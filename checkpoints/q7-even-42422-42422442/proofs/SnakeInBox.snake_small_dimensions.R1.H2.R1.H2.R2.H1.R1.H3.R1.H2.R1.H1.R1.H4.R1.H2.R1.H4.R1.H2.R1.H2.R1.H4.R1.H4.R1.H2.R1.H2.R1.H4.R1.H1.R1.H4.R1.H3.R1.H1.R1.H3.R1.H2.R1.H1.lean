import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s30132 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 1062944631225090188) (lf 7527136372163099492404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1990867) (lf 16846225512) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 1153049057888632852) (lf 2007157) (lf 2007157))) (node (node (lf 4899282953) (lf 1135006070465912884) (lf 4899282953) (lf 4899282953)) (node (lf 135801968320663) (lf 123158724870216) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 1071984265065775208) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956283625) (lf 8707755005684329529380) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 712727) (lf 15033983072) (lf 712727) (lf 712727)) (node (lf 17114325167) (lf 698139315498287116) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 1153029265873731592) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 1071975465952673840) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 9371729710346070769708) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1071941933532561430) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 6051207674188580175886) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211591) (lf 1153040265150922822) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 1134999476013858856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 9150593965840568942644) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443482309) (lf 1044942876092203076) (lf 16443482309) (lf 16443482309)) (node (lf 16712114357) (lf 10066984982) (lf 16712114357) (lf 16712114357))) (node (node (lf 1155085) (lf 963875884313002048) (lf 1155085) (lf 1155085)) (node (lf 1548467) (lf 139651667968076) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 7231763262812585050120) (lf 1827027) (lf 1827027)) (node (lf 14020088513050138345532) (lf 11140726822) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 153937533648916) (lf 1144050655733727352) (lf 153937533648916) (lf 153937533648916)) (node (lf 1663171) (lf 1130522263121756172) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1153056753664835592) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 15570108496) (lf 3490077) (lf 3490077))) (node (node (lf 8486322024707295297670) (lf 8265060173910305767468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874296258696) (lf 1062939682415673380) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1049465172316979368) (lf 9530114062) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3277145) (lf 1153051262549065832) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 1116987276527599660) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 112162400469046) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1130531063107223622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775538359) (lf 1153052356557783062) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11745222795) (lf 13423370312) (lf 11745222795) (lf 11745222795)) (node (lf 4362575925) (lf 139654620758136) (lf 4362575925) (lf 4362575925)) (node (lf 1024093) (lf 90169080578056) (lf 1024093) (lf 1024093)) (node (lf 9445881521099734106334) (lf 1071947978161913894) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1835200) (lf 9297942731852075089960) (lf 1835200) (lf 1835200)) (node (lf 1630279) (lf 16845488142) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 8560027917512914272268) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 17181769832) (lf 3326247) (lf 3326247))) (node (node (lf 92919873962120) (lf 98967723868206) (lf 92919873962120) (lf 92919873962120)) (node (lf 100344827939107644646129676) (lf 1130531060959739942) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792429645) (lf 1153049057485979662) (lf 68726792429645) (lf 68726792429645)) (lf 3178857))) (node (node (node (lf 4764917767) (lf 1144009973803499566) (lf 4764917767) (lf 4764917767)) (node (lf 1098977826827436180) (lf 7896107289032050409536) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 134150821412944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 140748494602276) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 1135019267223158860) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 85221278613512) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 1044909887320358920) (lf 17114603743) (lf 17114603743)) (node (lf 1157564759124213952) (lf 107757508788272) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 88255274414891845003001860) (lf 112161460944936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259987013) (lf 16845537300) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 8560172032700990390284) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 140750642348100) (lf 3506491) (lf 3506491))) (node (node (lf 26941055131685) (lf 9150548926545760272430) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040648847) (lf 127553751547952) (lf 16040648847) (lf 16040648847)) (node (lf 69826438324271) (lf 108861583835156) (lf 69826438324271) (lf 69826438324271)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 783718705078321192) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 7896107282434980642868) (lf 1433647) (lf 1433647)) (node (lf 16309182611) (lf 16846274670) (lf 16309182611) (lf 16309182611)) (node (lf 13724918087124272316468) (lf 7231862349700968775702) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11342520453) (lf 918834384642531382) (lf 11342520453) (lf 11342520453)) (node (lf 1107986125593821334) (lf 139651399532616) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885001) (lf 140754334580840) (lf 16711885001) (lf 16711885001)) (node (lf 1153058410315284696) (lf 9076770951952484466724) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 118209782145171) (lf 1144037461594194016) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702576) (lf 1130493675819008012) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 1153030365385375752) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 108864805060676) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120682653817520134) (lf 98967589650476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 747687708499165220) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751456828358694338600) (lf 7231862345302922264590) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293515) (lf 1044953867785797712) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 878297596391964716) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622121) (lf 139650057355316) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269854691524) (lf 1130534361507938372) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16443547829) (lf 135249997512726) (lf 16443547829) (lf 16443547829))) (node (node (lf 5167751181) (lf 1116998271643877440) (lf 5167751181) (lf 5167751181)) (node (lf 1564851) (lf 9371954913417183887446) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 81372987424776) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 135251071254566) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269907) (lf 7084324435803647606824) (lf 1269907) (lf 1269907)) (node (lf 11953832472922519257092) (lf 1130533258238197772) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315726437) (lf 1152999579327774732) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 16509747280) (lf 3440927) (lf 3440927))) (node (node (lf 57727112241189) (lf 9371864818334892130348) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679563) (lf 1107975678689460260) (lf 1679563) (lf 1679563)) (node (lf 1925227) (lf 882783597659455502) (lf 1925227) (lf 1925227)) (lf 3539291))) (node (node (node (lf 13221666949) (lf 819750793317302307) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1130534361642156102) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775440055) (lf 91270471270436) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1433743) (lf 1135017070347386952) (lf 1433743) (lf 1433743)) (node (lf 4094074925) (lf 698136016694919176) (lf 4094074925) (lf 4094074925)) (node (lf 1810637) (lf 91268592222216) (lf 1810637) (lf 1810637)) (node (lf 141304359002361) (lf 8781623047872106397734) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 352291) (lf 7896026211044618059816) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 85221681266702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 891789696731316236) (lf 15906676901) (lf 15906676901)) (node (lf 3211569) (lf 135256305746036) (lf 3211569) (lf 3211569))) (node (node (lf 127554691580040) (lf 9150404811357684154414) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306960629957) (lf 1098969578946330662) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 675621313334919188) (lf 139104127639725) (lf 139104127639725)) (lf 3342697))) (node (node (node (lf 11208302727) (lf 918833290969448500) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258023) (lf 112163071557696) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288983) (lf 17181925456) (lf 6510288983) (lf 6510288983)) (node (lf 66528440393833) (lf 118758262374436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 1008923977362178134) (lf 1220629) (lf 1220629)) (node (lf 8523358271) (lf 1044920334828765192) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 9127460872) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 108857020432432) (lf 3219847) (lf 3219847))) (node (node (lf 99517145063557) (lf 117659019165736) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453641) (lf 1044920335634071572) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 8707754992490189996044) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 1153040265016705092) (lf 3408193) (lf 3408193))) (node (node (lf 59926672416805) (lf 9371954891426951331886) (lf 59926672416805) (lf 59926672416805)) (node (lf 130856783528078) (lf 138004682096688) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040943791) (lf 129752305074196) (lf 16040943791) (lf 16040943791)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 918826693899681832) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 8265060178308352278580) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443400389) (lf 2097307) (lf 16443400389) (lf 16443400389)) (node (lf 16980549875) (lf 1153011674626949142) (lf 16980549875) (lf 16980549875))) (node (node (lf 1006739467) (lf 13087719478) (lf 1006739467) (lf 1006739467)) (node (lf 499763) (lf 117661435084876) (lf 499763) (lf 499763)) (node (lf 761939) (lf 1108016360619688046) (lf 761939) (lf 761939)) (node (lf 1040507) (lf 1153049058962374692) (lf 1040507) (lf 1040507))) (node (node (lf 117659959222418) (lf 16912769148) (lf 117659959222418) (lf 117659959222418)) (node (lf 17248559293) (lf 137998104920076) (lf 17248559293) (lf 17248559293)) (node (lf 1876131) (lf 140746615816200) (lf 1876131) (lf 1876131)) (node (lf 3293455) (lf 129755526299716) (lf 3293455) (lf 3293455))) (node (node (lf 127005338443943) (lf 9371765739143089799212) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906181) (lf 16845668388) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915945) (lf 8781388847497343172622) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244369) (lf 1108013059601662032) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 900827139401121836) (lf 4630618117) (lf 4630618117)) (node (lf 1369129474381430824) (lf 7896107283534492270646) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1098999269451923604) (lf 140750642962500) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 69827109511223) (lf 1153029266813255702) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11610988677) (lf 1144019869408149568) (lf 11610988677) (lf 11610988677)) (node (lf 1466539) (lf 9298276023513268551766) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 6124994647185017716744) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 7969876236634862157862) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 156136825651220) (lf 8264916056523206393896) (lf 156136825651220) (lf 156136825651220)) (node (lf 13758963909) (lf 1130537656284774412) (lf 13758963909) (lf 13758963909)) (node (lf 7852630117) (lf 675616915288408076) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 130856380121176) (lf 3195173) (lf 3195173))) (node (node (lf 26940786647049) (lf 9298167914032467279916) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663115) (lf 16845684774) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 891790796914212878) (lf 16040960235) (lf 16040960235)) (lf 3440993))) (node (node (node (lf 1006706695) (lf 900827139535339566) (lf 1006706695) (lf 1006706695)) (node (lf 11363716799950764785684) (lf 123157516910646) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804116164759) (lf 140754334302278) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805995245751) (lf 8560036937906308562980) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1171597) (lf 963882476215304259) (lf 1171597) (lf 1171597)) (node (lf 8389107757) (lf 85221278351368) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 7969741112153366380552) (lf 6510338135) (lf 6510338135)) (node (lf 141304358969537) (lf 13288128560) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1400995) (lf 7527172394363048755240) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 1130531059349127182) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 107761535320076) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 8560181070686570725444) (lf 3391797) (lf 3391797))) (node (node (lf 90068884478223274941366282) (lf 105564793733166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990904631520952460) (lf 107762541953072) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130307497500845) (lf 7305649324896429572116) (lf 130307497500845) (lf 130307497500845)) (lf 3162479))) (node (node (node (lf 13355835527) (lf 963869282075697204) (lf 13355835527) (lf 13355835527)) (node (lf 11437512784544503578662) (lf 123158187999296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288969) (lf 1130534362850115672) (lf 6510288969) (lf 6510288969)) (node (lf 1693419988264583272) (lf 135250937036836) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12147925139) (lf 1117010363385823299) (lf 12147925139) (lf 12147925139)) (node (lf 516143) (lf 1071941932593037320) (lf 516143) (lf 516143)) (node (lf 1585320401457315920) (lf 130851011411976) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 140750776483888) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 9298167911833444024360) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 10403102742) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 1062926485121794060) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 1153051260133146692) (lf 3547567) (lf 3547567))) (node (node (lf 90673421238059478307651596) (lf 9298276001523035996206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513262256791060552) (lf 16845930564) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718383) (lf 8560172037099036901396) (lf 17114718383) (lf 17114718383)) (lf 3473789)))) (node (node (node (node (lf 1335435) (lf 1008913530189774888) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 117659824472116) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832836757) (lf 107762542051396) (lf 14832836757) (lf 14832836757)) (node (lf 16980582645) (lf 10066722838) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476770955) (lf 1144014371850010678) (lf 11476770955) (lf 11476770955)) (node (lf 1007679) (lf 123158993305676) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 76974940848136) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 1044926379994775590) (lf 2056427) (lf 2056427))) (node (node (lf 5972877333) (lf 17046683715) (lf 5972877333) (lf 5972877333)) (node (lf 614467) (lf 1130511268005314572) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1153040260990173192) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 127556637229126) (lf 3375389) (lf 3375389))) (node (node (lf 6715398561535624495238) (lf 7527172396562072010796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1044953874296258756) (lf 1130512369127571492) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108474212521) (lf 1153012773601722382) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359063) (lf 140753998102608) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 1008913530458210348) (lf 9463472261) (lf 9463472261)) (node (lf 92487031301390908245950482) (lf 9298059833138968330294) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106488855) (lf 138001997496390) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975031351) (lf 140747555340310) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918828891447050372) (lf 963880277192015907) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056363) (lf 138553498501216) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 675614716265152520) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544365527102) (lf 7969885243834116915238) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 157236471185422) (lf 9371720700947792756776) (lf 157236471185422) (lf 157236471185422)) (node (lf 15369609413) (lf 738675560569667598) (lf 15369609413) (lf 15369609413)) (node (lf 7852564517) (lf 90169349013516) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 129757942218856) (lf 3162407) (lf 3162407))) (node (node (lf 92919941079177) (lf 9372062976718496792620) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 91269867634726) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 1098956382189256718) (lf 16040943787) (lf 16040943787)) (lf 3228003))) (node (node (node (lf 1543626759) (lf 11678277678) (lf 1543626759) (lf 1543626759)) (node (lf 134702322458773) (lf 139650191573046) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 138004279394384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805189939383) (lf 891802890870849572) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1204243) (lf 13690830915) (lf 1204243) (lf 1204243)) (node (lf 16980123837) (lf 882790748243132424) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 882780298319101960) (lf 778327) (lf 778327)) (node (lf 141304224555201) (lf 15838576688) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 29139809902597) (lf 9150485872852442087464) (lf 29139809902597) (lf 29139809902597)) (node (lf 8486466154191170060422) (lf 738675560972320788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 17181016076) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 1044942872669454404) (lf 3424567) (lf 3424567))) (node (node (lf 11745452171) (lf 9150485876150976970798) (lf 11745452171) (lf 11745452171)) (node (lf 16040681671) (lf 10402529328) (lf 16040681671) (lf 16040681671)) (node (lf 1067481769849749676) (lf 972858889278455828) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3482023))) (node (node (node (lf 1122313) (lf 12080930868) (lf 1122313) (lf 1122313)) (node (lf 135801968418967) (lf 112163608428616) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272279) (lf 1130538760896692312) (lf 15101272279) (lf 15101272279)) (node (lf 136905775554793) (lf 8560172045895129923620) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 188435) (lf 1144031961552699459) (lf 188435) (lf 188435)) (node (lf 12953575599) (lf 1130538755527983112) (lf 12953575599) (lf 12953575599)) (node (lf 15101305049) (lf 882780299124572168) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 130849266335792) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855906) (lf 9372080988917983051816) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166948361) (lf 891797948437413910) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 8560262104693537964044) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 140750776565830) (lf 3260741) (lf 3260741))) (node (node (lf 130304812884133) (lf 7527091336166825705524) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791060552) (lf 2056272) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443662547) (lf 972858889278717972) (lf 16443662547) (lf 16443662547)) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 100066497421366) (lf 90119) (lf 90119)) (node (lf 1062952877763674252) (lf 7896071253637961613364) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728659) (lf 15838961772) (lf 1728659) (lf 1728659)) (node (lf 68727597867123) (lf 6125057705276382412822) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9740205152082650513412) (lf 1144013272338382900) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 855784546461073558) (lf 9371954905720602493000) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762043081) (lf 1130534363923857512) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641238745) (lf 1153030367264423972) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5838921751) (lf 1117015863829921888) (lf 5838921751) (lf 5838921751)) (node (lf 1144019871287656622) (lf 1130484879725854732) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 876645) (lf 891787498379329544) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 140753058463792) (lf 3293449) (lf 3293449))) (node (node (lf 30239724216359) (lf 7379508371979579588652) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745161) (lf 1130538756467507222) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196222757368004680) (lf 6125057700878335901710) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227975) (lf 1153049061244076102) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 1144006675268616232) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 9298167918430513791028) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832672917) (lf 1130531062973005892) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 118757322850326) (lf 16980549861) (lf 16980549861))) (node (node (lf 3020005387) (lf 963875879145463872) (lf 3020005387) (lf 3020005387)) (node (lf 1548459) (lf 9372081008709192351820) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 7969633025762309292040) (lf 1827019) (lf 1827019)) (node (lf 114852565098911132447113276) (lf 118758396592166) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1261056275651919880) (lf 1144050653250650179) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1728707) (lf 1044920335097200652) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 6051171644292049518604) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 15838576720) (lf 3522845) (lf 3522845))) (node (node (lf 1384489) (lf 112161729380396) (lf 1384489) (lf 1384489)) (node (lf 1044953874296242312) (lf 1130533259848810532) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9150634525732254580904) (lf 118756785979406) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359067) (lf 9076897093423981297774) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 1135001675037114412) (lf 11074117765) (lf 11074117765)) (node (lf 16308953267) (lf 9150503894947532996662) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215052822) (lf 1062958374113345606) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204444672231) (lf 1153055655092715542) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1171595) (lf 1117002671837872200) (lf 1171595) (lf 1171595)) (node (lf 4362575917) (lf 139654889193596) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 7969732104954111623176) (lf 1843421) (lf 1843421)) (node (lf 9445881521099733975230) (lf 1098969576328790054) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 6715425583125804515368) (lf 1335331) (lf 1335331)) (node (lf 12027736550504451858498) (lf 882790748645785614) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241445) (lf 1153011673955860492) (lf 15638241445) (lf 15638241445)) (node (lf 3244331) (lf 134156257230956) (lf 3244331) (lf 3244331))) (node (node (lf 127554691580068) (lf 9371756733043346669614) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886871749) (lf 1062940781927301158) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 1153052356020912142) (lf 68726792233005) (lf 68726792233005)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 819754099167117364) (lf 4765048839) (lf 4765048839)) (node (lf 9002857884217955877012) (lf 109964048269376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 138005084799056) (lf 1777753) (lf 1777753)) (node (lf 9372063017957162926262) (lf 107763145932836) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12013723795) (lf 1135019264605519939) (lf 12013723795) (lf 12013723795)) (node (lf 4362592311) (lf 137997836746760) (lf 4362592311) (lf 4362592311)) (node (lf 1827031) (lf 1098953083654111240) (lf 1827031) (lf 1827031)) (node (lf 1157563659344150720) (lf 972885277557686320) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 99517413531813) (lf 9150503887250951602216) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 882790749048438804) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 1153029266142167052) (lf 7986798631) (lf 7986798631)) (node (lf 3522875) (lf 8560262135479863541828) (lf 3522875) (lf 3522875))) (node (node (lf 59926403964941) (lf 9298122879135705120814) (lf 59926403964941) (lf 59926403964941)) (node (lf 130856783528134) (lf 138004279394352) (lf 130856783528134) (lf 130856783528134)) (node (lf 1648378493627318318) (lf 9932767252) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 878297596123529256) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 109963242962996) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352197) (lf 16375832692) (lf 14564352197) (lf 14564352197)) (node (lf 139104933028083) (lf 7305649325995941199894) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13490004101) (lf 963877534855512118) (lf 13490004101) (lf 13490004101)) (node (lf 1107989974220062870) (lf 9298276015816687157320) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930377) (lf 1071986464089030764) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521933528) (lf 8707908128071660404772) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 118209782145159) (lf 16644333688) (lf 118209782145159) (lf 118209782145159)) (node (lf 175926223028284) (lf 747682759690207244) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 972852292208951304) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 13153992772) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952352403462) (lf 9297969755648862617644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906183) (lf 90170355744804) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196222757367775272) (lf 7305649321597894688782) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457357) (lf 1062968266563715152) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630585349) (lf 810742494416699427) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605737) (lf 9372080995515052818484) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679371776148) (lf 1098986071620747332) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9298276040563618513076) (lf 17181098006) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9887797121270128132100) (lf 1116998268757762112) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564843) (lf 136353804124246) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 7305577260705321746440) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 17181229094) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269899) (lf 7379472340983537303592) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 1071941932861472780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 666609713886167052) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 2097232) (lf 3490079) (lf 3490079))) (node (node (lf 26940786663433) (lf 117659287601196) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772262603) (lf 91269867372582) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 7969876223440722624526) (lf 7449976939) (lf 7449976939)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 819750800632234030) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 9150548930943806783542) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 1098987171132375110) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775308983) (lf 7231871364596804927524) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11745222795) (lf 1144024267454660680) (lf 11745222795) (lf 11745222795)) (node (lf 499765) (lf 738675560167014408) (lf 499765) (lf 499765)) (node (lf 2072797) (lf 7231871349203642138632) (lf 2072797) (lf 2072797)) (node (lf 141304359002337) (lf 1153052357631524902) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 417827) (lf 9150404808059149271080) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 137998239399950) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 76971183046668) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 17181868148) (lf 3244337) (lf 3244337))) (node (node (lf 127554691563656) (lf 9297978763947629002798) (lf 127554691563656) (lf 127554691563656)) (node (lf 121509793800333) (lf 1107976778201088038) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 7969669061156398088212) (lf 130307900154029) (lf 130307900154029)) (lf 3195245))) (node (node (node (lf 13355786375) (lf 918833285130903604) (lf 13355786375) (lf 13355786375)) (node (lf 65424633258007) (lf 9371864829330008408128) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526426882121) (lf 1044953871208480856) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440393817) (lf 127554355527716) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 172051) (lf 14362632278) (lf 172051) (lf 172051)) (node (lf 4228309039) (lf 1130531058946473992) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 118756383326216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227907) (lf 972886377069330480) (lf 3227907) (lf 3227907))) (node (node (lf 125906229469349) (lf 9150548923247225389096) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745223) (lf 1071941933398343700) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 1153030365653811212) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 8781695121958818873412) (lf 3440961) (lf 3440961))) (node (node (lf 59926672416781) (lf 136351119769646) (lf 59926672416781) (lf 59926672416781)) (node (lf 130856783495310) (lf 138005084799024) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718439) (lf 17181081620) (lf 17114718439) (lf 17114718439)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 918841537642201128) (lf 1335431) (lf 1335431)) (node (lf 61026049810447) (lf 112162266251316) (lf 61026049810447) (lf 61026049810447)) (node (lf 14161584277) (lf 2097403) (lf 14161584277) (lf 14161584277)) (node (lf 139104664576181) (lf 91269531746326) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5033271307) (lf 1116992774085738550) (lf 5033271307) (lf 5033271307)) (node (lf 1007677) (lf 9150548943038434689100) (lf 1007677) (lf 1007677)) (node (lf 1007711) (lf 1130538762373087342) (lf 1007711) (lf 1007711)) (node (lf 2072827) (lf 11140464678) (lf 2072827) (lf 2072827))) (node (node (lf 963870385950048390) (lf 16912449603) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140750441922748) (lf 10403020812) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925351) (lf 8560262102494514708488) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 17181474884) (lf 3375385) (lf 3375385))) (node (node (lf 127005875314855) (lf 7527136367765052981292) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502109321) (lf 882795697320525860) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608430249) (lf 9076536752677232869390) (lf 128108608430249) (lf 128108608430249)) (node (lf 3342673) (lf 140753058463824) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 918828892922937388) (lf 2483200005) (lf 2483200005)) (node (lf 1369129474381414440) (lf 8265042165009354391606) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1098999269854576788) (lf 140750642700356) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 66528440148023) (lf 1153030366324899862) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13758472325) (lf 1144019866924638272) (lf 13758472325) (lf 13758472325)) (node (lf 1466523) (lf 9372062999808240975958) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 675614714117668872) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 8560172046994641551398) (lf 2089087) (lf 2089087))) (node (node (lf 156136825651212) (lf 94569274638376) (lf 156136825651212) (lf 156136825651212)) (node (lf 112713432342661) (lf 1107970729880502284) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 1153003977374351372) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 134154915053656) (lf 3227941) (lf 3227941))) (node (node (lf 57727649128485) (lf 136350985551916) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772246155) (lf 882796796832153638) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 1153030365788028942) (lf 15906726091) (lf 15906726091)) (lf 3490145))) (node (node (node (lf 1543577607) (lf 918829992434565166) (lf 1543577607) (lf 1543577607)) (node (lf 11363716799950764670996) (lf 9371954895824997842998) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 122609976533143) (lf 118757658394704) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310323415) (lf 9002758795676143108132) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171593) (lf 963882483530252364) (lf 1171593) (lf 1171593)) (node (lf 1024061) (lf 137997836484616) (lf 1024061) (lf 1024061)) (node (lf 8523620447) (lf 9002758780282980319240) (lf 8523620447) (lf 8523620447)) (node (lf 141304358772929) (lf 655408) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1466531) (lf 7896107275837910876200) (lf 1466531) (lf 1466531)) (node (lf 127008023060679) (lf 1071941932995690510) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 9395896332) (lf 7449944167) (lf 7449944167)) (node (lf 3424565) (lf 8707755023276515573828) (lf 3424565) (lf 3424565))) (node (node (lf 11745468587) (lf 9371810776238875213870) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464460) (lf 138001863180336) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127393965) (lf 8560027921910960783380) (lf 139104127393965) (lf 139104127393965)) (lf 3244399))) (node (node (node (lf 11208417415) (lf 963877534721294388) (lf 11208417415) (lf 11208417415)) (node (lf 11437512784544503578646) (lf 136352327729216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967257) (lf 1098997066737025112) (lf 8120967257) (lf 8120967257)) (node (lf 1693419988264583256) (lf 17181212708) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12147925125) (lf 1135024764781297750) (lf 12147925125) (lf 12147925125)) (node (lf 8523341871) (lf 1130534357481406472) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323098192) (lf 135249057988616) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3416479) (lf 118753162035248) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565637) (lf 136350717116456) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 10067337238) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1098955282677628940) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 972886377069412422) (lf 3178821) (lf 3178821))) (node (node (lf 90673421238057828838834188) (lf 9372062977818008420398) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 184723389907016) (lf 13288824902) (lf 184723389907016) (lf 184723389907016)) (node (lf 1144045712696983726) (lf 891794095449096212) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3506557)))) (node (node (node (node (lf 1597579) (lf 11275624488) (lf 1597579) (lf 1597579)) (node (lf 855780147877691534) (lf 9298122882434240004148) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443449541) (lf 138001863278660) (lf 16443449541) (lf 16443449541)) (node (lf 139104933028021) (lf 972859988790083606) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624254603) (lf 1144014369366499382) (lf 13624254603) (lf 13624254603)) (node (lf 417835) (lf 9371954907919625748556) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 630578719991365640) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 1098969576328527910) (lf 2072701) (lf 2072701))) (node (node (lf 5972877321) (lf 17047249022) (lf 5972877321) (lf 5972877321)) (node (lf 680003) (lf 891797947766325260) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 9076842994153359736840) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 130855172161606) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707362447522) (lf 109962706092076) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 972888033719779464) (lf 972867689868099620) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136904835670185) (lf 78070694674446) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408215) (lf 8707908156658962727000) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000343173) (lf 11543085091) (lf 10000343173) (lf 10000343173)) (node (lf 12282405043) (lf 9371846809433940754486) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 972886381565771846) (lf 65426780905495) (lf 65426780905495)) (node (lf 113038991888536552793096246) (lf 8560262110191096102934) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1171471) (lf 963880277192015939) (lf 1171471) (lf 1171471)) (node (lf 2056347) (lf 139653010145376) (lf 2056347) (lf 2056347)) (node (lf 794717) (lf 8559964864919107715080) (lf 794717) (lf 794717)) (node (lf 115457101795695841518534718) (lf 1153030367398641702) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 157236471513110) (lf 6715398561528040243240) (lf 157236471513110) (lf 157236471513110)) (node (lf 13758931077) (lf 747682759824424974) (lf 13758931077) (lf 13758931077)) (node (lf 6778560549) (lf 7231862344203410636812) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 130857453863016) (lf 3211559) (lf 3211559))) (node (node (lf 128104447402149) (lf 9372080991117006307372) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 137999850012710) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 140747018469390) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260771))) (node (node (node (lf 2617368583) (lf 13087653934) (lf 2617368583) (lf 2617368583)) (node (lf 846776247694688404) (lf 9372062982216054931510) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798002144061571222) (lf 129752774836304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372063017957968363734) (lf 972867685371478052) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1543675923) (lf 13691805772) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 1130511267736879112) (lf 12685058221) (lf 12685058221)) (node (lf 1040479) (lf 891787497708060680) (lf 1040479) (lf 1040479)) (node (lf 141303956119745) (lf 16509747248) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 88253503491431971867082756) (lf 9371846801737359360040) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 747682760227078164) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 7305793435686459179020) (lf 7986864231) (lf 7986864231)) (node (lf 3359035) (lf 1062957271447371844) (lf 3359035) (lf 3359035))) (node (node (lf 15772016811) (lf 9371846805035894243374) (lf 15772016811) (lf 15772016811)) (node (lf 13624729743) (lf 16844980272) (lf 13624729743) (lf 13624729743)) (node (lf 1135037413930401964) (lf 1062930883168043028) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3195253))) (node (node (node (lf 2751537159) (lf 12080144436) (lf 2751537159) (lf 2751537159)) (node (lf 105015642742935) (lf 117661166649416) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 140751984877656) (lf 14564384969) (lf 14564384969)) (node (lf 141303956300009) (lf 9076680879959936892964) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5838659603) (lf 1144031966183538774) (lf 5838659603) (lf 5838659603)) (node (lf 17114341567) (lf 140747891343368) (lf 17114341567) (lf 17114341567)) (node (lf 17248821469) (lf 7969876220142187741192) (lf 17248821469) (lf 17248821469)) (node (lf 3383707) (lf 134148203872304) (lf 3383707) (lf 3383707))) (node (node (lf 8412490009117514285188) (lf 6715398563727063498796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 85222218137622) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 8707836057283482812428) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 8560262136579375169606) (lf 3293509) (lf 3293509))) (node (node (lf 130303739076749) (lf 7896026217641687826484) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 14496784472) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1044916484390387732) (lf 16577880275) (lf 16577880275)) (lf 3408255))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 774711505823563816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 105565196386356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 16846258284) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867061) (lf 738672805482364950) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11342520455) (lf 1144013269854871604) (lf 11342520455) (lf 11342520455)) (node (lf 1107989974220161190) (lf 136352864600136) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272265) (lf 1130537662458789992) (lf 15101272265) (lf 15101272265)) (node (lf 141303956185305) (lf 8560262117887677497380) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 47832446984211) (lf 1117015865977405536) (lf 47832446984211) (lf 47832446984211)) (node (lf 1581121) (lf 698140415009931276) (lf 1581121) (lf 1581121)) (node (lf 843811) (lf 7969885227341442498568) (lf 843811) (lf 843811)) (node (lf 3326217) (lf 140753461166128) (lf 3326217) (lf 3326217))) (node (node (lf 88858040197222780681601030) (lf 7527082324569524437036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502125765) (lf 140747891458070) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196222757368004648) (lf 738668407435853838) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293511) (lf 1153051260267364422) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 1144021519011135528) (lf 872488965) (lf 872488965)) (node (lf 26941189365801) (lf 9371954894725486215220) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482261) (lf 1062957274601717828) (lf 16443482261) (lf 16443482261)) (node (lf 139104664461493) (lf 127553416003606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5167489035) (lf 12886237248) (lf 5167489035) (lf 5167489035)) (node (lf 1548443) (lf 123159664394326) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 6124985639985762959368) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 127554489745446) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 153937533648904) (lf 1144052854756982908) (lf 153937533648904) (lf 153937533648904)) (node (lf 1613893) (lf 1130531059214909452) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 639588118269378572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 15972810832) (lf 3359007) (lf 3359007))) (node (node (lf 26940786663461) (lf 9150503889449974857772) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1071946881670430756) (lf 1663051) (lf 1663051)) (node (lf 1117020816129196200) (lf 17181032462) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391835))) (node (node (node (lf 13221601413) (lf 1144008874291871788) (lf 13221601413) (lf 13221601413)) (node (lf 16308920467) (lf 9371864823832450269238) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748167) (lf 1130533262130511942) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672215) (lf 1153056754604359702) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11745222791) (lf 1135017068199903304) (lf 11745222791) (lf 11745222791)) (node (lf 532541) (lf 9372081032898448162936) (lf 532541) (lf 532541)) (node (lf 15101305037) (lf 9002749773083725561864) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099197104318) (lf 1107976775717748774) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 303139) (lf 9297969753449839362088) (lf 303139) (lf 303139)) (node (lf 12027664485213765386246) (lf 1130511268139532302) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443613413) (lf 747674507178983436) (lf 16443613413) (lf 16443613413)) (node (lf 3457325) (lf 135255768875116) (lf 3457325) (lf 3457325))) (node (node (lf 1044928033423917192) (lf 7379517380278345973806) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 1071947981182058534) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 675621311187435540) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3228009))) (node (node (node (lf 9597689991) (lf 864790095440904244) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675319459988) (lf 9371846814931498893376) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287348809) (lf 138005219033168) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372058511608756486326) (lf 108862657576996) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14161207443) (lf 1144026466477916236) (lf 14161207443) (lf 14161207443)) (node (lf 4362592303) (lf 972862740790706184) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 107761266884616) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 1044942872669356080) (lf 3162371) (lf 3162371))) (node (node (lf 95119098552453) (lf 9298077839840896450600) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852103) (lf 891797948303196180) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 891789697402585100) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 8707836088069808390212) (lf 3350935) (lf 3350935))) (node (node (lf 33538393350181) (lf 9371909855430677545006) (lf 33538393350181) (lf 33538393350181)) (node (lf 122059348295822) (lf 129752774836272) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114718443) (lf 118757188632596) (lf 17114718443) (lf 17114718443)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 810740302842593320) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 9150485879449511854132) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443449555) (lf 16846323828) (lf 16443449555) (lf 16443449555)) (node (lf 16712114419) (lf 8560027923010472411158) (lf 16712114419) (lf 16712114419))) (node (node (lf 13490266249) (lf 1008906383028650038) (lf 13490266249) (lf 13490266249)) (node (lf 9076653868811560468630) (lf 9372062992111659581512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 1130534364192292972) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1153058410180968664) (lf 8781695104366632828964) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 100065692762246) (lf 16643981379) (lf 100065692762246) (lf 100065692762246)) (node (lf 1441187619047702576) (lf 1130494775330652172) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 1044909887320621064) (lf 1990885) (lf 1990885)) (node (lf 3211535) (lf 118760409858116) (lf 3211535) (lf 3211535))) (node (node (lf 100617059377319) (lf 9371756731943835041836) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 137999715532836) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282196222757233557544) (lf 8560027918612425900046) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3178833) (lf 1071975465952673872) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 810742501865848876) (lf 1409392645) (lf 1409392645)) (node (lf 11215908654132681343016) (lf 7379562420672666271798) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098999269854691476) (lf 1107993270875504708) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2023543) (lf 882787995705966614) (lf 2023543) (lf 2023543))) (node (node (lf 11610988683) (lf 1135012670153392192) (lf 11610988683) (lf 11610988683)) (node (lf 1564827) (lf 138552827412566) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 666607517010395144) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345000124) (lf 7305793449980110340134) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 156134677839884) (lf 7527046293573482151976) (lf 156134677839884) (lf 156134677839884)) (node (lf 11953940559313576148996) (lf 1130534357749841932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 6051207673089068548108) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 127557845188696) (lf 3522847) (lf 3522847))) (node (node (lf 57727649128487) (lf 123156845821996) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758980235) (lf 137999849750566) (lf 13758980235) (lf 13758980235)) (node (lf 7449960523) (lf 8560172033800502018062) (lf 7449960523) (lf 7449960523)) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 878301994572759086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11363464594523139899412) (lf 9298122883533751631926) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415255) (lf 1107994370387132486) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421719) (lf 7305658340891777351716) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11745222791) (lf 1144024264971190339) (lf 11745222791) (lf 11745222791)) (node (lf 8389107765) (lf 747682759421771784) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 7305658325498614562824) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002305) (lf 9076897053841562697766) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1351843) (lf 9371765736944066543656) (lf 1351843) (lf 1351843)) (node (lf 14430052551) (lf 972862741193359374) (lf 14430052551) (lf 14430052551)) (node (lf 16443547813) (lf 972854491231944716) (lf 16443547813) (lf 16443547813)) (node (lf 3326259) (lf 891820483728162884) (lf 3326259) (lf 3326259))) (node (node (lf 1400875) (lf 9371765740242601426990) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1269808) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 738671705970737172) (lf 139104127590605) (lf 139104127590605)) (lf 3244397))) (node (node (node (lf 10134610055) (lf 918841538447507508) (lf 10134610055) (lf 10134610055)) (node (lf 65424633159703) (lf 117660629778496) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 1130531064315183192) (lf 5973401673) (lf 5973401673)) (node (lf 66528440295513) (lf 129753378816036) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 172037) (lf 14362001475) (lf 172037) (lf 172037)) (node (lf 516151) (lf 1062934733338279944) (lf 516151) (lf 516151)) (node (lf 1585320401457348696) (lf 127552476479496) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293443) (lf 1044943972181000240) (lf 3293443) (lf 3293443))) (node (node (lf 125905424130181) (lf 9371909852132142661672) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933166964745) (lf 1130537656821645332) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 972854491232206860) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 9076843027138708570180) (lf 3506497) (lf 3506497))) (node (node (lf 59926403915789) (lf 138550143057966) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770662473870) (lf 138005219033136) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203773452463) (lf 7305793440084505690132) (lf 140203773452463) (lf 140203773452463)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 963877533915988008) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 9371864822732938641460) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443400341) (lf 891820488761327684) (lf 16443400341) (lf 16443400341)) (node (lf 16443662517) (lf 7305658333195195957270) (lf 16443662517) (lf 16443662517))) (node (node (lf 2885804043) (lf 1135007172595253302) (lf 2885804043) (lf 2885804043)) (node (lf 516147) (lf 9298122895628379537484) (lf 516147) (lf 516147)) (node (lf 12765696389844770111562) (lf 140754334695542) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2089211) (lf 91264834207782) (lf 2089211) (lf 2089211))) (node (node (lf 117659959222406) (lf 16913031292) (lf 117659959222406) (lf 117659959222406)) (node (lf 565315) (lf 16845471756) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 8707836055084459556872) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 13288210502) (lf 3408153) (lf 3408153))) (node (node (lf 100617059360903) (lf 105564659515436) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 1130511269615927332) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 747675608838094862) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227987) (lf 140753326932048) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630683653) (lf 918841537910636588) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 140754334285892) (lf 1761367) (lf 1761367)) (node (lf 69826975260759) (lf 972859988790345750) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13758734477) (lf 918844280247222339) (lf 13758734477) (lf 13758734477)) (node (lf 2056371) (lf 9372081014206750490710) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 82472499068936) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 1153029267886997542) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279072875734794252) (lf 9150359772062875484200) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 15369576645) (lf 1130538755796418572) (lf 15369576645) (lf 15369576645)) (node (lf 7315693605) (lf 6125057699778824273932) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 135254426697816) (lf 3309861) (lf 3309861))) (node (node (lf 57727112224777) (lf 138550008840236) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1130511269750145062) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 972855590743834638) (lf 15906726059) (lf 15906726059)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 918841538044854318) (lf 2617319431) (lf 2617319431)) (node (lf 99517816152213) (lf 136351656640566) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 138003205521488) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323383) (lf 11006246948) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1155209) (lf 1008918479804039244) (lf 1155209) (lf 1155209)) (node (lf 12953559221) (lf 10402988040) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 1153012773199069192) (lf 794719) (lf 794719)) (node (lf 141304224751841) (lf 14496235568) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1351717) (lf 8265042157312772997160) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 1130534357884059662) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 118756651761676) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 1153030369411907652) (lf 3359031) (lf 3359031))) (node (node (lf 11611234443) (lf 7896107279136445759534) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 108862053597232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598604) (lf 91269397528596) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3285391))) (node (node (node (lf 13355901063) (lf 1008905283517022260) (lf 13355901063) (lf 13355901063)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 1130537661385048152) (lf 8120901705) (lf 8120901705)) (node (lf 1693419988264484952) (lf 7305793448880598712356) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 98966046916740) (lf 1135024762163740739) (lf 98966046916740) (lf 98966046916740)) (node (lf 1040447) (lf 1098963530357309448) (lf 1040447) (lf 1040447)) (node (lf 15101321433) (lf 17180983304) (lf 15101321433) (lf 15101321433)) (node (lf 3449251) (lf 127550328799280) (lf 3449251) (lf 3449251))) (node (node (lf 125906229436549) (lf 138549740404776) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 16845553686) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1107962482066587660) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 1044943972181082182) (lf 3195205) (lf 3195205))) (node (node (lf 130303739125925) (lf 9372080992216517935150) (lf 130303739125925) (lf 130303739125925)) (node (lf 184724396580940) (lf 16845946950) (lf 184724396580940) (lf 184724396580940)) (node (lf 7986913395) (lf 8560181044298291658772) (lf 7986913395) (lf 7986913395)) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 13087604776) (lf 1335443) (lf 1335443)) (node (lf 1071961176664260774) (lf 9371909858729212428340) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564237461) (lf 972885282054144068) (lf 14564237461) (lf 14564237461)) (node (lf 16712114405) (lf 140747555078166) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624270987) (lf 900827140743299136) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751533025017898) (lf 136353133035596) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056413) (lf 7969624018563054534664) (lf 2056413) (lf 2056413)) (node (lf 68727329366109) (lf 140748628820006) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5972860937) (lf 1135043456478969976) (lf 5972860937) (lf 5972860937)) (node (lf 1614019) (lf 85221547048972) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1153049057083326472) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 17181491270) (lf 3440925) (lf 3440925))) (node (node (lf 8486285992611741450374) (lf 9150485875051465343020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044945627757707400) (lf 1044925283906158628) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129425608) (lf 972855590743572494) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424599) (lf 8781695132953935151192) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074084997) (lf 11544059948) (lf 11074084997) (lf 11074084997)) (node (lf 12148170899) (lf 7896125297933001785398) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1130522267014070342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204444672243) (lf 1153040261929697302) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3154239499) (lf 963880284506996808) (lf 3154239499) (lf 3154239499)) (node (lf 9224227824150015983770) (lf 9372063005305799114848) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 1153003977105915912) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953199) (lf 972868784883367974) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 157236471513102) (lf 7379481348182792060968) (lf 157236471513102) (lf 157236471513102)) (node (lf 15369543813) (lf 1130494775464869902) (lf 15369543813) (lf 15369543813)) (node (lf 15906709733) (lf 7305649320498383061004) (lf 15906709733) (lf 15906709733)) (node (lf 3227943) (lf 134155988795496) (lf 3227943) (lf 3227943))) (node (node (lf 128104447402121) (lf 6715425586424339398702) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 972868789379727398) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 8560262105793049591822) (lf 1941613) (lf 1941613)) (lf 3309923))) (node (node (node (lf 4764852231) (lf 1116988376039227438) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675319574692) (lf 9372080996614564446262) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076770979996205891734) (lf 130852286480464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372063017957968363702) (lf 1044925280483147812) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10134659219) (lf 1117004865827602499) (lf 10134659219) (lf 10134659219)) (node (lf 16980091061) (lf 891797947497889800) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 74772159791112) (lf 15101321431) (lf 15101321431)) (node (lf 1157564759124410592) (lf 2097200) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 88255274414894044227608610) (lf 7896125290236420390952) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535120453701) (lf 137998641790996) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 882782498147827724) (lf 7449927751) (lf 7449927751)) (node (lf 3391803) (lf 1098986069003206724) (lf 3391803) (lf 3391803))) (node (node (lf 8633859947400709554314) (lf 112161863598126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040681615) (lf 118757658394672) (lf 16040681615) (lf 16040681615)) (node (lf 1135037413527748780) (lf 1098959680723877908) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3252619))) (node (node (node (lf 4899020807) (lf 1116991674574110772) (lf 4899020807) (lf 4899020807)) (node (lf 135802505322663) (lf 9150548940839411433544) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 1062977065811017832) (lf 16711885015) (lf 16711885015)) (node (lf 141303956299993) (lf 7969885242734605287460) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 188423) (lf 15033720928) (lf 188423) (lf 188423)) (node (lf 12819292335) (lf 140754333794312) (lf 12819292335) (lf 12819292335)) (node (lf 17248821465) (lf 8560172030501967134728) (lf 17248821465) (lf 17248821465)) (node (lf 3178761) (lf 17180524592) (lf 3178761) (lf 3178761))) (node (node (lf 8412526037914533249156) (lf 9150368781461153497132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333810761) (lf 972862741730230294) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738633) (lf 1153049057351761932) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342661) (lf 8707836089169320017990) (lf 3342661) (lf 3342661))) (node (node (lf 846771849111306380) (lf 8264961099116549947444) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12470512451469747699730) (lf 16846094424) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16309182643) (lf 140747421122580) (lf 16309182643) (lf 16309182643)) (lf 3441023))))) (node (node (node (node (node (lf 1106053) (lf 878296496611885096) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 7527172400960118521908) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 15973179502) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 90170020102166) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13490004103) (lf 864791194952532022) (lf 13490004103) (lf 13490004103)) (node (lf 1107989974220161174) (lf 138551887888456) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711950553) (lf 1130538761970434152) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812360920) (lf 8707836070477622345764) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838921751) (lf 1135030262339436640) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702576) (lf 738675560435449868) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 8560181037701221892104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 1108019656671526960) (lf 3195149) (lf 3195149))) (node (node (lf 88859811084653856798556166) (lf 8264952087519248678956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 140754333909014) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 90169483231246) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342663) (lf 1153056757825585222) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 783720904101576748) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622125) (lf 138550545711156) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443285653) (lf 1071964473856475204) (lf 16443285653) (lf 16443285653)) (node (lf 16980549813) (lf 129752439291926) (lf 16980549813) (lf 16980549813))) (node (node (lf 5167489029) (lf 12885450816) (lf 5167489029) (lf 5167489029)) (node (lf 2056381) (lf 9150593984532266614870) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 666607514862911496) (lf 1826971) (lf 1826971)) (node (lf 141304224653501) (lf 130853024677926) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 153937533632520) (lf 6420241649148895789096) (lf 153937533632520) (lf 153937533632520)) (node (lf 11953940561512800755778) (lf 1062934733606715404) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1876069) (lf 7969633027961332547596) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 16375513168) (lf 3408159) (lf 3408159))) (node (node (lf 22542605918217) (lf 9298077842039919706156) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328511995280900106) (lf 1098968479434702884) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1117020815994978472) (lf 7305793436785970806798) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3490139))) (node (node (node (lf 11074183301) (lf 810743601377476654) (lf 11074183301) (lf 11074183301)) (node (lf 8929043885775664726162) (lf 8265105215404137693238) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881991) (lf 1071965573368102982) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204444672183) (lf 747687701318516772) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1171591) (lf 1135017065582231619) (lf 1171591) (lf 1171591)) (node (lf 8389140541) (lf 698134917183275016) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 747672308155727880) (lf 16980386013) (lf 16980386013)) (node (lf 9408965512754617893054) (lf 140748629082150) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 319523) (lf 7379517376979811090472) (lf 319523) (lf 319523)) (node (lf 12027736542807803314182) (lf 891797947900542990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 9395634188) (lf 15906676933) (lf 15906676933)) (node (lf 3178801) (lf 17181802604) (lf 3178801) (lf 3178801))) (node (node (lf 1044928033423917192) (lf 100067235512366) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871693) (lf 1130534359494672422) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 82473304375316) (lf 139104127639757) (lf 139104127639757)) (lf 3309929))) (node (node (node (lf 10134560903) (lf 900818892459933748) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 7896125303430559924288) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 17181139024) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 11006509092) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1144026468625399884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532543) (lf 1130522262853320712) (lf 532543) (lf 532543)) (node (lf 2089183) (lf 108860778528776) (lf 2089183) (lf 2089183)) (node (lf 3195139) (lf 140750642249776) (lf 3195139) (lf 3195139))) (node (node (lf 125905692598437) (lf 9371864816135868874792) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 85222083919892) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 7969885229540465754124) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 8781623064364780814404) (lf 3375425) (lf 3375425))) (node (node (lf 26941055082509) (lf 123156980039726) (lf 26941055082509) (lf 26941055082509)) (node (lf 130855441318030) (lf 138004547862576) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203773485231) (lf 127553281785876) (lf 140203773485231) (lf 140203773485231)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 819747502097350696) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 7896125296833490157620) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564352149) (lf 16846340214) (lf 14564352149) (lf 14564352149)) (node (lf 136905641320629) (lf 8781388851895389683734) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 900812293645844612) (lf 12215148598) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 516157) (lf 9372081006510169096264) (lf 516157) (lf 516157)) (node (lf 778333) (lf 1130537662727225452) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 9076843009546522525732) (lf 1024123) (lf 1024123))) (node (node (lf 117657878806662) (lf 16644595832) (lf 117657878806662) (lf 117657878806662)) (node (lf 17248559295) (lf 85221546786828) (lf 17248559295) (lf 17248559295)) (node (lf 1876163) (lf 1107960283043332104) (lf 1876163) (lf 1876163)) (node (lf 3244303) (lf 127556503011396) (lf 3244303) (lf 3244303))) (node (node (lf 96218610196615) (lf 100067101294636) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 11007123492) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 8707601871202370748430) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211601) (lf 140751984590928) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 819749701120606252) (lf 2483134469) (lf 2483134469)) (node (lf 1369121227842879528) (lf 7896071254737473241142) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1098997070428668052) (lf 1130538759554515012) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 69827109511255) (lf 8560172038198548529174) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 13758472331) (lf 1135012667535679552) (lf 13758472331) (lf 13758472331)) (node (lf 2056383) (lf 139652339056726) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 8559955857719852957704) (lf 2056395) (lf 2056395)) (node (lf 9445872513899808129212) (lf 882796791798988838) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 156136825323532) (lf 7895981175048344272936) (lf 156136825323532) (lf 156136825323532)) (node (lf 11953940561512599404548) (lf 1098963530625744908) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258149) (lf 82472767504396) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 129756868477016) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241161) (lf 9150593961442522431532) (lf 57727112241161) (lf 57727112241161)) (node (lf 1925323) (lf 11141341222) (lf 1925323) (lf 1925323)) (node (lf 7449960491) (lf 1153029266276384782) (lf 7449960491) (lf 7449960491)) (lf 3408225))) (node (node (node (lf 1105927) (lf 900815593925050414) (lf 1105927) (lf 1105927)) (node (lf 11363716799950764785700) (lf 9371909859828724056118) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 118211661586583) (lf 140750777180230) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421687) (lf 7969741127546529169444) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 9597722761) (lf 1144024269602144328) (lf 9597722761) (lf 9597722761)) (node (lf 499757) (lf 1130494775062216712) (lf 499757) (lf 499757)) (node (lf 1826911) (lf 747672310303211528) (lf 1826911) (lf 1826911)) (node (lf 141304358969569) (lf 13153894448) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1368227) (lf 105564391079976) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 1044920335231418382) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 140746883989516) (lf 15369543845) (lf 15369543845)) (node (lf 3375413) (lf 7969885260326791331908) (lf 3375413) (lf 3375413))) (node (node (lf 3154485291) (lf 7896071250339426730030) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464516) (lf 2056240) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590573) (lf 90169885884436) (lf 139104127590573) (lf 139104127590573)) (lf 3309933))) (node (node (node (lf 11208351879) (lf 963869287243235380) (lf 11208351879) (lf 11208351879)) (node (lf 11437260579116744491030) (lf 9371909865326282195008) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901719) (lf 1071975468972752984) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 130852890460196) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 434197) (lf 14362894422) (lf 434197) (lf 434197)) (node (lf 8523341879) (lf 1130533257969762312) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 129751499767816) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326211) (lf 1062958370958917680) (lf 3326211) (lf 3326211))) (node (node (lf 99517413499013) (lf 123156577386536) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 747682760361295894) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1044912086343876620) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 1153049061109858372) (lf 3522881) (lf 3522881))) (node (node (lf 90671650296583557193433100) (lf 139649654702126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750395977) (lf 13154607172) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 882786896194338836) (lf 16040911023) (lf 16040911023)) (lf 3441021)))) (node (node (node (node (lf 1204363) (lf 1008898686447255592) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 8265105214304626065460) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482329) (lf 1130512371275055172) (lf 16443482329) (lf 16443482329)) (node (lf 139104933028069) (lf 1153012774138593302) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9597722763) (lf 1135007169977540662) (lf 9597722763) (lf 9597722763)) (node (lf 516139) (lf 9371909871923351961676) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 630578717843881992) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 972868784883105830) (lf 2056435) (lf 2056435))) (node (node (lf 1543675913) (lf 17046986878) (lf 1543675913) (lf 1543675913)) (node (lf 581699) (lf 882790748511567884) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 8781623031379431981064) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 118760544075846) (lf 3424537) (lf 3424537))) (node (node (lf 127005875364007) (lf 9371810775139363586092) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906121) (lf 891802896575283236) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899561) (lf 7969741115451901263886) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342675) (lf 140753461166160) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630814725) (lf 1008900885470511148) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 9150485880549023481910) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 108862053679174) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975162455) (lf 1044917583902015510) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 112711552835717) (lf 918844288233209928) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400987) (lf 136354475212896) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 7305586267904576503816) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 891803991053746214) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 157234323701774) (lf 9297933724652820332584) (lf 157234323701774) (lf 157234323701774)) (node (lf 13490495621) (lf 698140415144149006) (lf 13490495621) (lf 13490495621)) (node (lf 7852564549) (lf 738667307924226060) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 17181638744) (lf 3326245) (lf 3326245))) (node (node (lf 57727649128457) (lf 139649520484396) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551710733) (lf 891803996086911014) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 1071934784022380558) (lf 16040943819) (lf 16040943819)) (lf 3539297))) (node (node (node (lf 4764803079) (lf 1008901984982138926) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573477) (lf 138550679928886) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571270) (lf 127553751547984) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310192311) (lf 882795691481890852) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9530605704) (lf 13691543628) (lf 9530605704) (lf 9530605704)) (node (lf 12953559213) (lf 16845438984) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 9127198728) (lf 8523604055) (lf 8523604055)) (node (lf 141304224751809) (lf 15570108464) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 29140078370853) (lf 109962437656616) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430036103) (lf 1107970730014720014) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 129751768203276) (lf 7047274567) (lf 7047274567)) (node (lf 3408183) (lf 972885277557784644) (lf 3408183) (lf 3408183))) (node (node (lf 15772000427) (lf 109962840309806) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097415308) (lf 138001997414448) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135037413930598572) (lf 9932505108) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342703))) (node (node (node (lf 13356032135) (lf 1008913530995081268) (lf 13356032135) (lf 13356032135)) (node (lf 135801968418983) (lf 139650862661696) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498056) (lf 1108004265991782488) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303956300021) (lf 7969876235535350530084) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1237015) (lf 1144031964036055126) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 1130537656016338952) (lf 12953575607) (lf 12953575607)) (node (lf 17248821471) (lf 7305793433487435923464) (lf 17248821471) (lf 17248821471)) (node (lf 3514795) (lf 129749620490288) (lf 3514795) (lf 3514795))) (node (node (lf 6641602578041397330052) (lf 9372062974519473537064) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333745221) (lf 882790749182656534) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 140746884251660) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 1062958370958999622) (lf 3227973) (lf 3227973))) (node (node (lf 103915460010125) (lf 7084369478396991160372) (lf 103915460010125) (lf 103915460010125)) (node (lf 184724396580936) (lf 1269840) (lf 184724396580936) (lf 184724396580936)) (node (lf 16577896691) (lf 1153030366190682132) (lf 16577896691) (lf 16577896691)) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 1116985077504344104) (lf 1597587) (lf 1597587)) (node (lf 1071952929991475342) (lf 123157382692916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443449493) (lf 1130522266879852612) (lf 16443449493) (lf 16443449493)) (node (lf 136905641205941) (lf 108861718052886) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7453250302387237781643) (lf 918839882200670272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564861) (lf 138552156323916) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 78074452492296) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675216444) (lf 108862791794726) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1261056275651919880) (lf 1135043453861691459) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1630403) (lf 972862741059141644) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1153051256106614792) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 14496235600) (lf 3473693) (lf 3473693))) (node (node (lf 8486322021408760414342) (lf 7896125292435443646508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262138234951729288) (lf 1130531060825522212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117020816129425576) (lf 140747018207246) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490135) (lf 1153049062452035672) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221568645) (lf 13087637548) (lf 13221568645) (lf 13221568645)) (node (lf 16308936883) (lf 8265060179407863906358) (lf 16308936883) (lf 16308936883)) (node (lf 103366625961301253300994070) (lf 1044943975603830854) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775538391) (lf 1153049058022850582) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1215997189164187654) (lf 13422362691) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (node (lf 761933) (lf 738665108900970504) (lf 761933) (lf 761933)) (node (lf 141304358953151) (lf 1044926379995037734) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1843393) (lf 95668786282536) (lf 1843393) (lf 1843393)) (node (lf 8412634141899923931268) (lf 137998239137806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 7969732107153134878732) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 135255500439656) (lf 3309863) (lf 3309863))) (node (node (lf 128104447385737) (lf 7527082325669036064814) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 1044926383417786406) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 8781623034677966864398) (lf 68726792478797) (lf 68726792478797)) (lf 3342691))) (node (node (node (lf 2617434119) (lf 1135002774548742190) (lf 2617434119) (lf 2617434119)) (node (lf 1098981675319574676) (lf 7527172407557188288576) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061472918) (lf 138004682096720) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372063017957968232630) (lf 1098968476816900132) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12013707411) (lf 1117004870861127756) (lf 12013707411) (lf 12013707411)) (node (lf 16980091053) (lf 1130512367248523272) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 972852292208689160) (lf 1843423) (lf 1843423)) (node (lf 1157564759124410560) (lf 891820483057057840) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 88255274378863047984037892) (lf 8265060171711282511912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 10403086356) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 7969876222341210996748) (lf 7449927719) (lf 7449927719)) (node (lf 3440955) (lf 1107993268392165444) (lf 3440955) (lf 3440955))) (node (node (lf 1417261) (lf 117659421818926) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 138003205521456) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 107762072190996) (lf 1957999) (lf 1957999)) (lf 3277175))) (node (node (node (lf 4899020805) (lf 1135006073083625524) (lf 4899020805) (lf 4899020805)) (node (lf 135802505322647) (lf 9371909869724328706120) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509769) (lf 1130533264412213352) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775456473) (lf 8560181053094384680996) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 450583) (lf 15033172035) (lf 450583) (lf 450583)) (node (lf 17114325175) (lf 698136016963354636) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942040) (lf 9076680864566774104072) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211529) (lf 1062968266563715120) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113556504708) (lf 9297942734051098345516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 1130531059885998102) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731139051561) (lf 81373390077966) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162439) (lf 8781623065464292442182) (lf 3162439) (lf 3162439))) (node (node (lf 1062952877763674276) (lf 9371765743541136310324) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761491) (lf 15570526312) (lf 1761491) (lf 1761491)) (node (lf 9224480056519836713138) (lf 8560262109091584475156) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p30132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9e1f384a307d5447e01f808e8e171f9438547d38fba1f4a88ec1eb0a660efc88247398e7208ba3a3c1470e8d446e01d808e8faf178c3a087650fad1d6e3fc875b05390f5e26483d6a233165c29250e58ad6439286cc1470356436288bc4df09fd44562fb865aa22714f42d885d89fdf14041a34433829e3fba217c42f093210ca887c091221d444616b81fca21f442c86b510d868e442e05f91098e1e1e0a874c4a90946115a3bac7750fce018c8744747830e08c439cc7470e7143ae1ca90eaa1fb0c7402290fca20f0ea41f451058b561712857c56b063e0e2c85751038a2e146401050bb862e09b485d818921a343443c2510189fa0e6a87fc31f0a7a01141c390fd879a0cfa1e5c3cb078a12ca872c54121c943ee27184b2a1f313d424650f7862a0cb2815c31f0ad20e2c81550f58aba0d1a879c63d0a4943c602b90d684fb139c363427784ee09f415e50ef8a02418a876c3870b41067e0a7819ea1d715042d150e98f023d22873c017017143961c3859ca1c7159483150e180560cb286fc71b0e4d43760ed82bca0d341a43ba50db8056430a0c4c1470aca062286cc20b030d435e18b8561086e0d2286ac3ff08c1434e7f88780a17b1f9c85e50d18f561cfa867c77f0ee543362b786bd2102432e28d85f2a1931624863d0550f8143161068186a1870c5429b832c88bf1c143b28787068d0d1618b834488bb1174250845ea1830ffc22d50bf8bee152c29250bd8eea0cb2854c26d215142ee2b0843b069142e63d58702a16f019c047428b8aea01ac1ac428985120aa414550a9828e42a285ac03d216701ac04750b18e7a1c3e3ee870ea15f112c1ac50ad8012001c08650ab800e043a854c55900be0622132c16901e6098613282a104c1429e34884d305ea1adc852cfad02753ff6271834d08ad3fbe03b8fee822b0c047fe4111822a004408850a3829a010c0bb503d85ce135481e50a187520f922eec0dd01e9176e2ee850b0bb51d163ec8744a13f155c2c4509d8a9e05fa84dc413096542662fb862aa12f17dc2a5862aa12b0bf414150938a460082848c0dd021d423e284850b0be5198e3318f208f931d943e4508d8a8e3f823bfc7e50efe0d1a0afc145005e07b40af46639e3e19bc793465f8cbe1454331508b829e06862bb81a0a1130be480050879dea19bc779508590021d8e14e87710ec5420e13987fd0eb31f8c3ac50818ade1af432e507f8cba196c1408458a0fb10042ff47db8fce1f6a83dc15103aa008283cc6bd0be5418e02b9062a0ef004c2924f498aca0d1e18b83469e6b3d243378f34a0eb0c5c0318348a0e708ec15e466b8cd63cb2838c14f0ae61492837c76f0df941661b49058a0db137c1f2506b81061cc639890698fce1bfa3a5c7dd0e95419e2c3818720c31dbc3e047478fca1d1a82cd05920c2020a832d0550f19418e18b834701061dfc830c7e50df9417e1c0836715bd41760e9821aa0b7149434b85fb0965416618b81470e721dfc0c486330691415e1c8859c8fd7159c2cf46f38fd61bcc3d784ec8fdf0b1418547e18fde19cc37ac6f50fc10cae18a832aa0ab1f943bf5053893e12c41e85051828a057a825c6972095413e18a852d06e60caa826c7090e65412e2fc84b2a093189c356503da07a13b2823c4c906620f42822c69509ca195c361504385da03fc09d50418c461844292503f85a2170c350503d861a1ecc3da876ca0770bec3625039888240de3ce87288d5f133435746e98d261ab435785f70a8a1492373c0050dd21b9a81ac6950c7a1b0c25085fea0671fdc3d647178fc61c5a818c3010d8d40be2a181bb0b4140b6297815ea05711241ac50298822108425950278a7e167a812c2430579408e26483d2a0431884345501f84760a12794cf1f1e4219b4794501d802e043a363c6950d8d406e18e814d009600825aac4c909651f463f287d096a72d545a984b2a033153c025833e8ef71eac3bd50178fce1cc239bc0df05791bc63788736813f04ac04f50159fca0cb23d0c7d50f41404e262900387520f42392d0030e4940462ef82208df71c9437d900f8f5a13ba806c695034215cc2bb86c6a01715dc0cf5009829e0682803c0e30219401606e810ca0071fe43d6500183a608827ffc4c908553ff634a84e70be21b127fdc14f0af206827fcc7770e131f743844ff795321b2c54f47cd8fba1f327fac4c507a13fce34986ae9fe31f9c3ba4fef8af2067a3ccc7f90f313fb638d87ae9fd73ecc3d7479f8f6a1e7a3cec6f50f393fa63bd87ab0e693f9e16b8fd29fcb1dd43f387c29fc71814166869e9fc316c42eb4fdf8ea61f8c3f74fdd83a608722d3c53f0c5614542ce45a58b4a14242d34fdb8dee1fca7ecc0a10b7a3f4a7ebc7f70fd13f3e1658fce9fab05440a982bc9fa7074c1014fd1875a12ca7ddc68f1f753f3e34784c10c0a1a7a7e6cfbd06153f2e3b4871b8fda1c6a7e4cfbd06113f1e0b182db03f91d463f687509f8b0c8419184b29f8708ec7e0c1d305b60af27dfc4c102613ef67d987689f77130434f4fb98e5e1dbe3f287388df31be43b74fb781ba00827dac3ff08593ece3f687ea9f631d9c7d7c7f90e493eb63ff872b8f6a1caa3fbc7f90fed3eae05082029f530b6c0ff47218fee1fe43b346f78dee1c827d3c4bb058a04c2279c4d505ce04ea278c4f3091e13c27d2c3af07c5) (ReplayFast.packedGroup 6 0xa323fcd19f017d1f9e01f81058a820cfa002c0050fce44c47394005a01a1f9c8b68e67217e463c02c9179028e46348d680d522be45848c0809104160c5c05f870f0f061cf41a5818b020a0014016841d0ff146b68c68e6722da463c02c80d522be45848c9c09122b946362ac85651cfd45e672683671ca1457e6a083671a794036733916d201945761059048a01b01ac1ac85510fc60a2c70380590386023c01f803922be45e48ae8091041602fc387873d231a062a3f3ce672326403401f806b0fc61f9c04751ab8a4e0cfa863c347218e162a8d4ce0300b6382c7068e05035a415a8d3ce6506ba398a8d2c5690cf244528d1c14f004146867358e49035a39528cfc70f00090d268698348a33b10ac8cdc4a907a1433e01890d90aae433a8bbc7910eed4036806806b0fc645dc73b83731d09466619f854b085916363e0858b8b1a14042c551978a8e45328cac06b0fc5464e73283651cd146465cb8b990965463e70683671c1546361368e70a317360c7a4878323131e441f9518787760caa8c2c70d0e1e3fc43c18fef9fde0caa8c1c683086145b6033916d0012043a8c0ce7f1c9a06b472c517f9a6a0eec725517d9fca459a830d06122cd45ee73183bb1a7142fe85f8e7f06e639d28bccd4106e634ea8bbc37d06e239e28bad1670a5a00d48b9c7c322df3fc487b516d80ce023c033916d0fc6068c0de8e491b0e395473285650416016c0c3873d0e1e02fc04880d51a7145b60338e67011e03540d1916f22da361c7358e650aae01746c783470cce1e0c3c883f709d211cc2468e68a2e30ed41f9516f9cce458c033808f22db1f940e1516b80b6082c2ac8186a2d31e441fb51678a5a161a8b2c57106b1458e73583671cc9458672c83671cb9457e72883731c95457672e83731cad456e2ab834720ca0fda868cf4921a20622898c4fd0d0a123286cc3bb209d42fe1b3835d1cf142ee01683bb065142c602e9056a07f40fc7a44d8f8aae162c3e087c520aa1e441a383f300ba0ed469183bb077a36246c7909b8a8e0cfa83fc02d0dcd419e2cb867f0d0617fc2925059894212a41f247e783861f943f350579e921594105903ea09302fc85881868fcf1f9c73e83671d0940fe3c38741030d40b62b9819ca01b403473e835d1ced40361b883651ce91f7e24b87de9fc7137c8504dd384ce04423fccdd306ce37423f6c7d30bc51f9e1be83651cfd1f962bc83588fc715ac1ac47df89360f923eec56320b11f662bb907e88430e2421047d58ab2419a3dfc56f21351ef60a7900c8f77014489847b980aa43623dac31d217d1ece03190ba8cd719a433547ab828a40b23d4c68f207d1e9e34990488f4b150482b46a38d1e1a8a0aec14502b9056e0a2815a82c305140b04327862a0c9a194c31506510cbe18a832e8317051c0c54185828e06121a4c3170691061e0a381868d771a4435d46b78d221ada35ac6910d691dc63478fe28d3f1a3c34f434b862e0d2a350c68f0d411ae634886b88e5b1dc439647238ee21c8a3afc7b50ebd1d963da87b284731d9411c46ef8eca1bba382c7650e090e9e3d583a68ddb1eac37647858f561e12388c7ab0e211e2e3ec878a8ea71f8c3a9475d8fda1d72375c7ed0dd51d863fc87608eab1fe43aa47a38faa1f7a0e8c7dd03a11e463ee87908e0f1f9c38346e58fca1b92283c7bf0a0d1e5e3de85068f2b1eec28347898f72141a24ac7a909291d863d184948ebf1e9c24a475d8f4a12521fec79707f91d363ca83fc874f1e241d3429d8ec20a723a1c75f05391bae3ae829c84731d3411c41d18e860742002c6eb00091b9637280048ddb1bb400246ef8dde001287ac05d21e90626031818885170c7c14550f186da43c284ec14d213941f634b907c82bf14d40af4f4980c63d22357c6930d5d40ee34a903aa05f15b481740e78252039a2ffc6970bfd07760a881dc8d831a5436046c38d2a1b0a362c6950d8906760a7819c8337053c0cd417f829a05fa0bec14d02f905e60a6817882f705340bd4199829e06622ddc6990b751ab634986ac8d571a4c35546a98d261aa21acc31f06b1091e0a9824682ef05340bb46b18d261ac27ddc2d31f750cfe18e833ea01701cc805512789ce449a22ac57508a9411617f90449ff701dc7fd5019863a4062864c2b105560a121a1c557062e43241a1515987fe115a103c70b0ee5080610082a3040d108601f831f0a960cfc21084112241455e01f8389011d455604880bea0cf06b48335153871a0c7c224828aa2a316c42ea50fd8a8e43f27e1c2fd1f85453e06983e68e831d943a0514d87520f4a89fc56f227d419e0a3820d20cd452e8308586a29316c47d2500b829e0a048055147a18e161a8a2c4a908c1450e271845aa2830ea41f1432d862a14b41965133862e44ca84dd0cb0cb5108e211909aa17b0c5429690bca1c30c5429690e088bf155c22f513f8d7a196a0d0c073029e0a040d0513d8aae0d1a89dc267200944e62818586a26f032c0105135898613fa899c439069143160a390c4a263156486c409b813612ca897c52d0aa6161a896c5b3096544ae22581108e071f1c3d587030105405618a802b20291f2638287c90b0d44a63e48704a24f17c481850af80ea42ba207c40f096544961ef84b288ab0c7c03a845506b1448e264842c8f971f9c3e55121875212ca1f5c1bd011d)) (q (ReplayFast.packedGroup 6 0xbc0f39050a2c70e5c01e81bf216d457e2a6817ca2bb10741305155807a023a899c2db1fa5443e034808ea213150c0bd50fba02e1f0c2c350f581aa0f4a83fc3ff21f5400e264914c9d0b079c7424d2d9a5a161a745c05b041615643a34e898ace1672742c53b20a23fa487b4e838ada150c73dc19f033a05f47e1817a9cf3153c0be4e758556080a706c54f02f5382e01e81769c13138c8834d8989c6115a6a0c03721ed34ee2ac8d889a6b15640d781869a471594031820d207d22e62bc80c903391c2e80183a9092e0f8a353c219205910668be828a881f1064207450380c244ca002cd871a6a140c0de806901aa15b40ce8209000a0e541c7839706b6399c353805d0e1634ec6918d3f01220eec01888b89a4701a40de856d033a082406a8d3b1a7201740488031017e348c38784390f060d1269dc05d1a8241fc8848344973311cc1fb470b8d4e01747338d350a0606f403480d50ada06741048005072a0e5c1ad900b0e1634fc74480910ac24432385cb991a7201743854b9980ba34ec8878e7a8d4f34d42818005072a0e3c73a81bd00d2035469e80311cce0eec048856d033a08241ad83e7042e39647fc8e810b621a9c7058059040d1a9e29e81bd00d203541c78d3d072a39d45cc8b970ada06740cf82fd06b6399c13a82bd00620eec19487771d061c2435380ab03be175a6a0ce7708723822281c50300ba399c002835b1c1a0e4c7428e791d1603546a04e91876a1752747c2f706253a2e01883bb1d153a36276875d0f5d3a2e1f9878f0f1a3fc482a8fee840f02441dd82069d0b01742ab83470f061e441f980d522f53836281805d1a6a01a4002835b1d163a1472e808d01aa35040488e911d1a15cc0ce819f041202fc3878783068a435c21c8e8f05023832748c05d21ea083c8854e8b8a06001402e8d3500d20d6c2ab83470f061c3c7458573011a03540ce8209017e024469c4e8b86820f9a732c23b04b536362bb819c8fa3090c83e45039cca34d46c6843300d215e40ce82fd041200141c4831f029e0d6c733808b01aa45545cf8b9d1cf239746a0803107763fe4745850307b2085c2f485f1013e008412082bd1d220c4435386e109d2404c1f885d50f1e149c7f8832a8a073a341f9878f0f1a3fc43e8832b0a0614042f15155800a0d6c7338e6322f6458469c507f9c1234ec02c91549caf076c2924e51894212a41f44e4d894e12c41f24e4b8a26175204cc5b90132077269acd351b0d3816239915e9a6b34d47244dd381ea360e31084289a6b34d402e800506b63d243c387410aca3814105818b01fe34d402e800506b63d243c387410aca381410587830e1e02fc0488dd31b05381669a800506b6392c7028e4d072a395c06a8f490f02051c02e83171a6e024401880f90dcd3936002835b1a6a3d243c387410aca01741a08e550416062c6e980ff2351392e7a48781028e017418b806701aa34dc0489091021e373406c907e9a6b00141ad8e6722ba39341c783891ca20354725917f1a6a45861f9917705153fe62998091006207ac0558ff90655457e2348aaaa2bb399c0028e6506b60e3c1c480d500b6457c8b08559035a45ac8ae876f01221f048b38d3aa2c3082c02d8e791a821c2e04883bb017e1c2c3c683f2a2bf397472b8d37228f0a2c89cc3bb20c144c627481409ba7374c0c550d98ace14f42cf458d835a1632867c3b9209d41868bb83f29cff1324707c3a9079d380e17f82bc9ba3131c3544d938fbe445a6c8c5290b05363e3b087189b1b02340024d8b898610aa6c4d06122d516368b5876f0b1936168a383469b0317dc33b913e9a5b1f0482a8f4881b7132480140bd8752411a002cd871cce45b400280bd00d21f9406d81bd011e008c01f80390ada06741048d2300b208247338e631a7245ec0488207817e081c1944d239c163824696805d01220eec45cd185017d036e05e80690fca00148b68e671c0e0164691808f004600fc01c803b01b639ac69c90cf1cc5036e02c8e7f1cea34f46e883150516024406d87730dca040445c4d239cce45b400280bd1c0e016403487e50346399404480d51a4639ac2ab8d8f068e199c8af4d239cd639a42ab83471b1e1e0c23991688fdb03c4073428b8062436205ec0bd051646546c580051cce0354691918b076a0eec3f38d88817b0a2c002916d1cce1fb405e8e0301aa34d4048805d062e03e408088b9068a1e043c186e70f2200c472591710fcd02f63f6805d062e45b4002828b1b0246540a385651e921e043c387411b0a035407f80f907ce062c2b3820b017a34dc37380311cae15042d04d859e921e0c387805d1c0a082c05f80911b07035469647ed8fda0a2a6c0c1a30fda392402e90571ca91fb68ca8e64851700148b68e0f1b02360c6c68d85035a44c4707916d1b0600146c68d851cce06b42ac8d81011202141458d8b1e921e0c82a87910f820fcc8b38587076a46ac6c4428b835a156402f828b22ca364c6c890a9041a1f5439e85030fd9383e002916d1c1e070c89c91a8a2bf12343c184e922d1383e002916d00d645941ac85510386383c89cd1a12261383e7068e031c1e06b470251318202254a806c20b030d383e7068e031c1e016c10a81870e7a1dbc3e987c12272178a002cd871cce001403487e5201a06f4047803f234d403600280690fca458c733428d853e) (ReplayFast.packedGroup 6 0x4a143bf821b18b612c4094849f02564a6c0f592891052008418e83d5253f4a4c1df929d9766082c5a1529b96162bfc583820b03d220a2944cc5b03d60a9415b820318b61dfc9429109100a144425884a7093e0f4c1f2929325124a42884d2850962127c88483d325354a5e094812b252d44260d191088eff316c15282b704064a14258849f07a61dfc0d1929b22132c2c0d281ad160e4424591529b825204ac0f5929325220ef480d8bb9034a399a3bfc3e1025204ac94d81eb25264a441de831d20362ee461b80211cce1594031851102be0cfc397835b0efd4a6e094812b25362c1c0f4929325220c7441e8020a53704a4095814d2036008494888daa53341bc041529782f605342878020a52b0b9c1855293825204ac419883500414a4694883bd07722c5a948cb1d077e3062947d28f034a06c4566528f971206ac565517da2fa06cc0d68b88a2fb2e740d28bbe98b70a9415b8203250a04a40958b271786316c010814d0a222e840f381a5100a45f4612928918861594593814d1742079c402802f0a224a2c19f835b20c60234576528b8962127c1e952898962127c94483d3067d4a261c48387038945f615282b7040605345d08b2703ce12c424f832507aa4a0c4194c5b854a0adc1019285164e12c424f831d07aa309462d92891741316e5e1831f1886159418e8c250062143c0bd81a318b631f40df8aed06c6418a62dc1a317860c7c62180630aca0c7461283610a5a45f42b287c722e2316a942c4b10252127c095814f00420c7418f850f07aa4a145938c25188600c49458ba102f6068c0dc81bb15da31f41bd928d8aae418a945c31d184a4a260f3883525070eec62d4807863a309429d81e700620c7c6218807037a2bb41b1928290630c7c621831d184a0d840d987ab1062201c39a808d21722bb4943c05701054a1624f84b1063a0f5493f849f09620c741ea81e9106a4a1458b83b916394a1618e9280a507015c8e9527f8a1e0c7c18e927f03d620d4940c3bf077a306293fcb1716362c1c299817b034606e40dd8ac7164600ac1bd855722e6161a414c129025620a44138020a4fb07a4583527b825604a480d8b17007a011c5638b0106f645d293cc10102711e9e26582dd0f4d49de0548132a4eb151c2a284288ed71d643b552738d3249c62db84b2a4df05440a7821aa4db12ec8fa526b81e61884217526989a61a4425d875ca4cf0ffc23d842aa4cb07641105263863a0c841e746258c261894292526189a61ea481984ec8f530bbc3d4525f8952128c22d525d827a496e39284eca28b138c8a283eca14f0ffc271834d08f63ff422c862d01ee429a92ccf591a1a0d8c7ba525786ba0dd4673525586ea0dcc68e52539ec234041c08f6ea4a3031c1ab83e6a49f11141f2524d8be2087a111c64509ca1b0a10fc2230556087a925c18d2493432410e52478a8605fa922c6f90929490e18086c4a463131c918419b8aee066a920c4b90ee148fe20380e6a47b0d5c850523b85b23fca91cc06f033148de17a84db0d71094e164815704a548d61d8809ea46715240bd520181d24802918c6d91fe5432e28a90caa10b1a443188237210a1ada3f0c7e11f75404605d901082f315240bc41358dee04d28f3c1790a9a152435847a989a6479a14dc4bd0f51093e14d81e1049d48be36a922d8c361ab2915c3b10186027a914c1952129482e26b920aa44f0ba435b522582c608f412d5211898e0b7c27086cb05fe3fcc36186c50b92484290ec0b12439488e0e980c90be20c04110522182c6096a90fc56d0b3948760568020a437058c0e052198476097a7e4cfc90d3d485e31680f7051147a626d91e89fbf0b347ef869ea42b1d6439452138ae6066a908c56f0dd1483e3fb86b89d33069c74c520d832a031410d520b8c5e1ada904c1fd0a9205f2903c2d3098216f4350520582c60972901c3ff08b10d561aa8524a403180412f51ff81d209828fec06f0041477628691dca3f7032484451f985ea1adc7d6813ca3ef18c431c8aaaa3eb03bc0984fdf9fbe09428f9c2b103fd47c61ff8428a3df0aac0ff51ed881a12ca8f5c6390d6d47a617791e78c621ada3cfc79f0ffd47962a68178a3c71c6c38a51e183fa075c2ea51df8092426a8eec51b0ba9476e0238176a3b303dc31682869c2b063410d4ccd8a8605e2658ce15199a018c0308cb0999b3854666805f196d3856029805500ae38528ebc53b22d147562a1803d02f546561c79194a1db150487651c98a7e47227dbc06d1f6d474e8359168a3a314040c351cf81c203d28e6c02920d647028e5c5590a5e161a8e4c5670d02167a353c06f0d4d471e013837921ed350629d8d40a38b011c2a6825902f9470e296916ea38314bc8b451bf810645be8b786fea37b1d2c11751bb8aae0dbc01491b98a5e1f228dbc1dd057946d6297855321f645a28d9c02500a2020a8d8c44b070a1f928d7c0250aa61f263e48082888b111c22284b2a35b085469a43df87b60f7c2114d858aa636128d5c04b1d0546a60f3822e9d0706ec741512587b64492862c55f2189469e29f86810b39467e1da91938a760caa8c7c363068d461e29d91868b771574012906287570eac2dd518d84760a1a8c5c083230b41bc0c351818aba418a8bfcff1065145f63c28346a2f701cc74151798af206728b8c3670b0d45b602d9192a2d3))) (q (q (ReplayFast.packedGroup 6 0x2e665cc91b2a38700ac8e1528195aa06dc8708ff124ff1f0c2c551b3963a31748d983e1169149f62d89070988704a4621527b82de07f2849c1290256148484951a385161ddc3c883bb06e60fca7fcc6831ff145fe30c86aca20704a40959102a0cf1a042145061810645fc37f50578016003429e82b3095a16c42ce90670b413fe634286ac86971cfc3c2834a8007000c5e64bc3836e4a32001c00318052bb601f803b08551dfe04880aa80070a9415b82030efe000c58981eb0962127c57683d315c20ef44d14aed962612c424f803f07aa2bb401f803b16c607ac94887cc95db127c258803f07aa07ac57647cd807600f415282b304b62f0a341c53f0d0616723e4d0610655000e0018b128b8b015c29481b706de155c3e4400380f217143e68003077a266661b892d87c2035a001c7cd0962127c1e9800300f217143bf82a5056e080c06b892d03d601e46308999164e0f841ce4c6187020f8461f4b27866e26623e6c4b1093e0f4c00181eb00f21dfc15282b704060d043e68b2706d2266419b839c964f015c1a08079025204ac62b81b723760dbc733899920360e723e6c057077a4a4462b804b036e46ec733400383d617143bf8023054a0adc10184b1093e0acc3e68155028a14d40d891690e5e468c1e98003062e015c8e9836306d23064630804904c62d9c1258985014a03ac3724003a346159c03c80230006035c1f08b26800706c429a91690e6a42e4399870903d6474c8d9800301560ef47fc4b27836214d48b487350ef6008c82b8b2724bb1a146274b278f4a2c9c60a5057893e12b461d837920ae30528d1c1b10a6a45a4399870903d6008c8d180ab0006474c1ad853f00f2035c1f091af0d063a228d7d1af186e0dfc61d51af86d20db462951a3a52201241de841b16ce442608e8c529ff32d24496c3e1186d1f360f5877f054a0adc10184b10252127c095892d0f9a406c023816907aa4a044c28b5f81de2d7a3e6c1eb054a0adc10187cd1ff1415e024842c9ff312c424f83d31345322e1958c7da0d2020a496c92d03d601e415282b7040631f4947893298fb0a9415b8203096204a424f812b20360f540f58baf17de06ac63e492d925a06ec5c7492d925a171262dc3bf1ff124b6353807901ad201e3e7877b0655171615b82ad0b8a032411045c5900e17145c7485b89aa49723e6c3bd1ccd171649688070b8a068c94781b1036606742b68ae88b8b2c4c15282b704061dfc403885b0b56415c29a815f0e661f342e283bd17ed30965808117160924b615282b704061dfc403885b20ae24b45838c25034606cc0d28b2310622c2a612c535007e16ac0118c5b20a124b624f84b10efe00fc1ea82a5056e080c403885b0b56415c612892d0a6a057c62dc7330f9a4a442e2492d807e2e4c1df80891259309601f8c2515da2e4a612c1a3007e06cc0d289a3077e30844188bb290b7415c258849f16562e946128c5b15e200fc1ea8c27077e24b40d981a510b5316e6128b2b0962127c0d88c5b16d601241ea8c2718fb0efc4964c258a6a2cac0d1815f0e6a1dec612803f00922bc45b58c5b896204a4253811d022e31bc5c083e31887112c0874c259656008c6138b27877e0cba403c77f054a0adc10184b10252127c095901b007a011c1ea8807184e2cac5788b6b077e07ac5938169178703bc4c24b27925a06ac0db885b978a3204418c56d0339201e24f84b1025604a480d83d50efe00f415282b7040616ac418885b158e201c585819d0aa215b459181b724f5201e0d5880690b707ac42d8aed877e268a42dc1eb15b2216c5d9819d0af215b460a8c2100ae0dbc29481b7235d216e10681ab124d20c6011883110b604ac094901b17dd216e1df8533223a1f3c3bd832e9063068c2d5803d158e201c58581bb1646154c93d4807841a157c02a87d7030d1dfe15282b7040612c409482ad093e04ac3bf8807029a055480d929718b600841ea883115da07ac93f8b2b16160874106885a95db0c7c24f84b107aa0adc1568b27191630946218aed043a2f0c10680a910a92bb62ae8031034606e40dd8aed18fa0d8c5f2c0571743020c894916690630a9415b8203100e04ac094849f0962406c1ea929310620a9415b8203093e12c40958129100e406c1ea9293029a008462d81550efe0ab493f821d23464422403c77f054a0adc1018129055a04ac5f2928b20ae4a4c403821d029e008418e9291063a20c659392831849201e82b9293025204ac41491092346322c5d0820d005e2f0c0a780210a2e20c40ce8c7d0346201a8d1c829252612c409484a702560ef462e83e3041a0c7c8d18bb8a21320a4094812b164e2cac1068b0b029e008418e9290a0af415c93e8b26a0af079c0f58ba096a72d4c107820b17892d4e25884a7093e12b459d820d16a52f9615282b7040612c424f8be520ae2c3a3bfc2a5056e080c258849f0efe2f945878c5b20af0f4c5c581ed25260ef45ec4c5b961e2f9415282b7040612c4094849f0256053480d929700420f545e881a3063e0efc299803117aa316c45b832b011a1df45688705250d316e1b0836317c206fc568477f854a0adc10184b102520ab424f812b250a316c3bf821b22124a240a6901b252e00841ea831f25362c2c57f8b171636016c82b836106c62c8c0df8ac6a53707ac94f8828a5130ab415282b70406) (ReplayFast.packedGroup 6 0x2a724c1c0030a7a2f3415b82a50cce167c0dd81fd1306268a578c4b1093e1f4c1e88af1158e2b848dd8ad895e3129c25883e902b62bc40dd88b895e32f343e98b13171e3a145f7492d89b647e23e9c12b02520c7c0ad814f00422f3415b82a50566406c1c3804903fa1f4c12d8b13125a260e0f38b8e925b2d7c4c147478af21d1c06490088fa7056c56a84a709620fa40958129063e053c01080490fa62d9c88490af022e2dea3e9c37f01923fec5fd8747855a0acc81590af050d056e56a8bcd02b606ac5d745e3823a2ef20adcbcd239a15ac001853d063e12c415b8129054a127c095815b161601542f1874707a2470458b80830dfe1bf47f8876f218a2cac2d885d90baa07f40a690c30042149459781650c1643623a3c5e302b62c2c02a8bcd025204ac80d892d17862cac39dc08320de43122f1c15b163a47341ba837f162e2c7c20e90af1849056e8e6856b063e42ec2f1815b17720dfc5de841d215e2d6c08b8b6e82b742ec1ad831f239a15ac2f1892d06b2056c62e837f18de10748578af082b7015415282b7025604a480d81fd004a2f3415685df041a157c862821d0e761cf480b874b02b60dfc3a3822f060a079c0a084791735056e09581292036399c0f3815b105203bc0248b668bc70d6c5e680030962127c1e8925d250a4a1c02a820d218a1cec39e90170e96178c3e983751702399a3e9d1a91725178e02a90c50e7a1f4c2af820d025204ac0a685e300414a265fb83751861178e1ad853d0b4205942ec85a90bc54a1e5dc837517654a1662e8375184d4976001853d056e04a4152812b0b6217642d081fd02ca053401050bb979a47342b580030a7a0c7c25882b702520a9424f82b3095a04ac92e83d1217616c42ec85d503fa0534010852502ca4364940c60b0bfe19ec35650bb804a0c7c094812b250205340108047250a015404186ff0dfa3fc43b790c518ba309c85d8b6aa50b4a040958129063e0534010804725072d6c08b811d16de42bc5de5281804a4a045dc8bb31712475c8c3cfe9230d4a06012805501061bfc37e90170ede43145d291d7184d49765e691cd056e04a4152812b20360e1c0fe892d24ba0154940525d825604a480d925d25032e240f3899aa4bb009404186fd0ede04ac094901b218a2e940f381c1125547364cc8bcd16462ba462b8bbf239a24b464051cd80aa06ac012812902560834862873d0e7e1d2c85c822f0106079c1ba8b9d20363082742c02503623a128e0c02500562c5a8dac1b1171d3fe682680aa992332441b683631839324660a837918752f96152849f1ff12f0e0148025160d2e060d891d6940f0d6c503836306f230fc61d856724ba1672503c35b182a30841b685670b3a30743428c3093332e04503899915c20d9c4968adc9333281c5c0838106de26625c0ca07025204ac5c0901b17332e641bd838118312e66570837315b12e065038bcd17022b1c5658ae103ce06cc8e0837d0e662b943a58233060a050427e8afa970304a40958383036e0dec1c0836f1832314c58e8c5d1cce30dc18e81e723821ccc3a5822f041a2ee40a791b100422dec024811716cd2bc65b581171701281e5e68af1036e2e645038c91163d281e5e68af11786281c49684b1093e04ac0948bc320360f445e68af1173215ec5f291b5183a0e8c8ddc3bb14f146d65e68af125062f0a5f2c12b0252406c629928118312f0e5e68af117322f0c5f28b8f23764a125f2c1b70af612c4253849f095a46448e691b500aa01446238bb7168e072c3534a07804a06dc2bd84b10252127c095901b07a20e745038b65a51a3052503c025140e30dc2ab8be4940f0534094812b0776106445b89510aae00840b48047140e03bc5b25285836e47348da805118de0f845a65283863e04a4095814d20360084023928116c62dde621811716ed4a0618f81b725061f0c7f892810516045c6218b7aa50744bc8a38c5ca50304a4095814d203600840238b6705162d8a8ddc1b7239a46d4028805318862e041f08b36992346ec9418b070a5e00a494086ff21723fc43e392850b0e2c5c2a98555070a2cac648844922c94a1658380290a5e43da940c08300a64a02941c1b723760c7c094812b029a00840238b01022e4a066218b04a37704a40958b1b2376155c02b901b162e00ac5d04bc3804a2f0a8ddcb071636015c8dd4af195e22b64563914715c149fe25884a707c546ce03187d4a21b024402e910c981706cc8e04af1958e2f3400182b702520a94095901b03fa2b2c0f381b3236a2bc42d88547063a04a409585d9133620f4199802097332f3400182b702520a940958b9918162b1c56c8547203607f456581b3238246d480b8af10f8616c48d9866f15ea2bec35285d6a36704ac094901b159606cc2c54c0b98162fbc5e681b7025204ac80d91b3160e14bc014858b0f86405c0b08249023604745828b01238701242ee51b3a36604ac094901b171d46ce0db91c1202e49fa605cbcd000604a409586670cde19b45f7901b192246cc6054c91836e2ccc5d491cd236a015c0288c91189a0f845ab51b39822109c2fb812b0252406c2a382a505661a94870c25b0c552e665e68ad5036e43847f887c322ce2f3494091c321c23fc43e1912f0eee1e443368667064a118c24f84ad0aae15642148b99094e12b46238c4d189e2edc35e85f70fb1)) (q (ReplayFast.packedGroup 6 0x12b431f87cd051610643be85570de2302c8c847cd982a2e4c2ab8c0b0a5e43ea001c15b0146053c57f87cd1052000c31fc36706e63052001c8290f9a028c42a8573033a082458985df02b6053c57f8181000630547f785572219000e09581290146053c0018021162612c424f815b15fe0f441dd88da80072f343e680030146056c0a78aff10aa260c58982b7054a00f40fe863e90532f343e680030146056c0a78aff10aa260c58982b702520a94095831f004200f40fe8a070c7f451c01e863f1052022c4954a0786e618fc41489328f9b000c05184b1093e056c0a78aff07a221544c186a7179a2c4c15b8129054a04ac61083bb1c9a0c7c010803d007607f45ce8b6903ce1f324c1c6a70962129c5bd83e490ab056c05188550962129c1f1814f025204ac49ec31f01120082493cc0b0e6746f4399485581460adc156898324fd20a661081b317251c4618f83e28c7f2b6458b40a3958e0a9415b8acd03fa20a40ad8bcd00060ab410d863f01462d4c388885303ce215460587350ef6249c145929c924f20f457f4855969e082c5df48539712082c59c47118b6212c415284a7093e14f4889856720a6175c2f983e517f64392051cbcd0c7e0ab415b821b140e0a9456681fd000612c4253849f10aa144428c851f104e079c05480a3172e2e2459c885300b6414c1f480bf0e221cfc6128b8922fa45ac5ce485590522f3431f82ad056e086c50382a5159a07f40ad8003096204a424f812b15fe0f4449e885500422bd48be892703ce2e4c1b98b9c924f02244934af58962129c57a4aff825204ac18e803f004124f64148bcd055a0adc10d8a07054a2b340fe815b000612c409484a7093e04ac1e88855004224f48be8af5a2260fa249ec08b011224f231fc2b7140e0a9456681fd1052056c5e68003096204a4253849f02562c6c5858aff160e0c7c0d283e90c7e008401f83d1162e2bd48898d3b164518fe00184a70962056c41482ad056e086c5038b1b159a2c1c5e68b0b034a2bfc10583e90b6218fc15281fd093e1444404808d22ca213c57a8bc31646309687285d70be62fee30c8be58d921ab25e1c37d1d162c7c182847902812bd6258849f07a22c5c889837316452b761ae8c2095b3079c5c94acd82b612c409484a70256053401e8021063e0f94563c0d302b5215618f815b179a2c6c60a83bb01a60c7c5db82b7055a086c5a3820b10a920a60ad81290256281c61b831f1052053401e802090532ee458e815b179a0adc15282ad03fa399c0f381a501a6086c5a4820b124e02244144a078682056c4ccc4b1094e1f4e06983e48c7f000c2d8815b09620adc152849f0a12440c01f803d07a207f42ec4333868249fa0adc33315c2056c61b8057158e2f3458e899917fe12c425383e307ca18fc5658bb90d4e2f940d187d31ccd18fe0ad8333186e2b844cc8bff00060adc09482a502560d6c8d78363164e306480d81fc8667000c5e6899902b62ffc29e84b1056e04a415284a702560ccc1da863f158e0f8c1f2911303fa406c5038be516260eec60a8bb3159706ac8714ac7825204ac5e1901b238118fe19983b51332056c5ff800309620adc09482a5094e04ac56383bb15b2406c0fe8bfa8667000c4cc815b17fe14f42588129094e127c095863f158e2b741998acb20360f4456c803106ba49fc2d885d507ca2bec3528af50a6e0cac3b990551e922b345f2c1bb0d4d1c1e38380aa975f032406b433382b612c425383e3054a0adc0aa81fd000626645ff853d096216c42b391130bae414c1999047171f07042d04b278a7a2e3a31fc0031332056c5ff853d056e04a4152812b0c7e0d6c1b48375235e305480d81fd164e311c5c7c5b10ace175c5f2859c964f12c425385df07c518fe5898bcd1332056c5ff800309620adc152849f004a2ebc0aa81b10c7e07f459383d1182a444c2dd8c26964f2e3c5d782a5056e05540fe8c25164e4a4a612c31d054a0adc0aa81fd179a000c4cc815b17fe14f4094812b067600840a7851f0bae30940d88025176e313c02a86a523a614e46254c258362009402b87d2975f2f344cc815b17fe000c25882b7054a129c24f84ad175e07f48c891b500ae009429e85bb01062e9437e85b1222641547424baf82b62fcc0128bcd02b6015c61287870e0a020c0d181ab175d3fbe6138fef16852ebe25884a707c60f943538bae9fdf1a9c5d94c2580ae04ac094901b004a2fbc612878f07e530967f88fee971f2f34001899902b62ffc0f38c25171d3a162eb905306663d245c44333863a159c09482a5093e0acc256812b029e41c4010833325021672612c1df096204a4253849f0256406c1e88bfba2260f8a5c0c05717e51f4e87791d282b726640ad8bfe8c7f0dd48c38b8082b704ac094831f02b6053c0108003056e0a9415984ad0a7a1f4c2d8907116f606ec0fe85d90bae414c19990e50fca18fc30585fe96f714f418f85b120e215e4258849f056612b421990ed21b219041e885ff0c1617524c1d179117208823e9c7d3000614f40ad857913060d6c5bd859d0d0a2bc45728ae106e22b625bdc7d313064a2457d4af195e230741ba8c5295e30de41bf8c1893072bc41c582a5055a260c189849f094e13fc0a049839626260c5fb4b678376167a4c1caf1071612c424f87d307a2056c2bc8bef0776127c256898320ce) (ReplayFast.packedGroup 6 0x281c57883cd0bc62d640418ba10dfe1bf40ef8ff10ede464c86283b522262daa2f1c04515e201540218023140e300c04186ff0dfa3fc43b790c50bc6471c1958b9b18de0ed45d081df2225178e0218a071806140429d8187174a082405bc00b001a14f4152849f0b6214942f9906b0baa02dc2eb45bb980600042dd85e3095a127c0038003008a010421545e38ad6001c25884a70716415c3a383e88b770004003800300824a0a1f9c0d107d10f365b1811d16ee3072000c07918060fcc000835b21fa2e6400083f318060d6c87e8c2106ea315a196c14d00860082000cbff07e6300c0958001065a008c015802916022c12196c001161e0fcc19683cd0e760c7c5fd804518310f361f98b0f065a0c7c1e68bfb008a2fba1e6cb0f0002178c503812902560f3480d8e6718ba2f645dc852f0b75178e503804f00ee01c45ec85e317711cee5dc805517b2281c1f085e396924a643dd45bb80aa1f521e6c07918ba154c5dc8055160d0cb65038b0f0a5a00048b7852d22e6020c19683e1225e3172196c0511691000658783f3140e00041e680450b760cb41f08bef0a5a45cc8978c06865b01140218041063e281c601832d17262d8c5a1852f00a2020c37f90b9202e1f1c0b08587049615542a98c2b185a178c613432d940e0cb43be8ff10e0a1f0c041916700a2014c2aa8b3716ae0a0485645e38b6217dc2a290708b770fcc1e68041000e00045878a070b76020c02a805316b62dbc62185e28b770fcc1e68043008a002c0008b0f140e42e43e385bb0e7601545cb473ba1721f1c37f8ff1063e281c6018bb31fca16c42b890c322ce2f242aa8545179617dc29245bb97262e242c6c52d0ab2161a1e6c001161e0c7c1f98a07180604a40958bfb0b1a0ed41e685bb0e76020c37f86fd1fe21dbc58e904f17262ecc0a687bb004201c43d9473b825204ac0278055004205345c445bb87e600042c68b0f063e2fec50385bb18060f341da8a070dfe42e47f887c7209e472c5d9458d961e0c7c5fd800107e6281c09580b903be16343d58735217216ee041805500a2034459d458d980604ac05c81fb03be0c7c5fd8a0717162e2402a85590e72020c5d286fd21721dbc3e387bb22ce2c8a000cb0f063e0fcc03c8a07180604ac0008023005600a4013873b17f62c7c1e690fd01720e140ef81fb17362d645c484270e722e9c2dd866f0b1a2c8e1f087b2963f2e4c0e48c4a961f0fcc03c8c0324fe2c3c011802b0052009c58f83cd17dd2c7e09580b903f62e4c5ac90fd083a0e82587cb1f161e30da58fcb1f140e2c8c37f808300ae01440688b469647281c60184b1094e127c256812b1fe2405c5958b23209e0ed405c81df03f61eac5879190965701e45038c030962129c24f84ad02560f3487e80b90742106c0ef81fb0f5646445d380570aae14ac041912922e12c8e5038b64963f300c2d880b10166010c0208045140e2c7c37f8b8101052c7e5038c03202e42f45b18b930a5e05842ec824b0a8a30aa58ec3b5079a2f648278bd08e7704ac39d4b0f940e4a32585c1df01712c1605c81fb1ccd2c061e68c188b7704ac61385bb17491ece0958b430b762ce239dc023005600a45e88b8b0b770f340fd80b887e7281c0018e851fd201bc1f98fef0e762c2c5db85bb17891cee50380031fd201bc1f98e851fde1cec3d991c1004a009c5878b1b16562c048d9852b084e2cba3d9c5590006013c50380830dfa1dbc69a8c07041a418c5ea473b8006013c5f08b23177e3204012873a87e7000c7f4806f1d0a2ccc1f98be1187e2c8c5df802515950fce7428fe91666000c036804f140e0fcc39f90b90f0a020c8e08025004e2c6c5828b01083a155c2818b1e87e7281c7428fe916662da460185b1000601b4037804f00260054152849f16f2155c8318347238200943c18547163a1ecc3c8856f20921ba474883f296f3281c7428fe916d2300c001806d00de2edc5bc90a9189a15bc8248c4e96d303140014b3396d2315c1b78c368f672c8c5828b0b16660dbc3d9506ba0ce41243745067894e0ab415984ad0bfe1a9436150498b6241e27f7cfef06de0da462b4fef987e0e0461b4fe99d0a39327f2cbbf178a44bc5d94e8580f2000c5d5c07101ad281e60181a31756281c625c0431d092eae6258ad5175646d45c54bab83622f32568d28f17562e2c0d38ad09d17107c3564add95ba315a742c54903f605ea56ecadd187d056e094812b02b534ee094812b0a3a147c0104c4b9896318606a8002989712c4253898380ca260a612c35b21ed2fee094812b029e01dc0104bc3870e3a225d0c53b006e41ac8284b9d842a157c8244b97834e0e042ac91b896f7136c09e4b6986d231825a9d17706552d3e0239296962f14a40d78586960f2e645d08c188b07160c7f2828a95eb2f6462e90c517712b6626082d30d412b367d8830a959301dc8bc4a078962129c0018a071306035a563c36722b5281e0638002930701ac1f2493d8962129c1f4492b89b647a47d6904290ab000c42a80c715911ce610687392189215605d80d6845f07ac11748298a7a16823e6c64508ad106601b853b0f9a475a0adc50f0a220082051c55922d9000e5fb815b0146053c57f8bcd025204ac5898003034606f40dc893d083230845ce8c3f077600c40f3853b20a20d743e6cfe90655106625884a7093e)))) (q (q (q (ReplayFast.packedGroup 6 0xf8a5f7c3010d2a19543278be19faa395c15e4bd9847e0af25eac2bd1faa075c292471186421c425e8c0730f792f2e56690428bf717ec2924bc986620f3a5e2c5ed0a492f0e3278524977f10042144bb98df20c2a5dbcfbb01d218042174bb3820e2eae26c813a975312a41e74ba783a63ea2324cb4302f600f41d146418c8219242924ba582c6072a5d0c4e307d12e760e981fe973706c48e94af189be2bc21a4c36106912e6602d8b9c962f156458b424f8592093a5cbc3671b092e4e2ab9170971f06ec8bd4b0b87522c2a5c5c5531b211626295858882c314e40b04add8a822f0a1e6c3cd15b92e2602b918e9703136493c4b79859647d245cc07711712dde036810e8e9b01548d643fd80b6403211cc31b0e99074618d83fc8297052c11c4149829207421d3c319074d2cbe1678b2e9647136c5914b1b85de2c6a5b7c4df220d2dae26f8b0090a70b4c429464389ce190a5b4c03723252d962b7904896c70de486d4b5b80ce42425acc07523612d5e0d6916a96933cd4334866d1e652d1e18f8bfa9687012c7064b3b85b248c259cc1bf23a91f9e1ca87e68fcb01dc3f24b3780964272599c2f51f5e1fdc26d8b23027618b407b845a965f12fc93b4b2b897e0c2c7e59276964f12ec165847309da3fb49364b2385ea1ada58fc2d309821c6c7d9813124023eea58ec18d21292c6e26b91ea9627138417f86c2961f134c2764b0ba32e0f42583c23d12792c1626884bb09d92c0626284fe95eb40e409d4af187d2126c27f4acb89b2040409d4a0789da40cc35b499985fa385249ec21d0442025c8fe48cf85b647cc12e485585b6058c8f9920490a7130409946438bd6190c360485182661c8c3fa86a0909f01bc845480b8ba61aba3d9c5e50a491d1e37d813c8793190c87943c387860f2425947018a8a49f21a4c557005614b480a909f08de0d2487b46ffa32a138c1c787e70dfb13241ff91208cc313241d4907e8c7f15a433f85a2865b04a4095832c8b131554334858882c3092c0b04187a296061a31ec8510be2233a1f9c3f3187630dc1b88c1487e70fcc60e836518310fce1af835d18a5000600083f300d631822ddc0b50ba900060008ad487e726640008b0110a90f3631f8c3706c230621c8c06507c90cce0318746830b03540e040b7806e14ec828404f825204ac404880b00410006601804f016e000403c833300de035c1ad818486670d6c0018185a1fa0fca000cc030002013c05b91af06b614f403c81850ace2c1459385a10b76000a0c2d27f016f02dc0008c0309620adc25382ad063e2fec0c2800300e2086c31e83e8830b0344027835b180643f418f80b717f600042b5853d056e129c156821b127a16c431e85f30b3a2bc4342902b0d85013e0278b010665013e19980d1063e02dc5fd804f00aa014459d404f855a0c7c05b8bfb056e086c5e6812b0252013c010814d21260ccc0008c0321fe281c1c8818516862ecc5c9820b0052213c4048083069a166c37e8c310ede44fc8068563185906160a68001180643fc18f80b717f62f34503802b01061bfc37e8ff10ede0f340c283b523260cac42991d0830b281c05b831f17f6000460190ff029a0f3401580830dfa1dbc15682b7043615ac5e6853d00f204ac05c81df171e2e841a688531012061c0c2859b0ac6099c3308ba8879b04ac5c48701079a2e82027c3330002300c87f831f016e2fec5e68a07056e0ab4095804f00e2086c31e839103f602e41da8bef0056418231ec0130ad60c7c29e85b10be614941a8863d0b390e463d9839118322bd401592988f6704ac5d28c2700522e8404181df0dfe02e47f8919e872304ac1c881df01720ed438090c523121cf2380cb89176600a463e919287231ce45c48ba117650cce7428a07179a0ccc0018bf70e02013c00980151806000429e8b1b004a020c37e876f1c9a01bc5db90c5188e16c42b385d507221492380c3b5000601e45d58003009e0ccc5038b1b004a020c8c4870086670ccc01287b316250cce19987b386822c0239dc01520ed0cce1a08c03000214f4001801500261cec2d885670a4a0ccc1c8c7b30b620a9424f90670d7a1ba2199c003180600041a083330e763934036806f0a7a16c402b8a0701061bf482a8bcd0baa015c565834520a62dbc21c839117791cee503873a8667000c1a0800118060ccc582c013002a14f42d885670a4a16743d9863d894e0ab415984ad0c7a1b0c8d385fe8f6712c425387b30be52c0625884a70f7703441f247b3819a0f922ddc1fb03810f361da8b0a816f2f340118a07079a02dc2dd8bf30e77460460345e381a2000a05bcc030002178c2b684a70962001c00180b704320f341f245e38bc60f3400380031806000450382b7055a1cec2b380b70f57032410d473b800e000c0228bb3176e0d8c01191811789178e0038003008a0f3439d8c910302010c60180010a7a01e450385e30736159c5c7473b80aa0f3400380030046300c0008a070b76178c2b380b704121cec3a38c4d0ac6462a3a3c565207d1cee6018a07079a00040c085bb00f2178c0038003008619fc0e090d88bc7008c02a80830dfa1dbc82a90c51e92311a2ddc007000601141f9c3f306c60dd461b43f3982a0da460c43cd800e000c0008c030962129c2b585bb079a0e2c82b83f2879b01542b580430082011401180071806) (ReplayFast.packedGroup 6 0x3f822fdcfc50bf612ca30bc5cf0c2e1aaa8f9c2ed23e5401e0399006a3b70bf493b50a392de055c4d64179a3ca05e48518b3723b60f52960c64b021d4afe16c8b1b85ee2c6a95ec2d922fd4aee10a8e9ca573138c59952b7877229e282dc57520b54ad683586310e524ace3ac906ea5630bb417a8a52a55f073c16486eaa0df08dc83751718a1215248b851b9875e17628b7c2f522dd202e55c91b913591dae16f880a84e308dc17190490ed609c2305c2df0c161ab2956c2df05794aae07284b2a53f15242ea440785fe139c20385e50d8d2f0e322929e8bfb16f4100424d859603bc1268b78880f139c2928bc30bd61b1a123c5fd080e091a954d1d70d55497617c82d724b946ee17a91baa54f090c14252a5881217fa742cfaf0fee3a1294ec2cb253a2ae2942c5dd08b53efe7df8fbb01d24a12951ce4716f14a860a6814f038545fe265917e96371b5c189410382062c6a94fc47d21814a760778fbea5370ba4185529782020482949c71b02594a3e26685cd0c2e1aa2819c2ff20654a362b58524a5170a8414352898c321aa2924c18d1332087c2f7c2b10bdd481617e818d240a1cac3ff8b23246e18b42ef9248a40b0bd426d8b7b027602ec07b920513314a1e36886c2a50b18048a24e0d85fe3832902c2b1163930b617f86470da230b28bbd1770e3945ae050916aa10748149004b1b85de18e48418b1a8d6b177c31686b4a4f3152493c5283832a086a940c275043549fe12082bca4f300f40be52779f5e1fdc79982b11d0949760e98fd90ff61c9c74252358b3e48c629f842ea453150c10052158b7a0f5a902c7230fea3f3a900c4c116f147fe3b490489fb30b4c260871b1f663f62742c2f51d0947f638c8b7897670bb45d94fd990a63f6435051f98c0a3d2a8fac71b026139e60258e78849b1c743a9824ca3e7041c26c8273242a04ea8f7c53f0c5547ae109875aa3d30be418951e39f7613048ecc7f30dee2de27efc4c11fbd187630e85248d47130416986a310a5475e10181ff0086457a55ec1b3036233b2554c0430082096a553caa7157a18cc5544aa78c6218e455351d5a1be2cba8e9d06b157531366268766978b179c5e2490185ba240435851d184be011c12e51cd89b60bd409d51cb85ba189c8e3c4cb0d612dee17a8b7a87ab13241ea84a90861470601f83d6a37b14542cf51bb86163ec483551b98b862a628dac3a90be20fa28d9c60123fd413e271904ea363177c05d821e9fff0cc47ff51af8a8a175a0bac17504c117be35e85eea35b076491a51a982a2053c10e519f832a48a4036821ea32f0ebc83f519389ca1b1a8c8ced91caa07b46a3518fa42a09ba0dac1b519ad462e12d917302f5437634c90dc8bdf085c14245e98bd217bc292518987fe11ec135c4c9066210a20e6c7f722121a441768faf0fee2dec13580bb0eb607341104be589924512135c2ef09b62c8c135813a97b31a5c5ec419f8442086c2b9819e8c370b7430d8be4a30f0ffc218842d08f643f28c0c79f087945f620384b2a2f70b0c18651798e5245de38b812086ab0fa41f383af06a93cce26d82f51f5e1fdc799517384b6153412f490184ba152448051718386072c0349008a2df482c3ff872b159531363fb8b2283e331340f8516b8b7a400a8adc2e90619452e036810ca28f15b4804514588fa3ed27decfbd1f752da61dc8b68a1c715d432e42eb85d60bcc52941ef989a07ba351c7230d453a66255849d085539762b390e29c8f3f2c1854af589b22bd2093d1e3024d32fe65f8e5d1d32338265fccbf035e06d4723513780ce401a12bc2b104ae07fa663d1ef062532fe65f81a9198d44be36687a6a25315b42cf510d836e06ac75251098bbe48da5ffcbff0e51440e1698fbe8ce31ff437a8670a1ff0d3c1f350a585ea136c8529236a1f70d846814fad85ea3eb287bc23b050542a605090a890a30b4c26088508d471fd435150f38e4e04ea877c62104b943b63f5859f21c715a436350db869a138c1f150d9856207f25f9c4e317e506762bb806f033942f62ef83e68f6715a432e464389ce190c3d986c4a177136417a8b1b020e4292854c6f710a542760338112a12b15bc865865ca12718b435d4fad83a6086c7ee80bb0bbe3eb45bd508b82e2233a83bc069033d3eb67d69236982b0c0460a506f81fe09ca835c4db2085418625e83bd0d41415e0399144a09f416422c504985c60c2a81fc23d01ba096a81cc2c70d3d40ce32b86c6a057188412f501582c6080260ac5ed0bce3052808c34f07352fce5f98458a01b0d341cd4fef9f8a1ba27f4c6a504c13f965dc88009e6b0d341f34b0785520ac45834f339646476409d4e9182a63062742d23720222dea72bc3bf1e15385634c81d70579187e16d81710c3e0972706c64718593616158825e9a6b0dbc7904c9189821a82640c0cd226d31f6094823d1f81317626082d318ba04c2637c15504b531767ed8fba989b1d1438f4c4780e60672621cfb1026d19ce3008672979313245e44c3f85ce2b345654c3785b60ac412a81fc84fb0bfc13e4c2d89ce1b0a615c2b105460adc5f04c2785620a8c12e4a478202291a480c25d04be011c0bd4839906e20e429248fd91fa24042924c19847a008260ac2db1f823f5411f8524980f13241988ba9975210a25ffc71702492f0e32a8bc297f713241e74bf38952)) (q (ReplayFast.packedGroup 6 0x165c79b815912ae4ca4238896e82b319fc2a0815924d619e42a1867b0a7a16542cb9289198e3cdc2b48f13058e09840748477061241247e5910286130c2451a864b14f511de1af83791e3a42cc67a4309861211dc323846d146911de2368a88861310d4286862d0d660ba426b8665244e08ec400861f04ba1be479783091e3a08ac1af899a82b319fc2a0859502b2282c33d932682b319ec33f86790b2a150c29e85410b2e2ea49448cc72666255c5318f4b09363cdc166862d1e263d1c34e92b71ce6056486187790f4211dc99a8a350c8e2a2417484d71fcb3f9491344778c5a199c99f847709a64b24913533585c60b3495153338cf619fc2a093279e6e3c4c8f8c3711e55428e8518a1e9e5f0a7c15084550fca0a0a663c5970a8214f42ca86790cfe2a1c4ba8081198e33ac7868f2f23e24ccc54f51f187723c7a663c47108da2ae48f88aac9753165c2a0853d0a86165433c867f0cf64c9c5d48cc6a663130c2144cc78d562a1c355813f15724cd4238808119d52ea699885410a7a150c2ca86790cfe19ec66386ab17524d0409f880aa68310bc074849b1e6e4d047899345256f2fec1b892b6a68b12e427787af26871c6c881534189a61344238933f9512191453d5335885e00ec047801100764cd407a449b8952126c214533d89ba480a99dc4c308524ce625084fea66f37a4797811d19dd4cd616a92fd06254cce06a83d6a66314f433d8f46a65f1f943258432998f0b5c66353278cf619fc2ca8597264d2ea62648ba8a65b12a45fd532b816a0802993c13f12ae4c9c4b7532988da130c21483ff12d147c626191f0a64f11c479b46ab85b21aaa992c47309e14c8e07f82ed25a54c8636c86ac9f6b130c23c8fb4a42b1ebc38d8fb310a62b640509214a63f49d42ea86992259437e88190df02752ee65bc90df1595040e11b8102961f0b1c58787b797721eda583c23f0bd22c1a91dc6d724754af636b92bc8757171c1d5531d8b9a188c35852a585ea482a936c2c10615493e366904488cf134423384eca41f01bc4184ce185e6281a563cce106f60dbc76f434980ae0d2230bc05d158d058616f8616806700cc0b051ad859649b28d4c0cb2359091612292a4a1170adc00085bd054a080a49ed1a912794216271924e85df0bbc8424f0180da42423eec0630fb9391e1628e469cb706cc0d28ebe9c9f393c72d4ec98a7e422a74bc4d3241e13b26dfc44b2609367667d83731a25365e74b8d971b7e08346ce4e979d923c0474b42d185a21a7a98dc0f30df54c661678132a62f0a7c1435315801e001c05c4e479c8e04ca66ecee119ba0d8c7745313894a0f92988cfdb05354c3e1738acaa61b01cc8484fab963e214c1588faa8fdf0b9c3f7530ba5ae168a984c4a5095e0fa2983c4e308b14c1603a8358a5df1c942774eed8af21492772c47308e22a32670cee506c63bb266dd15b19f64bbc6894cd999c233641b08cda8df71bec21853038952126c2165301859e04c297fc2dd0d614b2696487fea41f483c3d652fd85520a7c12e52f1829a4bc2967d2cf179d4bee25284af07c508f6004823d01e2462a3f6c4030fd94be60408124a5bf08fc96f52f786f63d5a595c2cf16554b3e56b81b71801443688692cea5eb0b14099515ba2b63d8c1b18f7aa5e7342c71a81171bf14bc60a881fea5df0d84682515b86de0dec7a747a3858e456a31dc7a30c7535c60f481e71ae14bb629f854304b94bae07b84589d470ba4751425785b6095a312c2dd0c4a1ac2798c4971e61281e2698a069cb7396c74b81a719bd443688692eb035a3322975d10d19d94ba626683ce9c9f393c66881a51985393e0d881ab1c9d4b9e0d08456a5cb0bc4969461d85b6187296bc14d25ad1bee80c82608273135437d813882d305a40264bb3955202e24a0cbb3114102ce05980208fdb08f43f649379282089c49b525b89aa496c09c52e38c520972970c41704c14b7e30a907ca5bb11cc234847114f909665a1842b04b210a28f6c5410851105e20b91ec97ab0b6c5ea4e579cae3c8a96dc52525b3007408652d7829e070296ac71b165d4a467b98f8906de342a601d291180532fe1148cbea54f0bfc32792a68e4b1c9409d52d389aa496c09d4e038d2a08ec70152d188e611c44ac52cf9d26335c0d78ed6a59b01b403790f6a59712e481c4c199faa306415e52c98eca13ba7e4c4d509dd3b26107820b1d913c0610a8f009e63126c1f14ea3858e3f226a6cd4d03da396a70dced51d4608347984dd99c36337c08b8dd8a5873b5466b811d1bad18760b1903e84230bc4108460d8c1a1872958c3a9016a408a94ec3e9096610042f4517b965e3f2c8bd528989964a228e9c2f115953eb60c08fac992301cc22c475589964104356426f85ea03fc13744b5896a287a2fec2d30e363ecc4298c91014217f225ac75509ce0bec361862d022a12d28c7c46f020245e456544b593ce0bc48c78a51046e41bc3ab871b0ea24a7416c84b4a31f41147478aa505b22b2c86f929c9fbf18147ef4755a586474a25ac2cb01de2de412884b50c021ab2137d18f20d508467d787550eb604dc108826ea3a72aec50f8a512562474c95a8727156e1c6c95e929ca58f0ffc59952c39d1e0bdc15082d925854b160c687aa9faf3f5c35052c39576287c94e8f330e3149de11b92ae948f03fc5234fe18a7a) (ReplayFast.packedGroup 6 0x14ac2be8af70c4225ca0ddc14d03162b6c2a78b97159e129418f849d0d3212bc15d905b15f205b45758ae31e9615440298e7904920df4573841b15ee19a42fa86090fb61f0c2c281ad15a5062e0dd837306f60d6c02990b515c5051e0a385f504da141c3a0818a8377014c0b6926b15d60d6c85a416d829a150c39f40538aaa0ccc0dd8053069215e47a5816d0a0249ac575450186f62d2a0b6cadb18460e0460d405397f21c0c19981bb034605342808beb069215e45cb8f4b0a4e05b40b58c6300a6161c3e18ff118be2fc2029cc2316fe00ac1dc80531915318e0d185dd18022fc48ba8b6086930d245fa4c5f8056433a5f5cbeb0a9230125f5c349066605345fa8b978d321a5c18f8eec8a030ccc0dd87030aa23d2c2aa814d0a021a6434b8c050a92149418f839d118114065f885010f9300ac1dc87c88e07155456b43498aaa2b5c19981bb18020ccc1a48f4b0aee0dbc2ab80570346303c4fd90c686930dbc02b81a317e214b41a487031ab22e4c33390f118251c0e01587028cb71a5c34a85770cb52d7634b869521c52d2e1b98ae28f8f2f6c5ab90c518be30e41f08b4a8e9b14ac63145898e9a3d2c02a8bd70b121f1c5f545898a5616245f6856f17d22e5c5ed47c7884e106c5ae811d17bd1d367a580550f8241543a68be90ae244f45eb474d8e9a2cfc3e390b900aa020c01280d116213106620836918b149ae1ba8c58a45f3d2c2b88c8303be015439c8be2a1e342c462a4afd95fa314239fc6990d2e0c7c94643338aaa0ccc5f88f4b0e7e2fd47a3c56b039127ee3348f471f011e161c08bf88e7f0ccc5f88f4b0aaa2b5c0d18341245e30042c885690ace2f3c60789fb0e7e1e148788bfd2162304a199c5550392155456b926b17ea0d8c5d881a3179e0ccc2b3928086672f3c5d881a306664a066918c088667068c34c86950be60824199526b8d321a5c0a6831f245e30042a1928ca45f15542bd81c8a44f106c5fe512b877e0caa57ecc3506c62bf288fc26d16e942c6349869509fa1b727dcc639181d2d4e5a98ae7187a0d8c60f4b5396a62b6c1b68c1696a70d7c1bc8ade8aab2d4c85885551f72447c2ba8f4b185f30bc60f837318a9447e8618fb9a2a6447a4fdcbb118123ee48624555a25642c45a981b90aaa430c89d84a50956118420d841d181e0a9c15a825f055e0a0c5d88b7517ea2d84136843b01de27ea861d0c317e915568958b5306b61294255806b0aaa116c8b2916981a64c22617c37706fa306a2aad12b21622d4c0dc81a300d60c7c01e82b9095e0ad4255814d01aa034c04f802101ce10748b48c2f176a2f4c58c8b450aaa45b28b4c37317f144ae5a9835b03720abc15a916908aa0a148958bfd16a642c48f8c37d17f1466e3368c0ea2d342c488f8b52a27744ec1b38373182d44ee61c83611835447e5fa836717f1430e1b58bfca16306fc6004b53837e2d4c600509d893a12ac79b4fb997ea018c5d84b5381a606e45a98bcf0ede2ec45ab8b409f0319b45fe4b53979e1f040dc81bf03462d4c6004f4b8d321a5c0a6831d0a9e14927a4c53107720c9a79bc54d08512d4e34c84af0576129424e814d16a60c7c2c6854f20b63cda7a3c41b181916365d8858d17e12d4e5a98f4717ea2fc42968b9317f13d1e34c8697029a0c742a785250ade3cde79b8c0f0cda162a79bcbfd181e106c2c48c0c96a72fd46048d2317610fe61dc853316a60fe21fec565034a0ff47dc80b69e5f0b649904f2783d241420c3c05b035a082c0c34d3f83d234fa6d2c54b1f6935662968361213d30562b385a0973713242acd19b0861061e2ac818696c70ac49404b0f85d212e45874b558d2a30523dcc2d71fb11e8616e84c7245d1c1617d92868cff03fc8bc90428c3f0ea45aa447780ce446a0acc2670311044e0898f791eaa0dc47c04113822611dc7b4411386820d9430f403380661c1433d867f1e6e0d6c0898cf506da3c7422a90c28227304460986ff1e3a0d9479540338e0a19e433d8f4b1822304c33f87a119ea1f9c37f8f1d02b238ac03387b9034606fc0de8e731dba3aac29c803301ba044c6ac91690e5e1dbc82a81891752099c21a909c8227304c60886ff1e3a033c8588da4806713247a58deb22464514019840302261cbc133876f03111ee60338395223d056633d8c130e0a30443d08cf50dfe3c740ac867f1e6e19e47a583950ad2168421c81a3037e06f47398edd1d5614e42b28ba90f021e1c80b874122d20ff46ac80cf1b491e8633f867b1e6e430c382867b0f423c741c384548f4319ec02b87b90f423aaa3dcc7050cf219ec7a581592016166c0dd8edd1ce614e40148b9b1ab2011487e833f1e8e07a405a899a8f4319ec33f8f370f421e1c7a447a18aca1d043d08da50f723b723d0c06d0e821e840d58edc8f4304740c4913b1bd51c1633d8edd1e2619fc79b86791e963c9c67a8b630efa1c1401587a122723aac797805700a63c7471584550b36402a797c08303463cba89cc0550356020a861c11b1c5541d6023842e9e5f046c8058e2a9e4f1e8433c867b1e963c4c29b8f2b01aa35641dd9139064d331e1c785a09753159483a4807877e00c4403911c8f4319ec789867f23e23cda3bccf150d3b0d7c785461f9ec20d7c7bc447786ba3e3a184ce671e4e092c6f14159a66616545d48a630cf619fc33c85950a82))) (q (q (ReplayFast.packedGroup 6 0xd40b68f4a830f116432f405580aa01e401a8f4b03160d2419483a1030d05b60b683288317015403c80351e9615ec0c3834f0741061e0328053259e255a02ac03500a601545a185bd05720a9c101838501a218e20acc079259d01562de803500a62d0c257849d203202d41e94035829a0a2c02a8b970a4e05640b6803517f201940c387c91845061e145805500a62b241048159006a2fe40c580650d261a545f88bcf18be3fc43e187770e960ee401581b70462259c4b2858b07f211cc587405582b20a2c0b6803517f2019429985290afa2f4c5da818700aa2d143ea83e1185115f65fc815900ca00d4145816d0a66317c7f887c3162e2eb40db858c8a67308c5f18bc1005614cc1dc86090655154e106858282b3062c3818c04806b2fe40c58159029a00d42a1816d182e154c62283b925f61a6434b856711b614922a9c18b0e0500d601a828b82b22fd201ac18b006a0a2c3818aee8517161c035803d00a60a2a01ac065006a2b5c2a98c2301a62d4406a8be318b62c922a9c06b007a014c2a98c290516053434b8699063e15c484e85248aa700f40298553029a15f484e8b968afb2fe41dc831f0316014c34c8697093a12ac0a6857d0ae214942a6842900d61274255838d223610c22becbc717d206b44b0455380d60a2e1c6808e806b2fe401a8adb0772062c02992cf12c100d65fc818b00ca014c32485290516154c1dc880714f20e3433680cf006a2c842a6857d166119b64b085df05720abc1108ac913ba083c40a45538a52177c15c82af0aa6033c1108b451592061c5da45538b7a0ae4153820316320ef40f589a285172fe40c58065051615342a9457d8d4e3d222a9c49d09562f4c1dc8a79071a10a2145cbf9063e062c03286990d2e05342928bd307720d3c53c403597e200f4029817b03be129418f814d093a1a6425782bb20b6154c294806b17f201941dc91050f9e1f2c3bd87c30516433c6c88b35006a19b42be8b03071a446a324cbf918460ee45f1818b00ca12742558a79071a3cdc032818b14f2177c02982af029a2e5c3248bc11fba08344ee466f8cde3032353cff10cde1f0c5c54609a0d244e22c1c1ab00aa461489c415997f20d0434c84af094a1a5430481590ace17cc0d7c0c907c905665f8805302b20ee41dd81af18fe312c59241af8c122fc40ac83bb035d05663048bf103160d0403280530e06056431c8be3017629e41ce80cf19122c943a6858282b318245f8834100ca18e48b08158835f0d0425784a507ca05660ac80530d4e20740d78bad036e033c56741af82b206bc0d680cf15a5207658881ad16191d3633380a105720a9c10186970d2a31fc5a885330e9a07ac353877313522f0482a8ba9086a18bc89f8c868b0730042ab852d0b0520565a88b3f035a2cf23edc4af094a141a381c6990d264a7a31cc4af2625141e35383e482b305645f843298ace4bea193c81d0a0e25ca0acc18b00a605645fc83b912c105660ac80e91d320564074818b00ca12742558431064e1294257834107c61294257805300ca0d043ed870307ca1a9c194848912ad0ca602982af0d2a0ad4194896b12ee18b431c828512951f6e23d89568e0715341a080530d3212bc34b84a5055e1a5415a83290c5a1c0c40a896d0c62252414287c7a0e20f8a381c62d0d321a5c1578695056a18bc3198825129a0a1431fd07125f50ca62a686990d26175434a8c7f234a3d12193c55722e905660c5806500a6127434a84ab16c247142148bf9064e00c41dd89511026259c194848908f61dcc7f8896312ba1dbc3e1862f0c7e1f1c3818b9302b11f1e34c86970d2605342a185250ad217547a2463f80ca27ec3ed81598d2a321c32d865f02b22f02193cbf900a62d848e284ab093a10a40c580650d261a5431f87030f8e0ee44a88327091212147f887c313f61b7464449fb8aae459a3e3c053180a312c58a47038a5a14dc642463f80a647141a087db0c7e1c0c3e38c4b0a6e323a31fc54300ca014c25282af0d2a0ad4255839722c6256c31f8461050e254c4a381010c722e0a3e3c06500a61c0c62587c715dd1f6e2a1806500a61a6434b86930d2a05341dc89511026259c244847b090a14944b1895d0ad218bc36e8c948f8f015c01591be8e9b00c489547038a861a6434985d5165118261a092fa8afb19a42be8c748b0f15f42bfc4ab093a10a22bec053238a3a62283c58f0a49062e02984af093a0f4462583ce80cb01940c5857d16a6141c029835b0b4a1a1457e457d8afa01940c5841d0afd15f6283835b00a615f42d2457f97ea15fc571836515cd15fe1b4836d18a915f628380650316014c24e84ab0afa39e48c18b528afb0a9c15a902a8a0f141c032818b18822baa283c18b00ca417c571836f187101962838065094a062c25783e48aab44ec611835d18b1141e1ad805322a906ee0dd8507187a0d7462a450786e20d7c61c41bb982e306c1b28c1e83170d6c0c5833303751406106893e8667014c85a418b831605b41998c23069305b40a6854f172e2f040298b4317c606ac917433383160e041c183330a020d240d78c1b029a153c5cb8bba8a032fc44fd84a5063e053424e8699095e0aec2a7905b18c90d260a68c1b0a9e2e5c5dd8f4b0aa2161402a87c10ede0d043e343338316306c913874c8377062c0b6805315d62b6c73c81bb0afe) (ReplayFast.packedGroup 6 0x3542aa925900360d8c3ea8d108037028442987230fea2b642de8fbb0c020fe4260831f001a0c8418e801b1ef21a14482877110ee2fec42a80b88aab0dec87d452187f2106428e85170a1e0c7c29086490aaa1c8c3fa8ad9053616f41df88391aca0d8c1b08201193606fc6b745558c920fe4260851d0a2e143c2909103165e03a441c8b7910ee058c16d8fc70562096a280c1a308320c7c18e84f10f5e1c6c7d987032206214c7dd8ad9005a028429b85bd07ae0cbc3be86f102be399c900886d02c620d40f58ee919ba0d840df8ef4879b0c741e68f61063e3d347ab841906b6145c287850119f20dbc3ea8f588a030f3428e85170a1e14842aa871b0f5e14022aad10301d20c741e685551f761804069831f06461f7c21845558a3a145c28785210fe61d94280c4f111f90f3620c869b0a3a143c18f8321063a0f342aa8f51070233dc06a80d30a021d342ea4501863e0c746ad8f53077a14022aac3cd063a0c7c20c8f4f0fba3d521e6c3f90346106418e836906ce0f346808f6f01aa06f40698d631d6a3b9c6d7856522d90f3620c87cf06ce0da418f831d10260f3467e855501a620541f78501863e1f7c28088da902b0c7c00f801506420c743ef9085021e23a40808e2e902710643ee87ce900f03441f347dd8a1e0d6c28b87d58d0a16723e7c31d1e191f2606a8d5e87f310641ad8015001a023c20c831f063a0fe43e487cd19ee0d9467c47cd86e20d7c68147c986b6145c287831f063a1f246858cf91a22340c1b087cc8f930d6c28b850f063e1f3c1ae83731a0a34243e48d068f9f0d6c28b850f063e0c746808cfb19ee0d9c3e48cfc87f310641ad85170a1e0c7c18e87d50f9e1ebc1fc84f106ea0da41c08f551e9e1f247a843f986f20fe23e7c419063a1c6c7d987cf10a62b6405085bd07ae020440947d58832020440c47cf88320d6c28b850f063e0c74304870307f23d847a6836f1eae1f3692c87c98d0a168a2bec57d22051dee11d82db24411dd69888b2e8cdb13f427a84f918ce31a47e24419918219b420c474d89920f4220cc4190b191ce616a858784762c7a299c60118b9144e069839a883314cc2c385130e7213c423184188e73161c289831d2429161e39c85870f5e1c0e38d8fb310a60efc56c45878a6613047e445838736161c1cc45138a661304289870309de133c3a6451391820c743d687af1f5e144c2c1474d863e0c8c27884ef08c6134426988d30f9a239a39cc533063a3c2a381d32511bd1ad607491028d4f043c71646a389fa3d82299c8c10a661a8c242858c8d4714cc23184c10d46182431fc7af0c7d1a8e29984c10d4e1ebc35146a7898214cc35187ad1f5e0c7438d885301423ecc56c85bd07ae14cc289c31f08f6144c46987df01762e02351c4630c7d19b624285328c93235426485008c7f13542764587811a167a299c5870a66163628e85170a1e148447e458989ee13ec7e24587863a13542c384c109da162423488ee8b13130427685890b19182616985b58e363ecc83088528b1b0c8c2c68ffd0c8a246a2c6c473121d162618e85830ff60c841918ffd0d6a436a2c3c7af0b071c6c7d98bb7220515f67ed8ad88a670c7419184c30a6610ac2a9c60101d23172299c31d06464cc2294c69509c23f12289c31d06461c6c7d991031f7603a430084308a030c8418e926307a216f422fc0a110a11066190831d064613242148bfb07a218042de80a10d450fe618f831d06fe0db47a6439181aa0d4e6b68e6703ce3bca1a4c5b10b6a0882199c5090a261762194cac719b10c9e33b85450d4a4262145c1e7005e0ef40af904d0efd062e1dd8418819f07ac39c406586ba1dd45b44055956e25bc2c08a8080a7131c79740358aea1ed2012cbf9006a014c02584af094a009402a83931306023a02ac0351e9601542ba856f25f50156067857b006a3d2c0298e7900ca1294255902100aa062c118896b12b20d4c22b42319f02466c63c418b806a033c7a5818b02da15e497d421d85a63f3456c418b819e00d47a5857302db05645e74055819e00d47a5805502da08c402a80cf006a153c0a6818b17d22e5c0ac416d8ae215cc0ac816c80ab033c5fe919b00a600d473c857b2042009402a806512b20e241988703043908c62ef91690049087662284371e89062e6248c93086e31c20b6cbd717da10dc5ef4159835a2ec2067c025006a033c1ca8c00819f00d401280cf00a6012c25784a50722023a067c03507120cca012cad7004a00d47a580cf0af22fd2067c02500aa014c6028c4b17ea00d47a5855100ca15c40678bcf1812154c5d8402586821a6401a831d0d2e153c31f8bcf00ca00d47a58159031601542a88053004a159c63f8bc1189606ac0679062804b2ec402a80351e96153c02980650d321a5c0a681ab1a4632346418c4b0ad205b464980250fba0c9c4ab418b86820ca4575416d9622348c596415995ae2ec401a857b02b2015c1a0805500ca062c0b692990b1105b602b806502da44e20c5c053019e312c602416d80ca117a067c0251629015601a8f4b0aa2153c0328053095e12940a6805502da033c5758ad30a52062c56f83e30ae62b3c0d68d2c83172b4c57582b9055e2e5c2b88acf15e608740d68500819f014c01a8b430b7a0ae41538203031612bc25280cf07c9062e029803516860e2405a901882db)) (q (ReplayFast.packedGroup 6 0x974976868112c7258c292856d038216924b1c5192615258634091ee92a300945c88c0d04962d8248dc02512362e3458881ed17cd18e60068c0118261a6434b849d095618e43d98951029e15b40de852508ee15042154951982618e43d982b9054e009406a81fd0d3212bc34b82af093a1a4c15a84ab12c20a1433d89631d12169428892ed12a1258e609863912c20ad4157828508aa4bea032c06517ad2586349869512c21b744b086930d2a04fc36f49618d321a5c856800d00ce023c2c8859725b518e660986390f671a14858463998260abc15a86390cf61ecc14181bd0b4918e6069863892bb06945d84639894a12ac22d91950c712546006895112b3164488c4951a3de10a42a087e70bae0f4a3d9c67b0f6525360d981a517811f4e25784a50fa5252e24e84ab2331246e012894b12362e8a4a5c1e903ce2ca2493c02505720a9c0fe90fd1071246e0f58b0880cb2eb45ed8be700ca2f4a487c025175a2e340d38ad291f700fc85b47b38d2e1a543d948ef87fe11e421448db801a0bf40e9823b1f8631f4095908b15520084966928291870bec8c948c18366079c4934891a17e399a059c00d015e02ca41fcce719da0d9c67448078456268a3eac00d0a9249f237cc00d065a000a2c6c0092155119e233858d1ada0ee46af458d877a0efc7ab44679f1635ec1dd8f64864308ec79941bb8ece4a52006c00d0376050218fc6f92529044e27086c0802b0b1494d400d801a0b5c0dd858d002a0c7c19083e307ce139c27180bb123623bc5bd84bb1f5e1eb408990bb08ce224458d890e8f9f0bdc8c6470b89a62c9a1fcc2fb07f114a66cf92bb1e09147617c8fdc8a2f3e8c766820d1e0d143e366903a899f0bd456542d189720b4218ed1a1118606cc0d28ea4801b003400a831f063a1c2c00a831f100d00360dd858d099e00343e788c0801b0034791851d0a1e1762006c517099e16f43ea88c103761634287800d11b620fc29445178b7a133c00a85170a1e0c7c3ea859d1e6248ea41fc83f03d2399c8e5817e8a2707b40f38ef6899f0c7c00a83e701760c841f184e7099e436c28984630376163425d84ed0f5a3ebc5bd88fa8a27005418f83e7063a144a41cc2b9107124561b3838119ed06ee00a81ba91f72e0447d49059c9239540d58cc091873a4c0d48ed690273d847bc83631a2114a618f831d07de3bd477083611dd10c8e16a8e8e835f07a46a1401f902646b200dcfd7246d00560d78529003e005400d8914802b139c34a801506420c7c1f280d100060c8a089c11312291f563ea89148a5306bc00f84e106420c7c1f2801501a213e40018528911702d48094873a57a050241cc02503fd1f3e1f788da8c7b495492941af835e137c2c684cf003e177c23184bb09da1eb43fb92371235160e16e922c835f145c28e85f306420c7c0d7432386420c74191840f082e20e2220c2cf03d604ca1fcc2d90d9a0c4a00fc01f0a2e143c18f831d0b06177c00f87cf0b1a0fe446184d510e61eb43fb8441246e0bc431e48738f9e163425d884d88e613b2220c7f71f5e1f3c2c6831f06420c8c26a813b027a48dc07b80bb260e0f942738acb11f5007e3e7858d0a3a145c22085f3063e0c7419180c90fbe10ac00f800d063a0c8c6e947598e3646b2382cfb12529110689886d1022a30b422082ed1099110626a84e70e0a18b436882fb044624143948faf0eb21e743d6894910e611a40808441092213b2439c88b20de21ca4a4c2d5062524168218acb111523a61b78cf891cf0c140a048df88d20404969484d85e2213246ac2ff0c8e4a2c74748d385e22ee2090c0ef024123260128e7a917b4c3c0809178916f1b3425a489d858e30fa43bc2d50c424862436c2d5243120e62658430906b18c40c18ea8904b397c72981ab198920767e58130903308ec40ac2f70505204e7f684f08faf03dc279417d837e05f23e7c4df07f2147428b831f06420c743e783e5037603242f986cf09fe034c1cd87d68f9f1f3c28b850f063e0c742ce859f011a0e6a3eec4c709c21b2c27f47cf863e0c741cc83f90f9e04fc44e47cf863e0c8426f83e5058a02ec26f83f9063e0c7419180d120260b9c45b84bf0f9e1c647d7930f026e4bac45e47cf826203a43e747d7898e044c46447d591b6170c41f47799dde39640f68d488a030be482e43f987f20c7c18e850106ca1de2280c501063e0c74784450187f20d7c1b885008f9f0c741918d8a8a6b14d4793471189ba13fa1fcc31d0e220fe23a6c0d31b691c46786835d1e3d0f362ae83cc8e0703546b3469d85fe4922336c0d5040119260f38d7a8b13456c1b6838306f23d42290c4e5096510661af836b19f90fce26a82ed25dd06ee26f87108227106400d8521063e0c8419181130cda13f427a84f906ba313c62884b282270c7c18e81bb07e6044a0ddc31f063a06ea089c31f063a16240894521863e0c8418e83230a42044c27d84f703760fcc2594521863a13f427a84f9186a30c47e243cd80c608343eb90c48037106418f831d00360f3428083711e11140618f8f14879b106418e83650d39006e20c83cd003614041b9835d063e3c643ee8f1c8a030f3420c801b06ba0fe618f8f1680370f341fc8419063e140400d8f7306c60d846858f89037e06f47338ebd1de6034c1c883fd1b69006e20c835b0a2e143c18f831d0a42) (q (ReplayFast.packedGroup 6 0xab40a78013003a054c12a451d82a605348774433908220b43028842883303bc41643498cf6167a196c657224d09561418221a5820a120fdc65312a5067e0c6901e82bb04a409580210bc649ba03bc04101720f3c2138b4304b9010e17c82d503a6057402182b3094e12c4845825b065a01dc3dd416f9c42378c08b8ce88197088423b821a8087032c0ae82f905aa0c4c021816f03f63fa20b7d1cb0087032c17c8adf1f820b547ea81d302de3ea40b880430f0905be06580b502ba032c0fd82610a8a0be42ea80d10691032e56f8fc305f23f040e982d51f8e07f40b782550e02032c0cf425585aa074c0fe82f915be44cc2a48bd91faa17a4844806f0a3905760e98adf05aa0be40ae8c3721160af203bc07100ee086a0aec2f903a605747d482d515be095415e816325e2236c068821b086639320aec04115be0be463e81d30a060b542de85b100022f640ae854701a22b6a194c58919b61f3420c8cf682bb074c17c8ae301a2086c29e85090a4e2b7c2de80011f8607ec0ef82490412057406a8ba482bb0c1483b8433073a06d4194822d0e92405c0ae889112ad0ca61948956836b2af476b81b51ca92af655e8e6b036e3302571c2f915be16f40008fc105aa3f54020878495bf0b5415a802504ba0be418986930d2a04fc31086dc95b708c410d4ad78476236c34b80251072116412e4ad389c60d348504acfa2ee440a566cacd02752b1e26183311fea1214254842a8757076c1d54aa9a5362ccc3b34a8da09e0f9c07b85df214929f623484ec941b067436149fb8ca619340c5498388d22c12390c2e924161c8400a4977869a4c1a4b6c1d32002086c7e987d503f92076162881d002925ae38d8fb31f7d258e074934292b710b48e1842892a71394360494b85d2251e160893d89824a8a493c4c7222d23ee36582dd0d5907e62f585e5031507d60fa81f905791f6e261933b09fe12848e1842c8c1741647fe40ab83d602aa04bc097008200320b0c2df0c1605847f985c9031506762b78ff30b6206723ecc64716251f4e2d8857103151f1e26d82f51f5e1fdc5bd86b90176177c5b7472589ba4562275c4d50e4a13aa3e0c4e7075e17941f4400d801a3eda3c2c00d160d1d560068bd48c4b00343124701801a3a42374c00d183119be00687548ccb003494e460d801a1832203c00d080d17a600685e88cb700345e24355801a0d52321c00d0c8519060068c808c7300345aa458b801a2f82292c00d1855141e0068bee8a07003449e43c9801a0f22196c00d065911de006927c88b300343804437801a19021f6c00d24390d0e0069210855f003483d4231801a41c20e3c00d2081067600686e8831700342924021801a00820c3c03f00d60e241ac8661067d05f601e817c82db447c5d84035806a061c31c80d30f0a2b5a01ac639006a0ae4157821b004a15ec0e1816d17622d045e7820b127d061e01a86390af600940e186390cde00d631c857b004a00d40e5818a806b304c01a81870fa5062e01a8c13030e1f6c01a8c1325f6061e3f2847d216100d631c8699030e053c0c5819d0462199401a81c6833b0d0c0d1818b030e18e42bd843708b21a2c99781a3095e129428381a3095e12941f680c903391166006814f0d3212bc34b84a50a962e5c3e344378316009434b82a70d260ad421b854b084e438221bc459004a0ad4153825d141a2544074869315161a545468343030e18e425284ab086e11dc32d8b330e32440a23bc2af08b2129434a8a8d056a12ac22d828714fa42ec51b44559b1a0a1c0cc4437834615ec23b92ce8687062c0c3814f06862e5c2a584590c72199401282b5054e09742bd84370d1628344a8804909561f942529284886f18e40c58187029e0d0c5cb854b0cca2ff422c8455029e2e5c2a387b30b161f0c80b8b750236301456b815f11f50d0e3d9800d0c7214bc0c381c708b21a5c34c814f0316140c2a585250aee2ff46078bf5086e0d0a281c025056a0a9c12e86390a5e061c0e38bfd031611643ec8bf512a2155c84f80490f82415428185dd16e91f6601282b5054e097422c8a0a838f1a5c25286950956199c3ec8230831700945c884590c722fc45e781b3038e2f3c0d98bf9031623ee06a8b14838f15ec01281cb12ad061e31c8187038e2ff41c18ad6838f18e42bd8025030e071c337c16d12ad19963378bfc8aff1fcc37b91ac88b3258c31c41878c7215ec012816d0386061c4ab803f11f600942bd81c302da1294255857f0cca42cc22c4665856a00fc49382af05061a6434b86930d2a1994284833f0bae12bc24e90f48aff15ec118857f0d1625ca2bfc4ab094a116c01f89270d32127434982b5084e46bc073894b218601ac1ac8519016645320c3c2af056a304c31c88fb050600942bd81c302da15fc0c38c2f128d061e2528695095619dc5ae8186928f1a544ad82af056a0a0c4a384a50956116c7dc895291f700942bd81c3093a12ac23b88fb0855259633b90970855258e8f88bfc92b3289c4c485c314251ece0128b908c73300460986390f661a4c34b8c1312ca258424e84ab12c647b44ac496792ce2b5a4acc6970d3225644b585190b4125ae34b869912b2305439f92fa92cf00940d88b9092b3003496b895892c71a4c34b8c1312ca258424e84ab23da003401286990d2e258a4b2c00d004a1a6434b82a7056a) (ReplayFast.packedGroup 6 0x14e26d801905ee014c032807710c6224c09f8b27111901de00e82f70026043429182fb0a321974170807710fa18c407f8e2880ef1a4411b92af256a2102032c0530d22006417b82e100ca4af4421927710fd019695e889480a7136c00c82e1029e1fec393813d01760b8435c830f035d00b600c82f905ee0bec1708065005a210c492887f112a014c42f402d80ee006417c82f705f60b8434784d5005a220c422889910c20b340e782370dd61c9c821402d82da006401682f705f2212c009801d021a03fc715402d80ee13540b684b9005a199c00c82f705c2050c009801d034e1adc91b85f50ab6178443c8607021a0784401879511be18ea0f0c14f03c23a741368e1c83c3053c10680ff1c2d06be2ef8529041e08346cc41a780ee006417b87ff0e56069c8358862834f1d643fd416d861e006203bc02d0a66006417c82f705f60b8441b8909111a215c029887480cb4af40164053846e1a44957872720d500b6300801905ee0bec17088f700a600b4422882d108220bc41b86310f524acc3fe402d91ee148c00c82fb05ee146432e890b05f60bdc17c860100a600b448b888f09a6053443c863105920bbc76d81e11ce100b6484888d10ae00b443a404f890a445a016c2c909b6073c177401980ca013c00c802d0d261a540b68077124a2474385887e80ef00b400c804f00ca01da0b6c01d001603d428885230d2618ac43a88f301de2db203bc01d001603d428885230d2618ac34a895110fa21d444184b908e60bd449592d310c603dc4004065803200b402780350a22148c349862b093a12ac24288910859013e00c802d054e0c4c032804f2542206a032c51f0a221a4c2eb8035029e002c291815312c219ec2cd828500ca246c5e78077101a203c4a88c0f0bba05b203bc0d512cd01960a7814d100a2f3c4ae8b90803300b41538153029a06bc00c83130d02097200cc02d054e1a4c28f851102a6053400c92d704ba096c2eb860101d2035448d8c5d108500660d7802d095e0a9c24e86930a3e14440a78153029a006412e825b0bae109c0d3806500ee0f3c4ae891b161220cc5d183bf1729019628c85110b461a4c28f814f029a2e3448790eb071e175c032420782a605340ac41afa54200b402782a70d26069e0a9814d1042056612e855304b5013e0a7814d009e2f8c5c681a91759013e0a7814d02b225345cf402d805a002c00c801302a2054c16c82bd000602e424f80010b7a1ac435784b10a32013c8d3833125d1013e0a88153005a0b6415e849f000216f4358923b00160064009800301721abc3668b3b0962147c28c814f029a03540ae81cb036a4ba42f9804f103e205c20d84731c3500b641e81a7005a0544009815318c20af2016c311034e00b406a814d040e06bc6a78207829a07b40f58e60834f00b412a841925ae240c16a92d70442081c0a781510de6069c06888c50436211c1128edc840f1444291862b029e05344028433040d088696b82d504422014462882c84430b5496b814f02a2004c00e89030de6069c06888c5043608844318847021a03fc0c18e128de7053c0a681ed1209069e0a7814d034e07a448241a7829e05346a28c97034e34da20cc31304ab05440a98311057a004c00180a1029a053c56892d7027e20844298255102e1354260871b103e1ebc426402d800200b47ea4207904a228474d81a719c5016e7368ed903ce355a016c2d5029e002c009814d0de6068c18e88791296034c06a808f06b60e541c7801d001603d40a7802d02ae10646ef8d7f1bae37541fe8de0805b053c0a68e671b0e39546e78e491a72398c105805b005a081a4a5c2d50de621e4462c2d5029e053446289051283335c0d38e92918b053c0a68905003a002c07a814f02ae06940d8841919491bce4a0890305aa01e4379813f1296241c04684bb118a03bc5bc8471024d252e37984c123b22b62379c87f011a04fc260886710ea11c426a86f315b125060a7814d0382240e41084c105aa203409f881716f2135438c87231f5e1fd48218fcf101e088440f48f790f2242c302891091e7240c43a8605120d22c62e982df25e122860d881a519a52246005801d01e908860a78013003a054c17b8221100120562fe91fe9003053c0a988148f7700d430f45338a6603bc43c4589a46e0c7c4004533827e007400580f5112214cc2c488ad0982440c26187191f5e1eec3678c5d1162180417a9145177222823ddc4870e221eec45087d915960bd4458458985960b9c47b86cf09ee13f494a8701187e1d9c2608589258e23ca47bc2e70596004c00e88f7090e1c44479810f261e04045dc87271b9612fc38d846d11c204b446280a1158d1c46261871091ef0b9c4a584c11772250447b8adb89c22af6261848709fd250626e8481226914ce448886510fe130c88187191f5e4c3c43785332289249e3b492949123121c44848db8daa249a448c01d001603d436a84c70c32221e99c842c8f9b1b545b547bb9282221a3c2c51d0f0a007400580f502a2004c0a6810d01fe371c7038141090e388c08e8cb501aa38640fe8d2f03ce10623c2c01d04aa054400981530f0a0af408680ff061e38aa3c2c013003a043407f8b748e030b2c95145898976130448486d51249149e2728bc284ab004c00e8255021a149c07f8b708a4f007412a800b0a3a03d45af886284ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9c41c46f385a63efa32ec6931fdd0d5627183548c770bb495a45fd8a7a45c2292c53d1d910ae615c85248bc31984726812b02520d5c05980210676414a2ebc4e513f61b0a2ddc4e50aff0b6417d84ae8a3f0ffc23d8976895f1b34506850e88571b248bf43d5a3b61d9a187c2fb0da2088a0f0c403085505b63db84ec82a720f428f8519029e05440a9814d07aa078416b92f103fa16f4000857f063e12bc2f982f7061e05b406881af835e370c1058eca82db0b5c97885bd000215fc0a8814d03fa14642918861109603543c292d70cba05b22bfc15102a61a5417d82bc863f0b5c2dd41e1907a078497882df063e22920f0c3d5107a05440a685bd114a15fc14f82e103fa02840f088b10bc115fe2de800102a2054c0f084af8d264ab20f0c5bb057e0b6c0f084af05ca24f448844af805a217c42b857f15b10f561ea883d029e05440a688a505ae18ec28043d5907a05340a782c505ce12bc94a87670ed21db47d7871b0bfa1d942eb83d5097613542798fa7023213b22ebc15102a6053434982df11624bc40fe85bd014200042eb82bd0602239235ac2fd25891a6e18082bc8c7703440fe44af895e4a52305cb7b041e48da2ddc51f0a2205440a681fd0b764bc2303c02f1ff241422f0c8d70baf12fc72345a3829e053448281a5036233222a9c4a907b2115a28ec34d0c15125e20d86a888cb1e842994433858a12fc09843d5805a241a0f0c1e110c90c7e01688e6840f1c6c3d7898283c300b443a887f040e0f540f087ad0f5e3ebc38d8fb31f4e4b2c074860108664c3c43741e191220784300831f259507861ea84bb058a0784232813283c30f540f084658e323ebc219898310dd10ce1ff847d228a192c24b87d708b50786162831f03c22b6218fc31f0fe9078625d898310de3efc264843303c10f5643182e309760b141e79049043a391c30087690eda16f4050871b0eca3e9c074851d10d213241ea833112d6219c437846516091476162814d0eea20544164433877a3f22103c02d10ea21fc43e82e709760b142198473207900b634d84790d3600b428e85d7029e054c0a685a3040e178414f82850cae154a2f0c14d111e0b1417190490bc20f3a2ebc02d0e151476016869b02a6053417386f30a3a097412d842701d2175c162830b0ed21c6c31d812d0142404a2ebc2e7058a147c288884306162cac3b488e10e3604b405085d707ad147634d802d0de60b6c42182a7054a1a6c17384dd16561ad2016c69b0a66147415282a705b600b442182e709ba181c8bd86b58dfa2382303c84304560194410402d8a66147416d829f0d36053401682230c0e168c42246078d3614cc28e829f05b6181c016c3050a661b3c01686b48c0f1dd429984dd029a088c3a186070456019458088108e872c043a142158ed2180438d821484431804110474391ca1dd442247118ed2123c8fa470b8d361bce288800b003a148c31580f51f6910ce26082c5029a0c2c1e7821d1c8e1da40f585fd08651ad60a68607122d1abe3678222863f0b1418f469b858a30fc47546718d9e2b6a31dc8e1097e0b140a8814d026602840fe4631858a30fa016c14f02a21eac016460789823a8c3d185e18c021da44b182608b470ba416284c1079e46cc40e455392420b1449384c1029a1c6c7d991031f761dc4074860104c2220a28bc3ff0963192c7fe44af8ece3ebc3fb82d089570b1c94a449d89aa410a20cd2c70ecd0f3e7de830a85df11cc93042d196f646c491b426988f21c4212ac4d508e6093e25c84ec844303a47da42158d6a3ed20f6c215041e3a520f2c3ff08fa450a0f0d1ad10d1069e198849b208d050e6e68d2b03da376a032c06500a5048e5ff91cc80ef313400a4065a5ae4a8400c814f02a2053403b868100ca00b4069812280cb4a8403b867b002600740a1810d254201dc33d86810032053c0a9814d00ca0a120a1c14f0512069c4474077a5ae00640a78151029a034c03b8edd005a048e10d8065a5fa019203bc621003201962998140805b216441e822711490066032802d00320a7c28e406580ca00b400c82f905ee0bec170829f0a32004c00e85230cba01dc42288611242048c086814f034d048e0e7814f02a60534112882325ae023412d80790286232c07480ff08ea384c7038e2916e6048c13481e50e2e1d0a03bc52300320bec17b85190cba01940a780770286069e76d8e1904da3a4a0a1c01325b101de0a68019053e00b40a9825b04ba148c17d82f70a32197403282f9029e01dc0b68143108220d4402416d829e053442e88090c623aa40d28e708287089431380e90c0231744104077829a006414f802d02a6096c074825d0c02019417092a10af601dc26d814318ba24720a1c6310ce21ada03bc02d029a006414f81530c4e0972032c02d00320bdc14f8153029a097412d862701d2180462e8894805b006417b802d111d014e28c851125424b5c046859c805b014c34d802d00320be417b82fb0a3e146428885230be6019432e862b122e21640a785170c62242a032c053005a0064170853300ca006417c885880cb20f443c8237059a1a3c28f85190a22148c0e787630fea0b4447e405380a6006417d891680a700b400c82f900a6209c17b82f91096211c3488013003a043407f80650e4e4732032c2f705f2212c11b82c905c21d44375824f1c31) (ReplayFast.packedGroup 6 0x178a20cc4630cca137420c466588c60b0402786650f3e1f3447a846d118d1e7e26d84c10f3d199645a846d11a10b0616082c50cca1b2c48982e7187e0f3c47692950c021da47da871b01d210ca332c4c3058213843c584fe88d70cfc3ac42c1923219943c583b5009e0ba445f87a90daa243423588ed07fe1ed48e5887b09ba0b0455447b58d4a1d648ef8fb48f5319943d3887b05d2135e25f870088d711ac26b479f8d221ea2332c91912261a4426d86648f17118c23c843f11d9199618d8319097a1e7a30dc8f910e2186c478443f89b210fc81b930e8c1f1b548bf44d786360c5c26b862f2302482a22fc3310c1e1804603849b0b7a117c82343c18f160f0221ec6010d4216f4603404f8cca013c21e84c7090a1f7445986d9222d10f633284850fba10f2382c0f7240510f60278665090a137c173843d15960b1447c830b069a1da438d920301ee04ec09b848f01762de409883e5110a03a43139302887b0b14382404f8cca013c36a86d90f8e22ac34884850f6a10f445147c7809e199436a8803090a1ed43e388dd0e422342404c5d325611f1e3e388058ece0052027c665098e013a401c4850cca131c88b86650db212143da880309b61a4418d83191146005425f92449007136c17a8691020212fc3e9c31b06321254396813a8ccb1d9433289128f6b136c17a865d8cba02ec39fc13d125a1cac31687ff22120d34369d0e921b5106620c80148cdf1364987846f0e521e7421f4665827e199439f84db09b222cc17386d2842b0b9c1e78215095510f618b846f087a19ba39fc6650e7d1ea618d83190f3f1d843b384aa8f370b9c566473f8d1e121418d831909820b4c3b0875d0e321d9c3f4872722062de434f904301d2180439f879b02024a547da88a28f37473409d82e711651cfe074873f239a2214436889a8e7f046408b8315062e3c5c786838919d51996347831b0632130416986650e7e06ee3b081ba8e7f0b9c26c86d385a60f3c18586010ed21c6c88180e91f6a23b2332c4c10d9e1b4c34788ab0cca19be18d831909b211bc3ae879b087d199636988a307fe130c2708485069a19947fe9203075e1af432b851124a20cd480292668ccb1b4c45190db0d7a3ff232ec34d1519196e27086cf09fd041e31982ed020e2bd221ec43d0f3e4a9221fc31b062e040421f464385aa41ca320c615003918ae2b583e68c173ebc3fb860a8c4b0c6418d875c887b1244247862f0879183e2648c5d1f7603a43f990a9233918362e3801c8bf701c43f145e9898e1ac2289cd710a25178626585a28b2316440b18fa90a4a233c0eb860f0039175e17e924a895f0bec16c84cd095d044e36781128b77137c8a042a78ad219ec2ce41b983720a9a297c52f03661612005c00b0f5108b6005822c895f002c257457f801615fa2d1c00b0b7514ce00585d68a47002c2f040978016025a28cc00b0fa507e600581f88a23002c4fd419d801606720b0c00b02c102ce00580b2801b002c006446580161cfa21bc00b0c49101e00585fa87db002c33743c9801619921c7c00b0c190d5600584068687002c2f4431f8016196a0e3c00b06a9062e0058642830b002c320417b801619720a9c00b079105460058436829f002c57f414d80160fb2032c00b0685014e00587b48043002c0e3401d8016062a00cc00b0041004e0fa817a8017004c00580531149004e032815300321b5c18f400b829e00740a6831d00ca054c34281510346002c00985a31daa39547498edb011e0e541c7835b1d9e3b446a0806321a6435a0a9c14f003a053418e81a30a3214442cf4151829e00740a6831d00ca068c28c85110691019676e801d029e053473981a51d55014e00e822b02a500b608c811d1965007600e81411036053c0a681851005007640d801d08ca014a00ec13f0a22148c03285330c56202401688ad10ca2014005801d01ea03bc6ee4065903605440328fc7029e05340c24809903601940ef8152900b22a43028864900705440a691110031200615684a70d89181e04886068c7b494c31e8f9306f634423fecfaf0fee473490b8b228ff30ffc23c845a8b47053c0a689050b4625023ecc16717390cf65a1907482b7108c19e815a819b063c066821e8faf484c0cd86c084f709ec13a82bc8f6f016404887f88f67090491f47a38a8615ac66347498a120cfa399c53503d21cca37ec6610fc91aee3108688854f00f4887422d82520fb48454207840e46b205bc6fd0d320bf480081d304361a5c118853d054e25b405b80d5259d02de15382fd0d2e25b405086fd0d3240040e9821b0462151c22c85bd0d2a49bc3d181950f6e177c3d48999016e08b4160895101d21d44143862d0d7621444bc46bb85ce136c35d92930ff508b64288944816f077c1048bcf17e208b43a49017016e1eca3dbc2fd0542090412183ed12d91ea617e81d30436065434982df0f520fb4094927e8f530b7c34982fd03a6422c812896c8f470b6c56b44f3858a1d9c3b48faf0e3613cc08c81308bdf379408b8cea8a27144c6a54271858209c22a9c2ff0bdd128e251855283eb00940fa47958da223522aac3730aa90aa61548b628f0b00948d54771804a2e3a3b6c0251d051d96261804e8e4b11e4392476385ee407a3acc4c311dd1d4602085dc8e87133498e42b985560ae2385c6cf0fb105f62a1817c8dfb)) (q (ReplayFast.packedGroup 6 0x24ea442c53d2451220e272903291030e841cd85410fd521ee1a68e4d0f9a21ea43fc06700d6480a43ec4e517a20724420ce5d1081200e27190330cae200c0fc48759ff621d23e6c4e30f660f9c1f2905908c21f3432c885690f7138c1f39059219a11823d9c34d0fbd091e08487b282cf0804101816302ce0ac4157824701cd21e6804884090eb3d1c420486b89c60f9c1f290e9075e21aa438c5fd0b62175436685f29083072442081c090df07240e085431d1121ae2b7907890d32594216486788ba1014840486589ca1ef47fd8c90838f16c40e348638a8a21723e3c7c71c5521860e982d724123f9a42fc5091c951cde094873690bb478410048598b662e820cdc163184e3f1a0cccffb2472484c0cc819b20ad05be22580d502dd215e93985f28a2b159c28a81c690a3080c2a481fc8b971bb42e54247880a091c70a801c909b0424157827a90970e0c1bb8cf88c7313942e485cf0c72144481848478aea15a41d04845869a2fca421c3ff08ae01d48604437899a10da420c5430b3920f640f900e907300fc84d45a7a1ca169c217483787b2111241ac12922f920ce0eb82028d371a540e9869a82f70d3486d900d02f60e82417cce91d4206ac769482d8bde388a3a3c4d50e8d209e82c84608f9b13943e6473b8c72140a2e8c10b021200622e5c5d10b960072328c6590ca21cea412d2590aaa23a47a6481b82363c7a2c7c58f0b2a0072408ce7922be10a2102c1d7040917fe20285fe900710147fe47d3a426066c46147c7822e37aa3dbc01701be46da3d4c3310f3f12141cd47978b660fa23c4c3af00411d862e785c900391b2655791f714910e9e1d386c88ebf1b14364472d897213bc7f5829a8ddf1c6c7d546d382921b4a376c6972049013e02787b6828f013c0a346e7809e1bba372c04f0dc91b4e02787888d93013c3cb46c5809e1bb234fc04f0dcd187e205861e8c4b00d489246238916445a246c331091a4c0a30dd1ad143110f621e869e892b476c3d64183830608a4749415985b6058c11d81588883214c215d16b15b10cf616a832184762c7c160431b82ee479419e431989821c643f4844115b10c5614f8f3285831c9c3fd8b23239a0a6631680f70f9d0a4e17b832083f7128c83f418b8e321eb43f4885320c213ba0a9c47b08bd013e40884bb09aa013c21581530f5213b434782990f5a1ebc9698faf0e3603dc0c588af02022de482188f51102225c0ddc6570f9d05ee2a081f882a7054c347817a82a7013c18c831b102212ec26a875f0fe606ec0a986011f76244a0ddc81109aa12ec31287af06320c6c24a87230856013c07482c11f4e260c23987c7123d054e40884bb09aa0c6418d84950e5a013c0a982c505960b4c457888110da410c44b415382a60c6418d8811097613543af87f30b7a2b640bdc04f1225054e40884bb09aa0c6418d84950e4604cc050846326061d7c3f9804f2046054c56c891282a7204425d84d506320c6c24a8723026618943d784ef077a054c44f817b05da222443691ad10d505ee40884bb09aa0c6418d84950e4604c408c87d282a70c6418d8811097613540dd404f9022135436984bb02f61ea427682930f5a1ebc7d7871b026203a40278b792086221444d87610c4e21b4459404f82a6132c2d1804e82f7054c1ff84cb08c60c5421584e50c3649d431186ad0c221b144a981fb02f51b160ce851908ad188e272829f054a1b1493985328c3713941ff84cb0d261aa47f98623053e0a9429992710d8910ae3698918862b062c18a404f809e050218ac6d30f3e209445586cd1245062e02788e682a7186c40d88111006186c231881109aa1b4c25d831b06324af40c584950e5a1c8c0a988b3261e23e20a9c6190996204425d86c908564a2414f82bf026203a4217842d0a8e128436186c50b62054a0c5c81109760a6446f86190da60c5447c86c908564a2461982a1053e151c81a818a8c37206c40884d50da612ec27687af0e36132c41391ad0c35209e40884bb0f520a6446f481b8da6204425d804f104a1ea414c92d30282206c08088f8904b11cc408481b89960c54366881b1866106c63d482388c62032369c2f50da5208632587ce8e3f18848c446d39022134c25d831b063249a43d786911d1a11c44c184630ff623b436988be87830f0438f481f87fe4ae2160c31b06320b0240dc2d90d9a1ab240bc4bf015220061738e4682f71a543628801053e05ec25985b31fe5204602788fe901f0d4482c409787fe2b4c1d48fff012e411a406d25f17411b4e1a686b90d6e177c31686d2900711a447847f988f63ff23e6c65720660f6423047c791ea0c3c45747a986360c6426a8e8c8f3f1b5c36488b28ec30c6c18c84ed0f3e1eb414987608f3f0c6c18c816d05323a322bfc4cb0afd12be27384ae8f17139c2bf466f80d6459221fc6cb02291066074886c809f04fc02788a68583440c2608d8e809f106402782c10f160b9c33782c5061622ec3b3876909ba0ffc1108b33087e231a110cfb30e36440c1108fba887f1f74466431789ba1fe2160c2c111b21064027879f087e23b423c8035062d1e7e23a8418862f13141d4831708ea41fc2918c3b00e2178a20cc90d090e130c32d8919058210643d4843f0f3e234447187b58daa09a23d4c419009e1ea4243843f0f3e1f3447a47a9806a19963308523018e) (ReplayFast.packedGroup 6 0x66e27486dd09ca118c898889903ba1af442183ff08b6042412387a3226213a436e86bd09ca118c42183ff08ae116c08482470622066c1578089037206f406a8b47109a399c79485db0a2611c44ce42af86220f8406b8751029a02642d3827b0df2072a0cdc3d903360abc04481b9168e096c12e842520fd0abe1f088d101ae04ac5d9424785f621048648089003207b606a922a83bb0ffc36e82fb1106219442080d3023f1aac0f68d9b041a365200fc247023e16941ff84e9033a1b7425b913103ba1f4c15783e3003d0abe1ff81dd051213a436e86bd09ca0aba1f1c1a9105e00f485b808f06ae2242157c3ff006a12dc97284eb01ee0d5c1ec83e121821fb415780d5011e446c001803d25c10abe06b814d11890a2625b867283bb13a436e86bd055e213c0cc84b703ba0a22157c2fb09e509962b98c46848f13a40ce86dd2262047c44187d30b4a12dc123816f003f007c9918942848f091c274819d0dba44c417d84e50d8e0ffc92882af089211347d28f3107c61fb428883b10c524c6c00c41758c5203cc0ba424789d2067436e9131023e220c3e985a509e21eb47d7888902df0c74886803d24a2023a0b3c12b1766000a08fd13107fe13a40ce86dd09ca12dc08f884f04ca1ef435e84eb09d2067436e9131023e213c01a82650f7a17ac6df83e106ae0f6435e82fb09ca0c440b780d50112000c207824710e2059c4624247850e091c15888ae82df00d443a80d7050e0acc207816e84cb0ffc17d84e5096e0abc35e845b03bb03dc972411fa2620ffc274819d0dba0bec272803505aa047c3de86bd0bca17ac43c889104ca021406980891c9a0f941d880190dd218740ee411f823e44c416a83ff09e21ec438b84e9033a1b7417d84e5006a314c77982af0d7a210c22d845707c236d41058ebd11360424210819b82c6053480a88630335047e89884e9033a1b7417d82d507fe13c43d8871709ca00d446787bd0d7a17942f58879112203dc1328079010a034c044811f1c9a0f9407483b100321ba445981dc84cb1ef417d82d509ca210443e87a300e6042446a83dd0186178c00c841704c923561f280d7076205345d9487985aa0f641ab8dbf0f9e1fb443c80d50112000c00c840f082e361491547bd85f6139444186c724a21ef4224914f1081233e89882d507fe13c43d8871709d2067436e84e5006a12dc62988cf0d7a210c22d845707c210840b1903f021a053444680d701122132210c3e101ee13942ed88d100f2035408f846701d24064210826091a30b5417d884101ae21d404c827a919f220c33948c589e21ebc38d84b726462312466cb2f12f5213e00f89c089e722348c685eb188d0abe77984e511061b1c7c687d7041a213c75e419da2624af40ce84f3096e0abc46388cb87de11cc54248c79dca22fe231883d89a620f2157c19d096e44c415784d309da1eb47d788bf07de0bd45428a07264647343168a3501ee1f3c5938a0a917f12dc1579131117e0a62462cb2f131d22fe26984ed0f5a182c76948bb84ba16f400081f4855f13cc0ce873f09e21ebc38d91310d2612dc00f8b2f264628a44db8a592396189c43682f70b7a173c07880f300020aba275c2f109d522d659789908fbf03cc00c473f87de2a22230d2e7260d0a6627887ad0fee3ebc339801f239a2c8c14c89c0833b067495e9130833b13cc0ce846108c614a405d82f508c6134c39f446189a612dc27684610f59067689884f305b212dc45a8ac113de11cc1a682f1033a216c05d87de916b13cc25b8ac113de11cc17885c08faf3e34779820f1b691aae77c8ec1041636da339d323138d13ce2f0913088f71b343b086730d5506660cc87d6812f11ec04b40138a92004a0a3c4bb09e5017e02f81468b8b432c2e248b385b64892321c2f70c851e8e13a9006833f0bf40cf4563837e1e8a1e7c2c5079d051e2b1814682bb0ab40ae45299e6a14a42b7851c900b207c40248b181ee147a457c09f0031228e25d88a2901b338474b885b25a618b42ef80bb01ee203244fc609104713543fd87270f5e2c8c91b91cd16f613b431685df01ee02ec411446185ea118243dc0ef21bd16d612a82d30b6a1eba413c4e3104d067642d92d3017603dc0ce4461869a138c7d787f7027a04ec05d80f71e6a41642ef909308c11f3642d8e970176227a3afc0f701761f322e0d2d310b603dc05d887a833b138c1a68f3520b2067423040a79f7617d44298ad9014e02942df85c10ebd203623e880c915b2cbc4cb47cd869a39343e648ab87fe11f444d8ef31b6a082c75e48a98162080480c90748de71c6c7d986f2914f36ec763820b1df9229616d865091470b140b648a1869a21aa2e2d08f0a31009e01385c49137138c377cffb11364c1a328cfb30ddd0abe16b823b0c863854157810b0ca1227e2ef8f348ca319448c64139817603dc09c47d789ca41143eb41a98352399a0ccc19909c62b248198573188e2242377d2070ddd226e7fd92e690af1a648cb484189ca072418788408a530d347268528906700743b088328a530d342718f350f66416442b41af835e14a244cc47108e6276244bc5b10ace17ca0d4ce5b0351098e2a28262912b37f471c81171a2106a674a81a91de913ae86a845701ee118c2754893a0862722448c4e50d7a1182447d0431475223632b87628a431a542904889893a))) (q (q (ReplayFast.packedGroup 6 0x1cdc07a41f1948a042e25d93228017002c898401f8dae160a005c00b0216007c1878aa0803f042c25d84d3003e002c0f887190f5a46b42768a1305aa010c31092bd13462a7c881831901d2046408e8e1919ae21dc89b825e83e30be47d78e8520860ac47998a408217002c13d801f153a11cc25d932309aa290423984bb09da1ebc5938a1300860c8c38d84bb02161b3414c89a88217010c19182d50e3613a436e81f1110606ec98c8553021602840018e02855f2c7c54f427b80160abc13d892b148109ee157801f08e6134c25d827a855f002c54e4299859e04c414bc0e90c4e21b213dc49509d908e68d689f883e33ecc4d389a52482161c4c241dd811a035a0e8c2c322f60a5c0f8413581d204d20d4c2fd20e5002e0059130828f0b140a3929482df0c0427292430bce14cc361864d0bda1a4c0e982df02de1d843ec92a882cf17c40b3416f85be0c040e98c7d02de127c000908b0b7a02c47d486b10a0605c4309831e82df0c040e9863922663ea405881710e75059e0648f34814f2de4597898a8017002c053801f061e059c95e8ac282cf4af426a82f901fa3ebc742904305623ccc52b40fd896e1c645bc8b2f144e010c4da400b89aa029c00f84b703a2002c07e816702de11cc99184ed0f5e1c6c1fc88b482df13542f081a882cf12dc55f84732646295a07ec4d5096e03f49278ac108e613b40b787ae81fb135425b8239157e11cc27687af0e362cbc4dd898b0d2a220c0dd888d05aa08ec039821702ce09ea005c4d5003e12dc00581dd053211cc27687b10dea0abc02180fc855f0be427286cd0a1e1b0c2f6862d0c9a11ea14cc3f91581077600f800b096e488c0ee8473158908e626a8b27157d002e02182390192002a11cc4d5065a2b145938a2a83a3135417c84b703a21eb43d78faf0fee3a1438d9043239a2c8c0e98b79165e03dc31689890f9e263a0e8c4d5096e13b427790a71195029e053801f05a61dd418782f909aa07444db818b1d0a07341588f33131d062e16984b70315074626a830f096e0b5c7ec925d0e4e1ebc82184ef07fe11f452c84b10e7d052e07f82ed10f503f63d687af1f5e1c6c8218b7913fd029e00f80a701fa488c0a4d0830eea11cc25b825526461ebc4c48739131d03f69118148814f007c104843501fa11cc0a587af0f72029a0a5c4b709da13c4269829881fb03f40a4c775136503f692e8ac0814f420c3ba825502921eb43d7898d10563ebc3fb871b1f66473491b8b2301fa03e42ad80a68293420c169877508e61a3c25b84d504aa4c8c3d687af0e363ecc42981311f762b6405283b701d203ac30086030b7e3a3411c81d110da05240a5899105ea1d6a14dc5c3158506a652d81a9137107c659780a903e1079607780f721bd06a68ea9042803f007c4ee84bb2262007c0f281a8848f115c3268f350f6607e419a8629085106a626a8aa1061e2a7423984ed26464b943d78a4101ee3ecc927865703522a7a0f2c4bb003e44c40f28247257a2a7a123c2f309a62a742399261140e4b94520862d01ee1f3c5938a1283cb44c400f81e5048e11c48538a78848f0bcc40641e585e62a74239926104aa281c9728a410f5e18b407b8fb303531f3c9208a12833b2de44df401f803e0fbc0ce91310352275c4f690a713de0c3c2da89ea8353007c1f7819d2262079418781a915122b0c241852901761354178813d0c121c9a0d4c01f07de06740d490a7150d079600f83ef033a12dc12381e5157e2b0c543847305e21704991904514ad0796178829b09aa079214dc3ef0b6a2a1214cc5b51581091e00f83ef033a12dc17981a9157e2a1c23987cc83cb147c30480f721e506a625b889e827327c414d897c813311c4547401f803e02640f284b709aa13bc3d68faf0272410c4e341398906145a084d1ad138102660f284b709aa13bc3d68faf003e026414c8463096e042432b9045069a228409c845c821312dc26a84ef0f5a3ebc1578b7b0ebe473204cc1e50512079425b801f033a44c40d484e5110641141a6824701ee042c084925b017639341f283b10032022c06b8311029a0264701884e848f195c3e7884e8353135412381a883cb079400f42af88e627ca14cc4d508e6224a0d4c4b709de1ebc4fa872d13020b5c0d441e5896e135427787ad1f5e0bc4458813a803f44c400f81e5061e0a64157847113b50abe23184b710790a66898801f03ca0c3c4f7913103ca091e25b829883cb44c400f830f03ca118c25b84d505e213bc3d68faf027603dc45f84e32182192c26a8471111d079625b82f10e8e02ec00f88ab003e192c25b92e501ee07920eed32314b906a67d989f513e60a6c92089810ca2270a0cdc7c719e9007e898801f096e066c2318899118e0ffc27282fb2076411443282470e0a0f84453419ba26206a400f82fb03360c4c16b88c4835344c40ce801f033612dc0d482f125ca1d1c07b80bb1dfa229c1078ffb1f2e425441341a989e21ebc38d84b7109e4c8c16a88cd0ca2272a0cdc4f10f5e1eb489882f7208a3a3c15082d71e6605be96a89b6803f067425b913109d21b7400f84630336169496881a90fa605bc07b824682df139486086bd02dd06a61ff84e50cae210c22b8ac903524554417419b803e0ffc44c846309d2067436e84e5006a12dc89881dd0d7a116c07b819b048f11cc23883f3146d) (ReplayFast.packedGroup 6 0x3ebc17b8691246e0bd45bd8b23012a08d479940958ab62de438e87530dee03bc165824d04a20a740a285390bea02542d782130da513ae24b8aba89a3001c07a427b96f21c743a980ef0596015416f8693049a09440aa860103fa07fc26580b104f6461a249c0c90686087a16ed22300a90b2617382dd24d90b0605a85d32299094e0609264844b2cdc1eb405589a22aec4738a7100aa294495e81ef92562ada02ac05509a22aec4738a71135a1a4c95f8ab7058245bc38d84f3154901564738a7100aa127c55b405580aa294450f84d10c762aea02ac8e714e213ac851896f143e26b416484d115760b6434980ef05ea463c55284cb23ce07bc4f3896f0cce476c38c874f165e094c54c86012312015424941ef844a073c0f784f089d726b450f84d115761a4c27584ef22de481455289e70c161c64279cb2f09e3199454c44eb943e134455d84eb09df18ec52844eb91ce29c450f84d115760b644d6869305ee2f34077916f240a375c55284cb10ae19943db8a9901ea02a40208d4689a3239c53886cd0f4e125a202c0c909c6101225bc489034d12c6523865f02222a9c714449f8dae12d21e8c0c3018e02cc1e88018892f22dc0a044058752382425984050685125637484cd0c4e03cc19d855887a30cec1e844838752120a249c5a51cd5120e41a84e31c1242842e28357086d11ee27284cd0d260ea488390a1106a1f041ab80b307a62c2c0fc8511080a419c290445d89ce115e06491b487570eac00e44378166453211fc5cd086d032e158823f01950f561ea830a889b031c00c43f980920032132c2ff203e463413286c687e7124c09d41d583aa48aa1f2d0fd092d0f8e2fd83e8879f130c216434188f2207a0f7c0a903de2cba17dc0bb21790b763058766855f12fc97a42998d5a3fcc2a285d90b621e5a14bc47f20190a3e34987892051095e12b91d684c70b7c2e7853f0d61093e7ac8f8906f234320fdc6951106195c0fd423990ba0ac413141f18c0a0f3a089c6450225067607b8316829709e4283413982722de2085d1310213042c084814b022b0bec0a4410b8976002c0538115021611a49918a40821728f454984732645042608481150016029c2748873033a1344234810b01de19fc5938a428217042c4fc419d941e2a4c26a8b2682130454053800b0976042423480fd0f5e1c6c991823882132a5451e8109141d045612784e9022a0504897814a822b029c00584bb022a0d0407e87ad0f5e3ebc38d8b79051d045625d824f0296029c00586cd03e203f43d7871b058604540ce41f189aa07c4507424f849e44c2147d30f1401093e00580a70296093c147823b05aa12ec07e82af0f5d0a3e25d800b014e052c12780fd0f5e1c6c25d8b791425093e25d8a9509aa07c450782d504762c7c3d7825509da2a4c23186d10c8e1aea0f8cb27185a2a4a0a5c0a70016052c54b84d108d207c4535824f0532228a127c0a70296002c54b81f1049e29ac25d8983058a1ebc38d813116f203a450a82dd07c5093e535846909a22a8c226824e83e3002c053814b152e0a3c23481f0851f052c053800b07ca2a5c25d898311be1ebc147871b16f204c414b8a1487cb002c053814b152e2a8c25c80fd0f5e1c6c7d98fbb22062de430080e910da28521a0c14714cd0cb626586271201052e25d8301014e002c548413981de45da084c4d5029503f62688a7c814f051c89880fd014e0424196912f01fa0bec09c81498da2252209cc4b708d2134427687ad0f323ebc0808b8101760d0425b82c308d2134427687af1f661c6c09c8149165e25fa196c0a7021203f4897800b06590d0689385f107ce18b41a08442851303240c6924c814f13a40a0810901fa0fe425b800b01fa0a2423484d109da1ebc7d9871b014e2de44ac8ad885130fe4196410982120f9489880fd24460a2407e800b225e0fca1f2c10900160f9425b845709a211a427687af0e364c8c8d689f688af12dc51784570e323ebc24e43e588f6042425b800b01fa117423484d109da1ec438b83e4851312dc23482c305110f9623482c326460f9407789bc88bb0fe41f9c4d507e50426274810908ba11f6021814088bb44c4084845d01fa0fe425b846909a213b43d782c305b619444f6445d821203f400583f908ba002c3d782db0ca22ab2084c10908f7488c07e410981fa002c23d84b709a211a427687af0e360b0c084447b88f6117626a84b709da381453682d708b911ee3d7871b0c3511763688e8e88af2de4501444d8f5a3ebc987444985620a8c12f4421877a32721f7c7cf0ec61634039909123150f96234929683170f944f140fd89d203f40a0800b096e1354557846909da1ebc38d8b79165e062c5148043136d062e25b818b155d0f8e313921883170b0c4f740fd801613a40a084b70602134c07e83ef07c60fca07ec18b09a612dc24a84ed07c603f20c5c2f709a61a4425b89df05ea10841f18aad03160b4c7d787f71e662dec212d237046a47aa210c4d309da4b9467087af01ee18b438d87cf0c350fce52490431f5e062c55643ef896e4c8c52443e5a57a27821f1d2bd1c090cb65568775135503f68ed818b01f90c7e063808701ad0c662398ab086030bd446f42f393061eb47d784ce85c719443d742c385e2237a14cc2e905c629120b6c2e71795051e16284bb09aa0b9c0a3816c84f7)) (q (ReplayFast.packedGroup 6 0x54c23881dc8183081c8d687191f5e0304368830f1c1a127452640c1821203bc16584bb09aa077459380c1012e2ac20a9c15315090016069800485df0a8498b42eba39e10a2171c2f51f5e1fdc3fe813d246e1f9417d42bb815a1132153c1a309d50a76264843684af0ac412b427189960f9212cc259063509be01c91c084d7118c13741bb85ce06ea0eac0b105c5029e12480a6815b02b40ea423f8a26399a11ec23d1a9a07ac69f423d9d0e192477f41dd89aa10ac27641d98b8629d20ddc2f505e2274a0c7ce510b8a41620c5c4a1095a0f220bac989132a09c44c741698316273a0a5c3150b0d05262c7868a8263102c1e1411588361102066c8ad14d5007e2748249014e11f400f40c188e611c4545401f821613a40a08249014e030406682d5003e045409884b902922abc234898326461ebc2c38a58829312e4180833d14924c8c23182ea82632ab41798ac2822b092405380c1019a007c26a8115158612e431084c923121bcc24f8a88822b030400f82f5022a12e426a833d0c4213248c486f30e4e1ebc24e84ed08e228d208ac4d5136a0aec393871b053a04c2066c2f90291032e22f8a30803f042c060801f226103060858249014e030427482ef0281030627483210492029c0a082f9019608ec060814b0dba0454313832d08c609ac0cf83f3080244fc066414b84760be416a8169031a067c87b869d02d6052c062c0c50bc505a611d82f905aa02bc11e83ef0d7a193c32a919f0166000c00c81750b1504562748249014e050406580c104760be416a86dd0c4e1d0c1969219031a067c87b80e91e022d6c0e482a703ba028426a84bb09da1ebc38d812e818308ec17c82d5015e063c44181bb047e179c1e885d0815f076406083ad015e027a065c249014e13a40a082d505f2045422e80ca819b094c06680b300320cec079808902d1032e19086dd0cbe1d0c06592df07560cb20c7c3210dba472c31385bd0002032c19691d104be0af407881d900320314042818f08f6087a065d1cb0b7a00043a182b10196030406280d109290eae249834303220eaa1f7c23b05aa0fba246c58d2315045612480a708ba045211fc5ed0ca6230a08ac4e90642092405386dd099a08fc20280c902520454241c0b3000508fe284850b047d11ee569886e835308ec0d4802504b911065a1915c885747d43d742cf86d23dea098c2cf097604c220cc5930b3200721e8d1d102ea1902190c6950d261b7218cc0f100310bbe16a91e885c7074c16d927a85bb13241d483d0814f029c141804e85831a542739120850712ec16140fd886a12e407e87af09d21232053d13100160a0c05382dd15222ab405a82e308c60b042388621034e29ea171c4b909aa0b5417184ec85bb202408540a7876a029a141c04f2262002c085828313560b742318aad05d711c422f8a7a85bb12ec26a84ed0f5e1c6c7d9931908562ab2160c46325ba117c18c42839356133400f84bb05e213541678e0509da4c8c3d68a4905ee08ec3c58f3309761354559847309da4b4c99187af01ee293c38d82f704760a0c3e781310aee445420c42bb8276410c07b882114ad0a7607482ea8017095400542938d2a19920f9c7e90fe21d6c3a2823518de07ca146c71b1f66110212ac4b105761992099c4e30d26133423d8482822b138c91e404f9382013c8988109003e0454099849708e2042400f89ed051a11c408482d504aa0c8416e428d82a6276a12ac49d053a1c9a099c9ed0972135427681330e721eba099c4b90ce5013e898804f097604cc4f9830113c20954853889884ab135499184ed13920a4c3d64133821204cc44c84f10992168c0a989f0826712ec26a82d5264613b489789c90f5e161c4f8404f821213a412a81330dba0c8c26a8473009e12ec99184ed13960a343d741338212133416084d508e6189c02782f7047621b407484bb09da1eb43d78f330e364c044c0404f89aa11cc25d932309da0bbc42489cd0f5e0b3c17a871b026204cc969885b01d603b4027425584aa13ca146cfb30519095612a87af08e612e499182d50b0e271a279d12f13d9007e266801e89e311cc23489e085df26044be82ef12f513be1d48bc889d70c74705910c891b132438d8fb32206214c7dd8ad901d2028430085bd07a612a4246416b82d64b8a246c4c9091a10c2135c46304d64b72258c661006a025e04b851e893f1ebc23884ec892f118c234847113c6117c4ea43f38fda03c4072912285d718845f242dd8e3e271214ec4c90de50a3690392b0842309bc108427b85420a32137c26f1096093a137c37106fa0dfc67e42519a1a4a441b58d028423367468541ef80920cfa0b7c075021d025604580870031015602a8809012900b66ec802d1b8a046c6534095812a1e9c0a0816f0dae1b3452881ef157505be02a80950476050417b82df0c4e22ec8e540958282127c0a0805504220b7c04a825113fa28844958a250d9a05bc50b863323e608d42bf84a70d35094602a8141012a084417c81d304a209ec11b8fad04dd09ee51f84bf1d0a47f2128c05502820254128821105f2074c54d8a53097e08dc13d84b084a30b741084213897e0932108c141093e287c04a821109de2ada108c095092e27a454d8a5305d612fc11b82cb16f203fc38c8faf07e6084204aca1f153201540a084bf03be13ac5bc87190fee) (q (ReplayFast.packedGroup 6 0x94e16a8e6504b61d8c3e78195032e1be4321821701e708ec8cf82d5099a08ec8cf82fd04a6424407985d0873f317416c42b7873e0ada267c23b233e0b5417e82531032065c26687ed0fbd133611d82fd04b6399412f91730df218542c544c99aaa34bc08d8c9888d711ac25ec75900923ed225dc4c320fd12e615a88131a020d7468444b79976046465744b59cd2381c08d8cc089633c5c70f811b19cd12be257855d0abe3a7a257cf1b0aca3a9a255cf0b1e2a0d8c674416b82d6007224fc5cd0c19127624e8f0b1e1a0df4787449d893a3c7c1b98f2c893b0ddc1b88f2084730b6c100823903f9125e71f8d1d022e380224ace21103633a2244c7070f1d0f4e2db83d288fb11ec1b38d1288f70944167837d06ca341a167c38106fe0b3a239cf2b1e820e0467a425184a24a441c1836d1ee911c61b48d3488d3163485b41f383e620942aa891487f7039408743f79e223c8c1dd8d56851b2b2490783a0840b152c2f441f3904a07cc1ba835d1a0d07ce67e83691ea1073e2179011204e0e8a09ac2df0b920812010c021003902a616981dd097a1a3c21b82fb15b2073c05487f3026a07ca0eec28d03ba04fc53441dd851a0774162847907ed077616281dd154220141fbcc3f1521077614683fb0986138427f83f703ba12aa1fdc63115210ede074857c874f002c1fa438f85d23f92165c76707fe11e45994223898e23ea0b6c6211f69052e23a92f8825b04b41e883f50dae09aa096c12d14e61b5453a412d8db61b6455f412184761d9c0a58768812704b44d582fb09b2088c4ca82c505ce040498781210e4e1cac02a871b1f661ffc3d089b50d1e130486f885309861884074842d07f61d74049816d131d024e04982fb0f4226d417384d910761c2c4db86b70d723eec56c86350c6e16b429883b7074d088e17d86db0242015416a822305c20c4a111c2fb024201543d089b51356040409686db09b2437c07488770c420444130868d16720ca2096c48705f5048624380ef049204844d5812d136e0bd426d822321be1ed44da422381ee03fc18b864b131d04b61ff84dd09861b3c32281130446149c3928571055a256c939838e8243130c090865b136d048608084d901de0b2c17a84cf1772437c3938729097e26d438d87171346186409680a1024212dc236899a88bf0bd45dc445d88fe076a226ce271bd2045c6774329996a388c08e8dc6856b01e4409836906ea3d5214dc9b705362a8212dc2b5004a096a15bc3290392443415b4445a24a035a19dc59f0fd643fa150c2a121b10776110876880ab0cec02a81dc8677015450282c5067630fc50c433b84d20cea02ac13f0675002e00580548883002c851443d801612d221bc00b101510ae005861687ef002c7fb43f180160fc21fac00b15710fce00583f687df002c51943e580162a921e8c00b14e10eb600589868757002c508433b8016287a196c00b14450c860058a24862b002c4d843018016268217dc00b13590bce00589ae85c7002c49842d9801625c2168c00b12bd0b0e005896e856f002c4aa429f80160fd2149c00b13cd0a360058a988507002c528426b80162ada127c00b157508460058a80840f002c541413b85ea136c11087fb0e4e2c8c09d819d8c5a06720eec00b140a287c1628c3f252a28643b3876909ba11e41ff8b33044228a43658a2683b7136c32e41cd9bde37ec1b08df282b7003c1d8815a837f027c04a41698a7a45420b0c4c70daa13fa0a9c6970d3200720a4c6cf0ec9007e263801e828f150c5b34133853e39d2085c06b06b1016e02d81e903d634e2084c3db088903f62a181bf0b4103063738792814f029c5a48f3c814f18043358b491e7d0266108826b0132093c1ba8f6281330e0497b404f89be12ca00fc6d502c1002e00f800b09760264180804f1431026602780c11451013e027810b0132118c234847108be095453d404f809e0264234810b04aa2ab2027d131257a44c4085804f05b20be404c82cb040e46b4239871904aa042c3a1804f01822acc26980a7039a292a053c2f50d260bf47d787f71d0a1adc16882b1056e076c31681970b16008601087d0813312ec8d6871b0c7d025e2448148809f025c04c80a705ea013c08582550211029e04c8097009e135425d8147040e46b4593871b104605a204cc0970182042c0a9825513c9025e0538097013212e418082f109aa042c12a8109051a1ebc07e84ec821312e418082d309aa46b407787190e46437c0ee87f501fe118c238843d05c628c204cc097014e12e416182f1018228a408582d30972135406091ad01de1c6439181dd1f5e1fd42318471027a10f405d80350a4629fa04bc097050612ec053809902122de451341098e36208c5564099814e042c0998a19028e135408492bd14d9025e25d80a702160304141829314562ad416580ef03ba025c04c429385e21354053810b026612ec0608a1d0e022c9c53792bd156504ce258813302520b720a9c207009d030689880c108ba042a084c207164e2aaa065c1d305ae3f9c84585ca81830304257810a8183029c060804f0976032c18782c3143103f6231847108be2822065c109019603f41498a18819712ec1618293143503060a9830f0da203048d687191f5e03bc16684b9040e042470681dd093a118c23880ca82a70304103810901de420c16684b91556) (ReplayFast.packedGroup 6 0x1943b580cb03ba03fc25f81390f4e282a09ec13d02b2058c40a80ca8277239c09d814309c2115c0ee413b902e04ea0a5c71b0ed21fba0a1c015151104f654381f1141504ee00a8a892446266a081c6d5157900564738103150a1c8453d84dd05960052081c13b150e040c473413b858e04ec61f8a7a827704ec473413794f608845434103860a1e8402a87b5098e1b543d092890c32121c3ee8137027a050c530917f05ea2ee408184bf0196297c94785c70fb60544010827b0ada1a1a0a1c619090e1b543ee87b5026e45fc15f881d091e0e3c3168688827b03a4443413794fe04dc3188a64826f04fc103412d89324ce2083c1cd020e37d41ae8df0820f0d9c1b98dec8197041c51680cb14720b1c1f7812d042a28c2096c107145a032c44e8a388197032c1f787dd020e28b41f782c5187e11e451840cb820e28b41f782c51476136c0654107827e0fba065cc3f071e1e6c0ce8a308153369419f409787b212ea013c671004b032c012828301fe0bb404b8305004e02a412784db125621ec09640a98196025c05480268197025c0138249087902a60778025050608dc36886cd04d63f7c1fa409791ce0f42013c0550282025c16a83a7004a0a0c01382ed05a6032c393906b1596093c18783e4812f009407f8282804f009c1f2826b05aa0e9c005802505060bb4495824f020e025c31688c325be032c09b82c3224e09540fc8293015218a42fe8854826f0ffc38a814b0ff20842083c2d3074d025e01282831256093c27282ed07fe025c23184750422041c393813701760d34123410785aa032a04bc3a7004a0a0c17682d50fc22b3c30080e9012e032e1d384c11f661a8438d8853004a0a0c176868f163e08d437581e3114a0bea04bc2d5004a0a0c3ab8273046a097a013c26b074e009414184350c6611bc08882ed159613648f9918f020e38643938729052212447d987170f3a1bd435081250886009c33a4025874e00941e882e701960572012c13d049e136c012829305e2032c1d3805503ca025a09ec3a701961304012829300aa05ac135830f11a60f92065c1410016032c19186d1028609aa065c24f067a0e9a04bc3a70d1e002c02a82cd02ae0bdc04b8143052609ac90082f10f2a1c6412780cb1f5e1fdc26d864b027a10941434157874e0154166800b07a2055c1e882e7049e1b841ea8edd05920a4a0b5c00b028505764a3805482af0b1c1828c3f07ca411429386e28287050c1918097052608ec16a83f50cce1b7458f872723a60f94446865711060ffc0cc857325be17940b5414380aa420c1fa40f384a211ec167847d1a09031656091f714a902de0e5921f0381025e09f802480872c8c56040258086074c04b822d05ae009417c80c9043602dc13b4043818a010c16140cb849e015407983e48087010c06280cb004a00cc0a18edd1e8206dc0d98cf51c1639ca0a1c043004a031406580330c9619f418d814281970e9c02180ca828706d42208004819709ac8418054818b032c14480c481970be40658312818b06340058025008603140a182b1163a1b7432586770cf619f42c681c30bba2cdc2174143831a002c4cc80d3039219ec36e40f38982117a065c2a30d69031601282f905ae074c2808fdd01a215bc7f3885101964542057c4c7001500960218055027e002c012804323f6175c17e83f508821304900824d0e3208d414a8faf050e2b2c07b83e5239a230c127405b80b64642012c025008602ba059c5ff048a043a057c13f08790096057809706220092027c4c50752013a04fc1dd1266170c4ba409785fa4832012c13f001602bc02180250012025c04f85db018a063405980f3086e3b6479c81b3036e39b401e8cee81e702cc2ed80f32392333421b8e6d1e86055c125857d0629031617e80af0f5502ce16c82e30eea0b42057c2172191027e01280090166000c04f82fd04361bb406b803b04de00fc22c8b9a813f009400480b3012e04fc005804301a6086404f829d038216f47f0908d054e01341db82d8813f05e459b81c91fc20f5a04bc2fd03a608b40a686ed1fa607f442887d50925009617e8043004a0ac4121824101ea00640c280af04360aa44cc80c5012e05344304097827e002c0bb80f30bb6057406a808f0286027c1d9809682bb176c21b844c828703540a14097862a420c04b82f2828703bc02d8142818b04fc005896122be11640ff81ed018903ce19683ad0eea0eaa062c1b5089a0b6417185c305a100960ae813f0016177c17e8043050a0a1c0c68219042e03dc2ee82bd0dda1a5401280b701e625443008961018a03540da80ef073d03ce8528320818b180422c891b062a478c1d6404385fa010c16a823b064604fc00580c501d2094c3b1819f032a03cc10b81a90c0247148e4839f036a035400190dd0dda18a411840f384a61d8c0cb80f30f9d094e1298281099e094c062813f00160c8c16a80430d7a085c0d486770db906a60c68195047609745a781a884a7031409f800b064608ec16a82fd21ee037412986bd04b636048488b5b16ee097403a821b0b721b7433e867b02a2153c15b425b8d7a002c32586dc84a708ec06280f30ade19648cf9090818b0b5402182fd04a603142b78577043e034c2b4848c818b0b5411d825304be17dc8b9825b05fa162c15c84cd018a4a0a246c23b0cb215dc87b81c90919))))) (q (q (q (ReplayFast.packedGroup 6 0xdac00a41b586d200520d4c3670029067e1b28014833b0d8c00a419b86c200520ccc35f0029063e1ae801483170e0c00a4187870200520c2c37d002905de2c0801482e7054c0c34089899602220a3c56d028d002e111800a82d702bc97f41658f42002a024c049067e104c3dd415d82a6101a0aac54103dd050600884d0823716342ee411382361abc15681130902191434a84a3097504fe1b88014826b034c0bd411b861e0502084c1df044a016a083c5690691040e7128f2d023633b2073c44f08a60f0a065c4f9021102de7338ce903623b4a058c0630695005e00b80f4815b277c4f7872113a1029e19480998bde046408d8ca8811318445df4043a5e6010c08c811d197101362bc856d026d010e6fc8dc9023632b201ec09907460052006c00d016200f40b281350402022400584df015e0b7c053804d015a1ab402184fd08520e8c2008418815b02bc00586a5083e13fa053c00d066e010e006803d02ca0b7c058800b0c1e022410085cf016d00f6005800d0162010c333803d0402173c053804900760552053c00b05be003405880430cce00f410084df015e029c01f80ad09fe1a9408384bd002a163423a882c815b13f420d86ac814f002c00680b10086199c01e804d0116029a01ec0ad007a011c0b9804b019604fc00a85a50131032e003800909fa066c67a815d0b1a112c15a80148087003400584df008600f4023804b0206041c00a85a5031611ca021c00d001602c410085cf0086039c06b80cb009205560538485027f0e8c808859e8197002c08380150b4a032c45c910d12e5041e19b8485039d039e021800b001a022c01f80a7802a169424e84fd1e563c4c1b98f408087002c26f8102801b002c26f800d008604fc06b80a7011a039c0b081070a120d3c19d8398820f002c26f80e70fba02bc27f8043027e035c053808d015a003416f81550d62173c083842882ab422c16f86930d4a080409982570a9a457c309875481cf029c242800a814f010c09f80d70016137c05782df01ce221405384ff0d5a05dc3418139a32a05aa083d059030a01ac204801881cf039c00a800d0939039e00a800b001a02bc16f84fd1fe61ab42e787a7081a107c30880e70a32041c077805481cf010c09f84631012035c05683e700d6006407380f71012077402a84bf0271039e0738235054205540ee821300a906160c783431ca104fe00584df0206034c15d8043211600340578693027e04dc2019124827f0614006813f0ad6034c0a1c39b028600520c2c13f0ad6002c069800d09fa1d940bcc4b9002904fe02188850016034c15d908b001a02bc16f86931066167420491250f3d04be0808a6c81c30ef472b404381a2010a053c00b0daa02bc13181848087038400580af05be010c7f9800d015a035427e80a702f20d440f0801881c3002c05782df00863fcc2f4800d09be02b434980d101aa029c09f817906a208b400c80e10f1212ca053c00b0daa02bc00a819904c6062a021c0d5014e002c36a80430b9e0034056819d02f20d4400c80e1025d06760688199802a06140c540a78086002c26f80af05be029a021c5c9001a002c16f804301aa03443b283ed032a065e2b3862a832b18f400a40438d2602bc00584df001a173c36586a50085062e27e8098830b3a24315859c82f3035488040438b7a0004218817909520aec0214179880610c20bbc5150d0505ae2b383e6827f0d3c87f8567026d04be00584df0b7a000434980af09661a9427e849a814f3a2c27f40438792063a006c00b09be202405782df0d260c940b581770b7a173c00084850eca1f74352800d0142034402180e908460e9405381dc81bf0ba40ed40a7897e0f040974043885a4c0c0c5818e801b029c0bb82df001620240b585cf0eca1a9424287dd09be183c2de80010b920d6c09f80ad015e077c3498baf01ae0c7c15d80d9080612cc216912507ba03c400680df01e6147c02181f510221db41708303034612bc65884b104ce43441a387830e961e440ee805507e612fc38082331d29010e079857b01ae02ec0bc841920fa18b40ee8055097e2de438c871d0fee1bd4021867508de24b4557417981e60d6c2cf828d0aa232c425884b5092a13241a38145005e1e043c1869f0f2202941f840a782ee0b7c005880902d61d9435284850c1e02b40578087011a02541c480d3072a035420183e7085a03c406e80df24f207f415581d308aa2d9418e80a712e505de16f800b101205ac05785e90c4e12142088177011a0354408820082ef002c26f82df101205ac2f481790822121431380af01e605dc06385e301a20a3c1008593102105e6308854b069e007414783511a7505de07983e71c9a159c147416ba136081419f415d821e025414b4159837209820abc77902ae34f40f48d6882af079c0f58e80824f2de40778126819720fc23880cb1e29050e255925719ca0da4784408181020052079c3a101e6005209ec3c3213504ee1fb8d510772354a09bc39d03e60052065c38106d23c6200ac065002a298a032c13f00490056473806502861b2c173801504d20b1418387671f5e2b2c53d406591ce0b1400a813b13ae2a1c172830d0ed2227409b40158276019400a8a8513ae2a1c172822704520b1c4cd813d12ad005600a88e70ce22a22032c13b002a239c4eb8a89044e1b2c3ee899b08c6) (ReplayFast.packedGroup 6 0x1cba129c253036a0ef46b3424b80ca0a3406a831d0666072c80c803f213608f410081fd049606a46b383bd1ef90cce069821b07cd0c7606980d5051a3bcc7b98d6d1b6a0174048831d0fce086c7ab87d71f1a02fc38687cb223a032c191c23700290c767b98ef303963e2480c803f0aae399c19f8c0b0a96405c3e186630a5d072e0e5831c863f0c8c18f419d81a60bb20c5c19d031606741998cfb031e3412199c19d036a07947a7432d90ce4c1a0e5c32d030a072a196c32d033e04fc7a8432d865a3d62197cf0b1e4207b478f432d83323dd20e5c31d039607b47a6432b854e04ac7e8432987fe0c52190c28305ee15d40b94223848e0c840f28222864333940f08f0c85470c84194819f05450ca678581991e290c8e191819f027e3b7a191cee903323b82190cf171e3e063c786431f9dd63bcc0c78ee2863b0c747ab8f4f03523d8a18ec31d1ee6066c7c4431d831e078c7bd424d9cce063c73e4025849a009218dcdd10049025e04b802484a30944012425784ae009218bc8db0049081e1038024862b362c012416d82da0092189c3cf00490c466c98024825b04b4012430f897a0092054c0a900490c362358024860f41b4012430589760092027c04f00490c0e22e802486031ed401242fd911600920a4c149004905860b08024803f007c0124297852e009217dc43f00490be635180248443088401242f7862e0092179c5bb00490bb67f1802484d309a401242eb8eca0092174c70b00490b96392802485c71f6c01242e1a22e009216fcaf100490b663ac802485af1f7401242d596de0092168cb0100490b3e5b58024859b2cec01242cb89ba0092164c48500490b1e23f80248587137c01242bf8986009215dc4e100490ae63658024856f1b5401242b58d9e0092158c4ff00490aae27d8024855313dc01242a7898a0092151c13f1e1108de11b8332854313d4012429d804a15cc262847707a60072098c03502610a562ae822c8527009426f806b029e187a148c02509862042147c28f0522343c0f18d1a852307bc0f28f90851f3db467f81871ebd0a3627e8024851311e40124283a67a009213bc487004909ce311802484df009427e80f284d71ea401242678d0a029a00ac5a5002a1672131c5850f8a1e4414f425b8fc6001c08241c99b4604746bf4047838207240239246845b08b40f9418b83c2067c09f8cf681d703ac12d8c5703162b8212dc1e1030a2ba2075c0eb15c9093e08282eb085d05460eb81512191086e2d280151d11032e065821b027e067c7a940cb9f163d940c78f7c812f025c8b24083805206c404140158196005479540cb804a13f401280150a8214fc2cc8f0b1e3e091c0cc80cb1e29091e7858f1f03e233a2121c037065d07364da91f900a906760ce8f5719f207347a6419d848607c40ce8f728487340c0cc8d0a8277111c87c40158a8214f429f859904ce077400a8025027e0ee40c7826f04c6032c0124015802a166413381dd0a8214fc2cb813b049e090c06a824684870354121424f8a86150429e8467110a055c0f489b2848700941358282827716642a08025002a04ec0de84fd049d04ee00a859904ce077401285430a8214f40e080d509fa090c1394015804a150429f801501971d648ca40158b32165c29f853d0a82150c1448015004a032c09d84fd04bd04ee01281e104ee00d40d1813b1cee36ac60e8733041e082c12d8eb107b212ec3f240cb8b32165c29f853d0a82099c0ee828903c2032c0688466819716642fd826703ba009401a85410a7a034460180ca85133404141c02509fa33ec0ed81e90eb22aaa13bcee709fa3b8a139cf531ee2067c27e8f6484df3df427e8f8484d706d40f0824f09fa3d3a133c53d0a8239fa131c13f03ca347c27e8d1483fb07f44c940ff81fe28ba005c627001509860c38dff022e38ea075cc53030e31aa052c145014a03ac372425f99ea3c4c0f28f2a84bb2c2c202425b9a2e3e340c381e5036a3e747b390e51efd094e1298d1484af122c1cd4253836a3df2128c6d52511093e127818f036a3402127cd0903ca3d5209dc1e503c23d9204fc5db013e3e82062c0c50d9103861fb80e1027507664ca81d903b909361c2841d01520d62125cd791f360ef47c442499a16108468a4247848e3da47c781e51a31091e1238f6103c23402123c13f03e23442121c3bd1ac509060888e2a847f04a4955423b8aba07e20eacd5d1ade07b46b640c5818a07543178a58846f003442f41f983f207ca11ac05d045a01fa058c565016107e683281f884673fc4612423187ba412a116d06503fd07f618082c50fde1d9c3b481fd135230fc1a0899e83fb0c0461f899f044211e43ee89a683ab18cc06240ad815a27aa0e9c995136e26ac39089b2802708ec16d908b03a6075489982fd002607f2112cced19d206140f18ceb083a3392111c13f19d5086e7bb81991eb5085e079841b026d08562a08e88842729cc02a8aab01de22f2108caab02ee25a2103c03f015108166b28d6d087234c20abc23f047a067c0ab420385b6080a041c35b010507fe1ad83f083f30d6c1f941f586b60caa0f9c35b068d01fe1ad8344802b01fc00a41f186f200520f7c37b002907b61bb801483d311d400a41e586ea00520f1c373002901f603e801483c30dfc00a41db88da00520e7c36f002907361b680148397)) (q (ReplayFast.packedGroup 6 0x78456a404380022f746398c77169a2ef45be85310416017a016c00f0012035c1e283b5058600d40758423008600b40268261053e328c6688d130f1a1dbc5ab404d830a078425b403b8252100c1e5400980120f6c06480c3058603440388003009a019400782bf056200d42598423060a40a420182dd0032029445481db044e277a004c04d01a2003c0798541018e00ec001833f00120c3c15f82e510ae15a4029400981e6150419f81550012163411e81e1033e32ac08c8cb6809b025c007807d01e615040268ae501a200ec19f830d00120afc172828310ae452c32c8052812f003c03e80f30a82025c19f81550b1a0afc17082670045025e03e80d10077003c079854105e6400c01d821480fb013466f8ae715ca034400783e100e2345c03e87e50bf63344061820d04a6406480d8403009d01f60268ae715ca025a026c04d00e201f40c380a3019617ec0878c6d057e100c09b40cb81a201c4001800f07b6032c2a084650609032e1ed80d100e2000c6368304814701f4068804d00e2000c00780a3057e0ffc31240a380e217ec1ac82610a120b0c024407d810201f4068804d00e2000c1f0800f18aa3bcc6b68f8d01463af406780cb07be010a065cf8b18aa03440388003001e032c13480e70149032e15f807107f604da051cc550fca025e1ed8304809b3c5c0da8f1e8077159c2d88039003a0aec15a82d705a2477201ccbaf112d003e01c800f044603540698d271b5636d41dd80db03b900e601d82470072092c01d800f0316034c6d881991b5100ee01c800f027e078401d818b194215ac13785fa8077067c09f8039001e034c1258da68073003c01e8039065e04fc0c280d31b5900e601e800f0e9a00f400780d31b7a078c6d5400f807600e4007824e807300e4007c00f0076035406d80a5009900e604b8015001e00e48ca8301007602ec16f82cf01aa05a4026c46703b900e6007809701fa00ec01c831f009a39dc7a781a50aca45b43e4404d863e003c04b80fd009a00ec01c818f049a06940f38702812f02ec0cb404d8176025c0cb809700763bcc7ab800f007203f473380a3009a3dca051c0970496003a04bc03900763bcc007818101763e240d680d5014501361c883fc801f02ec026803d031615ac137803d031615ac00a80d706b20c5c0a082bf001e360c05a932d00b33f8416a404d807a01340c5403b8076088a026c56b009900ee01d8059065d00ee01d805984960a8a01dc0590076061409f80390396308c610806b011e068c06a8d6101222e6404b8f6a80b3061409f8f0f0072060405d804d0ad6159c2b4831f043e082c124404d885e0c548d3812c807300e40268059019604fc0c2819f1d66092c75640cb80b23abc0f681991d7e092c75b405980b23abc0f88cce80b304fc0f08cca809b013402c8185027e032c787856d037a48c42d040cb807609ec7874059809a0a64197404d807a01340c540398072032c75e87e50af2071c2bc87e504de06e43f28c5318aa016471a844f009e03547338ef31f1206cc7ab853b03aa0d4c3038467014a093a02cce671de63e240d98f570a7600dc0a2805901aa0e440ea905101221cd407c86c48197032c0f18f2d0072032c0f2828f049715ac137919483cf14ec0f3824a851f00f4668804d809a09bc3f240cb80723ac43f285790196071e137803c819715e43f28ee3037239dc1378f6301963fec06a80db1abe07744608467041e02940e38f67208a423a065cee31ec606e473b820911821f2201cc1cb03160c7c15282b71d6240bc2b681bd04f639dc2d0882900ca00e444283d70196119c0ab828f1326201c14542b7854a062c0e5818f05323ae2152c18b03963af414cc56d037a09ec2d0803b24610a3e6b68d5f031e359a13dc06907d509c616182bf0561093e7cf8f6903c63e3a007c2bf0ad6005413787e3232a17ec161800f000e035c15880b9014a469c214824f1ca214942c88c1484df09a48d382d8845f2d5c10581ad0e7a1d2c1174253993a330c4608d12844f16344d58a6d044e00b2124c1db05ca277a10bc58d014d06be718818f1c7104e609c801482bf01e444a8187092d02b613487e5054201941ac91650aea087c36081af015904de03885e32249031615f82e1001a00d413482bf054203141248137042e102c35686a9054a151c0af424985420afc03883db0bc60d6420b82370d51031600680d7262a0a8414680af051209c409b87e506b245941f4857507620a3c3608299017203142c6827a804b1d24012415fa25a1762052c15f014a14f415491490bb200342ea415f82be20e4035826f049216f400082a905560a3401a83ff06522bb412983272509057e124815f05560a3401a82b684df09240af82ab051a00d413782b781d600f487e8411088909be12486a500d6217c1ac425389662bb418a83b1063109260af828d049214242a3803d00d60b641ac424b8776181a051c1d51f123bcc6da80a31d7909260af828d038e00f484d830d000e08dc1ac423d96ee010a0e3c06b01a608dc1ac823d001a176428d81c6847b17548a8885882bf0aa42b5853d234e005415b85d502d216cc0af82d907c5057e29e909b061a001c3f140a5851a072c41c826e80470a34032824b031603cc80c810502aa0c8c0118045047a08040fe824900fa02041298d6d1cce37e47c5815f014a) (ReplayFast.packedGroup 6 0x202053ce3d05d604fa042c27105d6021465e818703ca06d471f8e311c6609a412d408585d602140128e310102158c70880a701aa34ca053c53b07760a7c3c78ff104850216719807d03521f9c71f403f84360bca002c0350086107420d840b00020a84146801101a600fc04280d5029e04f405380051f2638046e08f031afa03b41de809103d6122414f400581aa0a3406980051bfa36ec77e8d7701de08bc02a81591d8d001606a828d0002068c0d48db31de235ac145822f000a06e475d40a79f2a3e140d48fa0814702c40c440438086002203dd29505ce310a00cc01900f6028a052c28d1e5501ee417823b00f6018c66440a399e206dc0d881ab1e7639bc0a38ea680df040407f406985a60b1453a405f80d6455a023c1290905007e28691bc80333a7c76881ab19cd005e00680171672017a00bc5670036005400f82c7001a444c023801700324032023c567002a1fac2a08296802f011c2b3801b002a007c16382d7001a1a4c0e0801701ae0f7403785e30609005e16380d1002e029c034818d0a5101a698a90ad21ce0432023c00d2226472a00fc00d2226472c2b3801b002a0034164801f02fa150c0a38ccd02fe011c10b405f8ace006c00a800d22260b341ca80d500b601a200fc56700360054164801f00be0e54046923480bf0034053858d00be027c06b405f815e1a4c1ee80d100da2ddc001840300830b0c259401f803600348898567002a0b2416b82cd0236050400b805b03fa03842a083950fd6035c0e08219003d005e02080170171007e05786930ace0b0c2f991470f7e16dc17791c7082a12cc15982ad050d006e00d801f22260942016c3ff1b11006e13b801b05d600b200dc277005a166c0a4801f0cf609dc032805f0bbe032428e801b058a162461f8aae80bf177c0dd801b058a162414d821d00be26ec0e88aa28037076453a82d309822b6400d87f30dee033200fc567003e05a413b802d0b360afc05180a5072a022c6c182910cd9029613b802d0ace007c0b480a30152095c19b85950b3602d433d86810626030c96f80f1003a16dc0eb80a5029a031c18340c386260afc07a8129048a00741549272816b09dc01682bf04e502a615f8277005a166c1c38429239209ca051c277005a159c00f81690b2a166c2548403080200740eb80a3014a0344407814c814b035c100820307c239e412b40a381aa034c0df409f81724c5480e4097894e129413f82790579024e7c38f99036a3482047c27702c1020e20085f70625016668081871edd012673f80db05fa034402c40438092010a040ce3903c638fa021c28d008501f60d78e3280ef08dc2cf404d85960b1c1584049851a01dc0c781e31f05010e17c804d1f2500460248011008606d468e40499f263de40e78d10808706a4008400180860124000407785f23d540d48f6e8003010c06d80430092010c15f8e0f00ee0b2413b80d1051a0a8402185a5015a01d401a80d50b7a0f1c000840f112a125c0af81e31a0101de02180d105424282038c939125e24d4390892880d303840fe405f926e08a4115897e809b066c7bc4043851a019413b82890592010c02685a5025e29cc4a7808102ee34342348e36809b16947c986310421010e1448043009a0774029c4bf058a1fbc61f88010ed22ab47d99060809b01944a782c9010209dc03280430512118c536812f14e6049409181770e2629dc02f8faf2446474c4e8404384ee0b242d2828d018a034c02680530085017e13b82c90b4a0a3404f8081009a33b402180d300a701ac056404d8592406420e840b083609dc15f84630df616940ee8055097e03bc1848127030e379a024c28d18220b2413b806505420a3414480350816106c231813107960c6c0248e790212084c99581cc8093107420d81150892080a021c043031e078c78c40439e1e06a4784403b80d620dc8b24029805214d43988082804b01ac01f80248047102c02740119f06061c684400f858a1e6a004c0110012034c00782d50cde0bb2007c0110012003c01f833f0a12042c16182bf056200ec01181e903b62aaa01dc00f001200fc008833f0a12042c80c80d5107208040ab8092805b0044004800f0fce46540ce40118012003c00882550fcd006600691cb166d0046007800900220954103401180220b2c0078009007e0ffc43f808f006a006480c81c280330b2c43f814f007e0ce419583210ba24012008c3ff001e002401f8069011e00440c6802d200a06440a781b903020b2c983845b02e618b42a3806501aa46a4100801901e2016c0ba402d801e00240348011029e081c15380d5006a0972008c00f001201a40a782cb0022081c01a83ff0dfa1182008c009001e00fc034808f029e06e416582bf07fe019406a86ef08c2064c0b9803503f6151c0ad82010ba20bdc316805b136e01dc4ca4009801e002406b8045005a004416180350a4602a41ab833f02b6006406e8105092a040c0c38224805b03cc17681048023003c00480d7008a00b419f8509260a029c00480d7005a003c022833f0a120d6498a8011020a03ac3f29019038a0b0c01a90fd00ca108c07a83d9174e00ec0ed8d971c9e24fa01dc1c512d229b465f89de805b1f94007800901ae0afc16182b1006a0b5405a8339007615c40b7802d15ba1a0460a867b03822cdc053849525be012400e85a90086))) (q (q (ReplayFast.packedGroup 6 0x211c04188570039001e03680f302861504000884702a6043c84882bf01ca020c216801d234a0aec1d78006802b0054000884701e6050c2a080d7008a0afc00f8111013e0a0413c827f002e128425484ad025a057470a810703ee070200bc2810a820afc00b86790cf605444ad82b105b6025a00bc00d0a820afc00088470b3e005c90d909705c5007e06b8001108e054c165826908a219ec0838017017204ac04d401780ca035c00686df0d7e1af480081a124361d44434401584d60002004c111229603946c44007821e0afc11f400581e60024002806507ce0b0c2f890a10622005c00d86de800b002400381a1193e00140008ce719e601742b081f8801303cc00380730ada0004004859b0192451c0d0800f04e203cc16181430342034403985e300ca451c13a80010b361504155801508320a742db9273002e039436f817b16ed00561618231016500460168f00801f019413e80f3028615041618fa51e620ac401086de801315b40648c46800f339c66480050002159403181f8800b00246748f150012004400a8007001e0004001808d010e022c1ca80d3003e1db44188e670412008c015802f000a3d746dc853b00ba02440124005805e05146d0800100ba024405f870d0e1e3fc434f8783000a036403f843508721a9a015c0150002000c04680d3003e008c0458009001e021c3b68e6701aa0e5478a80111aba349401b805d1ae600143b9905503e601fc2b08205201635d200fc0d51aa6034c0008015072a02340018f15003e36a46ca80310aca018c0f987811fe200146dc8023a3920f9a00fc00100ba00ac0f9807f0aba159401184351d8219ec00f913e8057024400087810f063fc438780bf023e4724019820b1dc200ac77d403380023abc761802b80620012003c0011a163bcc06980d51b6a35b402e80910056001c75e402b8002342c1ca8f5701aa35b401880d31b6a024402e808b010e0234007876d1062399c104853b004b02fc119870c802b3c847698f15002a004400080f301a6021c04685570002368402e809103e61e0c3c3870f0e8202fc5ab8209041e3a848168f24802b004407980d51aa5001e2b280068023002414680031a21003e000812b02520254570400980f2003c0048142801f004403c800f105e38845fb8ed3016e06dc02587711e41003e0088079000238845fb8bf900ca005415f82c9066e09ac19a8f1f023a378c2ee842708260094154842300564c7c791885503b201a494a8711001d00ae00691b902d500961758000802b004471080790002005413b80f31e3e04746f1826b003600cc1728f0107cd005676980791e2a0004164826b066a03cc440807722523c947918ea10b560f32008c0f700f2029424a400985920002002c53718490006004802b00120a34008800500120a340008194800b42bc002401180120a340018179000300240008015203200240128035038a0a340088b59000900d6004802b851a000a00ac03500560094004828d002900ae004840b054e09dc1468137015a01d4002402580120a240128105051a16340024025801209dc872803e804715942b08ec4800f07cc105910a8007000c00480d3004a00ac096831107120c52001c0030076010c02e8007072e000c7c9855707263d84633808b010e023406a80671aed000e06a80030086001c1c982c7072e021c069810f009e036402e842b1ede35f401883bb0122015c02c81fe8007034c021802300c2001c1c983970116021c04680d50006017c7c98f611b7635dc2ab806780ce0ed41df8f9500d61e1c0f9406b9f263bf43a086f116ae302c7638e670a9208dc4644067812200c42968efd03ea1ddc3be87090de21dfc0558c0b03be3e549198e6680bf0184027842b1ede35f401883bb012208d402b81ff01f6016628280c0809f370469491a31b5d010e003838d07260e5c7bc8f551f06468c06a8d6a800f001400380430029001e0028043000e01643f34007800a010c0038f2a8087019c13b80d3015900ee0698dba805709a45ad402585d60012003cf1d031e3c4a002c00701a6001c002806b001209dc0564005801209dc002800704d2010c0698138800b09a40038035004a002413b80d302720012012c0090526009200ac269000a0022003c009000e15ec00880151a22078c680802b203209a400087e5038900ae68881e31a022bec2bd802b002100562bd8014805700d413b813b0c3d00560f7818700563d82003c0090046001c68e80150ada15ac2b48cd51a12024c21d826d0002068c0514015800e347400a8008800f0024003825f083a2252003c03b04be06d40048023083a001c027805984ee00fa003c105000e09a408b87e31bed00ee0f2800900b200ae20e815e804738e4042802b1c622e145c3807d007638cc0cf80231c7900ee01d807d005638c45c28b870ad61bfc65e81e11c7a09dc3d2403b80fa0a9c1da802b1c622e145c38e3f030e06a40c28cbd1c6638f420d915300be00ec7218e450346390429586690ab6098a03ec2c9059d015e02e822c805700ac0408325027e01f471e804f8ad6005613b80148057021415383b501020c945c28b87015232f401580a7071638cc02b8e410ace0b0c73f83a9009e14f48a4801d02ba17e47228e430ac214dc5c490d303e9015e02b8085076a0a52054c08501020e5c167408185d6) (ReplayFast.packedGroup 4 0x26ac4db8221001626d2007c001011a1dec06b89ab01760b1c04c807a8013000400482c701bd002600786b300ca000400881d3001a0022008c003102e0772007c00f04ee2012007c2c5187e000c0ee82e7058a135c8dd80551492059455681210615002636f82ea800f0bd418140038012001c00082c90662022424f90110006035435281a68013000400480d50179002600083310592012401e400789de0002002c005000e01b41764007800a0bb400a810f01ca001402380f3054e034416082f300724532002c0090286035c022800700020b9404f800d01e60194007859b000a1b7c188400581e6003c0d180090286035c022800705ca027c00681110a8209f48a88e4d06aa4a9c96f80730f0a4c3400292c3000201540e4933701de01440148dce801f00240a1800101e6150419d800901e6006c1f34009800e03cc0368011002a043c15f80e5085a002434082e08013003c003801125860344032806d002a043c07180e5057e002407981430a820004894807711020a1413e80190266096402d8070801f050c003806d002a043c072812901e6150415f80090002164c0a9800f07ba0102007c00101e6164c2cd8007001d00561728007800e0aac1384007802a001c22882cb00da03cc0a185410002211c0a985e3096602741fc85410002)) (q (ReplayFast.packedGroup 3 0x9c443580d3000a0cb44224007800e0002005c00102ce0d3416390450cae200c43590e90a1a04d2004c0090006077417384d700aa052c21980e90fde1d9c7d7930f001605b40138aae8017000c17381dd09ae0154004814b165e1fbc3b487671f5e4c3c00582af014210cc074800d0472058c000800f114a2b0c5568a5712ea0aec91182c907fe1bbc0c189ec801f002400182e703ba135c02a814b165e1fbc3b487671f5e4c3c00582af014210cc074800d047205c47d984bf058a0004007801300222abc5558969155a014c4ef82c905760bfc87690390452421a008c00d00ca004436f826880230b2c32b82648017) (q (ReplayFast.packedGroup 2 0x1c6405782b905f63ebc02689d123a629b2002c00900ca001c53b800b14e600349118a7513a2001484182f1025e29b402a8bab114a1c9a003c00303ba12fc161800900ca0bd4003812f14da47348b78bb90e4e29cc02a871b011e2cbc53a88a51329002e032811305d20ad40378240800b0004163834d0016) (ReplayFast.packedGroup 0 0x240018065000207740038a77000a26543ba8b2f14ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30132 : (runProg 6 (evenMask 217) (s30132,get4 s30132 0) p30132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h56 h64 h72 h76 h79 h80 h88 h92 h103 h104 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30132 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1144 u88 88),Z5599,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6512 u28 28) u92 92),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2946,(R Z7282 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z161 12),Z4463,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1406,(R (R Z5779 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2274,Z6658,Z2274,Z2274⟩,⟨Z3089,Z7534,Z3089,Z3089⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4696 u56 56) u120 120),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1594 93),Z6034,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),(R Z6847 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,(R Z7669 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z936,Z5430,Z936,Z936⟩,⟨Z1837,Z6278,Z1837,Z1837⟩,⟨Z2648,Z7054,Z2648,Z2648⟩,⟨Z3644,(R Z7781 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4306,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1198 u88 88),Z5644,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2179 106),Z6546,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z2988 106),(R (R (R Z7345 u28 28) u92 92) u104 104),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z247,Z4530,Z247,Z247⟩,⟨(R u93 Z1485 93),(R (R Z5813 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6738,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3182 u64 64),(R (R (R Z7580 u28 28) u92 92) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4726,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6076,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6883 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3456,(R (R (R Z7706 u28 28) u92 92) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z988,Z5476,Z988,Z988⟩,⟨(R Z1869 u104 104),Z6382,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2677 u120 120),(R (R (R Z7120 u28 28) u92 92) u104 104),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3729,(R Z7836 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4358,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1292 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,Z6580,Z2212,Z2212⟩,⟨Z3029,(R Z7394 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4576 u56 56) u120 120),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1501 29),(R (R Z5870 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6795 u28 28) u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3258,(R Z7608 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z5338,(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨Z1765,(R (R Z6128 u28 28) u92 92),Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z6953,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,(R (R (R Z7722 u28 28) u64 64) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5517 u56 56) u120 120),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1949,Z6428,Z1949,Z1949⟩,⟨Z2751,(R Z7162 u64 64),Z2751,Z2751⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4418,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1357 u92 92),Z5711,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2241,(R Z6618 u104 104),Z2241,Z2241⟩,⟨Z3049,(R (R Z7511 u64 64) u88 88),Z3049,Z3049⟩⟩,⟨⟨(R u65 Z441 65),Z4614,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1553,(R Z5998 u104 104),Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R Z6823 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3314 u120 120),(R (R Z7644 u88 88) u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z907,(R (R Z5386 u56 56) u120 120),Z907,Z907⟩,⟨Z1821,(R (R Z6192 u28 28) u92 92),Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z6995,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3595,(R (R Z7747 u64 64) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z1096,Z5574,Z1096,Z1096⟩,⟨(R u103 Z2022 103),(R Z6470 u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2802,(R (R Z7239 u28 28) u92 92),Z2802,Z2802⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4258,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z5611,Z1148,Z1148⟩,⟨(R u109 Z2128 109),(R (R Z6520 u28 28) u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2970 u42 42),Z7310,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u72 Z179 72),Z4479,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1410 u92 92),(R (R Z5785 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u106 Z2282 106),(R Z6672 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3101 u92 92),Z7550,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z554,Z4706,Z554,Z554⟩,⟨(R (R Z1628 u28 28) u64 64),Z6048,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6855 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3375,(R (R Z7688 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z960,(R (R Z5439 u56 56) u120 120),Z960,Z960⟩,⟨Z1848,Z6350,Z1848,Z1848⟩,⟨Z2652,Z7085,Z2652,Z2652⟩,⟨Z3668,(R Z7797 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4316,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1206,(R (R Z5649 u56 56) u120 120),Z1206,Z1206⟩,⟨(R u106 Z2183 106),Z6556,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u106 Z2992 106),(R (R Z7351 u28 28) u92 92),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u14 Z267 14),Z4542,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1489 93),Z5856,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R (R Z6753 u28 28) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,(R (R Z7586 u28 28) u92 92),Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5316,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1734 u42 42),Z6084,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2523 49),(R Z6900 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,(R (R (R Z7710 u28 28) u92 92) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z993,Z5480,Z993,Z993⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6394,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2681,(R Z7129 u104 104),Z2681,Z2681⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4373,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,(R (R Z5694 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2223,Z6588,Z2223,Z2223⟩,⟨Z3034,(R (R Z7490 u28 28) u92 92),Z3034,Z3034⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4584,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1505 29),Z5958,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6807 u28 28) u92 92),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3291,Z7614,Z3291,Z3291⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5357,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,(R Z6138 u104 104),Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z6973 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3546,(R (R Z7730 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5529,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1967,Z6438,Z1967,Z1967⟩,⟨Z2769,(R Z7180 u104 104),Z2769,Z2769⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4434,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1375,(R (R Z5721 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u12 Z2249 12),(R (R Z6628 u64 64) u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3054,(R (R Z7515 u28 28) u92 92),Z3054,Z3054⟩⟩,⟨⟨Z459,Z4676,Z459,Z459⟩,⟨(R u29 Z1557 29),Z6006,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,(R (R (R Z6831 u28 28) u92 92) u104 104),Z2435,Z2435⟩,⟨Z3320,(R (R Z7652 u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z923,(R (R Z5404 u56 56) u120 120),Z923,Z923⟩,⟨Z1825,Z6210,Z1825,Z1825⟩,⟨(R u113 Z2603 113),Z7004,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3615,(R Z7753 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z1108,Z5580,Z1108,Z1108⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6480 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2829 103),(R (R Z7243 u28 28) u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4278,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1160,Z5620,Z1160,Z1160⟩,⟨(R u106 Z2170 106),(R (R (R Z6530 u28 28) u64 64) u92 92),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2978 106),(R Z7319 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4500 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1469 29),(R (R Z5803 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),Z6694,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7556 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4714 u56 56) u120 120),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u80 Z1648 80),(R Z6056 u88 88),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2510 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3388,(R (R Z7692 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z969,Z5453,Z969,Z969⟩,⟨Z1858,(R (R Z6360 u28 28) u92 92),Z1858,Z1858⟩,⟨Z2663,Z7091,Z2663,Z2663⟩,⟨Z3691,(R Z7806 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4332,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5666,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u106 Z2187 106),(R Z6566 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3006,(R Z7361 u64 64),Z3006,Z3006⟩⟩,⟨⟨(R u72 Z285 72),Z4550,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1493 93),Z5860,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6766,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,Z7590,Z3209,Z3209⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5322,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u106 Z1749 106),Z6092,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2527 49),(R Z6924 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3489,(R (R Z7714 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z1001,Z5501,Z1001,Z1001⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6408 u28 28) u92 92),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2708 113),(R Z7137 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4384,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1330 u28 28),(R (R Z5698 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2231,(R Z6600 u64 64),Z2231,Z2231⟩,⟨Z3041,Z7495,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4599,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1509 29),(R Z5982 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z6811,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3297,(R (R (R Z7634 u28 28) u88 88) u92 92),Z3297,Z3297⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5373,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1798 103),Z6148,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2575,(R (R Z6982 u28 28) u92 92),Z2575,Z2575⟩,⟨Z3564,Z7735,Z3564,Z3564⟩⟩,⟨⟨Z1065,(R (R Z5538 u56 56) u120 120),Z1065,Z1065⟩,⟨(R Z1972 u104 104),(R Z6454 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2779,Z7206,Z2779,Z2779⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4447,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1382 u28 28),(R (R Z5743 u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u12 Z2260 12),Z6640,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7520 u28 28) u92 92),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z4683,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6014,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6835 u28 28) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3328,(R (R Z7659 u64 64) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z927,Z5410,Z927,Z927⟩,⟨Z1829,(R (R Z6250 u28 28) u92 92),Z1829,Z1829⟩,⟨(R u113 Z2613 113),(R Z7011 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3620,(R Z7762 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z1119,Z5584,Z1119,Z1119⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z6496 u28 28) u92 92),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2833 103),Z7251,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4296,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,(R (R Z5639 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u106 Z2175 106),(R Z6538 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z2984 106),(R (R (R Z7332 u28 28) u88 88) u92 92),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u65 Z226 65),Z4510,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1476 29),(R (R Z5807 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),(R (R Z6720 u28 28) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7572 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4719 u56 56) u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6064,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6868 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3451,(R (R Z7699 u28 28) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z983,Z5464,Z983,Z983⟩,⟨(R Z1865 u104 104),Z6368,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2670,(R Z7106 u64 64),Z2670,Z2670⟩,⟨Z3716,(R (R Z7817 u64 64) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4352,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1278,Z5670,Z1278,Z1278⟩,⟨Z2198,(R Z6572 u104 104),Z2198,Z2198⟩,⟨Z3018,(R (R Z7376 u64 64) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z298 u78 78),Z4565,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1497 93),(R (R Z5864 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),(R Z6771 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3235 u64 64),Z7598,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z5326,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u106 Z1755 106),Z6114,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2531 49),(R (R Z6948 u28 28) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3498,(R (R Z7718 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z1018,Z5507,Z1018,Z1018⟩,⟨Z1936,(R Z6418 u104 104),Z1936,Z1936⟩,⟨(R u113 Z2720 113),(R Z7149 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4406 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1353,(R (R Z5704 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2237,(R Z6608 u104 104),Z2237,Z2237⟩,⟨Z3045,(R Z7503 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z406,(R (R Z4607 u56 56) u120 120),Z406,Z406⟩,⟨(R u93 Z1530 93),Z5990,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6819 u88 88),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3306,(R (R (R Z7638 u28 28) u88 88) u92 92),Z3306,Z3306⟩⟩,⟨⟨Z897,Z5379,Z897,Z897⟩,⟨Z1815,Z6178,Z1815,Z1815⟩,⟨(R u49 Z2579 49),(R (R (R Z6991 u28 28) u64 64) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3575,(R Z7742 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u93 Z1082 93),Z5548,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2015 103),(R (R Z6462 u88 88) u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2783 u120 120),(R Z7231 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R (R Z4454 u56 56) u120 120),Z141,Z141⟩,⟨Z1402,(R (R Z5757 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u106 Z2269 106),Z6648,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3080,Z7525,Z3080,Z3080⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4691,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1581 93),Z6024,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2474 80),(R Z6840 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3339,(R (R Z7663 u88 88) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z931,Z5417,Z931,Z931⟩,⟨Z1833,Z6258,Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z7016,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3637,(R (R Z7775 u64 64) u104 104),Z3637,Z3637⟩⟩,⟨⟨Z1139,Z5589,Z1139,Z1139⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R (R Z6504 u28 28) u92 92) u104 104),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u113 Z2927 113),(R Z7265 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3927,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1145 u88 88),Z5602,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6514 u28 28) u92 92),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2947,Z7307,Z2947,Z2947⟩⟩,⟨⟨(R Z164 u8 8),Z4466,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1407 u92 92),Z5782,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2276,Z6660,Z2276,Z2276⟩,⟨Z3092,(R Z7538 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u12 Z522 12),Z4698,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1604 u79 79),Z6036,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2491 49),(R Z6848 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3357,(R (R Z7677 u64 64) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z941,Z5433,Z941,Z941⟩,⟨Z1838,Z6288,Z1838,Z1838⟩,⟨(R Z2649 u56 56),Z7082,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3645,(R Z7786 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z4310,Z35,Z35⟩,⟨(R Z1199 u88 88),Z5645,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2180 106),Z6548,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z2989 106),(R (R Z7346 u28 28) u92 92),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u14 Z255 14),Z4531,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1486 93),Z5816,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6741,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3183,(R (R Z7581 u28 28) u92 92),Z3183,Z3183⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4727,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6078,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6887,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3458,(R (R (R Z7707 u28 28) u92 92) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z989,(R (R Z5477 u56 56) u120 120),Z989,Z989⟩,⟨(R Z1870 u104 104),Z6384,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2678,(R (R Z7121 u28 28) u92 92),Z2678,Z2678⟩,⟨Z3733,Z7849,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4362,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),Z5677,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2214,Z6582,Z2214,Z2214⟩,⟨Z3030,(R Z7396 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4580,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1502 29),(R (R Z5871 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6799,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3260,(R Z7609 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z830,Z5340,Z830,Z830⟩,⟨(R Z1786 u39 39),Z6130,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2552 113),(R Z6958 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3521,(R (R Z7724 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5520,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1956,Z6430,Z1956,Z1956⟩,⟨Z2754,(R Z7169 u64 64),Z2754,Z2754⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4422,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1358,(R (R Z5713 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2242,(R Z6620 u104 104),Z2242,Z2242⟩,⟨Z3050,(R (R Z7512 u28 28) u92 92),Z3050,Z3050⟩⟩,⟨⟨(R u65 Z446 65),Z4615,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1554 29),(R Z6000 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6826 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3316 u120 120),(R Z7645 u88 88),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z920,Z5387,Z920,Z920⟩,⟨Z1822,Z6194,Z1822,Z1822⟩,⟨(R u49 Z2590 49),(R Z7000 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3596,Z7748,Z3596,Z3596⟩⟩,⟨⟨Z1105,Z5575,Z1105,Z1105⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6472 u88 88),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R Z7240 u28 28) u92 92) u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4260,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,(R (R Z5613 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u106 Z2164 106),(R (R Z6522 u28 28) u92 92),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2973,Z7311,Z2973,Z2973⟩⟩,⟨⟨(R u72 Z180 72),Z4492,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1411 u92 92),Z5786,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2285,Z6674,Z2285,Z2285⟩,⟨(R Z3102 u92 92),Z7552,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z558,(R (R Z4710 u56 56) u120 120),Z558,Z558⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6050,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6856 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,(R (R (R Z7689 u28 28) u92 92) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z962,Z5441,Z962,Z962⟩,⟨Z1852,(R Z6354 u88 88),Z1852,Z1852⟩,⟨(R Z2653 u56 56),Z7086,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3675,(R Z7798 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4317,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1212,Z5652,Z1212,Z1212⟩,⟨(R u106 Z2184 106),Z6558,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2994,(R (R (R Z7352 u28 28) u64 64) u92 92),Z2994,Z2994⟩⟩,⟨⟨(R Z270 u8 8),Z4543,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1490 93),(R (R Z5857 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6755,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,(R (R (R Z7587 u28 28) u64 64) u92 92),Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5317,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1735,Z6086,Z1735,Z1735⟩,⟨(R u49 Z2524 49),(R Z6905 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R (R (R (R Z7711 u28 28) u64 64) u92 92) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z995,(R (R Z5495 u56 56) u120 120),Z995,Z995⟩,⟨(R u109 Z1905 109),(R Z6402 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z7130,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4374,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,Z5695,Z1327,Z1327⟩,⟨Z2224,Z6590,Z2224,Z2224⟩,⟨Z3035,Z7491,Z3035,Z3035⟩⟩,⟨⟨(R u103 Z342 103),Z4586,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5974,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6808,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3293,(R Z7629 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5360,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1791 u39 39),(R Z6140 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2556 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3547,(R (R (R Z7731 u28 28) u64 64) u92 92),Z3547,Z3547⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5530,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1968,Z6442,Z1968,Z1968⟩,⟨Z2770,Z7181,Z2770,Z2770⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4435,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1376,Z5724,Z1376,Z1376⟩,⟨Z2250,Z6630,Z2250,Z2250⟩,⟨Z3055,(R (R Z7516 u28 28) u92 92),Z3055,Z3055⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z4678 u56 56) u120 120),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1564 29),Z6008,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u16 16),(R (R Z6832 u28 28) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3321,(R Z7653 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z924,Z5405,Z924,Z924⟩,⟨Z1826,Z6218,Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R Z7008 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3616,Z7755,Z3616,Z3616⟩⟩,⟨⟨Z1111,(R (R Z5581 u56 56) u120 120),Z1111,Z1111⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6484 u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2830 103),(R (R (R Z7247 u28 28) u64 64) u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4280,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1164,(R (R Z5621 u56 56) u120 120),Z1164,Z1164⟩,⟨(R u106 Z2171 106),(R (R (R Z6532 u28 28) u64 64) u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2979,(R (R Z7321 u28 28) u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z201 1),Z4502,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1472 29),Z5804,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2304 45),Z6696,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7567 u28 28) u88 88) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4715 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z6058 u28 28) u92 92),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2511 113),Z6863,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3432,(R (R (R Z7696 u28 28) u64 64) u92 92),Z3432,Z3432⟩⟩,⟨⟨Z971,Z5455,Z971,Z971⟩,⟨Z1859,Z6362,Z1859,Z1859⟩,⟨Z2664,Z7093,Z2664,Z2664⟩,⟨Z3696,(R (R Z7807 u64 64) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4334,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5667,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u106 Z2188 106),(R Z6567 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3009,(R Z7369 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u72 Z286 72),Z4551,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1494 93),Z5861,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),(R Z6767 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,Z7591,Z3211,Z3211⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5323 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1751,Z6094,Z1751,Z1751⟩,⟨(R u49 Z2528 49),(R Z6931 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3491,(R (R Z7715 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z1002,(R (R Z5503 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u109 Z1917 109),Z6410,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),(R Z7144 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4386,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1333 u28 28),Z5701,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2233,(R Z6602 u104 104),Z2233,Z2233⟩,⟨Z3042,Z7498,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4600,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5984 u88 88),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2385 45),Z6815,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3300,(R (R (R (R Z7635 u28 28) u88 88) u92 92) u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5376,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,Z6154,Z1799,Z1799⟩,⟨(R u49 Z2576 49),(R (R (R Z6984 u28 28) u92 92) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3566,Z7736,Z3566,Z3566⟩⟩,⟨⟨(R u93 Z1070 93),Z5541,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1974 u104 104),(R Z6456 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2780,Z7209,Z2780,Z2780⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4448,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1383 u28 28),(R (R Z5747 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u12 Z2261 12),Z6642,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R Z7521 u28 28) u64 64) u92 92),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z505 106),Z4686,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1568 29),Z6016,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6837 u28 28) u92 92),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3331,(R (R Z7660 u88 88) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z928,(R (R Z5412 u56 56) u120 120),Z928,Z928⟩,⟨Z1830,(R (R Z6251 u28 28) u92 92),Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z7013 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3632,(R Z7769 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z1120,Z5585,Z1120,Z1120⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R Z6498 u28 28) u92 92),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R Z2835 u120 120),(R Z7257 u104 104),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4298 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1195 u88 88),Z5641,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2176 106),(R Z6540 u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2985,(R Z7336 u88 88),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z227 65),Z4511,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1477 29),Z5810,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R Z6723 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,(R Z7575 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4720 u56 56) u120 120),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6066,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6872,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,(R (R Z7701 u28 28) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z984,(R (R Z5469 u56 56) u120 120),Z984,Z984⟩,⟨(R Z1866 u104 104),Z6374,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2674,(R (R Z7110 u88 88) u104 104),Z2674,Z2674⟩,⟨Z3718,Z7818,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4353 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1281 93),Z5671,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z6574,Z2209,Z2209⟩,⟨Z3023,Z7377,Z3023,Z3023⟩⟩,⟨⟨Z300,Z4567,Z300,Z300⟩,⟨(R u93 Z1498 93),(R (R Z5865 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6773,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3237,(R Z7604 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z5328,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u106 Z1756 106),Z6118,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2532 49),Z6949,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3500,(R (R Z7719 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z1019,Z5508,Z1019,Z1019⟩,⟨Z1937,(R Z6420 u104 104),Z1937,Z1937⟩,⟨Z2731,(R (R Z7151 u64 64) u104 104),Z2731,Z2731⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4408 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1354 u92 92),Z5706,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2238,(R Z6610 u104 104),Z2238,Z2238⟩,⟨Z3046,(R Z7505 u88 88),Z3046,Z3046⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4608 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),Z5992,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6820 u88 88),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3309,(R (R (R Z7641 u28 28) u88 88) u92 92),Z3309,Z3309⟩⟩,⟨⟨Z904,Z5381,Z904,Z904⟩,⟨Z1818,Z6182,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z6992,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3589,(R Z7743 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1083 93),Z5550,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2016 103),(R (R Z6464 u88 88) u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2784 u120 120),(R Z7233 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3843⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4455 u56 56) u120 120),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1403,(R (R Z5775 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u106 Z2270 106),(R Z6651 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3083,Z7529,Z3083,Z3083⟩⟩,⟨⟨(R u12 Z516 12),Z4692,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1583 93),(R Z6026 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2477 80),Z6841,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3341,(R (R Z7664 u88 88) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z932,Z5419,Z932,Z932⟩,⟨Z1834,(R Z6262 u104 104),Z1834,Z1834⟩,⟨Z2628,Z7017,Z2628,Z2628⟩,⟨Z3639,Z7776,Z3639,Z3639⟩⟩,⟨⟨Z1140,Z5592,Z1140,Z1140⟩,⟨Z2083,(R (R Z6506 u28 28) u92 92),Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R Z7266 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4254,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,(R (R Z5604 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u109 Z2121 109),(R (R Z6516 u28 28) u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2959,(R Z7308 u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z173 72),Z4467,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1408 u92 92),(R (R Z5783 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u106 Z2279 106),Z6664,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3095,Z7546,Z3095,Z3095⟩⟩,⟨⟨Z528,Z4700,Z528,Z528⟩,⟨Z1606,Z6038,Z1606,Z1606⟩,⟨(R u49 Z2498 49),Z6849,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3359,(R (R Z7684 u64 64) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z957,Z5434,Z957,Z957⟩,⟨Z1846,(R Z6290 u64 64),Z1846,Z1846⟩,⟨(R Z2650 u56 56),(R Z7083 u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3649,(R Z7790 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4312,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1202,Z5646,Z1202,Z1202⟩,⟨(R u106 Z2181 106),Z6550,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2990,(R (R Z7347 u28 28) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4538 u56 56) u120 120),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1487 93),(R (R Z5853 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6751,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,(R (R Z7582 u28 28) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4730,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R Z6893 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,(R (R (R Z7708 u28 28) u92 92) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z990,Z5478,Z990,Z990⟩,⟨Z1871,Z6386,Z1871,Z1871⟩,⟨(R Z2679 u120 120),(R (R (R Z7127 u28 28) u64 64) u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4366,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1299 93),Z5679,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2217,Z6584,Z2217,Z2217⟩,⟨Z3031,(R Z7397 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u72 Z332 72),Z4582,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5872,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2357 109),Z6803,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3261,(R Z7610 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5350,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1787 u39 39),Z6132,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2553 113),(R Z6959 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3531,(R (R Z7725 u28 28) u92 92),Z3531,Z3531⟩⟩,⟨⟨(R Z1038 u88 88),Z5522,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1957,Z6434,Z1957,Z1957⟩,⟨(R Z2757 u56 56),(R Z7176 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4426,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1359 u92 92),Z5716,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2247,(R Z6624 u104 104),Z2247,Z2247⟩,⟨Z3051,(R (R Z7513 u28 28) u92 92),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z447 65),Z4618,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1555 29),Z6002,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R (R Z6829 u28 28) u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3317,(R Z7646 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z921,Z5388,Z921,Z921⟩,⟨Z1823,Z6198,Z1823,Z1823⟩,⟨(R u49 Z2591 49),(R Z7001 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3613,Z7749,Z3613,Z3613⟩⟩,⟨⟨Z1106,Z5576,Z1106,Z1106⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6474 u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2827 103),(R (R Z7241 u28 28) u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4262,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,Z5614,Z1155,Z1155⟩,⟨(R u106 Z2165 106),(R (R Z6524 u28 28) u92 92),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z2975 106),Z7314,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u72 Z186 72),Z4494,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1412,Z5787,Z1412,Z1412⟩,⟨(R Z2293 u76 76),Z6676,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3104 u92 92),Z7553,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4711 u56 56) u120 120),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6052,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6857 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3384,(R (R Z7690 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z967,Z5442,Z967,Z967⟩,⟨Z1853,(R Z6356 u88 88),Z1853,Z1853⟩,⟨(R Z2654 u56 56),Z7089,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3689,(R Z7799 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4318,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1222 u8 8),Z5653,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u106 Z2185 106),Z6562,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2999,(R Z7354 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z276 72),Z4546,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1491 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R Z6756 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3207,Z7588,Z3207,Z3207⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5318,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1736 u42 42),Z6088,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2525 49),Z6918,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,(R (R Z7712 u28 28) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z996,(R (R Z5499 u56 56) u120 120),Z996,Z996⟩,⟨(R u109 Z1906 109),(R Z6404 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2693 49),Z7131,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3758⟩⟩,⟨⟨⟨Z87,Z4376,Z87,Z87⟩,⟨(R Z1328 u28 28),Z5696,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2225,Z6594,Z2225,Z2225⟩,⟨Z3037,Z7492,Z3037,Z3037⟩⟩,⟨⟨(R u103 Z345 103),Z4587,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1507 29),Z5978,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z6809,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3294,Z7630,Z3294,Z3294⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5362,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1796 103),Z6142,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2557 113),(R Z6975 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3561,(R Z7733 u104 104),Z3561,Z3561⟩⟩,⟨⟨Z1042,Z5531,Z1042,Z1042⟩,⟨Z1969,(R (R (R Z6450 u28 28) u88 88) u92 92),Z1969,Z1969⟩,⟨Z2777,(R Z7203 u88 88),Z2777,Z2777⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4436,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1380,(R (R Z5739 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u12 Z2251 12),Z6632,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3060,(R (R Z7517 u28 28) u92 92),Z3060,Z3060⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R Z4679 u56 56) u120 120),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6010,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6833 u28 28) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3325,(R Z7654 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z925,Z5407,Z925,Z925⟩,⟨Z1827,Z6224,Z1827,Z1827⟩,⟨(R u113 Z2605 113),(R Z7009 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3618,Z7757,Z3618,Z3618⟩⟩,⟨⟨Z1114,(R (R Z5582 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u103 Z2029 103),(R Z6488 u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2831,Z7248,Z2831,Z2831⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4292,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,Z5624,Z1167,Z1167⟩,⟨(R u106 Z2172 106),Z6534,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2982 106),Z7323,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u1 Z206 1),Z4506,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1473 29),Z5805,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6712 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7570 u88 88) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4716 u56 56) u120 120),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6060 u28 28) u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6864,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3433,(R (R (R Z7697 u28 28) u92 92) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z979,(R (R Z5460 u56 56) u120 120),Z979,Z979⟩,⟨Z1860,Z6364,Z1860,Z1860⟩,⟨Z2668,(R Z7099 u104 104),Z2668,Z2668⟩,⟨Z3701,(R (R Z7811 u64 64) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4336,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,(R (R Z5668 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2189,(R Z6568 u64 64),Z2189,Z2189⟩,⟨Z3011,(R Z7370 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u72 Z289 72),Z4555,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1495 93),Z5862,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,(R (R Z6768 u28 28) u92 92),Z2329,Z2329⟩,⟨(R Z3232 u64 64),(R Z7596 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5324,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u106 Z1752 106),Z6096,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2529 49),Z6946,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3495,(R (R Z7716 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z1005,(R (R Z5504 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1924,Z6412,Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R Z7145 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4388,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,(R (R Z5702 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2235,(R Z6604 u104 104),Z2235,Z2235⟩,⟨Z3043,(R (R (R Z7501 u28 28) u88 88) u92 92),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4604,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5986 u28 28) u92 92),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6817 u64 64),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3302,(R (R (R Z7636 u28 28) u88 88) u92 92),Z3302,Z3302⟩⟩,⟨⟨Z883,Z5377,Z883,Z883⟩,⟨(R u103 Z1808 103),Z6156,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2577 49),(R (R Z6985 u28 28) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3572,(R Z7740 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u93 Z1076 93),Z5545,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,(R Z6458 u88 88),Z1975,Z1975⟩,⟨(R Z2781 u120 120),(R (R Z7216 u28 28) u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4450,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1400,(R (R Z5748 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u12 Z2262 12),Z6644,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7522,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4687,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6018,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u80 Z2468 80),(R (R (R Z6838 u28 28) u64 64) u92 92),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3333,(R (R Z7661 u88 88) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z929,(R (R Z5413 u56 56) u120 120),Z929,Z929⟩,⟨Z1831,(R (R Z6252 u28 28) u92 92),Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R Z7014 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3633,(R Z7770 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z1128,Z5586,Z1128,Z1128⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R Z6500 u28 28) u92 92),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u49 Z2895 49),Z7259,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4300 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1196 u88 88),Z5642,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2177 106),Z6542,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u106 Z2986 106),(R (R Z7342 u64 64) u88 88),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4516,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5811 u56 56) u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2316 109),Z6724,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3175,(R (R Z7577 u64 64) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u12 Z580 12),Z4722,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6070 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6873 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3454,(R (R (R Z7704 u28 28) u64 64) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z985,Z5470,Z985,Z985⟩,⟨(R Z1867 u104 104),Z6378,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2675 u120 120),(R Z7111 u88 88),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3719,Z7819,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4354 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1286 93),Z5674,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2210,Z6576,Z2210,Z2210⟩,⟨Z3026,(R Z7382 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u15 Z314 15),Z4568,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1499 93),Z5867,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),(R Z6778 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3242,(R Z7605 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z5330,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u106 Z1758 106),Z6120,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2549 113),Z6950,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3501,(R (R Z7720 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z1025,Z5509,Z1025,Z1025⟩,⟨Z1940,Z6422,Z1940,Z1940⟩,⟨Z2734,Z7152,Z2734,Z2734⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4410,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1355 u92 92),Z5707,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2239,(R Z6614 u104 104),Z2239,Z2239⟩,⟨Z3047,(R Z7506 u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z434 65),Z4611,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1533 93),Z5994,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),(R (R Z6821 u88 88) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3311 u120 120),(R (R (R (R Z7642 u28 28) u64 64) u88 88) u92 92),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z905,Z5384,Z905,Z905⟩,⟨Z1819,(R Z6188 u88 88),Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R Z6993 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3591,(R Z7745 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z1091,(R (R Z5555 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u103 Z2019 103),(R Z6466 u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2786 u120 120),(R Z7235 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4458,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1404,Z5776,Z1404,Z1404⟩,⟨(R u106 Z2271 106),Z6654,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3084,Z7532,Z3084,Z3084⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4694 u56 56) u120 120),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1590 93),(R Z6028 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2480 80),Z6842,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3351,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z933,Z5428,Z933,Z933⟩,⟨Z1835,Z6266,Z1835,Z1835⟩,⟨Z2642,(R Z7026 u64 64),Z2642,Z2642⟩,⟨Z3641,Z7777,Z3641,Z3641⟩⟩,⟨⟨(R Z1142 u88 88),Z5593,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2107 u42 42),(R (R Z6508 u28 28) u92 92),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2939 113),(R (R Z7271 u64 64) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4256,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),Z5608,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z6518 u28 28) u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,(R (R Z7309 u28 28) u92 92),Z2964,Z2964⟩⟩,⟨⟨(R u72 Z174 72),Z4470,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1409 u92 92),(R (R Z5784 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u106 Z2280 106),Z6668,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3099,Z7547,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z531 15),Z4702,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6046,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2505 49),Z6850,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3373,(R Z7685 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z959,Z5438,Z959,Z959⟩,⟨Z1847,(R Z6292 u64 64),Z1847,Z1847⟩,⟨(R Z2651 u56 56),(R (R Z7084 u28 28) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3651,(R Z7796 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4314,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1203,(R (R Z5648 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u106 Z2182 106),Z6554,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2991 106),(R (R Z7348 u28 28) u92 92),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4539 u56 56) u120 120),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1488 93),Z5854,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),(R Z6752 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3199,(R (R Z7584 u28 28) u92 92),Z3199,Z3199⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5313,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1733 u42 42),Z6082,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2522,Z6894,Z2522,Z2522⟩,⟨Z3462,(R (R (R Z7709 u28 28) u92 92) u104 104),Z3462,Z3462⟩⟩,⟨⟨Z992,Z5479,Z992,Z992⟩,⟨(R Z1894 u39 39),Z6390,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2680 u120 120),Z7128,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4370,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1304,Z5693,Z1304,Z1304⟩,⟨Z2220,Z6586,Z2220,Z2220⟩,⟨Z3032,(R Z7489 u88 88),Z3032,Z3032⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4583,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1504 29),Z5954,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),(R Z6806 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3263,(R (R Z7611 u64 64) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5353,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u39 39),Z6134,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2554 113),(R (R (R Z6971 u28 28) u88 88) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3545,(R (R (R Z7726 u28 28) u64 64) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z5528 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1960,Z6436,Z1960,Z1960⟩,⟨Z2768,(R (R Z7177 u28 28) u92 92),Z2768,Z2768⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4430,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,Z5719,Z1360,Z1360⟩,⟨Z2248,(R (R Z6626 u64 64) u104 104),Z2248,Z2248⟩,⟨Z3052,(R (R (R Z7514 u28 28) u92 92) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z455,Z4620,Z455,Z455⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6004,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6830 u28 28) u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3319,(R (R Z7651 u64 64) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z922,Z5389,Z922,Z922⟩,⟨Z1824,(R Z6202 u104 104),Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z7002,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3614,Z7750,Z3614,Z3614⟩⟩,⟨⟨Z1107,(R (R Z5577 u56 56) u120 120),Z1107,Z1107⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6476 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2828,(R (R Z7242 u28 28) u92 92),Z2828,Z2828⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4266,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,Z5619,Z1158,Z1158⟩,⟨(R u106 Z2166 106),(R (R Z6528 u28 28) u92 92),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2976,Z7316,Z2976,Z2976⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4498 u56 56) u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1468 29),Z5788,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z6680,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7555,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4712 u56 56) u120 120),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u80 Z1642 80),(R Z6054 u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2509 113),(R Z6861 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3385,(R (R Z7691 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z968,(R (R Z5450 u56 56) u120 120),Z968,Z968⟩,⟨Z1854,(R (R Z6358 u28 28) u92 92),Z1854,Z1854⟩,⟨Z2662,Z7090,Z2662,Z2662⟩,⟨Z3690,(R (R Z7802 u64 64) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5657,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u106 Z2186 106),Z6564,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3005,Z7356,Z3005,Z3005⟩⟩,⟨⟨(R u72 Z277 72),Z4547,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1492 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6758,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3208,(R Z7589 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5321,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R Z1737 u42 42),Z6090,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2526 49),(R (R Z6921 u28 28) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,(R (R Z7713 u28 28) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z999,Z5500,Z999,Z999⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6406 u28 28) u92 92),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2694 49),(R Z7136 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3759⟩⟩,⟨⟨⟨Z88,Z4382,Z88,Z88⟩,⟨(R Z1329 u28 28),Z5697,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2230,(R Z6598 u64 64),Z2230,Z2230⟩,⟨Z3038,Z7494,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z380 72),Z4588,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5980,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2382,(R Z6810 u104 104),Z2382,Z2382⟩,⟨Z3296,(R (R (R Z7633 u28 28) u88 88) u92 92),Z3296,Z3296⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5369 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1797 103),Z6146,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2558 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3563,Z7734,Z3563,Z3563⟩⟩,⟨⟨(R u29 Z1044 29),Z5536,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1971 u104 104),(R (R (R Z6452 u28 28) u88 88) u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2778,(R (R Z7204 u28 28) u92 92),Z2778,Z2778⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4446,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1381 u28 28),Z5742,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u12 Z2252 12),Z6638,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3066,(R (R Z7518 u28 28) u92 92),Z3066,Z3066⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z4680 u56 56) u120 120),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1566 29),Z6012,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6834 u28 28) u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3327,(R Z7655 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z926,(R (R Z5408 u56 56) u120 120),Z926,Z926⟩,⟨Z1828,Z6242,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R Z7010 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3619,(R Z7758 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z1116,(R (R Z5583 u56 56) u120 120),Z1116,Z1116⟩,⟨Z2041,(R (R Z6494 u28 28) u92 92),Z2041,Z2041⟩,⟨(R u103 Z2832 103),(R Z7249 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4294,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1187,Z5638,Z1187,Z1187⟩,⟨(R u106 Z2174 106),Z6536,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2983,(R Z7331 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z221 65),Z4507,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1474 29),Z5806,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),(R Z6719 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7571 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4718 u56 56) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6062,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6865,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3434,(R (R Z7698 u28 28) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z980,Z5463,Z980,Z980⟩,⟨Z1864,Z6366,Z1864,Z1864⟩,⟨Z2669,Z7100,Z2669,Z2669⟩,⟨Z3706,(R (R Z7814 u64 64) u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4350,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1255 29),Z5669,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,(R Z6570 u104 104),Z2197,Z2197⟩,⟨Z3016,(R Z7371 u104 104),Z3016,Z3016⟩⟩,⟨⟨Z292,Z4556,Z292,Z292⟩,⟨(R u93 Z1496 93),(R (R Z5863 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z6770,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3234 u64 64),(R Z7597 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z5325,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u106 Z1753 106),Z6106,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2530 49),(R Z6947 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3496,(R (R (R Z7717 u28 28) u64 64) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z1008,(R (R Z5505 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1934,Z6414,Z1934,Z1934⟩,⟨(R u113 Z2719 113),(R Z7148 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4402,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1342,(R (R Z5703 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2236,(R Z6606 u104 104),Z2236,Z2236⟩,⟨Z3044,(R Z7502 u88 88),Z3044,Z3044⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4606 u56 56) u120 120),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1528 93),(R (R Z5988 u28 28) u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),(R (R (R Z6818 u28 28) u88 88) u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3303,(R (R (R Z7637 u28 28) u88 88) u92 92),Z3303,Z3303⟩⟩,⟨⟨Z894,(R (R Z5378 u56 56) u120 120),Z894,Z894⟩,⟨(R u103 Z1809 103),Z6162,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),(R (R Z6987 u28 28) u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3574,(R Z7741 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1976 u104 104),(R Z6460 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2782 u120 120),(R (R (R Z7227 u28 28) u88 88) u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4452,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1401,(R (R Z5749 u56 56) u120 120),Z1401,Z1401⟩,⟨(R Z2263 u42 42),Z6646,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3079,Z7524,Z3079,Z3079⟩⟩,⟨⟨Z512,Z4690,Z512,Z512⟩,⟨(R u93 Z1580 93),Z6020,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2471 80),Z6839,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3337,(R (R Z7662 u88 88) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z930,Z5416,Z930,Z930⟩,⟨Z1832,Z6254,Z1832,Z1832⟩,⟨(R u113 Z2616 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,(R Z7771 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z1138,Z5587,Z1138,Z1138⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z6502 u28 28) u92 92) u104 104),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2921 113),(R Z7264 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4302,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1197 u88 88),(R (R Z5643 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2178 106),Z6544,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2987,(R (R Z7344 u28 28) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z244,Z4519,Z244,Z244⟩,⟨(R u93 Z1484 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),(R (R Z6737 u28 28) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3181 u64 64),(R (R Z7579 u28 28) u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4723,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6074,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6877 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3455,(R (R (R Z7705 u28 28) u92 92) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z986,Z5475,Z986,Z986⟩,⟨Z1868,Z6380,Z1868,Z1868⟩,⟨(R Z2676 u120 120),(R (R Z7117 u64 64) u88 88),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3722,(R Z7822 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4356 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),Z5675,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2211,Z6578,Z2211,Z2211⟩,⟨Z3028,(R Z7387 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4575 u56 56) u120 120),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1500,(R (R Z5869 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6794 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3244,(R Z7606 u104 104),Z3244,Z3244⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5336 u56 56) u120 120),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1761,(R Z6124 u88 88),Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z6952,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,(R (R Z7721 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z1031,Z5512,Z1031,Z1031⟩,⟨Z1943,Z6426,Z1943,Z1943⟩,⟨Z2742,Z7154,Z2742,Z2742⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4414,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1356 u92 92),Z5708,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2240,(R Z6616 u104 104),Z2240,Z2240⟩,⟨Z3048,(R Z7509 u88 88),Z3048,Z3048⟩⟩,⟨⟨(R u65 Z440 65),Z4612,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1535 93),Z5996,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6822 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3312 u120 120),(R Z7643 u88 88),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z906,Z5385,Z906,Z906⟩,⟨Z1820,(R (R Z6190 u28 28) u92 92),Z1820,Z1820⟩,⟨(R u49 Z2588 49),Z6994,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3593,(R Z7746 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z1095,(R (R Z5573 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u103 Z2021 103),(R Z6468 u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2787,(R (R Z7238 u28 28) u92 92),Z2787,Z2787⟩,Z3855⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4462,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1405,Z5778,Z1405,Z1405⟩,⟨Z2273,Z6656,Z2273,Z2273⟩,⟨Z3086,Z7533,Z3086,Z3086⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4695 u56 56) u120 120),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1592 93),Z6030,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2482 u104 104),Z6846,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3352,(R Z7668 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z934,Z5429,Z934,Z934⟩,⟨Z1836,Z6272,Z1836,Z1836⟩,⟨Z2644,(R (R Z7042 u28 28) u92 92),Z2644,Z2644⟩,⟨Z3642,Z7778,Z3642,Z3642⟩⟩,⟨⟨(R Z1143 u88 88),Z5597,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6510 u28 28) u92 92),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2942,Z7272,Z2942,Z2942⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30132 ok30132)
