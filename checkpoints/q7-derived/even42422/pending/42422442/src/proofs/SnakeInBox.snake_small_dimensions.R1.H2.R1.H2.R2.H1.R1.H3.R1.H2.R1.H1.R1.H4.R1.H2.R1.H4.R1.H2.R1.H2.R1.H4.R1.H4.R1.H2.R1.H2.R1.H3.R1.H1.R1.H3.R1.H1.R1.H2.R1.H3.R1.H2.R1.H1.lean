import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s38110 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 90169349013516) (lf 77978150488493595035746308)) (node (lf 11068532865973856059404) (lf 1144026463994478659) (lf 1107994367903793222) (lf 11068532865973856059404)) (node (lf 125908377247941) (lf 7896026214343152943150) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 1130480481410842632) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960357789828) (lf 3375457) (lf 107761669537806) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 7896017197248293535772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114947140) (lf 8265060178308352278580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167116) (lf 828747553654112278) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108525670533) (lf 1144000075715338268) (lf 8781478923887937257494) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 1008906378532012072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120885333) (lf 7896107289032050409536) (lf 8120885333) (lf 8120885333)) (node (lf 139104664576213) (lf 16846225512) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 352291) (lf 1080962874132160564) (lf 891803991053746214) (lf 352291)) (node (lf 4094009373) (lf 7379508371979579588652) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 9298113888429124780108) (lf 778327) (lf 778327)) (node (lf 136905708437736) (lf 882802293115224072) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1089541) (lf 3408175) (lf 127552744914956) (lf 1089541)) (node (lf 6936768500368374268044) (lf 1080980466318344259) (lf 135255500439656) (lf 6936768500368374268044)) (node (lf 1035937878814244998) (lf 9371846805035894243374) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404873) (lf 1130531058946473992) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5167751181) (lf 3244399) (lf 82473304375316) (lf 5167751181)) (node (lf 134702591025331) (lf 7896125283639350624284) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843418185) (lf 9150548929844295155764) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 138000521805862) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838659591) (lf 136350381572136) (lf 9076897045045469675542) (lf 5838659591)) (node (lf 66524279119913) (lf 1117002666804314152) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449786155080) (lf 9371900858127027437632) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9150688575524852891828) (lf 6789032397843495747592) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 125906229436549) (lf 963870381587324982) (lf 107763951337540) (lf 125906229436549)) (node (lf 532543) (lf 7822284272944942678060) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 123159530176596) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675216444) (lf 891787498379329544) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 8781325797102559870990) (lf 11074183301)) (node (lf 105015240155303) (lf 1117024659922944112) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535120437257) (lf 9371909855430677545006) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 882790748511567884) (lf 15906726091) (lf 15906726091))) (node (node (lf 122891) (lf 3375485) (lf 101165002326036) (lf 122891)) (node (lf 9002857884217955877012) (lf 810742494416699432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 8265042165009354391606) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527921232) (lf 138005085290612) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 172041) (lf 1144008874291871788) (lf 8707691955289546227748) (lf 172041)) (node (lf 499763) (lf 16912449576) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 123158724870216) (lf 1728715) (lf 1728715)) (node (lf 140204444672231) (lf 78074452492296) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1035927981531652258) (lf 963875884313002048) (lf 16376004724) (lf 1035927981531652258)) (node (lf 1441187619047702584) (lf 9150503889449974857772) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 139654083887216) (lf 7315693637) (lf 7315693637)) (node (lf 1148555360443678910) (lf 6124958620587021942796) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 8560036925811680657422) (lf 11208302727)) (node (lf 106114751783085) (lf 1116978477548240924) (lf 106114751783085) (lf 106114751783085)) (node (lf 1044945627757707400) (lf 7822284277342989189172) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091627) (lf 10403037198) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 783715955829489692) (lf 8707601875600417259542) (lf 1204243)) (node (lf 105015777091751) (lf 819754091852234792) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667603) (lf 9371900852629469298742) (lf 7986667603) (lf 7986667603)) (node (lf 16577880243) (lf 13154345028) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832345229) (lf 1144009973803499566) (lf 9076897052742051069988) (lf 14832345229)) (node (lf 2056383) (lf 1144037459110920232) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 9371954905720602493000) (lf 8389369885) (lf 8389369885)) (node (lf 9150697582724241866934) (lf 7305586267904576503816) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10920940896786378424328) (lf 1117002666804314179) (lf 9003056044246666379320) (lf 10920940896786378424328)) (node (lf 1630403) (lf 9150548925446248644652) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 9372062998708729348180) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 6124994649384040972300) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 891809492638416908) (lf 1335429)) (node (lf 130304007577771) (lf 14362001475) (lf 9076870049835984470086) (lf 130304007577771)) (node (lf 8412670170696942895236) (lf 7379562416274619760686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 1130493675550572552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3514795) (lf 1062927584633421838) (lf 1006739467)) (node (lf 64324987412517) (lf 100066027552796) (lf 64324987412517) (lf 64324987412517)) (node (lf 100344827939107644646129676) (lf 123157382692916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298226494919463764140) (lf 10403102742) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954848892909928580) (lf 100059182333987) (lf 9076680872263355498518) (lf 954848892909928580)) (node (lf 35737953558581) (lf 900825483422728232) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120885321) (lf 9371846814931498893376) (lf 8120885321) (lf 8120885321)) (node (lf 139104933028053) (lf 16846258284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1400995) (lf 1135006070465912884) (lf 1044926379995037734) (lf 1400995)) (node (lf 12953559213) (lf 8264952087519248678956) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 9150548943038434689100) (lf 17114587351) (lf 17114587351)) (node (lf 136905708339384) (lf 1062946278210371592) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 6051198666989325418510) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 1080981569252753494) (lf 135256305746036) (lf 8707709974640019669132)) (node (lf 44535120453701) (lf 117659421818926) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 1130538755527983112) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835723) (lf 3408241) (lf 7305649324896429572116) (lf 112711552835723)) (node (lf 103916265447573) (lf 117658213859356) (lf 103916265447573) (lf 103916265447573)) (node (lf 7583965261) (lf 9150593965840568942644) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913796782) (lf 1044926383417786406) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100065692762246) (lf 810742501865848876) (lf 7305658340891777351716) (lf 100065692762246)) (node (lf 8120705081) (lf 954875276826345512) (lf 8120705081) (lf 8120705081)) (node (lf 778315) (lf 9150593972437638709312) (lf 778315) (lf 778315)) (node (lf 69827109511283) (lf 8707493781512778776584) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1026919682161262724) (lf 1116992774085738550) (lf 108863462965318) (lf 1026919682161262724)) (node (lf 8523341879) (lf 7527172396562072010796) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 139652204838996) (lf 1990891) (lf 1990891)) (node (lf 1139548161054703836) (lf 108860778528776) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1105927) (lf 3195205) (lf 792723703900438542) (lf 1105927)) (node (lf 131404458762415) (lf 1135043456478969976) (lf 131404458762415) (lf 131404458762415)) (node (lf 7047094345) (lf 9371954891426951331886) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023324234301610) (lf 137998105182220) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597698182) (lf 3473789) (lf 1044916484390387732) (lf 9597698182)) (node (lf 31339772698647) (lf 1008900880973791272) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704818709) (lf 112162400469046) (lf 5704818709) (lf 5704818709)) (node (lf 132507057856689) (lf 1130512370469748792) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1286299) (lf 864786796906020910) (lf 8707745998485074772004) (lf 1286299)) (node (lf 516139) (lf 1080980466318344232) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 139651399532616) (lf 1663131) (lf 1663131)) (node (lf 136905775440055) (lf 792714907404632072) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 31338833174565) (lf 1116998268757762112) (lf 9002893914660080746552) (lf 31338833174565)) (node (lf 175926223011896) (lf 123156845821996) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906709733) (lf 8265105231896812109908) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 639588118269378572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3539277) (lf 882802293517877262) (lf 13355835527)) (node (lf 105564995961004) (lf 7895981168451274506268) (lf 105564995961004) (lf 105564995961004)) (node (lf 12175328511995280900106) (lf 9371810779537410097204) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127639725) (lf 1130485979774369812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 864780749122306076) (lf 6789149499130388987926) (lf 12013723795)) (node (lf 135802102669479) (lf 954862082686615592) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 9298122883533751631926) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415221) (lf 16845946950) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 157236471185422) (lf 900818886352863267) (lf 96768163971110) (lf 157236471185422)) (node (lf 1400987) (lf 6641611587432091074604) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 9372081006510169096264) (lf 15101304989) (lf 15101304989)) (node (lf 66528440393833) (lf 82472499068936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11611234443) (lf 13691543628) (lf 134152767569976) (lf 11611234443)) (node (lf 46734412161093) (lf 9150593961442522431532) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 9371954913417183887446) (lf 7986864231) (lf 7986864231)) (node (lf 3424537) (lf 8559964867118130970636) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 828739302619283468) (lf 1335431)) (node (lf 103915728511141) (lf 16643981347) (lf 15570108496) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 9371810776238875213870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 138000521560072) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 3260771) (lf 9076870019049658892302) (lf 11476787339)) (node (lf 64325255864341) (lf 7379562406379015110684) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629957) (lf 139650057355316) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574823) (lf 138000521789476) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954862087519248516) (lf 112163272884264) (lf 9002902903167637831702) (lf 954862087519248516)) (node (lf 4362543159) (lf 1116998268757737512) (lf 4362543159) (lf 4362543159)) (node (lf 8120967253) (lf 9371864829330008408128) (lf 8120967253) (lf 8120967253)) (node (lf 136905641074869) (lf 16846323828) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 24741763391493) (lf 900819991971561526) (lf 135251071254566) (lf 24741763391493)) (node (lf 12685058205) (lf 100067101294636) (lf 12685058205) (lf 12685058205)) (node (lf 15101313244) (lf 9150593979034708475980) (lf 15101313244) (lf 15101313244)) (node (lf 2072827) (lf 7305739390291907379208) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 8781316789903305113614) (lf 4630814725)) (node (lf 11142112669538808283150) (lf 1135024762163740739) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5436416071) (lf 138550143057966) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110461640) (lf 1130481581190922252) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552966797) (lf 3277173) (lf 792724803814735892) (lf 112711552966797)) (node (lf 134702591025301) (lf 139648446742556) (lf 134702591025301) (lf 134702591025301)) (node (lf 7584096337) (lf 9298276004821570879540) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 16845684774) (lf 1974385) (lf 1974385))) (node (node (lf 117659959222406) (lf 11544059948) (lf 828759099465728036) (lf 117659959222406)) (node (lf 136902151184567) (lf 1117004865827602472) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810643) (lf 112163608428616) (lf 1810643) (lf 1810643)) (node (lf 66528440148023) (lf 6051171642093026263048) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 56628540153895) (lf 1144014371850010678) (lf 127555160834128) (lf 56628540153895)) (node (lf 12953575607) (lf 8265042159511796252716) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 138552827412566) (lf 1990819) (lf 1990819)) (node (lf 9335178535360133824700) (lf 127552476479496) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543626759) (lf 3162439) (lf 8560027918612425900046) (lf 1543626759)) (node (lf 131403384938639) (lf 1144052854756982908) (lf 131403384938639) (lf 131403384938639)) (node (lf 99135754491495030974873608) (lf 100067638165556) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 68726792478765) (lf 1130538755796418572) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1006739465) (lf 3383707) (lf 130851816718356) (lf 1006739465)) (node (lf 65424633258007) (lf 900815587817930792) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470204565) (lf 117659958689846) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990128) (lf 1130534360702631992) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1279055281468375052) (lf 954858789453594670) (lf 8560181053094384680996) (lf 1279055281468375052)) (node (lf 1564861) (lf 1008923970718318632) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 9298113886230101524552) (lf 6510321741) (lf 6510321741)) (node (lf 135805995245751) (lf 8559955857719852957704) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 57728185999399) (lf 1144019866924638272) (lf 9002902921859335503928) (lf 57728185999399)) (node (lf 12953559217) (lf 139649520484396) (lf 12953559217) (lf 12953559217)) (node (lf 16443613413) (lf 9371909876321398472788) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 5534689831825006821388) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 1071953477867782158) (lf 7305658333200028598407)) (node (lf 131954281685164) (lf 7527055294175667142684) (lf 131954281685164) (lf 131954281685164)) (node (lf 1053954476615417994) (lf 7896107282434980642868) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057823917) (lf 138000521658388) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3557007381) (lf 10469531676) (lf 91269531746326) (lf 3557007381)) (node (lf 135801968418967) (lf 1116991671687872552) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 9298167919530025418806) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329300533) (lf 138004682096720) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15101075613) (lf 12080021539) (lf 1098975077242667046) (lf 15101075613)) (node (lf 1548349) (lf 95669054717996) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 131955086458956) (lf 16980353229) (lf 16980353229)) (node (lf 8121147449) (lf 90169080578056) (lf 8121147449) (lf 8121147449))) (node (node (lf 8633859947400709554314) (lf 954875276826345539) (lf 1044942872669454404) (lf 8633859947400709554314)) (node (lf 97926090784102505085681668) (lf 9372080991117006307372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 9298276023513268551766) (lf 7986798631) (lf 7986798631)) (node (lf 3473693) (lf 6789140486433576091660) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597579) (lf 3440941) (lf 891789697402585100) (lf 1597579)) (node (lf 130304812916909) (lf 16912449603) (lf 16509747280) (lf 130304812916909)) (node (lf 127007083520135) (lf 7896107279136445759534) (lf 127007083520135) (lf 127007083520135)) (node (lf 108807751456828358694338600) (lf 1130512367248523272) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 3309929) (lf 792716007721582612) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 109961632350236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1062962225558880396) (lf 9298113875234985246772) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090799) (lf 1130537657895387172) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 450583) (lf 116561319460904) (lf 10066984982) (lf 450583)) (node (lf 35737953542185) (lf 954873077803057192) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120967241) (lf 136352327729216) (lf 8120967241) (lf 8120967241)) (node (lf 134705544077493) (lf 5534653800828964536328) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88255274414891845003001860) (lf 12214362166) (lf 1062950678941237304) (lf 88255274414891845003001860)) (node (lf 16980091037) (lf 9371765739143089799212) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 9298276018015710412876) (lf 1892581) (lf 1892581)) (node (lf 2072701) (lf 7305793433487435923464) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 6789077437138304417806) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 1080987068958376032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 4899528713) (lf 9150539919346505515054) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 1130493675819008012) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453707914) (lf 3342711) (lf 11812372500) (lf 918828892453707914)) (node (lf 6936804533563976614036) (lf 9298167905236374257692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 9150449851752004452406) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 16845766736) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825393673) (lf 1008913530458210348) (lf 11812503588) (lf 3825393673)) (node (lf 136351858475188) (lf 14362001448) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827027) (lf 9298077857433082495048) (lf 1827027) (lf 1827027)) (node (lf 113038991888536552793096246) (lf 639585919246123016) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 100617059360903) (lf 12885426211) (lf 1441872) (lf 100617059360903)) (node (lf 17114325175) (lf 9371846803936382615596) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 138553498501216) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544365527102) (lf 135249057988616) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 792724803412082702) (lf 4764917767)) (node (lf 8781442908838841073806) (lf 819740897712603164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595131529) (lf 9297978767246163886132) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 828740405016592398) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 149534520999944) (lf 3506559) (lf 6789140491931134230550) (lf 149534520999944)) (node (lf 93696104730988573316399126) (lf 1008901980485435432) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098995421161226388) (lf 138550679928886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896691) (lf 16845832248) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020038557708) (lf 1008913530592428078) (lf 11006509092) (lf 10478164998020038557708)) (node (lf 2056381) (lf 1144031961552699432) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 9298122893429356281928) (lf 8389369941) (lf 8389369941)) (node (lf 135805189939383) (lf 6124994647185017716744) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57727112224777) (lf 13423370312) (lf 1062950674377605176) (lf 57727112224777)) (node (lf 581699) (lf 9150539918246993887276) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 9371954912317672259668) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 9002677717688710758412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598025) (lf 3473755) (lf 8781478919489890746382) (lf 598025)) (node (lf 12148170899) (lf 9297942725255005323292) (lf 12148170899) (lf 12148170899)) (node (lf 44535388872717) (lf 9371846808334429126708) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 1130537656821645332) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339626131) (lf 1116978477548462108) (lf 11812388886) (lf 99516339626131)) (node (lf 135801968320663) (lf 900819985864507432) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 9372080996614564446262) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434676557187076642734132) (lf 1130533264412213352) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1835200) (lf 954862082686738484) (lf 8781478932684030279718) (lf 1835200)) (node (lf 8389140541) (lf 9150368781461153497132) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 7896161338824648720460) (lf 6510338135) (lf 6510338135)) (node (lf 136905775554793) (lf 747672310303211528) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 59926403915789) (lf 1117004868713644108) (lf 129755526299716) (lf 59926403915789)) (node (lf 117111747322053) (lf 8264952088618760306734) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 9372026976508780085344) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 8707601870102859120652) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1106053) (lf 3178789) (lf 792724803277864972) (lf 1106053)) (node (lf 11068532865973856010252) (lf 14227767363) (lf 13288210502) (lf 11068532865973856010252)) (node (lf 8412670172896167502018) (lf 8264961095818015064110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781959) (lf 698136016694919176) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960357789828) (lf 3408225) (lf 8560181040999756775438) (lf 109960357789828)) (node (lf 1482805) (lf 8264952078723155656732) (lf 1482805) (lf 1482805)) (node (lf 100344237589254090412032012) (lf 9371864822732938641460) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167084) (lf 1130504671606538262) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136348821) (lf 94568939094056) (lf 9076626829067826954262) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 1080963973643681832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 712789) (lf 8265042170506912530496) (lf 712789) (lf 712789)) (node (lf 139104664576181) (lf 1130534364192292972) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 417827) (lf 1116991674574110772) (lf 8560181054193896308774) (lf 417827)) (node (lf 8389107757) (lf 98967589650476) (lf 8389107757) (lf 8389107757)) (node (lf 1040479) (lf 9371900864724097204300) (lf 1040479) (lf 1040479)) (node (lf 1121531563521933496) (lf 891809492369981448) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 129751768203276) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 1117009263874179139) (lf 130857722298476) (lf 8707709976289488486564)) (node (lf 8486466154191170060422) (lf 112161863598126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 1130533257969762312) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217805837) (lf 3285391) (lf 6125057704176870785044) (lf 42334217805837)) (node (lf 99517816152213) (lf 9150503880653881835548) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 9298122882434240004148) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452463) (lf 828753601303609382) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838921751) (lf 138549404860456) (lf 135249997512726) (lf 5838921751)) (node (lf 8120639541) (lf 1135017065582231592) (lf 8120639541) (lf 8120639541)) (node (lf 778333) (lf 8855401031261475225664) (lf 778333) (lf 778333)) (node (lf 9298262528114529304756) (lf 7231754255613330292744) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 810742502000967812) (lf 1008906383028650038) (lf 1044942877501489220) (lf 810742502000967812)) (node (lf 8523358271) (lf 8265006130714777223212) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 131955623329876) (lf 1990887) (lf 1990887)) (node (lf 14020088513050138345532) (lf 8560181037701221892104) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 9076473702282449567758) (lf 13221666949)) (node (lf 97318524477583) (lf 1117024657037197379) (lf 97318524477583) (lf 97318524477583)) (node (lf 7047028805) (lf 8855446057362144362542) (lf 7047028805) (lf 7047028805)) (node (lf 15906726059) (lf 1130511268005314572) (lf 15906726059) (lf 15906726059))) (node (node (lf 122887) (lf 3391869) (lf 882786896194338836) (lf 122887)) (node (lf 9002857885867424645268) (lf 900814488306286632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 8855337975369133785142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107241) (lf 138005219508342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 466965) (lf 1144008871808360492) (lf 9002839860469435924516) (lf 466965)) (node (lf 499755) (lf 17046683688) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 131954818023496) (lf 2056403) (lf 2056403)) (node (lf 140204444672215) (lf 5534689829625983565832) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1035923583015338118) (lf 963875879145463872) (lf 16510222454) (lf 1035923583015338118)) (node (lf 1441187619047702584) (lf 9371864818334892130348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 138555109113976) (lf 7852564549) (lf 7852564549)) (node (lf 1148555360443547838) (lf 6789041407241773760524) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 8781397854696597929998) (lf 13355786375)) (node (lf 132503030849709) (lf 1134992876326158364) (lf 132503030849709) (lf 132503030849709)) (node (lf 127556839325832) (lf 8265006135112823734324) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057873101) (lf 9530466318) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 810737553593761820) (lf 9076536757075279380502) (lf 1543675923)) (node (lf 105015777091735) (lf 864790088797028392) (lf 105015777091735) (lf 105015777091735)) (node (lf 7986667591) (lf 8265105215404137693238) (lf 7986667591) (lf 7986667591)) (node (lf 9224480056519836713138) (lf 16845930564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914386137229) (lf 819754099167117364) (lf 134151425392676) (lf 103914386137229)) (node (lf 1466539) (lf 1135039055815114792) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 9298239987019668127816) (lf 15101305045) (lf 15101305045)) (node (lf 9372063017957162926262) (lf 675614716265152520) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1400875) (lf 1135017065582231619) (lf 127555697705016) (lf 1400875)) (node (lf 1663171) (lf 9298122878036193493036) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 9372081013107238862932) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 792716007184711692) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1044931879969292300) (lf 1597573)) (node (lf 95119232770189) (lf 15033172035) (lf 9076897071433748742214) (lf 95119232770189)) (node (lf 8412670172895966150788) (lf 7527136368864564609070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 747682759421771784) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3162467) (lf 1107963581578215438) (lf 2885804043)) (node (lf 64324987412501) (lf 7896026204447548293148) (lf 64324987412501) (lf 64324987412501)) (node (lf 100344827939109294114897932) (lf 131953475846196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007367613317292) (lf 16845553686) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519248530) (lf 100066497314856) (lf 107762206408726) (lf 954862087519248530)) (node (lf 31339772813353) (lf 12885426216) (lf 31339772813353) (lf 31339772813353)) (node (lf 712777) (lf 112163071557696) (lf 712777) (lf 712777)) (node (lf 139104933028021) (lf 1130538762373087342) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1466531) (lf 1144013272338382900) (lf 11140726822) (lf 1466531)) (node (lf 12953559197) (lf 9297969755648862617644) (lf 12953559197) (lf 12953559197)) (node (lf 139653010940118) (lf 9298122895628379537484) (lf 139653010940118) (lf 139653010940118)) (node (lf 136905574121656) (lf 1071953477465128968) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 792714907807285262) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1080981565829988419) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4899528773) (lf 123156980039726) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803273) (lf 10402988040) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 95118293049477) (lf 3457393) (lf 8560027921910960783380) (lf 95118293049477)) (node (lf 134702859493557) (lf 131951865233436) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192777) (lf 9298167918430513791028) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374702) (lf 1130531060959739942) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117657878806662) (lf 810742495423397932) (lf 8560036937906308562980) (lf 117657878806662)) (node (lf 8120639529) (lf 963882476215304232) (lf 8120639529) (lf 8120639529)) (node (lf 1007711) (lf 9298167925027583557696) (lf 1007711) (lf 1007711)) (node (lf 69827109511271) (lf 9076428662987640897544) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 8412526040113556504708) (lf 1116992771199623222) (lf 1044943977013116998) (lf 8412526040113556504708)) (node (lf 516143) (lf 109962706092076) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 123159664394326) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703804) (lf 1044909887320621064) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 6789140487533087719438) (lf 1543577607)) (node (lf 131403519221903) (lf 1135043453861691459) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436416009) (lf 9372080992216517935150) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 1130531059214909452) (lf 1941613) (lf 1941613))) (node (node (lf 95667109314694) (lf 3506557) (lf 9932767252) (lf 95667109314694)) (node (lf 65424767508519) (lf 1116987273641295912) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852433429) (lf 7896125297933001785398) (lf 7852433429) (lf 7852433429)) (node (lf 132507124990184) (lf 138001057972280) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1269907) (lf 918829992434565166) (lf 9002893903664964468772) (lf 1269907)) (node (lf 1007679) (lf 1117009263874179112) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 7896161336625625464904) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775308983) (lf 6789068426640514777096) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 22542605918217) (lf 1135012670153392192) (lf 107764488110136) (lf 22542605918217)) (node (lf 12953575609) (lf 131952938975276) (lf 12953575609) (lf 12953575609)) (node (lf 16443580645) (lf 8855401042256591503444) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 8559928838321111941132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3178833) (lf 891809492772634638) (lf 11208417415)) (node (lf 131953275027628) (lf 9150359765465805717532) (lf 131953275027628) (lf 131953275027628)) (node (lf 15772262603) (lf 7527172400960118521908) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 738675560972320788) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161207443) (lf 900805692213452828) (lf 7305658333195195957270) (lf 14161207443)) (node (lf 135802102669463) (lf 963869282075574312) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 9371909859828724056118) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727597867093) (lf 127553751547984) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 157236471513110) (lf 900818886352986164) (lf 1044931881714122790) (lf 157236471513110)) (node (lf 2056363) (lf 6715398563727063498796) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 116561923440716) (lf 14832804045) (lf 14832804045)) (node (lf 8121147509) (lf 6125057697579801018376) (lf 8121147509) (lf 8121147509))) (node (node (lf 15772000427) (lf 13690830915) (lf 891820483728162884) (lf 15772000427)) (node (lf 55531042086981) (lf 9298167914032467279916) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 9150666042126304673878) (lf 7449927751) (lf 7449927751)) (node (lf 3375389) (lf 82472767504396) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 8707691942095406694412) (lf 1597575)) (node (lf 97318390243469) (lf 16644333688) (lf 15838576720) (lf 97318390243469)) (node (lf 12027736550504384708614) (lf 7527172397661583638574) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500509225) (lf 828747552714588168) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624270987) (lf 3309923) (lf 130851414065166) (lf 13624270987)) (node (lf 64324987297813) (lf 105563585773596) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886822541) (lf 7896161325630509187124) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 828752501791981604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 1335336) (lf 108861718052886) (lf 1237015)) (node (lf 3825655849) (lf 1144019866924613672) (lf 3825655849) (lf 3825655849)) (node (lf 794709) (lf 116561118134336) (lf 794709) (lf 794709)) (node (lf 139104664461525) (lf 16846340214) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29139809902597) (lf 918834390481076278) (lf 891813893100847160) (lf 29139809902597)) (node (lf 16980091061) (lf 7896026213243641315372) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 9298167931624653324364) (lf 843877) (lf 843877)) (node (lf 2089211) (lf 828737103596027912) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 6051207674188580175886) (lf 9463472261)) (node (lf 11142328850567594852390) (lf 1144031964036055126) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729796874311) (lf 139649654702126) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425608) (lf 698139315498287116) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 774704907278172292) (lf 3309941) (lf 91269397528596) (lf 774704907278172292)) (node (lf 103915996881045) (lf 8855392004271011168284) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716473473078755400) (lf 7379562420672666271798) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 138001058758712) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675913) (lf 11543273516) (lf 1044931881579905060) (lf 1543675913)) (node (lf 136902151184565) (lf 1135019264605519912) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810635) (lf 7822338331533634011208) (lf 1810635) (lf 1810635)) (node (lf 69826975260727) (lf 6124958618387998687240) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88859811084653856798556166) (lf 900825483422752832) (lf 129754184122448) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 8855337969871575646252) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 139652339056726) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089087) (lf 129751499767816) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 8781388847497343172622) (lf 2617368583)) (node (lf 131404458745999) (lf 1144052852273938499) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595147973) (lf 7896026217641687826484) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722662989) (lf 16845471756) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5435940877) (lf 3408255) (lf 134150351650836) (lf 5435940877)) (node (lf 65424633159703) (lf 11677319208) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 123157516910646) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507124957360) (lf 1130537659237564472) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1279072873654419468) (lf 963865988708352046) (lf 9002902910864219226148) (lf 1279072873654419468)) (node (lf 1548467) (lf 1080981565829988392) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 9371900862525073948744) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323415) (lf 9002677715489687502856) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 57727112241161) (lf 918844280247222339) (lf 9076689898154307928120) (lf 57727112241161)) (node (lf 12953526449) (lf 7896161321232462676012) (lf 12953526449) (lf 12953526449)) (node (lf 15906676933) (lf 8855446078252865290324) (lf 15906676933) (lf 15906676933)) (node (lf 3449251) (lf 6051198665889813790732) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 3277145) (lf 1107982274886811662) (lf 1122313)) (node (lf 1466419) (lf 95667980976156) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 8265042163909842763828) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 828747553519894548) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5704491029) (lf 954852741669879836) (lf 828759098526203926) (lf 5704491029)) (node (lf 105015642742935) (lf 1135006070465789992) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951430) (lf 9371954895824997842998) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329169461) (lf 138005084799056) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1573020) (lf 12080930868) (lf 1107982276497424422) (lf 1573020)) (node (lf 4362575925) (lf 7822203208151649861676) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 136353133035596) (lf 14832738461) (lf 14832738461)) (node (lf 8121131113) (lf 792724803009429512) (lf 8121131113) (lf 8121131113))) (node (node (lf 1417261) (lf 963882476215304259) (lf 1062957271447371844) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 7379508373079091216430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 9372062999808240975958) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 7231862344203410636812) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335443) (lf 3457325) (lf 8560181039900245147660) (lf 1335443)) (node (lf 130304007577741) (lf 17046986878) (lf 129757942218856) (lf 130304007577741)) (node (lf 127008023044231) (lf 8265042160611307880494) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751488355205487591464) (lf 85221278613512) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5167489029) (lf 3342697) (lf 6789077440436839301140) (lf 5167489029)) (node (lf 93091568025198314593222676) (lf 7822320292945868685340) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1062970472097464460) (lf 9371900851529957670964) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735783) (lf 11007123492) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 712727) (lf 117653516083240) (lf 127553416003606) (lf 712727)) (node (lf 4362543157) (lf 963880277192015912) (lf 4362543157) (lf 4362543157)) (node (lf 794697) (lf 138551351017536) (lf 794697) (lf 794697)) (node (lf 9298276040563618513108) (lf 6051162634893771505672) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88255274414894044026257412) (lf 954863187500105782) (lf 1107986675215024184) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 7379562415175108132908) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 9372062994310682837068) (lf 1925349) (lf 1925349)) (node (lf 68727329366109) (lf 882780299124572168) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 7305586271203111387150) (lf 10000375941)) (node (lf 97318524510375) (lf 1117015863829921888) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259986953) (lf 8265105211006091182126) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 1130494775330652172) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 7305739396888977145876) (lf 7527046286980775231620)) (node (lf 9002857885867424759972) (lf 9371954881531346681884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 9298023804341949300790) (lf 16309199059) (lf 16309199059)) (node (lf 13577312605488510992464) (lf 138004279984232) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 188425) (lf 1116987276527599660) (lf 7231952429390097743908) (lf 188425)) (node (lf 136352328261814) (lf 15033172008) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827019) (lf 9371864833728054919240) (lf 1827019) (lf 1827019)) (node (lf 140204444672243) (lf 8559928836122088685576) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 127005875364007) (lf 12886237248) (lf 15570698344) (lf 127005875364007)) (node (lf 17114325167) (lf 112161729380396) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 139653010145376) (lf 7047258181) (lf 7047258181)) (node (lf 115457101795695841518534718) (lf 5460875833932270125068) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 6789149494732342476814) (lf 4765048839)) (node (lf 8781505959783715651726) (lf 918820090991149084) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 127556839325892) (lf 7379562419573154644020) (lf 127556839325892) (lf 127556839325892)) (node (lf 68726792429645) (lf 1130511268139532302) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 149538950201356) (lf 3539327) (lf 7231862349700968775702) (lf 149538950201356)) (node (lf 101717107957927) (lf 1080959575597105192) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 139650191573046) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 107762542051396) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312397) (lf 1116988376039227438) (lf 127554355527716) (lf 10537312397)) (node (lf 1564851) (lf 1080987063388209192) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 9371909869724328706120) (lf 6241820701) (lf 6241820701)) (node (lf 9372063017957968363734) (lf 792716006916276232) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 57728185999369) (lf 954873077803057219) (lf 1098979471933440056) (lf 57728185999369)) (node (lf 614467) (lf 9371900847131911159852) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 9150666041026793046100) (lf 15369543845) (lf 15369543845)) (node (lf 3383707) (lf 9076464693983683182604) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899282953) (lf 3490139) (lf 9002839848374808018958) (lf 4899282953)) (node (lf 16308936883) (lf 9371729701549977747484) (lf 16308936883) (lf 16308936883)) (node (lf 59929625501773) (lf 112162266251316) (lf 59929625501773) (lf 59929625501773)) (node (lf 139104127590573) (lf 9933119508) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525670547) (lf 1134996726765027356) (lf 7305739397988488773654) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 918834384642424872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 7527172407557188288576) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028083) (lf 1130534363923857512) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15033958556) (lf 963869287243235380) (lf 9002839861568947552294) (lf 15033958556)) (node (lf 4094074925) (lf 9297942734051098345516) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 8265096220299510841420) (lf 8523620447) (lf 8523620447)) (node (lf 136905775554745) (lf 8560036922513145774088) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11068316684945203691532) (lf 1117004865827602499) (lf 130855037943876) (lf 11068316684945203691532)) (node (lf 125907840344261) (lf 9297969756748374245422) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 9372063005305799114848) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 8781388846397831544844) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 1138821) (lf 3195173) (lf 7305658327697637818380) (lf 1138821)) (node (lf 97318390292645) (lf 14362001443) (lf 127556637229126) (lf 97318390292645)) (node (lf 7822338331541218279556) (lf 9150404811357684154414) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 1130481580922486792) (lf 16577781927) (lf 16577781927))) (node (node (lf 13422895238) (lf 3473761) (lf 8781541969884674048014) (lf 13422895238)) (node (lf 31339638579237) (lf 9297969746852769595420) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344827885064449117683724) (lf 116560312827956) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8855504637150434525356) (lf 137998776270870) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283269) (lf 95668450738216) (lf 101165136543766) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 1135007169977434152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272585) (lf 8855337980866691924032) (lf 6510272585) (lf 6510272585)) (node (lf 134706483601589) (lf 1130537662727225452) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1351843) (lf 1116991671687995444) (lf 8781541983078813581350) (lf 1351843)) (node (lf 8389107741) (lf 7822230229749414133804) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 8265105227498765598796) (lf 15101321431) (lf 15101321431)) (node (lf 136905708437688) (lf 96766150705160) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 130851279847436) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 1144030864524427348) (lf 134156257230956) (lf 8707655931444491223180)) (node (lf 1035945575395639430) (lf 8265060175009817395246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 1130534357481406472) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 95118293049483) (lf 3309935) (lf 6789140490831622602772) (lf 95118293049483)) (node (lf 134702322573461) (lf 9298077833243826683932) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192781) (lf 9371909858729212428340) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374758) (lf 1130511269750145062) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118209782145171) (lf 139648916504616) (lf 792724804888477732) (lf 118209782145171)) (node (lf 4362543145) (lf 1144024264971190312) (lf 4362543145) (lf 4362543145)) (node (lf 761931) (lf 9298122889031309770816) (lf 761931) (lf 761931)) (node (lf 9298276040562678857908) (lf 630578719991365640) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1026919682631049378) (lf 1008913531129298998) (lf 1062957276011003972) (lf 1026919682631049378)) (node (lf 4228309039) (lf 9298023798844391161900) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 136353669906516) (lf 1892547) (lf 1892547)) (node (lf 114852565098911132447113276) (lf 8781541966586139164680) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 82472901722126) (lf 13221798021)) (node (lf 131403519221927) (lf 1135039058432458864) (lf 131403519221927) (lf 131403519221927)) (node (lf 4899512329) (lf 9150593962542034059310) (lf 4899512329) (lf 4899512329)) (node (lf 16040943819) (lf 1130512367516958732) (lf 16040943819) (lf 16040943819))) (node (node (lf 385039) (lf 3416479) (lf 107762072190996) (lf 385039)) (node (lf 1499191) (lf 11543085096) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 9298059833138968330294) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 1441947) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 466953) (lf 810743601377476654) (lf 101166076067876) (lf 466953)) (node (lf 1007677) (lf 963886874261880872) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 136352864600136) (lf 1728667) (lf 1728667)) (node (lf 140204444672183) (lf 6051198663690790535176) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1035927981061849222) (lf 1080969474624847936) (lf 882806687403638840) (lf 1035927981061849222)) (node (lf 175926223028284) (lf 116559775957036) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564517) (lf 139654620758136) (lf 7852564517) (lf 7852564517)) (node (lf 1148555359906676926) (lf 7231763265011608305676) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 91268994875406) (lf 10134610055)) (node (lf 132504104607919) (lf 7379472334386467536924) (lf 132504104607919) (lf 132504104607919)) (node (lf 127556839309448) (lf 8855301945472603127860) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507057873069) (lf 16845488142) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 819744752848519196) (lf 90170020102166) (lf 10134659219)) (node (lf 135802505339063) (lf 900818886352863272) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839052823) (lf 8855401025763917086774) (lf 5839052823) (lf 5839052823)) (node (lf 2007157) (lf 138001997496390) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 864790095440904244) (lf 828759099599945766) (lf 8117414155484147122316)) (node (lf 1466523) (lf 1135043453861691432) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 9372026963314640552008) (lf 15101305037) (lf 15101305037)) (node (lf 9372058511608756486326) (lf 8559964864919107715080) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3154485291) (lf 1144024264971190307) (lf 129754720993336) (lf 3154485291)) (node (lf 1728707) (lf 9371909854331165917228) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 8855446079352376918102) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 6789077436038792790028) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 11812306956) (lf 1138823)) (node (lf 130303739125925) (lf 16107462768) (lf 135253218738246) (lf 130303739125925)) (node (lf 1630279) (lf 105564793733166) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1130494775062216712) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3195235) (lf 9530114062) (lf 9597722763)) (node (lf 31339638464533) (lf 8264961085922410414108) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886871749) (lf 136351522422836) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 747687708499165220) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 105564055535656) (lf 891795194960723990) (lf 954862087049461892)) (node (lf 3825655861) (lf 1008911876090232872) (lf 3825655861) (lf 3825655861)) (node (lf 991319) (lf 7822338327135587500096) (lf 991319) (lf 991319)) (node (lf 136905641205973) (lf 16846274670) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1351717) (lf 1144013269854871604) (lf 127554489745446) (lf 1351717)) (node (lf 16980123837) (lf 9371756731943835041836) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 9371909871923351961676) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 1107982274484158472) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 6789068429939049660430) (lf 2483200005)) (node (lf 1433647) (lf 1117010363385823299) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 131953073193006) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 16845438984) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112710479093893) (lf 3482023) (lf 8707601874500905631764) (lf 112710479093893)) (node (lf 101716973625493) (lf 136349911810076) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 9371954894725486215220) (lf 6510223433) (lf 6510223433)) (node (lf 1144046262788341934) (lf 1130533259983028262) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117659959222418) (lf 819749701120606252) (lf 8707610890496253411364) (lf 117659959222418)) (node (lf 106115288719541) (lf 1008918473160097832) (lf 106115288719541) (lf 106115288719541)) (node (lf 12765696389844770111562) (lf 9372026958916594040896) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 69827109511255) (lf 76974940848136) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1368103) (lf 1135007172595253302) (lf 1062958375522631750) (lf 1368103)) (node (lf 8523341871) (lf 7822320301741961707564) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 131955757547606) (lf 1925283) (lf 1925283)) (node (lf 1139548161054572732) (lf 1107960283043332104) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 7231862345302922264590) (lf 2617319431)) (node (lf 96218744414351) (lf 1144050655733727352) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729796874249) (lf 7084369478396991160372) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930667) (lf 1130533258238197772) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11678113930) (lf 3539325) (lf 127553281785876) (lf 11678113930)) (node (lf 65424767508503) (lf 1135001672419213352) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 8265060179407863906358) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 1044936279022436408) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269899) (lf 11677319203) (lf 9076680879959936892964) (lf 1269899)) (node (lf 417835) (lf 1135023662652096552) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 8265096218100487585864) (lf 1810525) (lf 1810525)) (node (lf 140204310421719) (lf 7231790284410349322248) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 57727112241189) (lf 1135012667535679552) (lf 8560181064089500958776) (lf 57727112241189)) (node (lf 12953575601) (lf 136350985551916) (lf 12953575601) (lf 12953575601)) (node (lf 15638241477) (lf 9150548947436481200212) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 8707502790911056789516) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 96766553358350) (lf 13355901063)) (node (lf 1080969475564880044) (lf 9297933718055750565916) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 13758980235) (lf 109963242962996) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 1130493676355878932) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 918820090991370268) (lf 8560036930209727168534) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1008905279020367912) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 8855446061760190873654) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867061) (lf 138004279394384) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 157236471513102) (lf 918833290969448500) (lf 1062946280223637542) (lf 157236471513102)) (node (lf 2056347) (lf 7379481350381815316524) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 117661435084876) (lf 16980353237) (lf 16980353237)) (node (lf 8121147497) (lf 792723703497785352) (lf 8121147497) (lf 8121147497))) (node (node (lf 11745452171) (lf 13691805772) (lf 9076689904751377694788) (lf 11745452171)) (node (lf 46734412128261) (lf 9371954890327439704108) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 9298239994716249522262) (lf 7449927719) (lf 7449927719)) (node (lf 3391773) (lf 6125057699778824273932) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 101164465455116) (lf 1204363)) (node (lf 130304007577765) (lf 16643981379) (lf 15972810832) (lf 130304007577765)) (node (lf 127008023060679) (lf 109962840309806) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 1130504670667014152) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624500363) (lf 3178857) (lf 134149948997646) (lf 13624500363)) (node (lf 93089501971846011145191444) (lf 7822284264148849655836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1062970472097464516) (lf 8265096207105371308084) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503521126143666995246) (lf 1130504672546062372) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 188435) (lf 116559171977256) (lf 1044917583902015510) (lf 188435)) (node (lf 66524279136297) (lf 918844280247222312) (lf 66524279136297) (lf 66524279136297)) (node (lf 696393) (lf 117660629778496) (lf 696393) (lf 696393)) (node (lf 139104664461493) (lf 5239505895649074839560) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 55528894308389) (lf 918834384642531382) (lf 101166881570872) (lf 55528894308389)) (node (lf 12684992669) (lf 8264961094718503436332) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 9371954907919625748556) (lf 942181) (lf 942181)) (node (lf 2056435) (lf 9002839845076273135624) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 6124994650483552600078) (lf 10000343173)) (node (lf 11142328842320922066958) (lf 1144031961552699459) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535120453641) (lf 7896161322331974303790) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621465800) (lf 666609718919331852) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 918820095354028164) (lf 3252619) (lf 828759098391986196) (lf 918820095354028164)) (node (lf 134702859460757) (lf 9371909845535072895004) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 105565330604086) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 138001864065092) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3825393685) (lf 954857689941966892) (lf 1062946280089419812) (lf 3825393685)) (node (lf 105565532897460) (lf 1144026463994478632) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056413) (lf 7896125307828606435400) (lf 2056413) (lf 2056413)) (node (lf 69826975162455) (lf 792711608869699592) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88859811120682653817520134) (lf 918839888039215168) (lf 130853695766608) (lf 88859811120682653817520134)) (node (lf 17114341567) (lf 9150485875051465343020) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 131956428636256) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902529086) (lf 130851011411976) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 9002749776382260445198) (lf 4764852231)) (node (lf 7010555477762724118670) (lf 783712100156768284) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 1130494775464869902) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435940873) (lf 3441023) (lf 6125057705276382412822) (lf 5435940873)) (node (lf 93694038668630720082395158) (lf 954858784151683112) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990909030104334484) (lf 131953610063926) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132506990739632) (lf 1130538758749208632) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1279072875734867988) (lf 963865983540813870) (lf 9076689887159191650340) (lf 1279072875734867988)) (node (lf 1548459) (lf 1117010363385823272) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 8855401035659521736776) (lf 6510321693) (lf 6510321693)) (node (lf 140204310323383) (lf 81372987424776) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 31338833158153) (lf 13422362659) (lf 108863999754296) (lf 31338833158153)) (node (lf 869299194305118384) (lf 8265096202707324796972) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676901) (lf 9150593983432754987092) (lf 15906676901) (lf 15906676901)) (node (lf 3482023) (lf 792714907673067532) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73733) (lf 3359067) (lf 11812323342) (lf 73733)) (node (lf 3691421747) (lf 7895990175650529263644) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162635) (lf 8855337974269622157364) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091565) (lf 1130504671472320532) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704687637) (lf 954848888547205148) (lf 96767090229270) (lf 5704687637)) (node (lf 135802505322663) (lf 1144013269854748712) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917328870719638) (lf 9298276005921082507318) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582258228) (lf 138005219033168) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1835164) (lf 12080144436) (lf 11812519974) (lf 1835164)) (node (lf 4362575917) (lf 7895990184446622285868) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 138552156323916) (lf 16980353181) (lf 16980353181)) (node (lf 66528306077753) (lf 6789149491433807593480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 24741897609229) (lf 1008918479804039244) (lf 13153992772) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 98967723868206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 9150666047623862812768) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 7305649320498383061004) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597587) (lf 3506477) (lf 1107962482066587660) (lf 1597587)) (node (lf 130304812884133) (lf 17046683715) (lf 130857453863016) (lf 130304812884133)) (node (lf 1035945575462789314) (lf 8855337970971087274030) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 108807751488355205353373736) (lf 137997836746760) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3020136461) (lf 3244397) (lf 675621313334919188) (lf 3020136461)) (node (lf 101716973740197) (lf 8855337961075482624028) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854107422429315212) (lf 8265105214304626065460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 16845668388) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838921751) (lf 123158389325864) (lf 129752439291926) (lf 5838921751)) (node (lf 66524816023605) (lf 1008916274136809512) (lf 66524816023605) (lf 66524816023605)) (node (lf 991329) (lf 139650862661696) (lf 991329) (lf 991329)) (node (lf 9298276040563618513076) (lf 6124949611188743929864) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99517413499013) (lf 954863182198366262) (lf 12349472824) (lf 99517413499013)) (node (lf 4362592311) (lf 7527136367765052981292) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 9372081008709192351820) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675347548) (lf 8560172030501967134728) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 675618014800035854) (lf 11074117765)) (node (lf 97318524510351) (lf 1135030262339436640) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436416069) (lf 9150548926545760272430) (lf 5436416069) (lf 5436416069)) (node (lf 7449960523) (lf 138000521592844) (lf 7449960523) (lf 7449960523))) (node (node (lf 918828892453707908) (lf 3187075) (lf 828743700665794580) (lf 918828892453707908)) (node (lf 9002857885867424759956) (lf 9298275991627431346204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 109963377180726) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171728) (lf 138004548419692) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 466967) (lf 1116987273641484332) (lf 7305739405685070168100) (lf 466967)) (node (lf 136352328261812) (lf 16107044904) (lf 136352328261812) (lf 136352328261812)) (node (lf 2056415) (lf 116561655005256) (lf 2056415) (lf 2056415)) (node (lf 136905775538391) (lf 8781289765007005958152) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 127005338427527) (lf 12885450816) (lf 15839133804) (lf 127005338427527)) (node (lf 1581121) (lf 7896125292435443646508) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 136355548954736) (lf 7047258149) (lf 7047258149)) (node (lf 140204310388959) (lf 5534662810227242549260) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 7305658328797149446158) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 10469310492) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 110514207752328) (lf 7527136372163099492404) (lf 110514207752328) (lf 110514207752328)) (node (lf 68726792233005) (lf 85221681266702) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 149538950201352) (lf 89620666974236) (lf 7305649325995941199894) (lf 149538950201352)) (node (lf 101717107957911) (lf 1116988373152940072) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653250196) (lf 8265096208204882935862) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662515) (lf 1130533261996294212) (lf 16443662515) (lf 16443662515))) (node (node (lf 12684861589) (lf 1116988373153112110) (lf 9003074047650059616292) (lf 12684861589)) (node (lf 1564843) (lf 1117015860944044072) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 9150593976835685220424) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968363702) (lf 6789077433839769534472) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10920940896786378440740) (lf 963880277192015939) (lf 1107986671322398776) (lf 10920940896786378440740)) (node (lf 680003) (lf 8265105209906579554348) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 9298239993616737894484) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375377) (lf 81373255860236) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9195012228) (lf 3539291) (lf 101164599672846) (lf 9195012228)) (node (lf 12282388627) (lf 7379508363183486566428) (lf 12282388627) (lf 12282388627)) (node (lf 59928820162573) (lf 7822338320538517733428) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 16845537300) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136283283) (lf 1134992876326379548) (lf 828744800177422358) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 12214255656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 109964048269376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320661) (lf 1130537662458789992) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 303139) (lf 1008905283517022260) (lf 101166210285606) (lf 303139)) (node (lf 4094074909) (lf 9371729710346070769708) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 8855392030659290234956) (lf 794719) (lf 794719)) (node (lf 136905775456441) (lf 91268592222216) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11068532865973856059428) (lf 1135019264605519939) (lf 134153572876356) (lf 11068532865973856059428)) (node (lf 112713432342661) (lf 7527091332868290822190) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 9372081019704308629600) (lf 16577847527) (lf 16577847527)) (node (lf 3473695) (lf 9002749775282748817420) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 1204357) (lf 3260709) (lf 828759097855115276) (lf 1204357)) (node (lf 97318390292621) (lf 14362632278) (lf 129755660517446) (lf 97318390292621)) (node (lf 8412634141899923931268) (lf 9297978763947629002798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 738675560167014408) (lf 15503777959) (lf 15503777959))) (node (node (lf 13422895236) (lf 3490145) (lf 1044913185855504398) (lf 13422895236)) (node (lf 29140480991253) (lf 7527091322972686172188) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827939109294114947084) (lf 117659824472116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368015970476) (lf 1130533258909286422) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 810733704834072708) (lf 98966985670696) (lf 7305793441184017317910) (lf 810733704834072708)) (node (lf 1515577) (lf 1144014369366392872) (lf 1515577) (lf 1515577)) (node (lf 794711) (lf 9298059838636526469184) (lf 794711) (lf 794711)) (node (lf 139104933028069) (lf 15838961772) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1368227) (lf 1135006073083625524) (lf 108862791794726) (lf 1368227)) (node (lf 12953559221) (lf 7896017206044386557996) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 8855401037858544992332) (lf 17114603743) (lf 17114603743)) (node (lf 1121531563521933496) (lf 1044931879700856840) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 5534689832924518449166) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 1144030862041055299) (lf 135255768875116) (lf 8707709976289488486540)) (node (lf 1646665) (lf 116559910174766) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 1130537656016338952) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112710479093899) (lf 3375473) (lf 7231862348601457147924) (lf 112710479093899)) (node (lf 103916265447589) (lf 116558702215196) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223437) (lf 8855446060660679245876) (lf 6510223437) (lf 6510223437)) (node (lf 9372026984762366017710) (lf 137999850012710) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782145159) (lf 783720904101576748) (lf 6789149506826970382372) (lf 118209782145159)) (node (lf 66524816023593) (lf 13690830888) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 8855446067257749012544) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 8559919828922833928200) (lf 2023543) (lf 2023543))) (node (node (lf 1026915284114751620) (lf 1080963977066709046) (lf 13154779204) (lf 1026915284114751620)) (node (lf 516151) (lf 9371810775139363586092) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 138552693194836) (lf 1892515) (lf 1892515)) (node (lf 139104664527037) (lf 9076689871766028861448) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 6125057700878335901710) (lf 7231862348606289805445)) (node (lf 105015240155279) (lf 1144046255204073539) (lf 105015240155279) (lf 105015240155279)) (node (lf 57729259970569) (lf 9298167915131978907694) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 85221547048972) (lf 16040943787) (lf 16040943787))) (node (node (lf 95667109314694) (lf 3441021) (lf 108861583835156) (lf 95667109314694)) (node (lf 31339772796967) (lf 963864884028997672) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433477) (lf 9371846809433940754486) (lf 7852433477) (lf 7852433477)) (node (lf 132507192074417) (lf 2056368) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1261038683465875464) (lf 819750800632234030) (lf 8560172045895129923620) (lf 1261038683465875464)) (node (lf 516147) (lf 1008922871206674472) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 138551887888456) (lf 2056395) (lf 2056395)) (node (lf 136905775440087) (lf 6124985639985762959368) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8486322024707295297670) (lf 1116998271643877440) (lf 8707746009480191049784) (lf 8486322024707295297670)) (node (lf 175926223028280) (lf 117659287601196) (lf 175926223028280) (lf 175926223028280)) (node (lf 6778560549) (lf 139654889193596) (lf 6778560549) (lf 6778560549)) (node (lf 9408965512754617893054) (lf 7305550241306580729868) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 828759097989333006) (lf 11208351879)) (node (lf 132504104607917) (lf 94568469331996) (lf 132504104607917) (lf 132504104607917)) (node (lf 1663051) (lf 9150449850652492824628) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 698140415546802196) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013707411) (lf 819740898585133084) (lf 792724803948953622) (lf 12013707411)) (node (lf 101717107859607) (lf 918833285130780712) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986667543) (lf 9150548930943806783542) (lf 7986667543) (lf 7986667543)) (node (lf 68727597867123) (lf 1130533262130511942) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 157234323701774) (lf 864790088998453300) (lf 882802295128490022) (lf 157234323701774)) (node (lf 2056371) (lf 1144052852273938472) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 9372062992111659581512) (lf 16980386013) (lf 16980386013)) (node (lf 2039929) (lf 9076473698983914684424) (lf 2039929) (lf 2039929))) (node (node (lf 11745468587) (lf 1144024264971190339) (lf 130854232637496) (lf 11745468587)) (node (lf 1613893) (lf 8855446056262632734764) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 9150593984532266614870) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 675616915288408076) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 7231952416195958210572) (lf 1204359)) (node (lf 130303739125901) (lf 16107044931) (lf 1108013059601662032) (lf 130303739125901)) (node (lf 12027736542807803314182) (lf 8855301942174068244526) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642281) (lf 96767426232328) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3228003) (lf 127552879132686) (lf 11476770955)) (node (lf 64325255864357) (lf 9297978754052024352796) (lf 64325255864357) (lf 64325255864357)) (node (lf 112713566560397) (lf 138550545711156) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 96768030367780) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822230220957683957892) (lf 112155286634531) (lf 8781541974282720559126) (lf 7822230220957683957892)) (node (lf 35737953558569) (lf 1080969471201902632) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510256201) (lf 8265060184905422045248) (lf 6510256201) (lf 6510256201)) (node (lf 136905641205941) (lf 1130538762775740532) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29140078370853) (lf 864791194952532022) (lf 129753513033766) (lf 29140078370853)) (node (lf 12685058221) (lf 7084369473998944649260) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 8855446073854818779212) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1040507) (lf 11812274184) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 666610815545278478) (lf 4630683653)) (node (lf 61026049777679) (lf 1135024764781297750) (lf 61026049777679) (lf 61026049777679)) (node (lf 40136939708425) (lf 136351119769646) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465828) (lf 698136016963354636) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112711552835717) (lf 3195253) (lf 90169885884436) (lf 112711552835717)) (node (lf 134702591025317) (lf 138548935098396) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965257) (lf 9150666023434607001652) (lf 7583965257) (lf 7583965257)) (node (lf 1144045712696983726) (lf 11141341222) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870385950048390) (lf 864785697394393132) (lf 91270471270436) (lf 963870385950048390)) (node (lf 136901614297269) (lf 1080976068271767592) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827037) (lf 9372081002112122585152) (lf 1827037) (lf 1827037)) (node (lf 69827109511223) (lf 5534662808028219293704) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30239724216359) (lf 1135007169977540662) (lf 13288996934) (lf 30239724216359)) (node (lf 1040447) (lf 7896107278036934131756) (lf 1040447) (lf 1040447)) (node (lf 1990851) (lf 136353804124246) (lf 1990851) (lf 1990851)) (node (lf 1139548160517701820) (lf 9127460872) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 7305649321597894688782) (lf 4764803079)) (node (lf 131403384971407) (lf 1144050653250650179) (lf 131403384971407) (lf 131403384971407)) (node (lf 7047028745) (lf 7379517383576880857140) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478797) (lf 1130537656284774412) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11678113926) (lf 3359103) (lf 129752305074196) (lf 11678113926)) (node (lf 30239992635415) (lf 819750793317302312) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319253) (lf 116560447045686) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367919587504) (lf 1130533261190987832) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1286173) (lf 11678277678) (lf 107763145932836) (lf 1286173)) (node (lf 11585104751533025017898) (lf 1144030862041055272) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321749) (lf 8855392028460266979400) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421687) (lf 666607517010395144) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31338833174537) (lf 1144019869408149568) (lf 8781541992974418231352) (lf 31338833174537)) (node (lf 12953559225) (lf 138550008840236) (lf 12953559225) (lf 12953559225)) (node (lf 15638241445) (lf 9298122900026426048596) (lf 15638241445) (lf 15638241445)) (node (lf 3318163) (lf 78074720927756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 1044931880103510030) (lf 13356032135)) (node (lf 131954281685166) (lf 6641611578635998052380) (lf 131954281685166) (lf 131954281685166)) (node (lf 15772246155) (lf 7822320306140008218676) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823949) (lf 1130494775867523092) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220629) (lf 10940022812) (lf 8781397859094644441110) (lf 1220629)) (node (lf 135801968418983) (lf 1080962874132037672) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 9150593966940080570422) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528305913909) (lf 138004547862608) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1288081174635397134) (lf 918833285130903604) (lf 1071953479478394918) (lf 1288081174635397134)) (node (lf 9224227824150015983770) (lf 7527055302971760164908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 123158993305676) (lf 14832803997) (lf 14832803997)) (node (lf 66528440295481) (lf 6789140484234552836104) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15772016811) (lf 954875282128011340) (lf 108864805060676) (lf 15772016811)) (node (lf 97926681115943860034904130) (lf 9372062976718496792620) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 9372026971011221946454) (lf 7986798663) (lf 7986798663)) (node (lf 3440925) (lf 792723703766220812) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335435) (lf 3391789) (lf 107761535320076) (lf 1335435)) (node (lf 103915728511117) (lf 16912769148) (lf 16375513168) (lf 103915728511117)) (node (lf 118210990497927) (lf 7822320302841473335342) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807456308923179341512744) (lf 1130511267736879112) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 6051207677487115059220) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 7527172387765978988572) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990904631520952460) (lf 8855392017465150701620) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735787) (lf 1044925283906158628) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 188423) (lf 116553870237736) (lf 1107967979624726550) (lf 188423)) (node (lf 8120639543) (lf 13422362664) (lf 8120639543) (lf 8120639543)) (node (lf 991317) (lf 131954281152576) (lf 991317) (lf 991317)) (node (lf 139104664330421) (lf 5460866824533992112136) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274378863047984037892) (lf 12215148598) (lf 1044936280431722552) (lf 88255274378863047984037892)) (node (lf 16980091053) (lf 9150404810258172526636) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 9372026965513663807564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056427) (lf 101164197019656) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 792716007318929422) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 1080987066810892384) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7047028807) (lf 8265096203806836424750) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621449416) (lf 738675560435449868) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 918828891447050372) (lf 3277175) (lf 96766956011540) (lf 918828891447050372)) (node (lf 134702322458773) (lf 9150593952646429409308) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 8855301946572114755638) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 138001998282822) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 188437) (lf 1008900885470511148) (lf 1098975077108449316) (lf 188437)) (node (lf 1116998273120780468) (lf 14227767336) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810587) (lf 8855355999663247949896) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 6789041405042750504968) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88859811120685952352403462) (lf 918839882200670272) (lf 134152230699088) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 9298059827641410191404) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 136354475212896) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902398014) (lf 134149546344456) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617434119) (lf 3260743) (lf 90169483231246) (lf 2617434119)) (node (lf 8781505959783715651750) (lf 810733698323644444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595147913) (lf 9150404814656219037748) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 138000521609230) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435924489) (lf 3473791) (lf 792723704437309462) (lf 5435924489)) (node (lf 93696104730989123407855638) (lf 963865983540641832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364884) (lf 136351656640566) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986913395) (lf 12349300792) (lf 7986913395) (lf 7986913395))) (node (node (lf 1279072875734867980) (lf 1008901984982138926) (lf 108862657576996) (lf 1279072875734867980)) (node (lf 1548443) (lf 1135024762163740712) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 9150548940839411433544) (lf 6241820749) (lf 6241820749)) (node (lf 140204310192311) (lf 6051207670890045292552) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57728185999397) (lf 13422362691) (lf 1044936275599687736) (lf 57728185999397)) (node (lf 565315) (lf 8855392013067104190508) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 9298167936022699835476) (lf 16443547845) (lf 16443547845)) (node (lf 3514795) (lf 6789068428839538032652) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335881) (lf 3391835) (lf 828740402130911246) (lf 335881)) (node (lf 12282405043) (lf 8264925057125391384604) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162629) (lf 9298059832039456702516) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 137998642053140) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801187861) (lf 963856087936163868) (lf 1107982275423682582) (lf 46732801187861)) (node (lf 135802505322647) (lf 864791188308672552) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951382) (lf 9372062982216054931510) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434528969722038816768052) (lf 2056272) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15033958556) (lf 954862087988478004) (lf 7305739406784581795878) (lf 15033958556)) (node (lf 4362575901) (lf 8264925065921484406828) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 139651667968076) (lf 1826911) (lf 1826911)) (node (lf 8121032761) (lf 7305658325498614562824) (lf 8121032761) (lf 8121032761))) (node (node (lf 59926403964941) (lf 1080976068271767619) (lf 127556503011396) (lf 59926403964941)) (node (lf 97926681115943859833552900) (lf 7896017207143898185774) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 9298240000213807661152) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 8560027917512914272268) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 9395896332) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 963886874261880899) (lf 134155988795496) (lf 130303739076749)) (node (lf 963880284776317062) (lf 9298059828740921819182) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136905372803303) (lf 1044920334828765192) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5167620109) (lf 3211631) (lf 8559964871516177481748) (lf 5167620109)) (node (lf 101716973740181) (lf 112160655638556) (lf 101716973740181) (lf 101716973740181)) (node (lf 1062970472097415308) (lf 8855401024664405458996) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735727) (lf 96768164585510) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838659603) (lf 131952334995496) (lf 130851950936086) (lf 5838659603)) (node (lf 3825639465) (lf 1080973869248479272) (lf 3825639465) (lf 3825639465)) (node (lf 991305) (lf 8855392024062220468288) (lf 991305) (lf 991305)) (node (lf 9298276040563618382004) (lf 792710509358055432) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 125906229502117) (lf 963870386754863158) (lf 891820490170613828) (lf 125906229502117)) (node (lf 4362592303) (lf 105564659515436) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 117661971955796) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347516) (lf 107761266884616) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 8559964868217642598414) (lf 13221601413)) (node (lf 131403519221931) (lf 1144037461594194016) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729796874309) (lf 9298122879135705120814) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 1130504670935449612) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3219847) (lf 9002839851673342902292) (lf 1171471)) (node (lf 9002839869819446395028) (lf 783720896249823272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 7896107283534492270646) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662138960) (lf 138004682637422) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3825377289) (lf 1135001675037114412) (lf 8560118002699601379364) (lf 3825377289)) (node (lf 516157) (lf 16643981352) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 117661166649416) (lf 1826971) (lf 1826971)) (node (lf 136905775538359) (lf 9076437670186895654920) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 819750800901554310) (lf 954868679756505152) (lf 15973351534) (lf 819750800901554310)) (node (lf 1441187619047702584) (lf 8265060173910305767468) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 138554572243056) (lf 7852630117) (lf 7852630117)) (node (lf 1148555360443678942) (lf 6051171644292049518604) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10134560903) (lf 3293515) (lf 747675608838094862) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 954848888546983964) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044945627757707400) (lf 105565196386356) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016824881924623630630988) (lf 1130533258372415502) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 149538950184968) (lf 774708756574732316) (lf 8560027923010472411158) (lf 149538950184968)) (node (lf 135802102669491) (lf 1135002771930857512) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 8855392018564662329398) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 1130534361507938372) (lf 16577880275) (lf 16577880275))) (node (node (lf 14832345237) (lf 1135002774548742190) (lf 129753378816036) (lf 14832345237)) (node (lf 1564827) (lf 1135030259721961512) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 9298167929425630068808) (lf 6241755165) (lf 6241755165)) (node (lf 9372063017957968232630) (lf 7231799291609604079624) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10920940896786378440712) (lf 1080973869248479299) (lf 12348686392) (lf 10920940896786378440712)) (node (lf 1614019) (lf 8855401020266358947884) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 9372026969911710318676) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 6051207673089068548108) (lf 3408145) (lf 3408145)))) (node (node (node (lf 109960357789828) (lf 3318163) (lf 882783597659455502) (lf 109960357789828)) (node (lf 16308953267) (lf 98966515908636) (lf 16308953267) (lf 16308953267)) (node (lf 59928551661581) (lf 7896125296833490157620) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 138000521674774) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626117) (lf 1144003926019784732) (lf 8560117995003019984918) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 963870381587218472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167561) (lf 7822320312737077985344) (lf 5839167561) (lf 5839167561)) (node (lf 136905641320629) (lf 1130538761970434152) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 319523) (lf 1080962877555081268) (lf 107763280150566) (lf 319523)) (node (lf 8389107765) (lf 7084360466799689891884) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 9150539935839179931724) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238713) (lf 828759097586679816) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11068532857727317475340) (lf 1144026466477916236) (lf 1044943972181082182) (lf 11068532857727317475340)) (node (lf 125908377215173) (lf 100067235512366) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 698134917183275016) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 9076536751577721241612) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p38110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21fc44c53918c324e3e207938d90a22252998c3d70b86131c1fa44fb87c2115499844f989f214e427d52bf80de4afa9c5c4b909ed4e2636c85d70b654e1e26483f490170f7c405534b8076056c9a5430385a64df2180c30106b60c0a9c2c5cb0efe18ca9bec17f26f94e0e0bf82cb03a206d4999861aa703001c0018128a6ff000c095537d8bce015c0da537b8db21dec3b0441d87c21072161c7430e8a04b215fc2c306a60afa9bcc78f0af60ebc3db9377a47205aa94fc06f253d2e2e1bc837306ea2e2a9bac5350a5e0ee43e14131806601f400680b6825b04c4007812ca6e71d149765371830a00f40d1472586560c94633471f81ca041a345c7250b3a1c7a343c68b0b361a1a9b7c565093d4db63c6855d01424c1432e82011192206e456881aa6d7179430c536983ca08da9b3c5db03554d9604680b2a6c70b9416f836ea6c30edc17d535f81ca04aa9aec4b1095235ba46bc2370f1e235a9adc2a5020d4d66072810ca6af040c15e53558c7e1a229a9c08d018d1d8e04680b68ebf1d7c2d1876289170ecc245535187be158c2b2840a906f236c1a78845106d4d3e16b88d5105f22ec417534d844608ac0f480b4a697023405a534989761b8a9a3c853115f22fc4575345811a03229a1c18903d2007a9a0c2cb03694cfe00885b2a67b17cc207c3d9081d4cee1ec805b0821201e40388b1914622c299cc27706dd4cde0c386010b654cd602e9318a6671aac44a4ed390a221aa73cc1e704a90a36769828d1cf14cc601c8408a65f16cc3ca86df0a954cb62fa862ea65705f494d819aa6530de43cf43f387ae0fca428c8bd10a14c9e29b8549092d065e0be81968f3f1e343cf532580be01fa991c78d06fe1e7a98ec79526394c861eb85bb087e0fca98fc20906dd4c7636d854aa63716ec2218618a633079c04880c6a62f1c5c3d640bd81ca042205cc0b9000a02f298ac4a701b54c4e2b583f9092d4c463c985890eae1f0a987c7c105d20972986c3a7023205aa985c62b0da94c261da87930e761f0a8ebc39f23ad4c1e38987010b654c161c1865d0f454c0e1bc85530af2163c1e28887111221023d7c793076a161c3e185fd071a159c3d7863f022114962c393008917079c130825a890b1214292848aa493157432a9248a6031e4c1da87c4a5ff132c0aa52fd8ae21eba088c7910f5a1ebc36c85d10b65042e08580070221021e0c280370bb20abc0d44085810e000c04252fb8086101297cc015001e0322212c06d08494bde2c787b925eb48dc44047e991761fa2212c3e109e2180c21252f387761f1a978c5cd08054bbe0c382e703894bb61dc87c0a5d7061c2fd81c2849b024412680c6a5d30e2c0ba52e78e72165430c52e58b9618ba971c1790ad205ca970c27f06dd4b7e2b5849aa5bb1c443c3520f84ee0bf2535ca6b018d4776021810ca3af0de41e24aa39546475c3b691dc95471ddc3b8920e94d7005409543c987922a8c0508a6aa5b7039409747c78f261f1a96cc4b90a954b5e2e9849108151f3e3e788b2a5ab176c0228406a5a721fc42752d1825200540634805917e2012967c5f925914b36073836e812f053404b4873848208ec1b74871914621ca3fbc8710fed107e1f0841ea5974aac23052c987c21082963c5ff0c0e095a95fc3e1257d4ade95b87f6a58b1a3412d47db8fb61fda3cec78d0f394b0e064801502514b0631f86a4a57f181c21052bd8c0a071295dc0e902514ae60728128a56f234444052b5820203ec00f52b3829e05d2958c5a90e394abe2b584d4a55b180c955c3e108494aa694e858ea54f0f843038424838f061c30381c6913b22d444e52a58db21c6a951c565092d4a863c887ae909322fc424529f8c0e071240bc8c5102d1f6e3ed88810b1d4a76461888290e3234446047d38fa621c294dc84f10fe202294cc38924e94a5e41588bb0fdd1f063c987c0a52b212445f8896a527053406452918dda0dfc3d0528f8c1e063c899528d8c7e1a0a455c8ab0d794a2e41588bb118d4a262fe86a4a50f079c12b4637899e152a31ac6350b3218da942c5a30b521a92941c5990b361a92940d233119549fe04c864b24e9233e2fe875c9157233c46888a68fab1f54455525b8702496a93ed237118149ae1be926aa4f70c1493cc36304bd49de0c4818b06dd49d60f38226a4e711b42a552718f220e5c33f87b091171e34445526f800a0322936c065019149ae3c685610dda1e82927c39d249d49a63ea87e101b5499e41e87ed918a1fb23f1d25307811f5e3eb87e2a4cb0de41ba8bb690532314414526387c60f942a55261853a495a454c8a90d81497e07786e509ad497632b8200a4b7158432b87a2a4b309dc92bc1e7071e0dba92ac56102a9494e461883ca4a308dc1a682d6a49f09d416b488b8ac21e82405c5d708111ab640186ab917a202a067c6ab0b421ab2066c0cd001a033a421c8db07821f663ec88428f971f2c445859691af1ee446b8823915a208a40fc8d1103d4936072801ea49712e426b52498d7a1e8c454c8a911872314461524780ba0322922c3a124870f14920c16d247f20ec91ec8d10fed48ee0b6923991b21ffe44487fea46f23444675235919e234441d52338fae1fca5e0c7ed118a1f7a1e4c09d013e2f021e3c3c9067e0f1a918c55506ee0552917c46b092948b6188839d078d48ae32483690a95) (ReplayFast.packedGroup 6 0xfd2a34c11b023232faa33c3510609519601c94638b9a101aa30c5e70be64542a2fc2770575517601c945b80c601fa871c4e321c551660308080a8af17dc3bc93f4a8ab09f40765305a60a44c2a29c4d50a82125a30ec06125fd186e27284e722a9164e30e85930c35202e268880aa49f018c20f476f8ede493a948c063252151462368096a4f70edc93d544f80be4c94a26c0070255512e94a9386a87344ec23c8ff0a82f4e1c2dd802f112e21241fa53898bca103a9c3c5bb0c2d4e0e23c9320a6db1e2c36c8788a6b7009c264847907e14c5e2e98406a61f4a143ad5305a266074489252ff848a4b4630081c2a587181c21152918bf2108a427c5d1109d49762aa92fea4b717f4a0b524f8bce4e0a924c78d249148ae1dc930e94d700eca1c48d187064db2462c06525a122f60328a6a9177019496148b78f2e48aa45ac38324b922b602e807c914717d4a00489387be4e22448c0e726b5223e3c6930491131e4498b47af8f5e14923d2c78d0f49066e0be819a833305f40cc43ef87ae0fba1f8c3d707e10fde1eb83f6910f0c2492741b782fe06da208c3d9082106ce0bf81b28f6b1e3c3da47bb8f1e1eea3dbc78f0f6d21fe3c6925a90fb1e3494847a18f1a1e82209c3d908251e8e3c687a28f731e3c3dc484588864e1a400c84510011fd642287f4906b222441a48679112221a41cc88910cd1f4641c87d088d321fc23447cd90fe1f3242cc87f10b12196456886490bb22b442e4813915a204a3f0c8ad0fc120ae45d882a9067231441947c9918a1f22431c8c510c5217e468885e905b2344416487b914622da436c8b510d9000645e80008b2f224c2cb48799122165a43bc88f0b2d14b643e852c90eb21e4296485f90ea14b241ac87b0a5920ce43b852c88d3217c234434f906a0d3a3e4c833069d00063e480008f9b1f3400047d18fa200029f8c5ff08394e9e02a93f0a6cf017c9ef534980b64e9a99ec18526cd4bf63ca9348a5f7016c99e52f18f224bf2977c3df25f54b5e1ef92d68f8b0f7c97847c380d64bba126c067049903b60a580ec8dc71e5437141f1831207c23dfc7930f7d1eb63c987c288e31e4c3e241c3830e070a0e0c18703810f8e1f1847082cb05240b241ab830a06aa0d4c185035106960c281a4834f06140d341bf830e06fa202c3df0809102e1ef840a8c931e5c32447ab8f221eb23d4c7910f55130e3c887a888470f84211428183160a021f2c3e50985068e0c281a28f631e443d8488b870a222a203c3df080d100e1ef8402a57b01ac95e489f8c06227a9d2c06b274902460c48090a79f019c9e7531187724c420e3c06f038d4b561ef92d4a4e315c4938544980aa016c823544786c60d7417e5445897213caa21c6b10d4950562219414a8831b643b254138c060bac9bd539f898a4e7a0dac5e702fe504c0da422b854a0dba112c22506aa08aaa1fc74b0f0d50f63598614a877018c9645387805e4e1aa1cc15b286f041ca1ac015016550ce2ff92c8a86318fc340542f80c201f29e5c5d3279550b619e942b84de495c138542980be01f2a13c26f04e249661db92588fe71fcc1a7888910695096141810ca84701849db481190722042a10c46d0935507e16d836ea83b01f4a0dc005019550669998616a82f0f7c36c93890d421d92a0ac02f26364a549c35413a666186295ec18705f24af2937d26f00f94e369c68616a823061c174860503814ede0c393b6a77f1dec9df538787ae16ec9c3540fa4ce0efaa03c3d9280d503610d82709137178c44d540b82fe08bc0d943f587ae0fd2973c17f03690246321809091730e4c1b7489b913622e4973540982b6041a94fc187253d501e2728410a53f0b9c94f540580d24aaa9dfc6d90bae4efa9dbc605276d4a9e320854a917f083c1b744ef80de4a9a276c4ef09d9227e1f0806d09e2108a446c6950b2e227c45f888ca80715ac26b52f78af64bdaa00c6c70c614ffe0a793fd877a05ca450c8b511414fee01c807e90632344418834ea7f30f4c138462d8bf218b29fbc38f05814fd636c875aa7e704241fc80b4a7e317ac20753ef8b521aa29f6c03500fd10861f085f908ae10829f5c187253d13763a5830089b3136429884dca683016c9a053e987120882204c3df08114f9e01a807ca7cb166c35453e38bee18ba9f0c36304a94f7e019807ca7bb00cc03f53c188b24f029edc2eb025d4f2e1ef803f27954f66175812ca7af0f4c9e853d585520a7c1b753418bde4e6c0bf9340a7a7056c05a53d182b605ca9e7c24325d54f362d285a7003d4e6e9cd8858a797124c203462d8b9a18b2276c4ed0a9508f60ad803b0169024611e8209012207c29e4c73b0b650bd617782f506dd4f1e16e82e306dd4f161e9826ea78722fc4468596909f1a0434287a7263d07160c381c48f9f1f3c42753c18b9a18ca9dfc4d105621c829dec03b02b6023c10380b2a777005405d53418be24d029dcc63f0d0918b6229862ca76f0ba40e253b58c7e1aa29d9c6c30bea1aa29d8c6c325814ebe3f687f8a75b07bc1b753ab82c6043a9d4c02526614e9e0bf85f303694e962fd92eea747056c01d80bc8bdf0f642f784e30821085e10b820706dd4e864248852a73f0ac4086539d8ebe1d842fe8524a73721fc407489990b2226430a53998a7612529cbc21b092602da9cac5fd0eca4e4e2d486ae9133)) (q (ReplayFast.packedGroup 6 0x50960e281c3035249640d354078bb606a29f9c35d044d4f5e2ed81a6a7a7084c0d3442180c610829cfc03703454e5e03192cea72320140cc408180c6115c040538f806e01f29adc1f304e14c8600a810ca61f00c41fa8199098a509224fc5e703a606ca24cc4990a66127a968c6770d9d457612892d0a1c713948715155a8964e0a8a9c5e5271d452e02c9406a28f1bec2d951418dae4cc439c887b109900060009056a27f050c7e9505389ca4362000c00100c24f7c8299158a1c30f4c0bc50dd841e436e321808ea1ab0ec41ea50ab9066220a853c2770571428e22d8039285d425e30281c2a09f07bc2d9504d8e221c3c2054ffd89a2102a7fdc5e50b764e427f9c5a10d013fb6323808f811e07c230dc61b21b9211642292950c2939ae28e8e6a9fbf17f49874001800244e2735c5071bd538e6941932c9c6f17d42e486c30c5d21b62e4862e8003000482b485582e64b8c0b24001a2b200047f640e189ca4352000c0e10002021422c8767084e456482685f325f6214c42a885b109221b440880d31fe63fec735803500fa00340078e370d621b2428e84b308e611dc9e98ff89c6f4bec42988490ece38dc0ad93d301660424239821b098a0fbc2e090e127ae04f48a04e379c7238dc7ef813d21463fc2735c7670be64bec429884910b620440698ffb10aa21b473586b10d92413c2598477215a04dc8704e6b8be64bec429884910b620440698ffb1ffa425c09e8137214a39b473590a387a60ceca13833c9ffb034c97d885310924d6a7fdc05300be4d9ca148007004204bc99882c51ffa06dc2e5822f289a3fea7f9cff326ce436c09e913b27ae429a827c511094e42bc01783f0a09b021422b91569fef17249f140e180023fdc0704fff84361b2a7fbc08522b2103422d803928523ffc86f813d227e034c09b8ff727ae42aa7ffc7670ee641341e9833d21ca04dc85782b122c50386897800122b203848a8806328f903868ac808501c21dcc3b6904d1ffe437422d915322a93ffe03193df20a53fd6031807c81c31db4029817f00be4d9ca148ff5000e04bc82682eb01c23ffa826c777228940ce23b93209feb044c8ab8455228e1ddc3b68773229644ea000c085084e4564000845708b23fd4823904f209a51242f990a3206613942088853109204dc814803500fa003c09e904b22ba4f5c7df515d805611e499883f1273e4152851d36728523efc010803508f240a426483f12003211c42892fa9feb45647fa8feda25a43540698fed027a04dc89393d721453fd60008ff522b20214213939725f6214c42485f308b24fcc0699461006a01f4006800f2002056c0838109016a02cc262847304360fbc2e085c321c2457427287111b5d51868ac8085084e4bec4298849272e11642f993f301a64d6c84b8137215d5136363932ca8730f4c7f85097a12e00bc26483f108e611dc098821b21c14d6ea3d935aa7e7216c40888531092014c02f93672852001c0108035025e4cc416281b7045e034c7e98ffd1ff613242e586c7265a0fc40a1877f28714d6e7ef935b212d4e5e0428459229d4a1610d8130a153172c2fb87790c5d3fd6042800108ae3fd49b390dd027a44f41e9813727a242a28a6c5650b213fd6042800108ae45640698ff4a25b017ca26512b87720dba829c0d3200122662c681748003000482b4857823233420bdd2850ec90006042800108b6109c8ac817b225644a402a85e5081e214444a9471225a034c7f6821b092604c20bdc0850002116c01c915928c2414c0bd807d001a003c02f90df01a63fdc09b93f3215505ee01c808500fa0034007805f02f50a7e2b384c282f70f4c213915901a605ec44c8137229a4bec272885710a221c444a8521098a51c49cb810923ba05240ad829f056238e47fe85b90c2a1ac435b826f285609247fd514d9fea4fcc8544899a1ba51d497d85b70d7222620bdd15901a60f4c2c684b102f6453497d8851112a18542db9475026e4e5c0ad9000a72f42b49cb8fd2a29b43747fa815b229951d67ef939721c151ce2c68178a7e7056c9f950538002021422d803920a644fc03e805f28e9414e042800108b600e403e805f001a5184213915920a644f497d8851112a034c7f89397228251c62db86b90c29414ea309052a8df017c9af5053884e074487282c928dd0006897808508aa018c21391590002414482685e70b764f7c7df93831092225c30a86b720a6038e2ff92aa8003038c0428063084e4564a3b947127ce018c9ef805302fe51cc86f90ab00023fdaa39c5e728e551ee09b8fd2a8e751cc2dd83d328f551ce4229472a8f7212444b86150d6209c40b992e3072a0592070c3d701124e0c01580e1108d51de042845500c651c4a3b40e381c6018c8ac947b28fb4f7c0698ff6a8f707448a24001805e022423c8000a8f3217c3f540e3810a1154213915900c64f7c029817f28e251dca3c90df1fee0224015847900024f9c855400187ae038c2648001108e0fc2a3cc0630bce4c6ca0a889710924e0c9f38fd2a8ef4f9c85390da81c30004070812aa8eb04f486f5473a7063f4aa38c063289b513403e54138ac613529dfc5630a95454e8a993bf229b04dc854514ba1b64534a09914a823f047c000546f80a64b9c407885925f6455aa36c5bb0eee06d2853c137214d03f607e80eca70700ac9c1546b8b86) (q (ReplayFast.packedGroup 6 0x3a347038e0b0392384a74bce972bf6387a749c601048a4ed2746ce9303aa073c7464e939d46072c7494ecd9d9a07647494ea983b657da74bd5fd1d52072c74b55fd83a6076474655fb9c16073470355f983ae076c70355f79c3e075474b55f58baa087c0d355d1829214fc29b95d0abe73b3474b81c91d5157c6af881d703a23a32af8ce93039a3a8a9f1c77d27c557be01b9554abdb1b242e48684a9131b242e494888b57052c0a685ab0b5a007aaf5c5fd0d51555610a9554abd300d408454a18bb25282356c6ad032d579e0a5814d030e01bc00f55e5806602d2af1c24b01995786a5081a9055a135aaefc58302d957762db81d30c2d52162b083850f45397691f83c29c8f01bca424e2fa76e13da701ce031bff37fc06880d31c3537fe6ff80d51c8d380e7018e2f01ae3972aedc14902e557662c1951d24724c32aebc5c90c61575608c8c00aba718fc9d955d18b2205d2ae7c29312e5573637d86e2ab9705240bb55c98df61eaaae3c14902e94ac69588682ab8b0cbc15e557b808255ea2d4c5a90d11570e021871eab8318fc99b55bf8bc61db430c55bd833a0882addc7090f554f360a5814d279956e61988172ab6f168434455b5a6560fca532ca65013e2ea276dc3a10785390676d847d08ee390276dce4708fe3b6aad9c11b02d122262b68393111152b6303806f295956c60818334834b0abc0d255af8146055aad6c6630cde16caad5c5d30ba2134aad4c3990aea560c95086fb2b31569e3cb95a58c8a152aad1c189030e0952ad0c55529e1567e082871109b156762bd878f0aaa20caacdc4b909a955ee15b957aab3319b433085b28e2b1c0c38a85b2ab2f01dc06f55958b461664390559388ca11742fc92aaab231554ac354db8752536aac7c16510161262ac6c621082a116aac5c5d710161024ac4c0ad02c9080e2a0853b09ed07fe101834303fd561e1c0809d02ad56162b787092b05547e3c6951eab070e643d5416f875e05baa9bc5752a6d56061ba9576aaff1744341957d8b521c8aabdc5d9035555e63a1825d8b121eb212cc25d06ba0962abbc1e5040155d634f956eaa3f547c3d155738fb214b2ab8c5872adf0eec238553f8dda0e0c32b879f118e2324415881b2a7d55b61e09235a46a1edaab5c6ed0dde3542ab4c5672541559e30281c0aacb13040765563871a4a82ab0c53109ed557e03381beaabb0ebc2c187b8aab7183c8dd55598b124c02aabc37b031e0c8414d55558baa069aa7dc0ef29f5554e2ae87a2a96b0794a5a55518f1e1cbc13a88370f6d553e0dc8338aa9b1b84a5d416fa47205ba962c0bf2589552e418881503f955264128236aa8f01ac0df5545a27246f4aa1c5d5034955063a287ac904b1ffc412528ba5160a5aa9fc18f03fa54f61a68296aa770694a9cc5d90baa1ec2a6dc57b29b554de1cc92a0911f1574447481986ea54d441e83c106920d1c100829910562062a9ac817105254d2a8ac6f32a2954d6100834d053154ce38587aaa77317449dc553183724d82a97c7cd0b2d54b633886650b6554ae1d195078afe541aa94c3a30f6d538e46694e2aa4f0dfc37987a0aa230e5ca88552586320f02a91c6930f71548629d849aaa3f20d4465551d8b065372a8dd2530f45546626b85410935545e1cb85670f5520e641c8480aa2b0dfca7787a0aa2720bc3fd55118ace53daa87c5d7080d543630081c0aa17072c8b5550991861e82a83c72d0f6d541611095038baa06a2a80c60f0d8153fe454879ca9fb12e427a54fb8dca0af2924c4a9249153e637586ed18dd53de33a92a0a9eb01b495c48ab91561ee20bdc5fd02f548ee1d7923b0f6d53ce301841ca9e303c40aa54efa5160a62a76c2c106c6088aa75c4b909a553a61ae8222a9cf156437587a0a9cb14a424354e38dd6222a9f7d39d0bfa4fbaa70c7370f6d537e08e82d6a9bb0ea4a6dc72f0f6d53661448830a9a7534c241415986f6155c05180f702b1535e94194d58bea18c23f3c7e7028d534e43287f0a9a3180ca1d48399072232aa67c5d9034953361f1854a8fcf1fb43f354cb89ae134ca64c043262d531e02081a2a98b044c39382fea987173c0d2531580da107a7bbc0a1018a05b498a8f598fc21ff2025c04b1eee016c02c8f589eef012c7bb80571ec1012e025804d009e43aaa60c5cf297f00dc0d3529188ae4a42926c065249952f62f981b291731c8438d8277117152ee0738280a947528c1b754b980ca04aa800c4a9200152de2c387aca86701a4a19546b899a51aa8aec06722b952d64188815040152ce2d193eea96300f40d35001a0020fcaa4fc5db293d52560209494a61f171c98754af8dba0a029d5c03b275552b62ed8045284952ae02085d9056e06a2a54c03f0809529e2ed8045081552960f8836ea947191c0f854a1855e06a2a4fc045081152761219352893f08bc24f538d8bc21adc9c6549b87160592405c04310155266243886510e9525e0ad9364a92b173ca49c2ad03515236147948ca92301b4967548f8b8e0fcaa46c5c50331522e2358648a91317e4318548784ee0bfaa42c6070385520e102836ea837506c03f538da71a103aa40c3f3252a185a9eec06127b951fe2ec81a8a7234e4444b547d84ee0edc17f547b8a5e13daa3bc037010551d61c79274a8c3173c0d3544b89920fd2a24c4e508621042a13c5fb0b9e) (ReplayFast.packedGroup 6 0x5ce61a183beae6f17f43b2573581a23e5a979c6a325e55cce35186a124ad5cc632c8d92ae5f026405081650ae6364ab96c67704495cae9ae8db4ae53031483a452ba47a0314167852b02d95c9eb6f9606a4c7498c0885725986e06bc66e57238ce64bc2b90c3772c0d5c7e5af81af188d5476a8e8b94ae3b4fac27c571b882e13e2b8cd3772c615316b1894c502d55c5e298854109395c560c596c0ae272d6caa98b2ca58b557496295deae231e8c940960eae1f14bca90570d8f2e07ac1b7570b871e067c38782ba859f48f440f82cf10615476a8e8be8ad37160cb4d56b3ad660372b84c6e5057d5c1e411823898870314621570581625af2934c83d0789490e2c09242903b49a43fe47d78fae2072b81d66f1b555b6637296d8ae035b841df56ff875605b2b7bc561070a5bdc0aa42d984620d3416c56fda316446416491deab1303fcac456fb862606bcb7cd0672abe4592b37c0c5075659bab7bd28111155bd640d87f0ade719dc36556f1951a581c66656efa6a6000c3b156ed87f2566ab21c38f0416590ab75c38f0ce2067c11456e980d6070ab73c5031ba95b9640f87eaadc703e407f801eadc348fc0b356dfa4ce0f12b40c56b2d015b7691f83c4adb70e841948e5d2c294d5e1c89356adb3192c3cf56b184da41d29f2c59927c959e6aa98bbf2cf25ac2b6bc6e50e221e842ac8dd28bbb19f42ee56d587f65a1a1b4c36306aa0da482756d386c60d5415d56d18236338ab65c6e50e225b2ab67c5590f455b3613d86e2ad971e7c3d086570ab22f52b64c2bb057a01040d356c78cae2efab62cd8f2cc22f9ab61d6872d6a102ab60c279003d5afe3878782a4af0e3c92b927704f616cab2cc56b07f2596426942cf84620b3c0b356bd8ae60592b5dce8f05815ae634f86d2ace71d54b3956b786de078c10056b5ad0e000c01c92ab08c55ace3eb8840ad6335ec4478bd4ad5f095cb51825aad5b11ac23681f0ad5700fc232504fa4ee413c1b756a9807a5182b53c0cd2d2641d2b52c1ad03bd5a8e03381c4ad4301dc06e569f8c561b4ab4ec27b06dd5a6e062816cad33048c0b35697818a311284ad08f0ee64252b4ac36f24ee07ac2d9567f871e59fab49c0c518555a4603b8b5cad1f50a4182568d807e102ab45c1af22e95a262e9968788ca116c03192aaad0b01840df568381a64032930c1e7071e3b149308220ad030fe424a567f844659f614e836eacf72d1c56496798ab2195c3d1567782060592b3ac6a30b6559ce3a785b2ac8b1974b22567183d6522ab37c58102d959b691e966b874205b2b34c3950162089ab33c0c52ccb04640b356638d42522ab30c379111e234446683492cbf1f641e2565d83d619229e9c03d27a5596e091858102d522a632a84a91152554ab2cc5410929595e1c7810301620592aa9c6552aa5594e0819652acab1584ac345dd87f61772b29c3f909b121fe43f85612502561ab28c325078d593e2d9964703760bf2b26c6572379592e112822903ce09bab24c64306dd591e39f87490b6559160508200ac87056c15c5641871e098c0cf81e7044558fe0509596ac3f1a6434e85b2ab1f15ccac74f7787563dda800c4af2001454e2149152a5ef1e3c97b538d88664e32aeec5e72bb9455621f9154a8db110ca364ffb885a3feaae2c7112b89562e2eb958aaa470eb4a9155b38ade587aa1ec5e1287954fe2c095b2a9e30c84a9f523b8b0648eaa24c37d29e1016602c9448893f013424f544b805e512a234c3db08d158f61c095aeac63160cb1854e187525382b09c3932c25583e1c2960ea93b019ca4e548f8062523aa5ec05b297906962ec81a4aa4f1564a9353a9888a4ea2a35c02f28d521d62ea8874ac0b0a94b024ffd8bae3ff2af3c3e12bcd4f5e02293d6aad30e34ab455838aea560aa32c45928c94b0e03792c2a67b011499e563b875e48f491b85832c6205ac393811309ed58e62a884a50b1d54f6a9e81faab5f157cad756378abe503cad75635a5aa4f2c110563382020592ae2c27702065712b18c3af0f6d53ee1c285610fda230c0aa94fb111558be2ac80f3070a0552a70c57f29c158b639f87492b5958ae2bf83a30e5a48d4b0c56298b0e0ee43d6562786ea0efaac5c4030ae6562ab12c55b2b0d588e2c1923d246e05ac16687b6ac0f157cb035621827643d2b0fc1032c3b1c4426b561b8a6a0592b0cc329078d49461d383170232059c3fe87fb104620bc928561782da3d6406e56158b02046c0b556138e161ea2b08c37929cd583e2b08156ac1b19dc113504389c6410ab05c55f013e036c3ee87df247a218ca72816cac1319fc9785607813e055a9e4c3bb0d3e1f029ddc74127914eae1a6839d077e0b1e163823090eb00f410f81aa89231234248854a868b0d1443a41638076058c9dd93aaac0b039ca57530f909220149874ffd80863ff2a1ec5b72879580e22c9396a8db0744a3652db80be4b6ab00d04920b2072c79a55ff875a08daafec5ff0d494e3602d938cabf7000c96455f987f21192a0cd41903654aa62e380312551065e01885c7032d57de0339344a67f004c99f55f58bf618c2954c3f32536065a766c53f06be11c2754c5bb07e53a8e95487a29d3f0cbc0964e8f807a57d2707ce9f1d1e072c7074e9380825552746c0452aa9384e3628e929c17382c7548ecc9c17384cafc8e1e9c0f)))) (q (q (ReplayFast.packedGroup 6 0x5bae2fb97a30eb90c56b75831523395bae1d38df5188a582e0d79706988712a4b054153813e054a033c06718860ecc0bc560d8ab21e72adec3852c0d4dde346955c9887019c62183b502f149561c292549887310c0bc52618c3e1e22621c0670796310a834cc49180657646224c43a4c2310c03383b107360d741ad8db9071e4ddc6018cf3018a160cb4d87f90ffa1fb43f0960d2f2e2c041cd835d071e01dcb0b80d90132089cb7596770cee102c66684791f0241a402e95bcac1b2a341c2960f2c1a5bc2b66c4bf0e7a1bfcb66560d813258329bbcb3b00ce0d6c189807702324414baa8f96a4c3019c1d897ba98870f34033480986264672033c06702f116be1d7858326ee5572033c06703ce0e3c13085af101205d40a4976f2e6618040de848b268a08846219260ae670cb40c3826103ce0714b5780132f065cac8dc535d8c7e59fa949c07706263e4a2d7c06704c2079c943825510120ccc196817502924a4cb20869d0d3216bc99f80c9002e0064bc1529380ce079c0ba976f04aa4a4c02e80652ee22c045ad811926ba4462949c1e704aa4a1cade92932ee226964d28b60a527079c1c7879301924a4c9a280190442067cb995779875e5de22d7c5af0b625e0aadec38f2b794c6613b82fa9013019c130979080cf019cbcc880902f20ccc1969685282254340df806b26321f045b08cf300ee04647ad5319aee22692919c119206d26965ae95d9160120260bc979900ce269440451679f1e017483a49a5865a2cec669807702323e3c02f90f892b30264919491d9f1e42e409990f890135e641968067071e05d40a4891d12b22cec03b8809180603148b3979b134a3cd28b3c38f27be088498c90749013019cbcc8b3b071e0cb40ba8149123a01dc199895903e60a0c40491671c5a0dbc98c97cdad263cd28b3cc45071e4f7cb3b8517186d42c691e9764934b4c641b74959833a01f4bb88b3a923b0e3c0f9828303160d8c13c829d04420294055801f12b2269448e8077101306bcbe5912527ce021403e90b1084e008401c91670b8e066c40492d328955c461c285612e215f2e0d78f72af9304dc7aa57c7919a1e92bdcc20d06dd5e6e03b8e10ae7f5cfc7c7579982f2019cbc8c38f07a9410e821903aaebb384475981db1d755be6b498f352df2076c837574f80be04a2b2bcb5d2c87046418b9067118a43cab0dc3630441438619681789c175d747be4067a1c2019a621c2ad2c3516962b7965680cf05e41339643030e5e4413b8b3b0b4a0bfc30281c30026019c0308c429bff3cc479b81d71e75310e13b838f188637fc317819f0b960aea6ffcc4304ee0e3c70587792e1a0aec1098e02988709dc1c78dff2e1a382cbd296d306de310cb4b82050c1e3ec48f181d522b5382e13b97989bff382c1098dff2da51696b219791167609dc1c7806b25d6070c2d2979b02ea0524bcb97a506de0814ba79342af4b3b6478081db1c595e76302806703855e46b21817904ce0704a8695672d0a557c2fd97912d265b4abc8c7c12f555b4e7a0908f03b641f2b21d7b904ee0bec59d97a52eaa590cbce8c44ac870e3cbdc827702f22cecbd2826702ea052417d975505fa1c9cbe387930e9e0dbcb2182052da659dc38d85cb2f4e5e44b9ad73520295f1ebde97ad188648eabdecdfb2f3b01dcbce57a584ee0bf417d873f0e961d2413b970b071e5d540ba81492e1a4cfc09597a5003a591abdcd7bd16765ee46018cef018a01dc19597c5a0fa50747cb57c38c5e4cb42fb87c0af830e1492a94e38fea538abdecb3b2f7a55e409697c11806338c06680c502364112be0c3132f7f046488257bd82f2099cbddcb3b2f5e5ee603b97b786260464882976d1f2d5ebebd78c02af6b0f942a557b38ffe2364b1857b18b020ebca70812326ed5ebe6768cf32f5b0eacbbd57ab95b22d6c5808b61074a5deabd4d1e32f4f5e7c0e881cf1f615e9693b80771c595e8e2ce862e8fcf0e143f39254af430a8c1b75755871e017cbaa807caf3f45f47be81d5225d48ce919960eaf3b0cac7cb579b871e50bcbaac19d2ea95e66b859646af2f0e3c0ce80ff0571507602e941caf2b09dc3a282fcaf271a3423855bdab7a01f2b83c0c52d361a4cb8387fcaf233b5c83e836f00ca4c62bc7c3b307a95de60f38255250e02fc34697792bbd5e36a8695670f815e2e0309096af13096c12a86012f0f01840e255bda7be56f2bc1d6410d321a74bc1961eaf0b183c19591e323ce17d435357838f2a495abc0c00d01695dfe2138618aefb0ef40bc577b8d265a6cbbcd2392ab95cce1dd9732aeef131c8e55775984a06bc666577380ee2ceabb8c0771f1d5dbe1c7970501620ab4110576da70250a2b20c6712c815dae2218f80aed31ff4062882304615d9e08c82d69bab147c28a8dd4acef15bcb3b57658b064c32bb1c55d08fa1e8abb0d567038e06fc03584f8aebf01dc03c8b1caebb3dc40e68fb0aeb701dc7cb573b84ee5c2c92c87952e755d661ce831107855cf6077973caa3315aca8c575784620d3416a5755806a0ae2ba9c11919e15d46623966719e15d3e13c80e505715c7eb8f8cf0ae9b0d8c160574b86f21e82ba4c70b2b055d1e40d87fcaa931a4caa45745ad362ddaba1c83b078d590e0a4964306dd5d0633a9612ae7f40340689074ae7b02640a8573b84ee49641db87972c9d) (q (ReplayFast.packedGroup 6 0x2543628f75260209cc13b8589025a3dec0f283ab2ea24d5cb814f7b95b2300c08c83132071057e3ff834e812b070c1da96930f2657fc1528c2b03ca207c40a8db907560794b4980cd02ea019c3c683832c8a02541398277069e1ffcb338cd2812b0e440a482bb057a5b241b793d702b6057c2cd85cf03e2003404a93e7093a5b4c59641c382ea0e4415295ff0386019c7ba827306b609dc1ea86c91ef607941d597d72ea24d5e3fc878d07061f227bdc78b20d13dd615d85d52d91070e7ba80c502ea0e441d595ff03ca0a940338f7b03861fe43fe87fb104620bc11b868d26ae09dc15d96c90b9e1b2a9abc817018a07940ba839100ce5d443c683832c8a1f24c02827305760af49eb815b0931070e062969b02ce5f5c5b0811304ee01dc98c979d05fe18140e180611e813dee7ba80c502ea0e441d595ff03ca0a94033835b07620aecb6497d70b9e1ff441182370d1a0f343664f75854a57fc6238c490b0605d41c8806715b201dc7ba8f7b0ff21ff43fd881710261fa49ab827705760af40c693d702b6583424c8c24ac1b028432e81fea6af300c83481190626051c07782bf0f16063430581e09ef70ebc2c1976502d658546018113187609dc17f93570e9630dc28b8c449eeb0d6c1d882bd180603bc08c930d062635ee3fd87e9028d0a960ba839118560a947ba83b52a3a1b14b4993010f8214bc29d95ff03ca1b640a483910f2649dc2e8864b0dca0eac40f87dd11823dec04c80a12cee1c6c6bd87410cc6224c24b4f7b9ef60364ac7c07716bd35ee6bd8d930ab20e0c3d24f7582ea0e443728c2b054a192c7ba958f013259dc05080c503ca0eac2e8960d04ee0ec4c0087fd104608c40d682fd26321b6438d874b0e925c942b9866302ca4cfc9af57259af6140c6c2560d818a07941d597d72ea21fe43fe83831186208c3d282310ab25c92ac7c0c503ca0eacbb48f7b8706080440a881b247a23240b685230f493dd6615817507220eac152864b00ce1b945f58bed2e8a1fe44618f7b013259dc7ba4f7b9856019cbff4f75ac1a2f52152cf7b02ea0e4403380991eea1e4c1da95ff014205246b7857302ca0a94ac7849aabff019c5e4558fad5a0dba7bacf7b2bfe028461581e502ea0e441d580992cee0314ac7975704ee0ec4c0087fd104608c411b81ad0d1a0bf436c8f750e355d5e06283ab2fae26943fe87fb104620bcbab8cd2ab1f03141c883ab2b1e09dc1d898010ffa208c1189809046d563e06297d70ffa1fec411882f046e1a34c0298032b1d6016596975719995f5eb4d966719e557fe0ba8c2b07220eac7bd80992cee1b940338beb17da2f5406297450ab21fe43fe88c3104657fc91c83b10f425bc41a197d6abff019c0ba83912e8a1fec41787fd10461f843fc88c3013259dc5ea8559018a1b940a49805159201dc06e83cd2eae2e5413b9807046257fcc04c1ad0d1a0bf43bc86cab00f02640f1834306de1e9429a854708fa126c5df5757823206bc1899756b00b0f541d88b952df62b227bdcc2b00ce3dec1da96931792079440f87dd2ebf5dcc06c4f7baebe30ac03397ff2ed20e0c0f283ab018a14ac1d88f7b01b21f7491e98009ef7031403b8f7b16c114ae06283ab0a555ff63fe96f110465f5abafcc2b300a019c61583b52af25a4cbfe81e52af20eacb81881f0ffa1f74baf57fd95925ff4b81580580ce0eacbff81e5018a60043fe87e12ebf208c06c82372ebe1a34c01c62b0d956006b4d8dbaaed30eac6fe8b5f2d360314bfe5751aea25c7cbb457ff87562fb456480c52e8a5ff603b97f28a5714ac3ee80d900ee2692bfdcd95199a57646c857f9999a2cb406296faafef01dc56457f5a1b60dbabf9cf5901b15fc646c87ff2c295fbe91b9630afdb5bd410057eb835a0bf2bf4c3a307895f9e0328128afcb07940fd57e38c561e2a9b2d25307894d4e9a9800326c95f86929888aafbf37ec6fa83ad0d2608dabeec07715b15f6e2b58494afb3191c1b757c181e65f02bc9c3a5075a33ca40fc3ab247a207c0b682370aee5e4a295d23d0a565a6c67957d7835a08c2beacbed2f5a2f9a7bdd6f12d3606b47bd551d876a0f5291ccbed2e8a48e4a8e42c78ff21ff43e48823058d5f4e0eb916aaf8f1fd4be3579d84ee4c64bce82fe9ef720941184f758ba2172c3654f6b9eea3dac0eb8f7aafa314bc26a57cf8a8614d426a57cb8fe2206c0ff57bb8fd60eb491e969aaf7337d428b8dd2af3719d4a9b57839782037abc0c55b2f355c96b928b46aa174f7c0199780a2675e0c899950b1f0d5e0ebc181d303b24492bd1c07703bd5e6e07981549b43145c6d0579980ba018412a406780ce05e2baac0d11efd53a610f8164917f19d418ad4e907a9019ebaa831500ce571c45f8174af2f01dcbe548bf8f220e3c2ba95832a6e0ac415088bf02c95e467c79175039644e214ec38f053a5ee2bc1cf6d039a3dcabb7d53702e95d561e58315871e0c54b8cc3b304c20f5218ac315071e0ed4b8c83d4862b0c5459d5733a7ce00d40078108862b0c54b8cc26700ce1e441c79609079a05d40a485752b0654dc334821b109e0a940b2555f8c021a9a18ac38f07aa0ec403381752b0654dc38586752f5e0c540d783132abe459218acc49062a300ab7cc5fb0c5d5bc62c183af04ee0bf498c872702265c62aafc1ad0382557cb4285fb2df1) (ReplayFast.packedGroup 6 0x60a601b81a8b04f063c5e454c5a47a48dca628363258908e60f3927f11a61fe4962423584720d2411a58258b9618bc2d1871cb047173c1125821a55e1504989581f8fea2334935581d863e0cac654581b8e1a1bf4b3a58198b961c8ac0bc56128916056386878ab0270df42ad80f702a954562b080f72a295fd625c97f4b01f0e741e1527f870a15843f688c324fd4b161d792c4afeb1c9c27b57efab7a4a04aa9565b874e596a93fd60f24fe1e8abefcaed061a2c02bebd01526e24512be3c0e90501501e0229406aa27048c2c082d72a2605aabc7c2652f1d5ef641587faaf73063c8a257b786260c7c62a571f800e003c03e4dfd8e1a16ca623cc471bfa0eb4b8f57958ac20e14be3960eae3f311cb8f8dfd2e0e37dabaac22704465bc601e947ead97005c00480b48df314ec24b46f5afde20ea2cac6f90b2a1bd2b3dd0072eaa419ab3ac6a12ce959e631f86010d49588e138919c80cf019c0ba4da1a68a01a402e845e80cf019cba48db711123682aefc003021155260068003016d43862c183af02d537e61d796229bab0ebcaef4d4d8ad612742a084da947336d42578d40946f109ca4749399baa353428b8d5c91a30f0c91f976480cf019c6dc409583a23df2033c179012a5edc1db827721c2019c1c3832d04ca05d40a497cd275a24e451b879310e60dbc98c81e314722344bdc86572a9247946fc9069285205147d9554983423dd26fcc6871b222cec19591e494735f5c5f44a3780ce09dcbe68149012a0edcbef83832a9228dc04a83b704ee019cbe697df0706552403b8149147241a4c098095076e4c64b7894292f7928de1db82771bea37e419596f11db221ca49cc17502925edc1968387012a0edc13b90e12f2a5edc1968175012a0edc13b806721c25f34132838712720e0c51b967b00ee195cb3c8a38acf75fd4460967aacf3019cbdb827720d202541db814921c259e47ba8f091f6621cca149318acf30254bdb83b704ee019cb6588c1298a36ea51cc3832cf2230446494c52fea1f846ca8077301d28de04a8277076e05249d68067147228dcc0498151bf124e604a8277076e05249d68067127224dcbfb8bed302b5d5cb7896c901fe604e439942f1c595e563c988732f29604632e8d8eaf6f5edc0bc580f8952028406f580d882a118ac05c1ed014e5142c02c09930095edebb997b6b01301dc5ad57b7a1c2334c1e997b71675601e2e497c2ad7b173c2e582bea1c35af48709806ac9b1a1cb268d8eb00f5dcc7c7976d21f204646694f599eb254fac02c0ef02c9600e34680bf04b160063f487faafff12e4957c3f9255d06862e8868281ff03fc0d082beaff755bc3e085890c0a1d82bfcc8430f715af6b5e8178aa932d745a395492feb53145b057df84ee019c5f497cd2faf145c5ea57d58b121f1abe6c3912cee040cb2157afaa260b52afbc25b2bee095aad1c0c92b455eae15c90db034d5e7602e9344aed3160cb0b575f8e6e1eeababc2770e1e1bfcb2753ad8f2e4eb2ba8c4b92e8b15ac1fc84d2ae4b172431793778b421a0a168d23726ee1e3c1d3923d246e577c16880bf1062078c12d570387660e1c1ea56bd870e5e3c04a42d18752160cb1882d102d55a763ca969cad174d14ac4c25b04aa18040e254df872654ca96cc56b25b148e69ef8033001a02ca8b3c0771601025604a81788a57145c6e440958a560e4c3c8809500ce0f2cae381750aea54dcac182b105425fd40b250698ae60e44ac449a5a7ce4f7c0b2452b82ea02540338179065a0f2c1e9852b2f1a269483481e5012a05e41e5832d06660e448b38cef1602031403b881f0fba036404c96770a2e33728b3c09502f20f2c196978d167605e41e9968aa0d305e41e9832d29bd269656c80771806046406696932f9a5db481b452b80ce02540ba817907a60cb41998391134a48e483481e5075601dcba88383018a14ac4688f8f22ce0264bfd93e72d7948e691c8b76a9bf2e54b458ac88e631cc4a6f56fb8982152ab6bc37507895b4e0d682faad975b2cb6b56578e2220262b78808ac87436ca5882b8abff3124bb28c02a98b160c1d794c4aa932304a7354c5a47a48dca625239875648e2aa0c3b92a81436e15c85d9057922e60af969a812b05e40ba839100ce22e41da83d5012a09aa4fac68d260102560ba839111720ed41ea8149012a1e4493b95832a6e1744b9186610d8a5a4c98087c10b121c2c03390db2e060eac3fe87fb0fc2208c4178bc92a9227d4b399804aa930284baf50db988a143461d48b980ce30ac45c809502ea560c38583912faa0794aa480c507560ec4beb87fd10465f7cbd783cd2c8522e60ba839118560254ac187030e1615d4a9b88890f22019cb918661179257fc1ea86c902922f241d585d10c960314b2b88b921b602440f88165001a55ec9f38dff165a02847e74dff80ee37fab2bc0c503ca5f5c3fc87fd0ff6205c3f08823105e6014050820101b20d0403b8b6116ba2c043978119062e0b5aaffc3b107565f5c3fe87e1079a0314bfc80a101b201dcb2b8b00838748f4a9f4095812a05d41c8806703860ed4aa4c26b07a94d5e3b482d69ef70794152c3ab018a0a920e1c06702ea0e4404a81c29013040c92542a5aa925a6a0e1c26b07aa0ec40e18ad91012300a0e1c0c52f565becbd7409582ea0e440e19693019a5474aff82a500ce))) (q (ReplayFast.packedGroup 6 0x363c03b831f1f2d33c6b9591de852b07d41c481750292364c1d9826107aa0a54033833903ce3b1c1b782db2ef10a561c483b304c20f541839863052a01dc6784dd380d64aea14ac1e716be2c041bf92c504ea209c46082952e2533c61838f8f2eda43e4ba981e702923b1c1b7827306fe4b1441388c1052a04646784d93819e6184b4980cd2125363ebd68ad89a9b5de416d83389a570594a558220988f07347d54be787525d7a1a6c1f5071258246c884a9188a0eb4b4896972ed10d0e007968a854b07d41c49863069a5e4cac186e52b762f9c8b397dd2bfe0a94b8387f9068606bc414989f168d2f9e0fa95372b0615d41c496090f22618c0338b3b2f6e2f9c3bf83cb029207d41c48067188e0594107821f06de52bc00781bf27be44ca623c0672f6e03bcc36954b18052f9e7bf968522ca5dd42549194961b0314b0b428b875a5a6a0fac06719122c341de827100ce07d40ba8399314644e4c138b3a83eb0dcc1d183c5107a230c1de82710f1e019c0fa817483fb0edca6241f796b6063c5f341f5988e2f240fa8b5f031e44e4aa2982f299e531c0fb91c121720a2c3e441f59186195caa2879f052607f485c81f502b64032623c3bd04e2019c5ad8be71bee063cb6295272272374ca67954326e24cf4a638d4c961b2c346234d298dd63252623c06719112c360338c4702ea34ac58682711a4e2e8c694818f2ab6530c89c4d2b97920e2c0338d8f314634ac59d818f27f244e2695c0670716363cc518b3b031e34aa6c7c0672d8e4ac40c797d701320284c6c8d8f1b2253c46c952b196b62d745af86ed0cae4fe48e092b123795b1e1c580672c9b511c0c7981d2d8d511e5ad8b5d16be1bb432b8323312d34aec0e9144988f019c0ba8c47161a09c46938ba3031e551432586572a6e34aa623c06707162cecb2695373146192c62398272a8a0f4cbdb9144988f5934ac186fb0e0e019c1c598a32b761e443cc8b3b02920ec419898d731aa311ca23827d2e5e2f54bfb80f5063e43047cb803502195cbe0c7831f2289593659d98db1792019c0c7972f2fae026405098d907a659346c958d9871615cc0b283d3298e44e2bebc3d3305d5cbe0c7838b00ce5edcb63d7d7228a636404c94c72e5e05942b996c6b1b72f241988b3b0716019c0c798db063e5f5c8a294c72e5d636e59d818f0662019cc6b8657063e63668f295432289628ea6795430f51582e9f38035001e0432aa5c3a90b0604646bdcd7b02d5511e93b93ad06de21ccb27944726c2004c00e8f7b8e9604aa623c38b04d6618cbc98c472b0654dcadd86e50c963dec5648b772c162e527bdc34d2f261e3c1bd8f7b031e552c0f298a29ef73dec56c58d796b62f9c0c7838b07620cc41ea826b30120c7cc6c80990142363c2b98165298e3dbc9f381b900be635ac6cd8d926e2068c01b8f20b1b33dbc7f88033285e4d9cc6bd0d909ba046c6f258d5871a618e1d89862b1a70e34add58af8cae62bac68c22f22e9633e1b98298b19b01041104295872a02c4b82822101de063414a58cb85a605aab98d6c72e622faac64c21b04d9631e1bc87a2b18b11dc69b54efa9de62aac50c7f901de6282c61c73d097e13cac60c6e50f0162fe39e87472a594cbe301932eb17b128c06f58bbaeca1cbcc5cc7fb316f20bcbb358b5874e0ebc67958b383ca0dec3e458b18aba21f2c57c6ed0f3d62b633b9668aecf09d41869766b1570dfc3d255ffaf265a6caff58a98b464e4ac53c11324f562960778298afe30ebcbf89506b147300c5bb8c372bfe0dec07a830d0ff262864148298b13f03d4c4ec30d05314c860029320869b0d3413a82a51805626e1f2858b0a9562660558164b12f479495891e883fb205c3e4828903f9625608d9104b1271d2c3c257eb8ff21ff43e4882304e65fac1185811ad8e364c5f586591bed5b1ec0886552d8d6046c088be6b1230e5cb0455c9872e5722ad1c0170022568ac47c39706dd6236110863f311717543405889a75e59bac43c0170022031ab69c34d04e65b4c11840cb802a003c0655885ab4e57aac41c30d05ad62062b5854b091e136a6ebc6ef1bad4a5e94b9448afdf0e14bf7423984c20ecc1c48238b0ff1cbc37a48d1875e2342c3ec27f05f961ee1db9286aff30e8cbfc534f87525d7c39b811d269d61e67c7900d01ae46e2a20c78928821e2ac3bc133223161d62d385ad0d4961ce00a8007016961c600a80b4a58b48f491b92c499e33334676955319e161be1b9985cb0db1a4cb4980cd019e41c2bafc57f2ebd5c9e1bb9726b0d70dfcaa95869b0264a04a9358678636503ca2458658e961e22c31c33107a956ee2b695bab0c330ac3498db4b0bf133c0855841823a6102c15d82b107561761d1985b863a0f0ac2cc83b246e541ac2ad23d246e3754aae80bf30a9615e25d8764b09f15c4c2758558d1a097ac29c1bb24f561461c687aab09f19e4c26c7070985451e2b892f10f56199c33c9146b09717e42d9584986a60bfac23c709098556be00180ca8fe709d43f995aeaf275e4c60183a9189161163f98150a86f00eca1b5843b03e605ac20c3a90e6e4d3ca7052b18ba24ac2c1fc6e50f0560f611098298baa60a2c1dc2ed04a960e60f39275306f088cc1ac03d3067173c0d4583184fe1bf497e423b8476511ac17d00d26e244e2c16c7850b961e22c15d23d1ba9) (q (ReplayFast.packedGroup 6 0x5a569eb82b789aa0adc2695693871e5a52b48c7ed2c7953b61c794ecad1b174c201567d8ba65a32b26c47f175151de0319476a56f4adc0b5524187424902b10d6730f8d44ae153967ca24f1e4c13b912a9ed75ea4bd39127039a07647b551279ede074c89356118a3a146c590558f8bae1c6a8b5d58f22ca45ac0ed8f72ab1f563c7c381d11efd563e0e981cf232d544e91e9742a69b173c2e5934d044a088c01d974ca9e30dd41bc893ea88f154c2a88d98a7730e440a493b3a4ee5b041b7537590ce163a9b2c5a30b321c6a958c37926ca5d2a947d61106f21f8a928c58f256e05b26c0c5530aa2153c6c04dcd8a0e14742898dcca36758847c251679efe050485a50d7ad660f1a6fec6fd1bf94226b1e92672dad40be1d188432a0d3ce62b698469bcb028c32c97cb2c7936d6ac193b92a6d364e2e886849b1f4f5caa19371093134a60c7913899e315b498387aa84671a4c2c1827507521e3cc5981e511a61fe41194c63897258ea119c8210f76632c11949398dca6292177c275316508ee0c78c62832b063c86b401d82f200660338019003a08ec0ca83b5067255e4b68812d21f108ee1e9801d803206541da81752e620074abc858926021eb434687271b6e08ecb49916684770ed41c583d5029200742c487ad26025cc43c9823f06de3534b8f97731f2d0076b98812d2da2441200cc195076a05d41c581490f26006400e823b12720bbc0f38a3986de0b6c12a42ef832a00641988db5076a08ec6db82ef300e550c6448bc9251e2cea177c1752a6e40bc1774939832a0ed411d8019066236d449c98071b6e556c59d493982ea0e2c0ca83b504760064198801d02921e4c51c81e7307249d41b79755044602ac0ad816105be06a42ed87ad1b4214e426d8938947305d4a9b838b032a0ed411d8019066236d400e81490f2646cc6788251049e0dbc16f8a390f5933c60ba823b2a6e065400c83311b6a46cc1c592ed26020ba451ccde5000601740d1979105df2bb49588ac884770f4c00c401d80320f4cb534019832a4c441da8175071605243c983d51b26098451c8db500324bb49ba823b0f5a1a84351824506de14e4180987d04fa04ac001933f0346007471b85d12b06363a00ed72f02ea54dc6db8f39276617342e584d319122f24694818f228500660ca817507160ed451c8d930f26052493b875500321a843de9713032a05d41c583b507aa0984644964d179100660ca8755262205d41c583b514725cbc6da83d51b260984980852f2112007400c8cf0803b06541da8a3902ea0e2c1ea8d9304c24c446da875526024224c03852f0f260524177927704be0d8c0f79361003a04ac0099250803b06540ba8793076a05241c59277003a49460888d8fa76636da00cc195076a601c0ba838b2e5e36d43c9814924ee4be4a5c8019002601749288d8f276500660ba838b032a0ed497c94b9300e5cbc6da8793029249dc0649345000a00640b2807d021a49449d995830cce4c1a9d9d72f1e72183c8f15251ad22379c08d8f5ca11305d4a9b8f391b6e40be6448bc929e236e279ccaed288e2b226f2d2f90a7614bc0649345000a49440b242ef85de21ca51cc175071606541da83d51b260984988879302921d149b9823b0d421a8c122836f060261f413e812b267e1e0c51c8c89063e2cea3c1c5c90ba21e0a51cc1952a8214ec3a2937502ea54dc6f286292a2628e4c0891d89bcb1d143c44d93819a5a4c6c9972f20f9364e0ba838b032a4c441da83d504d63794b4980cd0e8a55049b9853b1b2640bc18082fd01d204ac001805f276605d4a9b97052e563ce482f9089039e563c32a8b2cae0b02c4b829251a5be0432817c26b25fe384c300800300d61aa42cd8647035208a4058815b2e5640bc09a903c9b270654aa0853b0e8a4dd49b9817507160ed41ea826b019a4c446c980b12e0a494418082fd26be03a4001810d25be4ece31f93b30f11494697f8e13001e4b7c8ee849c9bcb5a4c066980916b6329c6f2831f0236364c81c8f3728de5c128b3d7c522ce4944bee5731af6e5f7ab89c1492e255cbec0e8aed06462d72b68c1192da15c4e2ba9262ae0f0e9cc5c528d8b924a326ebc379248934a66948dd7195534a63768d28ad8f0de445456c5a11e1ddc83e55ffb10e57fc2d9541b80ba506ab4dc4e520d5528e00a827d29455a5e35c91b8a3671a1cb98972b23655a16b9a907cac671bcc07b8f52a4df017493755af800a56bab04c00500060322621c3ab018a310aaffd33f0032031aaa2c18b003600440958304aa27173424a54cfa5f20a02a62c67b27f31c1c3d44d93ad265cac83b4d8f8cce044264acc950a0632726a6c6e105010d3613a83a72a250d0e2e88722832b06546dd42a5872a5c1214ac1473002059a0cac067191206540bc42098ade0e54055963283eb027cbc19606832b07d414a87910712019c0ba8149041206540f383b304c20dbc6a683d4832b08240fa82951b6a05d4a9b86692b061744c4880671b1e0d34c0e80770c1e0a941e98f8f23760214043845908ae5be489c91a7237246bc8ba8193032a4002152d7850d26309425491de841307d414a81752b0615d40a487910712019c10481e7076609841b798d51a560d0ca57420983ea0e2414a95bb1b6a05d4a9b857502921e4403382a50412086c1e983cd06de0594073810d006a) (ReplayFast.packedGroup 6 0x2c243a582771a025c2c15d8b9b1bba195c903918f09ca4af488e4887850616d44388311064a1c9c57c874b0e8a2c6c2828b2490e3472c8f291450caa195c01895b4909b5b7c918479b8f361d2c3a28d5a8f3732fc3a18cc68a0b0e8c2bf92352e5507de00c86250c5207dc2828b1f064a3412282c1f70ef218942e680190a0a0c943cd4505961e14145a9874b06222c0a282c4ff0a0a628c5ad479b961e0c4c65b874b0a16348a0fbc2bf0ef21df42e686290c4a006468281f71a9e0f06bbb91e8857f1df431485cd19bd07de2e683c12b3e1de43be85cf057e040c2e486290c4a00640fb8d6323960de415f80ef109a2a743cd980f24ce49523cdc79b19861d2c6aa484d885611148ea945b1f2d1e6e3cd884d0e8a142c661484d8a1635923cdc727110d0f0631280190782319457783250b9a189431483c118ea14863be91cb087a477a1e0c7790efa18a42e786250b92173400c81f71ac62acc58f8d0506320f046a786f323d10f0618c91e931de131418c837f0e4e347c5eb879b2fb645140c99331109a21c429083c119861d146b28887874615fcab645218e4e1d9cc6585210af64dd4a9443c1873a0c641bf83c1107620b408e888697af0c648f24ab38ef21df42e68c9719da2acc3be85cf0b9a18a468f85f717ae189400c830b051e32dc3a58ca69a3f472c147914e95670c7c5594ced8efa18a42e68c970632337e2fb8cde992f17343be86290c4a00642fb8b0f192e33b4581830919bd33b63be86290b9a17dc3a58ca7051e337e5eb91ca994f17342e7914f22ae11149488f70992f189400c8b0f063617343be8779239210ac2228c9697af10ac2228bd6992f1de43be86290bee4744a1d8f9497af3e5ca1d91d49567472421e91da83ef54dcb098f39298a1ea4c2784c30ace07dc6938d050a1e347a0fbc1f7163e2a7463a8d4f176634dc18c80f7031e028c85281631fe107de0fb8b490a1e2d6a0fbc1f706322f5c65341f799be0e745598df703ee2f5e2878c969567450c89d84c715662f5cb1b8d7c83ef07dc6534cdfae9a337c2878cecae9b1d2c6ee98d91bee327c2828ca69bef063c0fb850f17ad37761a88353113e4b0c17d4d638b9a189431487791ac6146c28585151bee37b4c4f8ddca17710ac8e890bb098e5d32c6cd13b085644f2a2fd187085645fa00cc77d0c52173c2e698db0ef2172400c98d928bd5d361498c98a8bf61b4a2f83152e9a2edc6948c76a8bf0f44a2f52f58afa163c97a9630a8bf61b403b80851f2e0c7c1898c7728be3312c62c3132a9500663bc877d0c52173c2e698db00320214995d8df098e3edc8b181d523d1006699598db0b9a1894314877d0ef2639c00c57dbafb610f4c6258dfb1be3e7a00cc01931e1632e6b287431aa94a4e9498f7103923e5a949d79f1f3e4b0c2158fa880334a4cc6584d901de3554283801902e22a742c0811b275e0ebc1d38d650e8a330a949c74b0972134c2b1856b003263a428d9293198563c6c658d4eb1df150429984d2b1db158c26998eb8a721642c74c4ad094e34dac52d8a52449639e3148084ae9b0e1cba683d4a26b075489a58e5a2ae461c0e491d4b1c715ac26958dfa29e07548e5532bb1b617342e786290b6a1df43bc98df010a636432b865500ee3e7c7b88f971f6e00c426383ef063e4caac70d15923ea485cc708031098e4cac1fb58e1a2b2485c14791deb1bf636c2e485cf0c521df4c6f518fa3ca457c0e4918eb1bf637c0428fb2b1bf457c0ea91e4b1bb1d2c9f558db8b9a18a43be98daabbf003caef431587120c52c6dcb1731b30214c65d8cb31af051422291cab1973e7c7cb842b027a3ea444f8f68b1734a6c1fb58a5898e47e2c51cb490a16158c26984b916a5627e2b194eab12f201c2ca53998aca4e642c85157a2ae10ac8a7586d871a1ea2c30c56902c9611e2b1924aa54f56ac3408797254d4ebe92a93af02d56106a2493af2c2960be13a9840b05760ac1e358278ce63ce2c0ec38d2e4560461dd87c0b01317e420e54e98c46116a8cfc667291520de1d79506888f0dccc2d443b8f1e079441b9522885f10bc223843b233d0a760a4829d0a6a53a20a9c55f02a5594e3889652a98b0e5ca625699874e5a62b31c1ef2cc557161c895c4ab430df4ad0553d86f654f2a8fc3792a3d54d61bd9534aaa30ea4aa851418ed64502751c5531d455c561c896e32e2a0b02bd4c3772f51601e3a584f2b0032c4cbd88af6afef144c6a557e98a36144c58c57df8a3a141c5f057dd8576202c15c57d787061e82be5c38102ad5ede3018764af53503c0ab57a79f0a072c8b457938bae102a940d281111d5e161d09614aeeb01ac9af56ff818a5bfabb9c00d000602ca95bd2b70b1d5da630385b2acfb146c5dc51ab892659f28d1d2bd09e546260ec81cb231110be8d1842f235553a61c782ad29d15d7e7c38f81085a3e0aba9c5410a66135a9bad37511b15d361ad835105751dbe026876eae87005400380b6ae5f0614b9757358aea1ec2895d13322563aec70881d31d4159de1c8967681fb12f407e573186ee055ab97c18904455cae1bc97e8ae27175434457058b96173c15d5637870258dab60c3930e2a1ec22d4c59d0b515ace3368673081509e620380090b6503f613c80fca97f1754a5f55b78b3256dab53c3a107890ade96a82b69aaf1474283851b1aad))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1471084491c392e8e40881b697433c045c2c1850b9e2a725adc02520652c963cb879507c25da2587c6b71d7d2c0e302875a95f310b4a354aef8ee64c6a559d2f9297105be2c1816e953b1e5c3ca83e130952a5601e82130ec511fe23f83f295231db43bb8ed493cb3a9c02d8ee4910f1e5c3ca818507be176c2d948718b7e131c23b83ee908721a43fa963c900f0cccbc74803894a195475147cf8b7610b49b542a3854652ea3dac5e70c311e6e2f394188dd30d8cc1d461d8d264bda2dac4b1018a143a2cac6770da114861c186571d45143e2be855324a113fe2be8ea289570edcb1043f78726159ca9943e9876a1eb2187c2af2de10a26144830f1f510f060a281431ea90c66bcf81cf03923dc2028c051240610f48f7430f888a47ba15fc13d1ed10a2621584391f3d0146206843100a108ee235849a832f07248ba4191884e0212045c77d0116065c0c88f972c06475421891de8323109c21c91d5113e06420cbc77d0116065c7cb81f788b202120cbc77d0322022c3be819723aa114c44f41978efa4af48be808b0efa065c42d92fa832f065c83e80d523bd066e10993d6832f01944088197039646748a293d723be084c06b9014832f05049a490c102430b1495c408b8efa022c7cb8121032304ec882416384265aa2090c77d23961de48f4808b1f2e4ea442388510a420484212845c8243227c8ea92bd25f645f208fcf9702824302045c5210ef21df41e091cb23d246748ef85c30116137c94891d509ca441495e917d023e214c42483ef2662512c23b8031218247947499144823f4a4497d91d48117170c21091d501160fbc423885100f645f495e8061220a4f9c09b90c0811711cc23b847923ca4a1480a407b8be64cea028d1f50856480a00cd8e70032022c0fb85cd0b92173c2da877d0ef21d9c02898d700f63edc7b88f970062131c1479897291901ee3be85cd0116635c7cf405180a23ecc22291f880a3635c32b86551ee23edc7cf84c7032e00c4c5c4019811617342e786290efa17dc03d801931be111421592931ee21d2c0e4979f1f5201bc0e2401980f600640fb85cd0b9e18a42da877d0ef217dc08f8657024247f48a78d1f0392469c8bf93cf27ba187495e97872102405c8fd910b0e9601440149291033647bc40184e50bd621442094121803207dc08f86570caa022c2e685cf0b6a1df43bc843d31c1047e04585cd0b92173c3be85f723f2463c2158061038a481c3a5929080f70afc045401981161df4c73801900f63e5a00cc121023e022c00c83130a1634943a58cba82431de43be86290b9e1734045811f02424cac11d83c102c60c6418781c9032200d4a2c945e8323022c3be96bd18b21d2c27f8ca282431de43be85cf0b9a022c09085b50ece06443bc877d0c52022c08f823b0b9a173c8ab8289006a5164c72945f085607248e542898b9e17348ab96bd09b2326418c90bb239508ee3149396832700c40cd4191b1be11147b88f971f6e00c418c8595100e066a090c0190c4a173c0f98121032609c404581f70b9a17242e785b50efa1de43b38191234a466489a842b03923e248d6916d31ba4a420c8c191031e196411d843d234d08ee8db91a107ee1f3c2ca419384e244e20b1d14f098e458a090c0190b9a18943bc935b2382131c8d3411f811607dc00c85cd0b9218942e7877d0ef254dcb098f39298a613c2618567023e04840b1850f04760c640c9423b990212841f4865923e5058e0b18c7d09421964909416386325ee2090c121170a0c64b1141218242143c5df412182420c642878b8882430fa425091c4823f047c5d0850f1745047e08f8c611a1a2a540c78de4823f047c32c8c5d1a1e063c2559158823f047c1f4850f1a1d047e8a4850f0475022e0fb80190b92173c31487790116047c6838b092a6e584c79c94c50f52613c5488c5b19fe2e6c67d80f7031e028c32c90ad02c63fe208fc08b03ee17342e486290ef2047c5918f39298a613c58c8ac302422c5208fc7790efa18a42e785c90b9a07dc045811f063218a43be81b1810a5d6a0c9c18f2286131c89d411f8b6a1d9c0c9961305122c8c18781b1023d0a268f491cb228a0f0401885950f9e0fd20d8d6130e4e1d2c3a282771ab235a4b85857f064a0e8c932956c832731dc79c94c5309e31bc5c08c6b02431964c52411f998a584c627408b83ee00642e685c90b9e18a42da877d0ef2221c67e808b023e2b94438830f189d047e04587790efa18a42e785c90b9a00640fb8cfd06f216d439381210632047c8e591e923ca45141d183d70dd21954326817d2a4a523c41d8847246e1f2c34887b482432be418491cb23ca451432a86572551047e04581f70bee1de43be86290b9e17242e6801919fa16d418c919d239647a48f2914507ae1ba432a864d02fa523c42388510f9604848be81b1023e137c3cd4121ad464facab3907d23aa09149d391e6823f072c2f98f9725224752045c7450e9607dc3bc877d0c52173c2e485cd0032221c67e8727011631e42828c70811718a43a2874b058a1de43be85cf0b92173400c81f719fa0de43c6872710862c943cd89e713ca0c641d08581078e472c8f491e5228a20ec41e865503260a2491e948f0f9205ac0b688470116048408f484386f20e8c2828b1b064a210cb1848878b6a221c54e8cb316120a0c1898870953b) (ReplayFast.packedGroup 6 0x64458a817f0c9a3be40e992bf1d5905fe2068b850056061475d8ebd03a617545928ea0805700ac0bf8b851dd105fe2068ba102fe13341f78e230c9a38421f7c0630b86212c64c85c30f9e212c0c287950f2e0f8478185ff0b66176478284c707de197c2dd8ef717421e4c23c93831092225ca2181850f2a1e5c1f085ff0b6617647828063032218542f3847f1d59212e1f08ba10f2e1e540c285d50c9a16cc2ff8ebe8f9f0f843cb8795030a3b7476f85d50bfe16ca2e1cba10b863b743e5c64d1d69170e0c885e11dee1adc2dd83ef0c2a225c424938300c62e8464c8e8f0c9a38f21f7c3e117421e540c2876718ba1dcc3b68f051e1e170c1f786032a59197e29a85432f9e52ac26944cd82fe2e8477c864d1d7505fe3cd817e88ff061459285d927d6181c955847f0ee650fc6bf447f8a7a150c94f8e2e82ff05fc32583e11dee2e840c887970f2a06147108e251c2e1ae42ff84770b661764713877308fe51c444b884910e111fe71085e70bc63834714806f25fe4edcbae86d5165d05fe77b81910c761ad43cd8e211c2e16dc2f084771c2211fc70091552706211c4258849113a225c32f947101a638140bf8e0d0486391a0bfce1707ae05fc0e887cb1c2a1b9c2668e2688ff3bdc70b819127a6176423f8e268f37018c9c7447f88fe21c23bac1d3009a1e6a2e0c1451da113363ca8791194d11fe4248773112e50f2206c02b1dd10fc6998929515dd0fbe3cb87912e2500ae0158ef6855b1e5c2fa87930d4900ae3cb879300560ab42fa86a50d8e3b1a156cee307de11e465b82ad1dc60fbc23b8ebc855b00ac77183ef08ee11e42668ba103221e5c3c9864d0f9e3be47268ead04264f4c54a81d126e2176472f8ecf055a2be426d43ef80563b8c5d083ef07e23aec2e18ef919023aac2e081910f264a0c97d93d310a6392c424847e87e30fbc5d08d7107de2e842e186b91e110fbe0158ee3174206441f8840d1d1e193472583ef1c62457475084cd03a6185c708440d87e200ac77184cd174206443cb87930daa1f3c78083ef081a2a5471d81d30c2e3802206ce551c62074c5958e0487df16ec20684db1a62214c22f88491d520fbc01784c51cfa394c0ad973287e31ac41f886d51e021e4c3cb802b0f9e3b8c06993831092225c3ba47cf848a180435747759dc616ec2f281911cca185c63e43f197421934763402b9e1a3b8c5d083f100561f3c2e18ef90d6e35c45d08ee3081a0fc401581910f9e170c77c86b71a86117c23c8e4d16563af22e1c7970f22622a015cba11dc60fc42e18ee31d1e2e84326802b07e711e471e402b9dc62e843268ebb0b7610340c88d3108be00ac1f988490ee900ae3268e8f005638f23bac5eb0322214c2078049271d170e5d08ee30d960fc63cb8795030a173c1f885b313da11dc23c8cde87e3173c0c887970f2a1e442fd87750d021f3c75692fb10a63af442493d31c9a00ac23c83f11a620fcc31184c50b861c6c78247cf88ee1ad46b847758b9e06443cb8795030a1ac4399847708f232dc3e747339ae234c44f686210b6519363cb87910baa08543444617806e22b226dc055271113367718ba107b206443cb87950f221e4c0c28775005e24642e084cd0b9e3bdc23b8b15166624444878b3507e616cc42385df0c4617d42fb862116622cbc35a864d1e161ca43e544cd92321dd401780ef1742064429a87910a86185c2ec84db0e66179464b8ef3099a2d345948655282d325e819929519851cce7768efd08ee13345944617923217043ba802f17420f640c887970f2a1e443c981850c2e325c7768477166624444878b3507e62cbc32685b3108e1ad42ef86ab1df61f2c99b85fd1d563bfc3999348992f185c48c8ba11dee11dc35c8b2e8c2f24643258775005e06443588f010c2e4f4c36a46178b82179430b8897109240cc23f8e4892333bdc3ba80ef081a06443cb8795030a5f3c64b85d918ba132458c89191965325e3ba80ef2f9e10340c88c970c16116c2648b18992f1dd407797cf174210340c88ced1976133458c891908b6325c3cb87950f22061474785d51c9616cc310868099db03bc1ac8535013211e40b28b2901e6296a66fccb71e1133165a1872d16711dd629a85431cfa52ac26987749987179435c938699773c147478e4e9657084c09847758eea3bda23fc02b08fd1dd673e8b2b08ee11e43ba8c97196f3a3c7294c978b9e1f3e72693d31d791dd623c84772956325c65b8085197638fc7278e4b1c021dd402791530f9d32ee7478ecf1c4604e49d18e86996f11dc64b8041081a117c65b971f021132de23c94ab008201f4024815b1c7e393c72587751ff532669ef8e4c992f52ac20681910f22318415685d51e0a325c64c4b2b97422cac5944c97992e117a595cba11222064458a840d0f2e1e5429e8543030a116c2e785b30c4617dc59884f30a022caa659d4e90b6531762ec8c5c994f1764a5582af2f9e1c8a57cc85310922be263ecc7d0c2d32665918b190de62b9264bc037055a5c7c0864c818f2e1e4c122955e98fb38b4632c1d31d612be67888ee315f239f2630c041292531763ca879129565f3c38d4ba18a8e14d424b8e8f092906460c88ba118ba38642258ee498bb10e42188e1c97af313c96a4ba1884e2e84a3b8bd698b32e1475d4c4f8a8e14d4746819b09352e862278ba097af)) (q (ReplayFast.packedGroup 6 0x39e2429c567109716142c844138b12152a1f0c3872a390f7e9cd841280a315f41d392b68017002c1f083df00a12116940963c900f1ddcade45b5875616d23f1c26328e91f3e1c388068f97158441c94848a5314a42c74777813e534a3bac0ef24a9002e00589d880270e8c1e1400b87be0f8422e8013001601f23b8c0992e211dbe3bf871c8cbf00ccb5546018bfa1b149da45c38bc6110c2dd876d10890b86170941e8b8316642d086848b6f03d40788a5e89f72ba40798a5688ff12e4be894fc885f10bcbaf440da3563ff40b243f5a93605e21f9c4d52a1e135a187c4590b9a228a0dad2a12a6e159c0bb419180620fd2043c56730a101ee022802b2bce52b2015c02b010e01ec262847e80f7021c27d8ecb0056221c29e836106ce150c03d8eed170a17dc2fd84f305fa04f40a18e85028a39dc96d8e1c80f7021c27d8ecb00f652ac0a18e7680f7021c1f9802b110e501c14181911de616e42068ef100f650f41878eee80f7021c0c8802b110e501c14183f31de616e41ac84fb06ce0af43058ecb112e225445788510dee1b5c77a86030c0a3b9475389e5027a07440da807b1d0a0b1475c84df25b6118c5eb44fb810e00aca0385db0a6a150c1578c6109ae11fea538c4f1d7110362ff86010bfa3b944f2847f1de90fce043802b110e501c2068ecb055e3bcc3b9876b07e510363b8877707e73bd42fb8eec87df3b6404281451c590c3e7468eb8810f0fcc187802b110e021c2db860507de1704746865e87df021c1f9860b09f600aca0387930ede16dc1f7840d0ebd0fbe043802b110e16dc30287490c060fbc02285c28edf00ac04383f3061e1dbc3ba8e8d0eee3b3a3bac7771d651dbe01588870b6e1d1c59f45b7810e13ec1f9860b0056221ca0381910a7a150c96e85b70ede2a445aa8b21082a13ca3b7c5b709f600aca0383f30c16021c96e83ef061e221c29e85430ede2f5c7468455244e13cc3b68dae8edf14f42a18a910cbe181c2798dae8e670e143f194848cbf3a840e88eb28b833ab40e88ece8b6f137c32f85c0810f13ec1f7802b0bb614d42a180870b6d197e1f7802b0c9b115492745c1861e00ac2e08e8d0c99170677384e3244d13ee1f9802b0bb60fbc27d94a7189e221c2e086050f2e0f7c3ca93370a7a150c2798b0f27ae182c968865e8c9b3adc2718ec28b8300aca538c4f0bb60fbc1f9860b27ae170458792d1167a3a840e88eb31b46021c6308ec1099639c22e0c02b0bb60fbc27d88870bfa529c62783f3032219343998e7118c21702326c02b0bb60fbc27d88870bfa529c62783f30c16501c14181910f2a1e4432680870f121c6a399c02b0bb60fbc27d94a7189e0fcc0c884cb1d82021c2e0ceb71d663a842e08ec28c9b3b042dc87731d6e3a84761849f80b611fe36b85ef268e1bda1f9c3ef061e00ac1f984591df23a3475d43f3810a0fbe187802b1d8e066c7468e2301ae3932187c30f1c5a0fbc3cd8eb70056221c1f985fd0c020fbc3cd8045285214f42a184fd06c20d9c1828ea11d8639fc27182d319a10fce325836b07de11fc1b083f30d9e185c12d8c2d018a395a23fc02b07de0c3c0fb8e1087df0c3c01588870bb606443cb8795030a2f5c0cd8c4f07de11642fa8e011c4a11f435a8732881b1c443c543ef8056313c0cd840d093e0fba206c02b081a2f5c0228463285e00ac325888708fe17f436545c38a7a0d843c983670a8650a417d84f50ebd11fe0158c4f294e170c206819b280e064496e847f1ae611f47228e4b1c76394471f85c183a24d0223fca911e0110360158c4f294e066c5eb830f280e176c1ef87970a8e0db429e8535030a2c9499784551c1a170c7008e211c2a4b7423e8a9103a22cc2187c64b0056221c2ed83df03221e5c2a3836d0a7a14d40c28073061e1ac42068bd70336313c31094a708c6170c592932f01ae392c71d8e510ede38fa206c02b110e10345c285ff0d9d10360158887032214f43c98543081a17dc310861f09e6351469f8d490e5a3b0a206c02b00e6221ca03819108c61b3c300840d162d0c3e039864b0056221c23f85c118b219343ba8463061d1dd629e85430bee13cc32fceb71d86138c6d6464d8d6a3aec2fa8ebe8b8301cc015888717ae313ca5385c30c9a1ad42e084630bfe0fca2e0c5f50b8119360158c4f03360fba23fc0730c96182c35c847f061f00ac2ed81910a8e14d42a192d5293e2f5c58f849b2eba0c3c630940288ff1ae430580730056501c2ed818508c62c9423f819b081a2cf223fc02b0a6a151c039860b0d72192c24d94a70b865e9423f45c38056176c02285350a8657822dbcc6109ad13366328f00893f1ae4780447f965e11f4729440d80e60dac1b6836122565d721f9c6b90d6a3bea1f7ce5308fa35c20bfc0b102e900ae206817f170a00ac0398465257d05fe1f78eb51dee05fc0c8802b081a2e141f78ebb0d722d6c42488972bba3a821f7c40d170a3c040bf802b1dee2e840c887970f261ae42db83ef1d4a074caee8775112a08b435583f308fa390c9e98a950b32396c24f86af1dbd0fce2068b85005601cc5d0819108ca2c521f7c191005605fc77b86b916b6212444b95dd1d6105fe0158ef7174205fc1f78edd08f2393475e8a9501aa397a1f7c17f1dee2e84747864d07e62e843e5417f805601cc2068b8508ca10345c2802b1742) (q (ReplayFast.packedGroup 6 0xe841bb965f11b53bee0f7919e9df354d43fc4ef79da21eb277ac7530e9a16ca779c57d2dfd3bc61bc951b07893bbe1bb809d2dbe5f2a776c3a317093ba61b786dd0f5538a60f3825524ea38a411043e98b0e0fa2773c4d72b86134a640cc8109011efe2c487be9dcb0dcc2b098669c831a342454d938aea54dcac18ed51b2527a61948eda91531fb4461925524be1e82356c3930f5508762c385670f5a3b44238404da81e5e02011c0230396013435692e6841b083410e836e861f161c06742cd859a0b248b942ada1ee0b2c87342179dca0c3c2fa860b002e062c00485ad1dce0ab4720821707a212641b88271072e28344f488a9142d085e1ab821704e20e2c0594e418312062c00b836f0a6e05242a48f07092a579472089e89dcb0c3c7724ee7849209bc1da86a69dcb18fc2fa86a52ba60eec1568e370b923b9476f8ee70ef21bec3d68e910a7e49da773c7ab0a5e14dc3d692771ce93b9634086830432086c99392771cea1eb4771c52f0df13b7e10c838d04e13b4e21984b31da64e2276ec5a1065e09dc2d185991cb53b561cb95c9298a4a8433485b29da317f4950863f02213b3e3a296288323171c26481909d9701a420f4ec38c7e17fc2d94ec181b22f040ab4ebf89324cf48ac450f8a1e0cfc7514ebd8c561e0275dc3fd015a125a75cc58528893ade3b091270eb53ad601f91ab0816175c3d8400b80164932255c00b095509e600582789d67002cb8a4ead80165a4a755c00b2d813aa600593b29d4f002c9dc4cf1801633c2752c00b2dc537f60058dfc9d43002cc5f4e998016451a74ac00b2ead3a4600596749d17002cc0d4e878016495a742c00b209d0da600583689cfb002cb9d4e79801659ca73ac00b277539c6005962c9cdb002cae04e5f801654b272dc00b2c9d395e005961e9cab002cb234e53801656a2728c00b2b31393e00595ac8e2b002c38a480580164ad23dac00b26851ebe00593068c33002c3d74111801604422d9c00b0b65007e005801e8333179c02685bd03aa008c0cc92e7062e0c349c887b48333179c2de81d5004620343558805112a066419186188ec7086c3b14e4da59216841f14e498d9250323a1c5890e861efa708c32f241d254e4ad894912a658ac4b0489f8076525a44bc039080906fe84b82ff037d212607294088f871e5c3c885c90d010a4618888d0851b00ac1468e951d320a44736428d851a0a3c1498e748bc717ecbc34535a66606ca262c5612f510fc6018914087df00ac7508e9103963842181cdb318521a4c6d641219c922c5c0908e4d1dd10486724889f1e2614f41b083670a86048477183031d1613dc27392c31d620c141698cbf0886111478092911c590c0e090889f1e260c0ca488f00860700ac74e8ee30b8e00c41f787950f22178c3b6844307e2505498d8f111cfa225c15880e510924c3c0c8803b098a0d0c29a4121913e0c0c30385f91e021f0c090844f1c5a00e49924121913e0c0c30385f90f8601b475881211caa38b23e1cf131e021db4758853d06c20d9c2a18e8b09ee0c1427382d319ce04dc72787808607227c789802b1d3a14f42a18e511e0216f472995bf112a1aac3e18e8b09ee0c0c9618eb08f87227c7288e5307de01b472a8e2d02421f0c758412180563a747898f010b7a56fc44a86ab0bc601340a092e7024239f272ac06d27f5394e7288f0108923bda728c7970f2a173499f92c8913f180c44f943b1c59227e44f813b1d15393e4058e7c9c9b10c477b4e4b8b321d6a724c02b1d3a3b1c0428e2d03b2072c7808eb1279e399406a8ef68a6b3b8c784802b1d3a0dac2a383590a6a394c114849d03f2593263bd56b29f231da722c31b194d390e8eb923f051538fe3c88e3daba20dba71dcec524b138c61da97d48f7b1ef43ad4e2f831e07fa2dbc5b706460c6c58845b795c60ca457844fb8b6e13ea5a2ce2f168e141c5a24e2f8a26140c5a84e2980161754ae04e27800e4dfa712c6d930f9388e19383c69c3305f42e380312a5d2e161b98b849c2f161c3df401386ee004a6eec3b11bb93856196920e8c3b12c41d6861c9c0b41d4c6891be9c030ecc13092869bef04640284de58af627926eec32d290d35fe1d796149afb154cbeb4d6380ee585a69bce0b039607648c64d0da60a34340e497d29a4f18ac3c4443b875a10ea45cc78f075e22e23e0c3b50f8132de1b58cb69a4b5e9c8ac4d23a4fa223a68fc3d31ed5343e03b8f169a1b45940e6919699f701f418c4b25870e2c92676c18f1fdd10b603c8f9f085a3ea266fc0c5206d330e1d096d6885b10b47d84cbbacfe0f5265bc02b04452e8e5d1885a996700ac1b5835904c2088a438c26110e1329ebc2923f1db531761c38c5c993301dc7b44c97896263a2640c865110931f61de947298cb0eacc204c5d86660f521f0c32d07c12c361d58b0c98b348f4b7f4c4f805650925ebc6732a6d1ea61cb86750f512e861cb94f6970b0c6c1e14b5b87a63db2598c6752ac52cae9298eda961f0e8c5874b2987320592592c32d21a92c861bc96da95df0e1c5774b1f8ae2537a587c37330b2617257cc0c51bfd2bbe13b832d05792a561bc9758952309dc1968a5f87620bea4f6c0bf02d12796253858e93b30dd4b6d4919aad205ca488c567121f161c2c848af84c24a62451c58509e52276391878a910f161427a48718766) (ReplayFast.packedGroup 6 0x10ee00d8009021e1fcc4b1896d11c6028c21d97ca8fe70dec3c788df11e625444cd89ef03ca1fca46fc37b0f1e061446f8947132623940f28159014603dc3f594d91fa5237e47788e1129603dc0518fd491ab07e41d883b5128224a4496893511be604c21dd0b10fd508ce37281f907620ed41cd8233010e10ec4a08929127624b449b872f29b662dc46a443b846607e41da83b107660e6c21d8983149a26a44ad88ef8f1e09d4c5987f9051510ee372808707660ec41da835108761eac2b688ef0af628ec288897694770dec3778951147a266a477c98b0dde289221dca3f1346255c522897c846707e41d983b1076a420452482330c960ed41d883831c1e10ec376898b0b06537446988c30f4652142a988e302e223ba21dca3b130508ce2d883b50762169c3ae83b318c623ec11983831c1e195c9138a95130629344ad82750b0610ea119ca51130e26b4119895e98c70ed41d98c629c1f26a4376896298c716b42d386af0da12a56376898b0e5e258a147c28f12d929265288a49130e26b44af8a4586f6160c51ec1e52aa128ee3768a1283f33b1c0c4818b03f20e3448a41f983f224c24fcc187030a3c2a0fcc1f914750a3e37689f883f30e2c1478a3d201a06140fc9138947b002400b80b2947706240c589149323061489c497f887e52024bdc30b228923768988f7f03964592147cec524ee0e2c004801701660e1c0c3818512f60f3c4bf8fef2006401c0e488dd120e248c147979492ff061c0c28fb71a4a035c7bf8f6d03923dca4bdc009002201f24b9c18903160e2448acec506dd23ee4bf8a410dda2912477ca3b12fa1bb451e43ef8cfe0e5cb974279866209e21afc58518c50a360c381890022005cc3a80c904be0edc4cb4279830e004400d818b07623dec52f407f91de167c0048189003616c40c5897b02e2041c03f872304f20f4c1e883cd06be0dbc3c9828d131625dc4c388e3075e160c89d93af0226046452f896284f301fc00d800912f605c408381870022061413c897722760fbc483807d00ee3d2c7a281c91e8d0fbe004801107960f3c483807d07dd09e603f800912f605c4477801104f20c1c1e583cf066201f447d83ef124624548a4890a87df061c0c4818b030a383c1f7836e91f70024008807d0b3e16c4391801b020e23cc47d88dd22761bcc7a942798b3e16c4477872300360024083897311e6237489d827892e703c413c8923122a03c4004801100fa1bccb198145217d09e618f90b480ff006c004897b02e2041c477897300360044517812b02e22a5403f83d307a2297c733899080ff004454a801b145e04ac0b8807f30c639fc76282790a7a49da73fc39b0796399c47289ad133e1584c20407f8012004403f83cf14be425c4c8c99f0a16264213cd14d0b5a169c2cf85b104f23b14be79276952b006c0088a2f0256158c2d685a721360f2c1e783d30662568c48786af2d3e2a5408c8ec51cfe49da84dc0090022006c095807d2136297e0c3818b14bd426e4cb909782320c347fcd09b02823d7254ac9b1128e5eb44d34a2f8ac6212a4bdc97b0b0a4b8c2c849c1a55e056c989497b8036004409588ef145e27044b2897b02365e1491e87ff107623647fc8a952c62262a54ac9651d9e2a544b14ff992ca0de43938ff91316161c76787ad12c60eec73490969ff30de40c3818b1c861cdc76d894512c60c1c9b049c180360044095818700123fe44e0811b22aa273c1d790e10ff61ffc41788d922ae263cb1887272a8a0edc03e890d310e252403b80c51e5d455e39b834ca2ab05cc8a9c569121d44d637282989ff323bc517837f226928be4c38ff9139628bc8a7c373194d452613a95149ea701dc7a94e73874639ca8a3c3a11ce739cca9350978742425cb8051418ac6164289dc0f301ea238a477c8ef12e605c44dd83730ace16442c291359c8a281a719c009002e5444b9180b691df25cc004801b020e44d4477913b01e21e440c4818b225645047198173071a0dbc1d883cb1cce266a8a0c09d013e24d4c4889eea277159c281884b140d44d62b3870931d6135a895c009002e02ccc4896caa1c7159c8a686732a41186e871861aa1ab560c0438172a17b1c249254e679cce006c00881292f7d42ee76c92769ff70df4c334e81830e06147b588dc9ce72334737c7d91709399e00d80110252399a734c30d06222592733c01b001242b4083835f030e06240c581431cce0dbc186831112ca04641e690989ccf39bc1648e6886bf0024008801b029242b4083835f025239cc08c8e810286399a739c01b00220d7c0948009029242b408388e512c603c4739813d1ccd0d7e1af81870022006c0c58ffaa15b002400d818b030a0aec15c8711021142960a48791073249da84bc0c51289420649d89290dda24fa827c57d0b0636ea819d8551075405e92083c69ff70bec7bdcf7b05f93fe64c3831b13953ede481809d11b90d3613a988286130c241a645338cc214cc238852f0a764a841aa86488a670d441ae92a10a6619227c4ce7925d93d563a987be9e270edc0f3825b02920e541b7827d04fe38a405280ab003d3c462fc94049e1f3c3c7b190fd027e4272787cf0f1e9e04e485e4f0f826a04cc7c94f0d84b639b412a4f0b9a1a240a05ac00d000602d2784ce5d02d53c1613b95309e071e342ac88329dff0e84b6e96fe9dfb)))) (q (q (ReplayFast.packedGroup 6 0x5d9a1b4c36b06d1268e2c48ef50f59266e2c6899b02f1267e2c4838d076a26424cdc54f166e2594c69851d167d264e13f86e293233bdc980497d873249c433f80b1054a52acb25497389622cf24b6c3b52af125962a98b4092c712f426a494183ce62b249dc18903161e4c1da836e91cb1e44c4748d18232031482248bf87760dba353c6b31de10fbe2af97a8847b061c4c89175039a46ea119c9a312c50566062894e816723443c880b3072e056493b95cb127625ca0acc94101660e5c2d685a7030e004400d8185002e23941e583cd07660ec445f896507de621c353823d125204a40ac8233136a447c09a90d082b30ecc0ac494191a223941da8940928b061c008818527be5e42059c009002e251405990a511ca0f3405d4945933623924a0d0a502e924ee0c4818b071a0f3471f492f879a05e2496c57d1eed23a61be960691cb05e4468c0110ace23a48528399125e2514a888e3302ca23441db988711ca4f9cb9f48e5877a09a2468c8e907322514b9185672a2238cc0b2892f077a25b447288d111c2621c134801127ce25f2468c01b002204a447283bd11a226c44a089ff0232028419d8fe491a3239446888e5077a264c49680a106764052468d5d911a20dd449d494591d242944b689450776286c14695d91425251647489452a6e24bc4b690a50772267c1cc85670b5a169c354801b002204a44729887077a061c4da833705620594c6490f91c0a26a24dac18722fa479c83e9105045e26a608c8946928b24bc47490a5073625b44a98329128a256e2b3859092a72904526977b12b525161de85770b0a254c1e3883b247a48dc4a295231435267eac188e8930f0ac419b492f91d205c44dd48e9a7fa267c474892f2256261c806492f813a027c49798911369268e1d58948930f4ff44b6899f138e23a44c389c52256169c2cf862f121a09c43079891136a027c810499fa256266e3c8818903160e344b283cd1c79261e895879100120624008818b130e266c1c689652f1e621c1e6807d1c060dba4c3d12b130e266e9fe89ba930f0f4c4b2498387460e7c4b0497d867659ea4bbc3b7060925b61fb807e92cb06240c2838d044202ea4b1c949138a5dec4e74957818a20724a5c0c5202d2516b0a8a28927f4ff44b24937830e0e241e68eb11d5e49da3f3c0f1063e1f9a49ac187030a347a494c18b030a0e3c15c48e586522392493c18703161d2c17e46f58dca1bd2490d5610b21241e2ad8eee91ff03144a548f3b1125952477c18b030a4fda472c3111351238e2c3914c91c3161caba48df839a383246ac379063a2cac43e47f38afa4c323e4d7e1078501361bb804c8ebb3754c01955c8deb03bcc23443b845e45a2166c09d02a10ab61c8986083f30a1cc5941978aea2ca207bc6f50025031e73489630636263a05dc1f9076202ec06383510316061419982bb05720ab438580f707660ed41cd8187032e1de468689f9124a241449181e50b061e3c1c18119261a43cc06282c6855b004495c40c781ee07e41d983b1076a004400d80c70b6207e41da83b10b4e1d7407b83b30022006c0948187059a0ab4397895b035e046487342cd92421cbc156c11921ed065e0cb82cd055a43ca166c2d3059a45920cbd19b059a43da07bc0bb03f20ec448580f70666043e0c381852272065c8ce40f786a2062c0c2899101ee0f2c15d40f7876226a42d883b50b4e1d744d881870022006c0c288d5039a0724bc8919d238646ec39693850252267c22b84f8817707e41d8859f0b62061405d80f70f32043c38e843b125a258c485818f226d10ee0fc83b3076a10ec4c587c9128110ee2cf85b101ee1e64087871d03f20ed41d885a70eba02ec1d981850876249c4a2895b120a063c39791608877167c2d887990e3a10ec4818921120e160c1c18a3c8877061c0d79170821f07e41d987f3021e10ec493410f8fe607e41d983b5021e262c3e4c9610f922492087c0f707061fcc03f80bb03f20ecc0878945120a255c13a818f06164a2c6be410f8fe6043c0d788d5830e45d2087c7f3021e241a3f9c1f90762061449689631a52242a087c1f9073623ba07bc0f7021d1f260c38185035e063c892410f83f20ed41d983b11362004400d80c7825204644b08011002e031c66f40f783f203dc00d81f90762004409483b3002e031c08780c5246510ee004801100fa061cbcb8902821f043c0fc83b30022005c06383b10012006c0c2892d135a258c0f298d306f6031445c9049021a0a1c815410f803607e41d8801102520ecc00b80c7076a169c2d8875d021e26a44b180c506460f2c833410f830e031482c907305a640da07bc3b10766251c4a28011003604a408c83b10766251c18683cb21e502ee0fc83b307620ed41cd80bb01ee24fc5288987135a23bc4af40f781ee07e41d983b1076a0e6c3c6857d021e262c4a089b112c20dfc0f282750f921fe4986410f83f20ecc0878159928a0ec41d989470022006c0948119061a0f2c882410f821e5574346815884671a34702415983f20ecc0c38011002e031c702410f91b21ffc14540f7846601fc0fc83b307620ed41cd8937147e268c4ab88ef12f902ee37282332b06002400b81f906a21eac2b880bb0a9a006cc69810f07660ec41da839b11aa10ec4c589b112c227fc47f8a2506f609d40f28159014603dc3f58e351061) (q (ReplayFast.packedGroup 6 0x64402d85f3108e21448a584110bde43e426f93db23850a362c292aa84f30eb446b40bb802e06240c293e9017508be3649536842f4c3491f922c83330c648be914503963e5a0c5c1c9231905868f1917d039a45120acc55d1de102ce69b8e0b225e074c8ad4017816605841bc801702b2061c0c483a1078a20ec50d9855076e0a444cb407f8b0a453200bc15900fe06240c3869f0776097c0088017019102ce0598a1680ff01fc0b0c9bb066e0f4c0c380090022061467d8912818f15f477b407f98fa056405985ad0b3e061c0048011030a0074063807f07a60f4449d826100fa1a0c7038f071246240c32b891e80ff05641dd879302b202cc4dd85ad0b4e167c0048189002216c40c5801727fa05241178ea71d0a1a0c03f815d1262283450b859f0b621c740c28657244a457cae790ce818f286c059801d02c205640cc821704f2031c14681851d3616b42d3859f0b6208bc74393fd00fe1c7449f89cb138e1bb48b1428d82b20edc0c280090022006c03e81291ee204ec872427982b202cc0b08923121a0de47a340c7803a05840ac8199030e0024008818b030a09e4146917d063250a49f393611252031a146c01d0b4e167c0c380090022061403e8d371efa18bc3bf807f065e23bc95c813b21e109e60ac81990b4e167c0c38009002206140e481cb039a09e41db828f00fa34dc317877f27c601fc4778fb925723da4169828c851f169c2cf801123c63e5c31793e7125201fa13cc1cb02c205640cc82170012004403e85ad0b4e167c0c381851a6e38ac3178e8700fd085e0ac80b3030e0024008836116523ac410b81cb140d085e0c3818912463c2c486419984e205860ac80b30b4e167c004801107a60f44130817100fa398431789351d02248c481887f123d05662d3859f001200440b08199042e0f4c1e88159003a05c403e8e610c5e24d448289252f5a247a0acc2cf042e0ef40b0819902b224dc13c8553066e0a3c4b08925035e26c2147c28f05960b249bc433787a63b5c7a2428f928e18744d3421782c209ba0ccc19902b2058416780b3042e0a3c0ac8187001200440c2898f07a60f4449d8eaf12150a3e05982cf02c205640cc82171376004400d83d307a224ec49b81291dae0b24744427982b20b3c05989cb12be26b449b81af1245085e1d0821712be26b40628233a45a0464b704217a7fa0e841de8379078a20ec41e923d1186085c291855d0ab208cc13c85a51dfe254213cc8ff1bad08ce2d8859f0b5a169caff807f018e1c7419b823320f61e7c47f864b01623a8a119d30d1c1d085e1bc83c5107a230c9fe8ef12562192c3728ea302b602c4477807f11f6554c147419982f205840598187030a0f4c1e683d11276007429f84710332381caf882172be5066649189050b6a247a0acc19902b205d20ccc161059e169c2cf8149046608bc46883d304f218bc49b8f4503322ca2468c15902f108ce497815982c24f140c380110036062c0ac83b91ea505664688161124e05c411985b10b3e16b42d395ff130605644a9832920f9249e2d685a702c216c42cf95ff27fa38b411948d182c20b3c03f832f125209bc03f832f00220f3452f892726bd0586167826702c226ea117c149072a49da0b0c2cf02c24ff41ca8793029249dc1dc85b10b3e16b42d395ff0012004400d807d0252252411788d1121508be03b8187030a382c7be8f410d8e08bc7da49498022006c0948905135232620b0c2cf04ce02cc4a489cf12c229444c191d7107a230c9fe8e6313fe15749588ef10dca192c751815b02c223bc4c5952710fa2894526924b00fe28cc51f84a7260525261678267129e24344a485ad0b4e167c00480110b6257fc062807d00ee3d024a7c0b3129e248c4af80c5064a60aa4a7c379129d398e05886771d453986856807e859f16c42cf85ad0b4e57fc1678e2d879a0f440ac8e611cca49da167c9bb016653c4167894f82b238b2167c0b329e216c42cf85ad0b4e57fc3d983a1078a20ec0ac894f1cc60b3a716c3a1078a20ec91e8dd51435281e03e8e2c859f48f4b3780c5143624c450381e5059e4c444cb4f778afa3bfa7a9c2fd05f61d5c0954f478f660a441464f45879a0f4485d4f0ba0665caa0ccc121084e00240088f0100fa06647164ef78962148275dc38f224d3abe03e8e069d4706240c2839504513a762c297f49d2b0de41484e7fa7d6468a73ec38d1d3139a6369863f0da921d6b34864b1d450bce17982ed06dd202e229880a855f0abc43a4e6784fa559272dc5db18c1391639f827f05fd38fe29d853926265cf49574e3d8ada1c2479c866d0cc21eac3c083530c3e4bf42d94e358032605216dc26324e904be1cc9734800f001c001812e81db0b9c16d80ec9c6717d42e7940094270cbc509420d8056083270ac5731d7538361b98e448edf172c3b746e986b61ba2704c02b284d34ae361928c9a3f15b485e4d0d806a50a266fc3892e3132de1d88e14909300ec42444db8866136a0c9c5c703250da61ae836886b30d6465b4c638cd659c2595c02b1c112ca60158e9c858f0e9416342cf874a0b3a54ac79124c528e61db8a3894930d1cb6942d9874a0b62522c341275529061db8e5a947b052ca514a3b872a34aa514c3bb2ff5284e1db8e9493f30decc5749ef874e62ea398c3170e6127161c19644936b0cbc73e436b874e) (ReplayFast.packedGroup 6 0x288a09ac8410b0624fc50c8473026a56140a486b1142a1f4c09083bd06525864c15883b06be246a1b8c3d710821e3c1ed83dd0b06217c43084a90902192c41d893f1432159c1d083c506e24a8249fc3dd07b6269a420c4a91082286449f89970a3e28524cbd3fd073212a41d087d307ae0f641fb95852b061beca9b958b0ba2192c8f78893132e385c3a194f2932f0f5c1ed898d144e155c2408e6f10d124fe3e989d690830f5c1ed893e89430f5c1ed8996826b12844f5883911e2286448883a10abe222442089a3026921063c78ffb131920e63e989d70a2a280a3e5c3f7131904d62af837707420f741ed883510be26d442087eb1db604d40aa421d87760872250c99f06f21f4c1eb83db0f9623ac47695530caa128441c47cb8fa61f2c32a89ea8f97275c4f583d707b612843e5493f86f2157432a88392aa51dc61fc893f0dca5964c77864b0ee24c4a244c865091126c637287a312ab192cb2c47d38fa624444aa49ab873208723bbc3d707b65c842af877692ab255450e4999829e05ca4aac9550fa6159c2c885850a0628224aac7d30ace164429d8539133225524ced7732b252616c0e895dae460e640b9495593d6280cc488889255e29ac989493d8652004a48dc583075e02fc062893d12aa270c5168a2b06525764b0c89a1107620fc91e9237102605ac3dc963102261a34393927b123606b430797a2927b0ebcbd8850d2c2a26ac4e4895d247a383441d89851986496449e49998fa6159c2c885851412160c1d7878f023626d42af855711e2280cac2850d1429263e0b888f091cf0f741ed855f013e52623e9c9990fa6286447385630b22161c50e48e7931e28243c683dd07b6160408d8503144e23d42b0850d10be26d451187eb074e3b3c473498f8f1a15a40b885910aee161c5138a3513a2156408d83a113691f4e4cc87d3023628223e9c583075e28643c689b50ac21f4c47848f780c64f7a3e9c58321c21fec3e9899914321e341d789b50ac215742a685910a7214ec4c788f713621ffc46c950702e227044ce89b691ef23dc4e089f293630f741ec873709d5267670689fb136225ba4c7ca190f1a160c1d789b521c248f441d85590ac21ecc47a8171131d26662c285910ad215342988a2f1332280c28b8a149333161450c878d07ba0f6c4cc89a310be14b43f58801261a239c3a584f702264384513962f1201239e473962f13392666988896d2af20e6c4de88f114062664188804c936b0f741ed852d100205aa4d8d5c52ca626524d6c3791db526a6194928e934f157432a951e9347160c50e499f8ac2157447649978caa1f2a4c8c6e52ea1263e513972b137d262e1dc821c93070e1c99c4961818a30b24afc15b319a04324acc6e52fad255eb3b810307225f3410582b892a709dca5882c092a3478c7d881cf2319253e0f3835304fa088c16d803d0035252604f89572dfd251e2ae8de4928b0f6c1ee8832927f15acb7b888b01de232c4ac94529277199c00f49378c56119249ac30d0622319a498c5670f6100ee01d9871021124be33b88ae91df15446f24571876a0e342b888ee92530cccc69810a924f139c27190fa924b019c639492382863d2248fc0413065244e0f3825e921b0d6c93c41598caa0562485c05b17464bea482d0fb09c6440a481c90301e203d454d490394fa03cc63748ff8ba2190400f4009801239f247dc0091c7923be004899091af00244cf48d18012268a459c0091f11224e0048ec2908f002477a480580123b423d7c0091da91c560048d92843b002410e468380123c4a30ec0091db9002e004800a89570024255461980122a722f7c0091d6516ce0048eaa8b63002467845ad80123a922d3c0091bf9167e0048ea08a83002474c44cb8012284a263c0091d21127e0048e8a882300244da43f1801239e21b0c00915290cde0048e748633002473842d38012397a167c00914810b2e0048e568553002472a428f8012394a11ec0091ca106460048e4e8313002438a4187801220120c2c00924b504460048892821f00243d740bb80121862016c0090221007e00485b28037002400f4017808a5282008d6810a824aba004c017001202ec4a289128013244c00b85a70b3e061c0c48185005a00440878009067a0cec1548ec51d8e08f4bc8936327aa18cc22b82e309f100260878011005a244c00b85a70b3e061c004801b030a0a3c11e979103221dfc3188459020e04342b794ea851f244c00b82cb047900460168913002e169c2cf81870312004400d85b1030a4aac087828f067a0cec09582b105520b14762913922ea08f4bc891af238243e475b85f30c664f048e18427234e13a41f8428f821e169c00892ab1226005c11e802d1226005c2d3859f030e06143bf877d059618c489c91752f220a3c8d791c12386109c2f98459058a138c1f891a6859700b44898017030e00440c2862b27da5e42087c913002e043a147c33503230ac41418767060e244c00b81870022061489c9175047a5e4404591c10b8a4fb422c84572386109c8d391af098e127a041c137028643ca016c913002e061c0048011030a42e489c823d021e5e4401681910ece1dfc3be91c123860a4c26585c50dae1bdc45992d30106109c22c9331234d06464898187002e0614bc8810f047a45d489c85a70b3e004400d86332782109c22b91a7235e))) (q (ReplayFast.packedGroup 6 0xf7429687f502aa04dc4da434589020f6c1ee84510aaa15f429687d9106505de09a84510afa0d14240855507ba0f6c529878d070a24042968835128a03bc3fa88cb1106055c44587a30b1e0264bb186e524ba192c5009519144d04d63e58135097215b40bb8589069656ac1ab87ab0e020f5c3df8f550c810f5e402889309e50d5e2c4835106ae11c4ad388d08697162425c856d0f22130c950871306a20d5c46895a508e105de09a88890ada1f2c228857d068a12044c68177149e14644f3834b01de5bb450083d72ac64a844e88397063a23f44a143d7868a11443258489094a291a1a5c481068a22244c6837d0ada11442aa83d707ba0f6c0aa87eb0fda217c41e834b1dc239ecc2d84d130a227420bbc481068a04d4444898d06fa1f2c22898d31a3e274407783a1109904d6240814f026a05dc421c34508a2210c43047cb88a2141c50446a99c52122a1a2c4510a3a28541d78451090215541ee83db0f1e15ec28d851311ce5674441858f106a232c46987b9068a1aa44ed89df31a61ad4a4289e28d530d144b583dd07b61144240959d11a615ec3dc85550f1e144c4c787f52892220c28388e70b1e20d4465892b0d6a52143e586a931a628c23e5c48108a215544c787f52892144c4b5851b0f96280c3888974925728ac4c089f714421c44ba8434592d60f741ed845109025674469857b0f721a343db87270aaa1e3c28d898f0fea512447383bd106a232c35889670dca222c1a28d270c560ccc369959104ce24aa4b5c3dd07b61144240959d110623ba4b3c4510902155428d898f0fea512447387850f020ccc315896a91cf11442bd84810aaa0f741ed959d1106163c4c787f51346239c283851d2892146c4e189c912ce26cc3889751094e26da4d1c45109020f741ed959d131e1fd441e837707460f0c0a1923089131204228855507ae0f6c3258675091126861c685b0933f189c36a49978e222bba4c7c48108a215541ee83db0f1e15ec29644899286028cb1e84890fe124fe79c88fb0cda1984499c7470e7a007a48dc32d2e05240624083dd07b624fa47ec55f01460e84bd446418f2611c4766835106c30d842a58641254123e634b85328f6319ec3d848f5873e5c9a240c48108a123c627391ec890323c424085131405155eb6b8557107523b62fb88eb90d218ba473c513137d1aa62898507143d02b642388d10f7e0eec2ff86a8814f029c056801a90d3172c2e4812e890321a42409585143112961eb83db0aa21294640963890df63bc24b48698a3a2852430c5130a3a288a421c5130a0e289c4b68a1e8903120409a81790a3a287450a850712da2822419c3792d4d12062838a090a36144c28e857b0aa61e341ee83db090242ac2c74481940612e42408a1513ae129c4f587cb07f2270437e870d2b1a25e2403d81d02f11f4e2ba84b90e2e040c26b47cb93d6280cba889d68e8728c44b689cc8c231a6c3a1455784e207f2275ca4505ad12062588a0e88a304d450543d9873215d475a819700863ff420585d3025d0d164d989df13a660744f1413588a204d44de848102e2287405d8a19068a0f6450444a184c22c921ecc3e90e4e16043c683dd07b20f6c08d84eb10de20cc2b088f089030d1409a87d3090226cc28589c28903263c24084a1068a1f4c2ab87cb0c22276a2abc3450fa6155c4f047cbb1a61f2c2b08a188f971e3c1a283dd07b6160c41987f9075e585450444a18a1a0d143e989dd0ece155a240c13513790d1609a89bd02e223b44cb8481123623c42af88070abe0f5c1ee83db013e120c43488650fea581c1a284a10b06294a250c0bb108512064cb88ed0fa6120425087cb13c602ecab489e70c961e3c2c188e68f97157c1eb83dd07b6027c241886910ca1fd4b0383450f96160c28f8a4b0176293a3e5c3dd07b6157c1eb809f0906219443487f52c0e0d14474896d0b061f2c5294481932e23b43e988eb1266120447e851f0a2a23e4c6988f489030f5c1ee83db0f1a1574240886110be160c480851f12da23e24cbc8ed0fa6265a421d5690c96210c3c7858311ce23c2421c3d707b62404523855f2a221204421894292371f4c48d89978946275a48dc0bb08e6246c50c88f1100f0f5c1ed880692f311ac00f48ed8b0a1f4c0b8914d11d924fe92a856128f123b64e988ed0a3e14544fd89f112da12e4c698a0113fa246c3c78583075e58ec4da87eb026e4952499c64b0caa55a447e491b933e23f42af89fc8deb230c3f692550dea222a48bc585271504d63e989d7026a27ac8a685850a16282242ec583042d0d7e20e841f0b32000c2034135826a161c1af88398ad216423bbc407313d0d7e3e9835e8c2314542858a1e86e34bbca54986086bf275c1b888f0826b2874308835f1072158c09a84730fa6164451788890a7228ac4c08b0f0eee290a420c5630b2214e43bbc7091e7263b4a6484d68c2320e41af95110fa6275c25189d706e224cc05088f111120f5cac295370c96285424288690fb261bc4ba435f877a1f4c0b989d71072287450c851f0a1628541bc835f2cae571414889a086bf1e344ba858306360d7a2abc50b0a3e28b2228c7d30a2a275a1b8c4a30eed0d7e1ee83db0aba55cc4d6413590820e842c1893f14320dc42ab87d307ae0f64254813513b601e41af883f10ba1144308891686bf2e14b0c897907ee) (q (ReplayFast.packedGroup 6 0x154c43a87451cd612c42c7888311860cfc4a2857d0aa612c42c788850fc2220c4618ef70f260ecc1c597df03ce49641b7827f0a1e01dc06f80dd013202fc354450f96aa21f4575433f8f2633442be85530962163c44188c3110248f477b838b065a20d40f38a39017e143c0b6864b0caa0cfcb3487a11b121bb463f48758afa154c1d9838b18ba618c6d684b11dee163c4408883247a230c9868c5317260dfc0f388752aa6332a4a2cce710fa5c0c629420d8afa154c1d9838b1bde12c477b858f17ca220444281e704c248f43f0930d19d62d6403b80dd01be02fc04c848b24ea0884714827f04190f861a783e11b5a16d461447458232014430bc4b11cd50f8661f8ded0afa12c430b434f82ea0e2c0fe87452b8e36c4132834f2a3a0f8448095750a5e14e49e4869f076609943a0873b0efa5abc1b486cd2b56144c6cf43e1a7920994a8e869f0f26618c1f0922b26c6079c0f680c9000601740d1892b8a3a2d545f08ca1123701dc386c18f1ed90d3e2be878d076609945ac891b19d60e9c08c930d06261fec3ff882f0a3a144c28d8df31ba2356c3e7862b194a0dfc13a836b069e0b5439381e3035a1e0412b870d0dfa0b2a48dc2650716618c28e8df29087246c652474583fa05d46d8884307a60f3428e8c291086099c49587451b5d24ae09680c51de61e340668db319a25e3408c9035207206bc563838312551d166d993730e8a1b1c3c448438a3a210a4a1c6772615210e1c58c291b5e618c09680c5019a215c81b461796ae0b1e06283ab1ac507f66d581fd058e185c13081e7076636c496288811085185e30b8843110248f442fc28b1851210e2a9857b0b1e13fe2588dac858f07f40ba8267058e079c1d9894109fe4b1444089471ad913fe13389410766079c6c592c5110223ba163c1fd02ea36c42a982670af60b1c1ee923d0ffe220446c89470b1e2404aae84ad0d1a1b4436986770c5634d21eec28b2eca3002163c2670716618c48041fd9b560b1c42181fd07a636c41ee857b10bd0f761d785530af62f7c56384b100ee4bd42c792f70e4e2204442923d10264384bb28113172651f41808b87035a0dfc18f81df0d6613fa0fec57b058e05d46d8855310860f7477b894303fa25146728df9061a220464f85130a3623bc6e58d552ca6361a4a2cb53063e144c64f95c51b95250e28e8dea83fb15ec77b81fd19ca04b408c90f883fb0e0c2bd8ef70aa60cc45a981fd00ee22044608f7f0a2623bc6be87a3010a372c2448d8687bb15ec5ef84b10b1e220491e976517260f7441a48438af6185c421885f9dee36b2421cb752f5a2f7a30bcc3f2f5a37b2163c1750c2e0f4c1e6826510be210c4a2894f0706250c1638ad706263002163c78f051603140f2923b058e1c9c28d8d27197d250e4a18ad7063e2fdcae285131869253e1d7857b16ea2b1c06280772476585c39384ad1a4e2eba4a2cb57063e0c4c6518ce92b8a144c6e7485f84ca0f341e9894510be5f7c1c18c29128604b428e91050232339a4a2c265079a0f4c42f89450706253c0628943247604b4393851b220a349ca34494f95ae01dc7cb80850c561e243c587270dca58c493e8d7c928b2dd456380c500ee48ec83e8f970e4e349ca0d485f987e2d5c06280772f89185e0ba861710be0c1c1c5978e920314746d7485f8716217c421d7df108624041c1851d0f1e30f4673828b018a24ae0f282c690870c1c1d8892b0706210c4a1c3af0f1e0a2c06281e524761c9cbf5492b875e0c1c6f88be3187e0c8c0f2828b018a5ff4651485fb0c604b409e90f8909b47040d291388c2f05d41c58617109a217c41a851d16aa01dc5aa8b251f1e32849cf8d28920337c4aec8ce891fb2e4caec8be0909b618c3e7812d21f2213408c8c5315fe239e0c78077227221869cf8f8e909b2e4c563811900ee16bc7b4868d2d3e021230bc1750c2e210c0ba8617109a217e09690f902321474673484d82ea185cbef83b103ca0eb43c78b25051603143fc87fd247641d44118727117a08c40d6830504e622e4c5983831945210e28e8c3c906b14745f046178716618c096919d21f20cccaea812d21f204645c98aff18a6031403b818f20ea3e3c30b91389067063c4bd47cb9bba5dd465b474385a6253a320c575166115563a08e168a3360fc3d244c3ae0e4c32252c3332e051226372895489030e1c13b94fb068911f6693862b0daa4db436985fd05a511460f383b724b25de4b4e835903760b4a1eec33103f90f6e0c781dd0ed2555cc02953c86af03ec95743458ff2234cb1890e10e4e044c6ee417784ce618a0abc3772eb104d6228857d090215541ee83db026a0d5c3c683850a5a20d43fa88cb111649741a28843137d04d609a878d06ad04d609a848107b60f7422885550afa20d4465817702ae1b944458a1882ef1204228857d0aaa0f6c1ee852d0fea05dc09a80ef120248c4283851d0e86292a0abc48108a215542be83db07ba14b4400813502ae0ddc1be8385139a2624577930d135d055e0ab848107b60f7422885550afa20d4465864b290a0d5e09a8a1882af120422885550afa0f6c1ee852d0fea055c04c9753106a232c09a92df06ae521450c4357890211442aa857d07b60f7429687f502ae2514441858f026a11f44fe8345136e0d5c1d3899515de56844b74357890211442aa857d07b6) (ReplayFast.packedGroup 6 0x1bc46d6858302d637544d79631022602fc393927b12ce2ce404281ad258634fc03b83251f5e077c2198fa88de31d9c1d096d710761a9c41e87ed2caa2aa46d988c3246e195c43b868f0d2217642c182172c62281499495c50dae321c39c86f10f99210e1bc8bc72d4e20f43f688432caa2aa2421c8e11b5a0de45e396a7107a230c42f881707761e4c421887710f236bc4fc8c8690f305241c8967704ee0dbc04c81e31169210e1bc8bc72d4e20f446186571086631a42fc8e11d9e36b432b885e90ef195c6cf8559318d1a8e25586a301f91d8631d85e90dae196c337c695114219ba37bc32906363282353d2372aba36ca255c0dd01fa0a243b084ab0d4e4ff220ec6f7116210723e8c79525c11a9e1d0837911960f1441f8813107648dc43b83b7054a079c6d687d11b662ce4c2a955d00ee06b412181b93016061c19281df1b3e1564353487787420de41e2883b0bb348f44d744ab877a05cc1dd85870f26079c0a4839501620a941b780e710ee3aec13f85d9098e12aa2ecc5650cfa08a42ec80410bb60434b8b84d28957318c255487790ea192c42f487587761e4c0f382a290bf0e8477888438a4620d610b8cd085470a94058839502920a8c114859d2d3a1dc602081a8854705241ca80b1054a0dbc15182288ec303f406e82890ec2098c3b883a103ce0de41e2883b0fa348f44d78db3076e4b123e6c87b08391dc6470876187420de41e2883d118636b4aa98d6c85130a2407e80dd1852238c7218db28513037407e82890d4735b4b308bc6826b04d470c4699826a1f42337c13510ed165e09a85968a3304d49e1441d826a21e21eec1350f990a261de89990512033461491d7107648f455480c5136226cc1dc94b707721e4c8eb883b02920e546d780c5103e0ca483e81e326c50b0e194831119cd0a2661491d7107648f44d88ecf12d626ca128c09f128d03f606e897513022aa442f828901fa099447082510586107447082c304ca1f3c315930b2d3e0f7433787eb059648f49b68331135d0b0e497884284a30a2406e80fd11c2099442f8aa90586094420ec561083a1fac3fa923d119a26bc5928834883b59541ee8be5164a23f2128c0dd10be0a2407e8265058623841d98aa9070a15843e783dd0fd61fd491e88cd135e0cc4c31835306aa107431280850a321b4434c82cb05523914c3e8e2704a201acb9f8647a86a04aa28ccd2b0632096c55982fe883b1b5432583190a310f762b094492caa2e1a161c265071219dc0f3892f0da21b54111869d0b9e18ca07ec85f01ba0a2407e8aa883fb1c448a68539280503f607e82c30ee2238c323841d2caa1fac91e83dd03fa26da323c267093f03344b59074883b2f84be08bd2858703f4471841d04ce19dc36886d50bea1abc2cd863281fb03f44718771058625ac4d987f90fda5954b178bd28587099c4a140fd8aca0b0c07e841d92d626cc3fc87ed2caa2f1a07ec0cd0712099c33b81770da21b5409685f50d5e10740e080850c8e48bc038973f044602bc0549835293e03f400d42c38b0e0fa4aa082c3019a02144b589a28513037442f8aa9136a0a243518771093d1a8e14488750a4a0fa4351888d02420ecc1c48cdf04c2079c3b08ec526c51d8609087610dc2245243ac88d10870e24130927f0ff226bc11c8df33086210a24fcdaf2f82367a144c2890ee221d2144c289111a08e46d942898b0e4c2429284c707d20064a798875093e10043c583d3010a0a24bb88b1a90eb21d46cf84a530d2321a4dec0852ee126d642f89b501b926de6f997c11ba126d647180cd019e0c0c4b59092936737546d949a7a47a26c242fcaa901ba269c42f89b304ca23844da89b71b1126d64d380dd155226cc47082652b7a1fac3f8923d103626bc59289b50766079c9628db29377099476285c90712337c0f3848b1c0219942fd96a3003e1e5417049b3936635b24dbcd8d2bb2610c6658b2518fd26ce04f83850ac225ac59c80771d81217e6b689a701ba2aa442f87cf2b7a1fac3f8923d103626cc4dacbc70e8a58324d9c8e102ee26be6d9976519a1217e6b695bd0fd61fc491e881b13660f740bb89af131a217c6204177871205da1eec3dd19d631041d396669367161caa089b192d630a466883ab2cc926be5ba828b17c9269e5548d6d2fde36b24d1d0451e8201e4a34492f8f9e09941c4867703ce24bcc1b86d4932b0284abb498f84ce54724c6c1e51389262603c98bc930325d40b9497b874e046407993ae92eb03740b88d1492df01dcaa5496b818a30a240ec81d1ba9259e3158ebd2db21b2a4aac67701625c3a4a7c45b0c065a1a4a3c0c501b61f743ef923d10c65394b7f493787f224da465c2631281219e1ce8c0090cb0e7c62045298cba028446488cb10ca219c2948486928b02c4b96448387ce120a11bd739046d223643a8aa8894b0984252487f894e35b243acdad10fe2f1a41acdaf10fa321a401c37f10051d1659c818f190d1aa61338c5c81bb03740bc465183ce098c962450f93621e82240c13507060ebc2a9858f25ee22044419237118658c4beb87a30dae17a42df865111190f861bc8f76869f48f491b92c50eba07b4aa7801a867f09dca7d41fd851607f453a820d865a12020fec28b14ea2fdcc218c3c81bb36ac0fe95c702ea0d3c1f08db1041a03741308dad0afa3bdc5e340dd8afa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65c24f807500220244c0e95831ffa15d4ab186610cda2cc40b883d32bda1b1402b81dd059237a45a88c3b0b060b1a164c66f15461b643ad860308b6355a0eec0110f2201d41c68149012215d4ab1866116620f341ed981d2bda0f4cac1866d31a65d24086800503e20dbcb0282a90f11015e03a8011303a3ff43e088b312d60334ab3812d20ee40f482f907f210e0b2402b946c812301d40b881dd012113fe77980c52fe502468dc809100ea05c41e9801d09fe185c865814323bd14ae09990c089ff01d40b880110aea558c04881970436192c04c98d32e92077400e8b4509fe565c28987df1926205c71744ff8a262f4a048c07502e2024400e84ff1cd612c48dc44ff80ea05c40ee807502e2056c27f8091002200742ba95630a563a4c13097df0e8a4562295d67706910246295807509fe0ecc0ad8171002215d40a4838d31a65d24ac186e50a82582c04883d50efe46ec4268f8f03b22d12048c6fb2ac617441c694ab31a60ecc3c883d30b66199c00485d92c0a0dbc439809103325a1457f830d15d5176615482cf0376039c1808e27021916ce2e885c111fe3a14073989a8a8309840f38a3a8a5701d427f80110a5605c4480801c8a5715d442f44ff819a25ac03a817103ba42321edc01501ce52921dfc8790b1e15446c643499b9a14ac6f341dd89fe36aa0b6c2cb0da101d6008807512ba05cc008817900ea54441cc95372b06192c3308d1503ba0d240b64327863a20620b6c6e5064e1bdc0b685b1074236cc5e39627107648f491b86a70d1a26bc6ea90e12c6202fc4b581130e4e614a193c7171b3e145c6d742c3837625da119c2690da5077668a817900ea0044ac283f72b061b94a9b864b2a2205b61d08bc7190e0c6cb138d6d1b3e20f405080f52a6901d66d68d1500ea05e4008823306920e84c4882c307b62aa41bb8daf178e02741df8db3078a3bbc6cf883b107a20fc291923d246e1a9c3f6881302da05aca94868d02a202fc08987270e5e3bec0778cd1076e49ec0dd81ad198a09c4087860f064e4b140ee836306aa063416086f087b700441fb8867155200445e383bf1b3e56ec1aa83511e720e846d983c510763b7c96243bf8742241a1a4c179068f2444008430387f21172161c303019e03344b5826d20e108ce68a801102f208cc03a82c31b660e841cc8567068e36bc4468329107620f441f923d246e176435388171052204c5e3868d060660ac87096311df602fc0898727301649ec0d681b9037633142d983db190d0d1ec48801085870fdc6d983990a821684c48984f0742159c2c88577178e321c1ba97ad248a20d418d97f9185202fc15481bb1e121a34c53423380220e6403a8179043a6244066896b2d6101d66d681731ada0b0c1198d151b6636bc1d08a0500e90b0e00883991a2a08cc0bc821d2b06262ca9b80cd12d641d4c648197130e0b0c83e42339b5a00440bc8d150c1a08cc6b683f710ce1cec1a4834707462ad4652972101e20c6c3f887ef103620ac42198cf17ca1b94a8b4233802205e468a860d1d9e0efc665839d04650efe0bc80111a2a183439c856710ca3b3c1fb88670f9a3b3c433864f077e20f43f6972115511f361a4839d15162e4cb9096f510851ce639c8d6d0f9a1ceeb938aa88e733b3c1fb873910ce193c39d460d9ada345400881790732183410e95370c965614ac186fb0e0e1b940a483f70f2212a41d08db31b3e321c2c180f506e60c6c5c2883511564914784883b107a0edc34680bf022648dc4149631319e1c9c1398741a4f606ec742460d92d60334306473b877e269c41d464f86220c6c629460d84de41d22cbc3972b750f760dc927a84670fdc63f8aa106ee3fec078831b0ab60efc6bc883d0e121fb4a8b864f02a1026e062823280eb160c25483292c3260ac41d883f0186030491e92370fc21f5487087b92c62183408a86910d1e1ca42cb83dd00ea026c06f45b3873209dc2d681890b665aec0cb45338d3e14ccaba852f27921d0439d88a1047a613219bd4c5066d228619b9810911b5b5c1e3832917c121ee194894a90f323bc28e8d8890ef02ac00d486786ee0dcc540485f90ca0eec1cc81490f225d2442f95832a6e1bec38385c1098e3a149b9960505025d0c0cb485f8732560cc2785410df6217a432d4c50f5e572442fc4c70e82604225ec73b098d0d5e25e83569087028432c82008ca719ec334801e8c1b183432986c08fb702d49a247cd8746219239cc39f10cd1bc63a28bc68d470f742cb449d8aa6163c94e888e85b3501c24e4235835e08d416c868d0e4e1f0204ac1db01290846102821106dd19be61e8be1125a362232dd7bb2b79193e32780a1013e29a2327cbbd013a2a82309c57d0fb63bca275c0f106fa0b3211bc4eb02ce1c9c3fe923d1c2e208c41d868d046d13ae1d083110232059c3fe87fb247a208c417883b09d508ce1d08232802300446d844ab810a3daa144c583074205642ae83791de24ac41e2865b0c9e20ec91b95292aba17a436b866e80231a8c255828901fa0de406e884307422f1cb6b883b107a20fc91e92370fda230c40996551b662aa4353868d0de236bc19494e70b0605ac6ea89af2c62367c08980bf0e4e602c93d8b39035a06e403b81df030e1da430993291a7e192c00846f187425b5c41d86a70d1a48f46d9883f102620f4461923706f2) (ReplayFast.packedGroup 6 0x51cc25282670bba1b3435445dda8e6129413383890bba0f54366c35d315a210c8dc45dda8e612941338177010a1774104880b0d9a03341d988bb106a13e42cf877d0da9202e104856f01620a944a282d92956396cc7746cd8ade12e4b9f815b09aa543c92545dda8e61294133808512da17744a088432fd201dc7d745dda8e6099c2ee8677054a62b44a28c6103d652542cc86cc8bbb210c2ee4803a6da22722eec5130a365fa42be82c7182d16d60a090b688df07ac00d846f14191296a3985b506665b34252896d100602c42b982a520d203e406780cd18c621342ee880a90bf24cc3c4480b90ce26c420b890108c51776042805f0bba24cc4054803a8e616d41999657094a25b46c0894723be033484680c5027a282a2dad4730712200c05882a50b6a079c1308cdf0df3088450c8c608b6b51cc1c485b530c6200c4b680cf18c6033415285730162052437c820901f6217c4268a0907aa1e141ae8a3a941325b40678c6310be278429d92df0cfa0e241e58a092e7d1be6066960b2e7d16d6a398803019a0a942b980b107a60f342da874b1016285c10489f28b6b51cc40183cd07a625b40678c63019a0a942b980b1029216d410480fb10be21343c289e109a21be22dad4732ec20e240ee92b9101628542da480b84061e143c484f91016125a50fc0cb2b5e0432401d4731006098450ec9472371286ebcc93de9433089c2ea82209007251c06688032119285e3c287890b961c8c2d18e252dd2391250ad60b2a9a0664015948294274c74c0c4a0f8372049c26e480392c203142be8c3117ea200c6114a0d80361bdc04b4a0b8afa163c440923d21c230ca504c00f00be018c27c89331a9a5c322dac5130b69281e05595af2e7d1efe47c8847003e1a6c3df4a0584ea03c4c4e4a03889e110c7cd49ff874227fa500c1dd257127fe72e8ef293fb12b467e49fb88b600e423149f98b1255d24fbc6d30da2187c16949f3824e049442649f18e1e18943c549eba70202f24f3c6030bee118a4f1c8470f7d278625c84f300da4e2a4efc51d1b3517760cf870f0c5217724eec7570601276e0628c0c90bf1d1c42f4225a93e08924ebc5a30b321d1c391878093a746e483a80d51f1d274690886b32425273e8ef90cb027e3eba4e6cd4d117d272e0a596fa8f630e5c38387b0909b2134054801a9393118c22e85cd081522fe3c981e7117d111e1d08446938f15f492845b595aa2d342da8b48938b031461349b5a03a3eb4068908a936312c42568d42926b26d449a89b11971270e2898c38937f57ac23849b5926a26d24dbc127024a006a4dac3290636315a4d9c31119ad26c61918c4c935f2c4418b8af6934f15d43a387ae90332064a1442818502168c0e249a3872a05241b7970d03ce1aba4ccc53128f524d618b8934930309dc182466b8cfa19ac00f497d82221182426c84d00350b66a8182d88d9b1abc36649778eb21d4499f497588da061a4b7d833280e11824b5c5bd2719025604a895092cf5a0c8dc495d85821dec15c49478962129c6b84047810a011a158c78105621e224a1d70d0d0124be01597a0925b12b46a4492b9f5e0504865491b992e219a483d1dd006a1182480c6230c52007a47fc51b0a26354a47ec4a71aed22d6882813b1f2d22c625f84f6914312c46e0488da80e51fc269487fa23204ec7d748799c9a152a43bc5530a9e369a433cfaf211a034480f485f8972169c499840131c521363da9450908712b42538d30906b4afca1992868b8f171c01147458e8a007a40cc0ab0f9b00d40cb47c1821a006c05281968e8b12fc371473b802a1304a664739800a04340cb4717919625f237bc0a510ed1a9e33d87208c1b153c306466f8a3a144c6d24651876e1942327c27d11c9185e0f38263044118362a88d828bb3129c6b945b3835e0b52299d50d2ace38c2217c2e103760d3e1698cb28593105c22e42af80d2006a0cac58d00ae05d2048c2e10fa20b2c12b40578022024403a85752ac6560c598981d02e20e3402b834f04ca5e3c0ca82af02620b242d9434f80ae004404880750aea558c598981d02e206540ad95492e865bbc747813102560d3c1648c3b018a10ba1a7d81d0cc20f4caf682c916a22be461d42c9b03a21fa0cac057002201d404895830aea2cc4c0e8171032e55ec164819510fe14ca164d57b303a0f4c0ca887f193a2d445ee8d85063e063c0508ff0832b21fc0334057802201d404895830aea558c598981d02e20e3402b95492e8604ac1a782652f1e0abc0988195059216ce0338c9d16a2246c5ee42c9aac60e34bc782af04ca2cc41648b2512550b2619c888906910656ac185752ac60e34bc782af04ca2cc4c69974931aa1dfc8d582c9193a2d445ee96d103290d3e03a8011012260742ba8b3100ae5d0caa4812b02b65bbc098834f12d610be815903702663cd21a7c3d31e1d015e008809100ea15d4ab186610cda560c598981d02e20e340cb957b00ae0994bc782b1085e0ce424f834f0a6732745a88bdd077e36121a7c265076615f41a743bf831e02847f7434f9b9a0efc28e80fb020222041a78df2893f0fc49e4442f802201d40489583032e0e3402b978f05620c1c1328575166255ecc0e8ffd01de05c4c69853331aa1dfcb0582c91bd22d444b78ce285932d1489993eb085e1184bfb41dd801e000c08640578022)) (q (ReplayFast.packedGroup 6 0x255e625888f16f924be2be851b1441242e0ed8f9691a301ac094443ba36a10ec83648cf87a60662405c6210da51f3625387cd0aa201c4405857b0b1e22143f0884516e258fc56948458aa2184a405c0cd1282423209ac729014219640ff813509091f36a3988d70aea2262102c395040911c623897608f930df450242b3856624ba07ec79901f91ef61b189568d2f0ec44c143a987521a5a3b4c5fd0f790bb61768dd28ea301c40ca474d88aa51723a1c2612e0518761db861c8e2b16ec4bf46f986ee1f22366c3a11e111a5e08e9156873f0a3c38a439d873e0e745fe460186f20ddc55243ed81e24eba0c4c39303121eaa1f5c3ed07d61a8a2ecd3111991004e18880128a672dc4618884514e514ae3498d1683570e741cf8c06807b06ac020803d032d129601987cc841f09841c483b307aa079c107447f83ce1d0a238ce4728220b9c27c442f83b244e2151ca2722b10a7601c840a82ff1d44c3e40e7a5aa58d41114071a8e601c41308ec507120ecc66f817f03ce039c2c682a302ea0a7419c842f01ce51cc0388cdf02fe0e2413083b31d8a079c151858d02ea0a7419c84711c021a7416582d3143232cc9a2936300d2019427c429d99be0ecc13081e70712590438e829d059657dc30b447199be122c34e83b304c2079c1c482a3144a0b4c19c8cb32cfd0a8e3e8969d067105fea39807119be09840f383890b1a05fc107c175040b0a9405886f882ff51cc0388261128e0e241d9817f040a61e47d7934b268a432c032987682ff079cbcc817e840b01c4a39826113a505fe0f38a1b1015020634b8a3280e3033403880810b1a05fc4b340818b1a05d4a39826700e216340408205019a0f4c1078427071215cc15289a51a1a105c03084f905461c9c36642a3a11a462c90196fd0be60314485420580e251cc133858d01ce020406683d3041e033c6319891094a0e241e695c702ea0a941028e470cde5d44104897d13e65d82102c095040a0662107c2670f2616241da93110f5a11c430095eb02ea07ac15141db8a564412040d47304ce26c41e991df1362039c31a9211010a3ebc0ed961080e31d342c6817501023b14a39807101ce033450e85330c8255641c489670da61b449b3815b0c4e1884a3284570cca083c00f847f141a17644e1474d810a14ce04080cd13a50d66169835889ff0184975425d818a30ba040d4730102507413380e707a6251c84691df018a2b4c1958c2e81030334a3983d304ce251c433908d1f5e477c10980c522b207545694071819a14cca39838900e2574c2fa8081164a4c4435781eb1245020603885f52ba614cc07394730712097427f88cf0d5e07ac1118227007a274cbb6808109f11c761ac8389197513fe1c483b52a3a1a5c4688a170b9e172c19c94ed02b64d3212ecec504b901c6299874d2622033c038947300e616340ba864131522c9407386d50d5219c42fe871d12ce02643b484a709fd01c63a69311019e163429998a90daa5cfc3388e6d1126281c50480708e9b14cc76280e728e609743a688cf146a28c4516d76d09f11da6516921124321da490b4a358a66274a3a6d47301ce14cc762825d0b120ed43d6869b0e9a0b4c36a425d8712033c3c983b507aa097419c81eb26b928ce1da88d0946317fc35448cf919e17f49c94a2da88e184c61749c39b02270a515d04920de073482c4a27a2d207348d84a0d87621f424b3c96720e925de4bb830481a341bc7c380d1201514cea39826701ce033c1da93110a6609742cd944d128e462c90883d323be07444cd8a0c84bb033caf5825c8e8706e43a18914944b0ecc1308389091621c471481b9140d1a0e130887103721a0a505c1bb1415288e28e8d9894434c34663474384fe06ec3a149c38a3a270a4bec4f90c0a42a44be44138f26104a4e1c6131385285e2e4982289ff13fc6114a0d8a3a283250ac46308ba17349964a0d8c262b72505c759060128260938a06940328040cb4a0782ea275e37b815b134f049473345d9894e35dc2ec8951abb23322483d381016a241a4a2c0c5186125060628c32909f213c27b4923b06e089a48dc89d0f15241ec388128913b116c0c5846281cf039c44c418b80725e4a0b0c161031607440eb912e812b254404a8f9703a645f2102c91f040a24ba08fc3c1023d062e0c5915a909f5244279481984c2079c1c49505115d202e9c782208d9b12c46e08961247517768b38145124512964b984a48a8316647f944a592ca184c569447d82964b32073d47308fa634cc4895830aea0f64a9b89a70df61ebc33480e712021054230881909f1039ea39847d0712039cc3195830df654dca6298912e92634cbcd8149094a079c1d98f0d299e2392252c085192e5d8450395031a4a5fa2073c47d28e654dc33485750f5e560c37d98912e92634cbcd879102920f34427821b032e077407387c1094a240420a8906894b51cc23e974931a654dc10d819731225e6cb058261143e246a23ed473094a099c0bb85dd0c5611f43e786cd1176202c2cf878109f226642a084172689202e1d981e7071222bc11180ab14364d14034896e8d9b0ecc0f382672b125e6420b846288fb51cc25285dd04ce1b34199847c8d9b51cc25285dd04ce25b43668209101618ac23184150d51202e315942900fa018c27c859f0da91b3631589d70d531b4c73486ae8bbb) (q (ReplayFast.packedGroup 6 0xcde1dd88650a5e55bc3d686a1066d127625c849c8697131cab74183872e0d2c33485b0830306040c188308fb7348ca83434f84ce3b140f383b30712235c50687db2bee28e434e834e931300140f849838ac6135a39ac7352cb511461c78450928f189433886d491530e1445447a98e0608f22aac69b0aa91c760f383b304ce0e2459886750f5214dc38e9754923b0a2cba3898c91f761fcc3742a1810e55a42e8838d0ace1e441d9826103ce337c76288e51dd205c41508f0d0fb6582440c48efa94e08a2473d1f1088a3eaa459c33d0a220cea327c1e7076e193a44dc4650bf21172128c55f04a1210e0a48395117d1ce60898916893f54dc336979b0aea23e41cc81490f260ee4421849f0e71037628380dc908723e40c4859910852216283801090871a6c459470bae821c2a00dc1ed00351f36c698010867f0cbc19f475d8712263a290c2750a4116b62d681648e7322cc34d8a3d0b6208f43e88fed0e7207c2385c3930e16584c19782771ee91cd63ff88d917cd127e47c849f0cda4a82392d65115991af619690a68d33141c01881948b8319040ba45b3823a4462290c3a50a41154623e810c8a430c4c2d944a78a0e015a1b6c73508390ace79c88fb0cda198415442978f120bfc17e861f2dd109e6208836d1c75076e192831b15cd03fe3a583b702920e44197861d04ee5b343928a0f275a007c09284cb21b603fc00d82bb03da0aca018c58d006205e201fc37513d100c60ed84a712da01c401f80311b2e2f0c2be8ef71b3a634c2898d8283b7226413c8031007e129c6b8857b00e216344a385510a4235d414b974907a631ec0ed8b268aa301c45dd403f807e09e401884a70f9e099403888430aa218acaa186d48aa32eec63d8d29164d00fe13c84a704ca01c43e789f9006200fc6418bc311ce2cd201fc58d094e09e4132803f006215442a78553127d15462bd858f110248f49868cc8894f00c4477449d8ada56ac1a544858ba6175cc364297b1aa0a5a1cfd38113310d3625f95cc852f0ecc0ba95372b06170438386fb073e0da431f96ae82730dec1a68275031e1c9cc608296807f4ba4c3140318b1a05e42be8551094e163c44287d50062162413c803f027219644fa86bc827301c40189311027107fe2948174827315f42a884a70b1e220491e930d172100fe2c495750aa215f4253803f0b1d04d64b68178807f4c444e14031807e251c01880710aa215f409c858e806304d401f82790b1a05e42a8857d0b1e220491e8dd5018248dc8708115022e58c498688850faa1f844418863102e1d9c26f849d014258fc59e8659090a1b040ff8989113605f40188698893b01c42a8857d0b1e220491b96310e4e48f48708113261a2e441988725158a2e0c0edc31f23bd04d601f89830b1a05e401f8071113204d409cc4a7110a1f845e8963f168504d61c584a7110248dc91e807104f243846ea955d2c62044c05f868d0e4e12742ba813524f637740dc89a513a6219c7d783d314d604e40ed41358bd2220491e8dd50182438408a81170afa4c3444189c30d1e129c431881719ae04d45c8449d8afa22143f080710d0e129c909875d2c7e127432c8b628ebb2f3c32a8bca807f15442be89e5007e226413c858d02f215f4440923d261a22143f0807104ca0e2cc3184a70f9a0a3c3a3875d173258fc583475da46e48f4870875d02265c723e6c4a7246e48f42be8a0921c258c43ae81130e4e5c7201fca050b1a00fc0bc4511876e4ce201fc4a71132220491e857d261a09e401f87cd19b615d4ab186610cda0e2cbc7879104ca0ecc2be8881247a05240488363123a37142888da8923b09941d989a1140e1a743ac830504b2044c4f647cd8aea558c330838b2f1e0994440923d246e1d74503866e807f09e41328881247a15f498688850fc2220c461889900e2154401f8a09164a272c50b8bf0807f09e41328881247a15f49868883118648dc03890e11baa1d74b1881130e4e00fc4cc87cd017e044c1c58b2503722694b9f8a6b123900fe13c888104ca0ecc96281ed246e58c4393923d0eba4384089971d037200fa50bd63f16cd282667c849d17311f3628e87cc940f22244d081bb067100fe1c5856f030e269c0b2801b007e566a502c57d0aa22792405c69d1015277e0de825888ff00ac23f47cd8f9a223c67a4725865e51f22dbc5b7063e1c924e5c88f17de21f45c649c3910248f49868cd4930715f4b1c89578a3a36f247ec119074e0fb246bc1e70c2e3b1450c802b012121164e5801a8c1b58f405197ec875b0ec43a583313092618a177c3ad0f1e0bba294c57511ad09e62948c2304f2154c2949473108a23f4306854d12ae235c4ef49578aa6288a49fc9571ae923f6bd68d70908b51cc29482790aa6153c6b58d75127e22240668d7318f60314191907507a641f22ecc74b108909e62949473019a09e44a3861284f301c413c85d911fa25b44774279875615f45dd8613051603140f288430ffa48ec13c88230a3a1c9c34682311ae606b469383d31c0918364b6860d31a636724abd8d31ad517662be858f110235dc91e930d0bb123be28e8d72908b0cc46934529894e14a23e6c51d0a262f62294c0710f9a1544a398845130625b44778c4b12ae14a45be48ef8f9a01c442288ef1106230c5b8888f1861260e422897f8a3a30ba4bec51b1ad1) (ReplayFast.packedGroup 6 0x153e0388c328a571634bd687ad0aa636fc77987ff11b21634bd687ad0a9e557464589ff0a3a14acc698dbc8a9f153c6d147ad9de61634bd687f911861a6430987ad0a0e1ef44858dbf13620dfc28747bd910a26c428e97510e121ef2442ce6b31a601d23d6d7ad12f116362c680711b81163652884b10afa0b1c4cd44a7936e13da107c11b00e901c6038947281bb031c5c1407181ba1a64038858d041e292c25385710a3a031c5e645718a3a370a253c9f912ad03762c680dd0d3101c634c80710b1a03760ba85710b12129a038ca4b00e2037415c89f90f5a154c528851d195d1eb628e8cb080e31eb403888848f5b292c3d649f993f225b4551869893f327e454ec89900e2129a4fcc899153a27e42534a9d913201443d680dd094e55643468a9d17051eb644c83b5094e4c44aac85890d1a1eb4393851d0afa2a942618c04954b15f454e84c3172d048e091823492eb064424d49378c5624dc1fc835708b6018c053931312ea6082551d81d11092a869b894c702c92a7677980c50756209254dc05f02552a3eb2d8cd693ff0dcc18d89fe9267098c94347bf8dca18461bd818f063e0a6a1a6c6112af20d6c1a8834d12664fe43df4a1794c62a3c185c30b0756285a1ffc3ff2d0d29b65368a85031e298a54ad86b1a5d1c4ea54871293d30e1c4f4494989522522420d82710810d266e68348941b146c5064211805608424ddc6c313752a061d08a808c9f0e34bc7414b8296193a1a6c73d0699289606e8bf885730a0c15c4195850606524afc0a9144912062c1848087af0f5c9504091876e0242452c95f02151cee0a5873a87b7052c1ed485f8f2a3ba234acc9b031e2d3a333c38d0012613c97886670c46217a242d81d090a100a31ec321031e54f2234c63d0d2a11a44524a8b9706549c5e24a81875e0eac6084a3d84b606ec1b44a1d831e2872514cb9d0caa2e924cfc603280925ce87a84e52351259688b84e5240121de2cc8a3c908f0da432441898aea54dc3308188900f029c0b247bd896236f21a5d3eb0696071215ad60904bd08ae15a822a8e8756dc3654205a232139c90c40518b1a05e4028828305721a642c6874304c208140ba461daa92065a028c0510d310b3e1658277065e1874167819106d2522a25dc58d100d02560dd898080a351cc028828305721f3c44c85070a3a146c02b866f02065ffc6a240519132129c44c84bb012a0a0c15c965701fe25e43de855300a2031c5c847bd90ee3364028c119096201422b5c7f319b112ee34c8b1f012b025434c442fa7d65e1c1a5c60509f109ee91786a4812b19bc14182b90b1a05e40ba95c7070e59dc0819069111210bc1e9964306ce09dc13d84bb108e015c2b58965012a0d2c042456b848a28a225dc58d02ea19bcb3b9069020605e41c38283057210bc1e9964304ee1ef444484bb025a16340ba805702f20f4c1d98965078250bc456825f250638e49e9816089775ffc4cf434b87f24abc26c853909761c641a5442f8b1a19bc0ba8103094e15ac25c97ff2d2a021431a842f2c21211e2b584b90b12104cc40846b0e321c1442384c71c6125964b289730236014457e4a7d8236015a387c61d0e1e1bfc265836903220b2ca454a69a23213949014a3ba75a132a102c1e70409273e910920509d2446a217d1bb085e3e3a4cfc0851362273a0b6c80b0322267c0b6401b803656224efc69d13bd025604a9461033126ce19489b2944716742cc87648573141c0ca4297964a0ae401582112f55065614b819492b328ec5554297a8e6037453e80dd052e00c4c0e80710afa5bfc3fc87ed12b2154c28d8a231a8e040cbff49598afa5bfc3fc88c300626074038858d0c2612b453484b92ffe500c6a3895917550a5e06e8031019a01c42c680c50cde0ccc83e89f102ea41a414b9761034e419482b81c90a262cda53eca7d0b1a05d4540965710ee29444bc4a81819a00c433781032ffe26c4062908c94fb16340ba87d300622c7c3374a758a26369a534c10302e9297e23a8f0294a70cbcc324a518962184a527d81d0d3103765fa897f0b1a1a6458f80dd0b1a05d4b2b8a4d8a26309a14bc333076209dc3a58296949725b44424a478aa630c20dfc1bf152129161c99722921712c464543c18782242a521c4ad18d9290687c91af09d2470a51fc1992986025251ec6272da928ee6de8da32f8236fa51cc4250f1128d64f387649467253c3c04a27ad02086c9894a2583d25142511cbcf2b222aba510c73f306125e62898da28eab07cc8de95431a511d3e3aa874f032225e250ed1592a863afa50dc1d3208d285e13a81af2cb6048cbd7497989324b7c200897894070d4ca3348e7942e280c4734a17887a11242258f9c886f3eac21b8fa0941b14542858dc89413010c2034a07ad6a5e4a502c06d025527d62e8957d0d1118ce2fa863293db17f400f4007800e1c7a477c003020d1c4eb4688ee869327b41a4412f8cf61c4c09749ed8a1a5b9a306c3810c1924ce330866d047a24cc1a6498986de262408649e9865a09dcb82862f2df217dc65b486990d24cb24f2c4b90825272e61581af1675270e6248cf3035e2d824c7c4b91dcd078640981e0931b07bc9444825904a4da247cc16b247a20ecb6b4865a7c20c1201ec3990aea54e401e402d91f24f24aba852f005920c6aca92e48d4313e44cc88932541)))) (q (q (ReplayFast.packedGroup 6 0x623493a439d8cd621d2164c757094d096e3a992f284a30fe4bff80e525725d3c16441c186d2096a0d5c5c92861048e3ca8797003d026e48881230356026c31484bd11c618ac30581c10a4a05c44b6868d0022308c618825112c2195453995bd0fe21f5425486ba84a35a643fc87ed2b7a29ca0e0c0cd0c5609bc4ed8c0b181e12a4836412383563b3c3118629097a07043158123018a033459e81af20b209bc1f4877d0626416a091d1530356026c76786230c5212f40e088e30c560314066825112da00442c096990ffa1fec411882f02462c9c4a48a5c84a303141379059035e2c2a0d5c09b1d9e06ac0b88cb4835718a43158251097a3b3c0d58bfe84a33b3c66a41ab91c63b3c6648a8919b212a432a82508137026c31484bd0c560ef413781ab12c241d20d5c629097a033204dd1531d9e188c31484bd038218ac1de826f22ea238c0d5900d013602e42a98ecf121e46e42a684a90c020e741e2883d0fda5cc453881af150d06ae31484bd0c560ef41378ecf0b0e0264487896730f214c4462845709ea43e48d784e500e9026e31588e30c5212f40d5809b0c46182c8a98a5b0172154cb638a6281373b3c66a809b15b506ae31484bd0c560ef41378ecf11c6188c2ab81ab165e23d456d41ab829e403405c85530ae25c9cbf781aa8ae30ddc599839d2dbe583a2abc8e3013e2c9a25ec4bd0a9d154e2b387ae8a9f0eeca5b44bd897a55c21a8c35127e514ae0188c731aba330447d8d608a3b3dfc8ca80d7200d146e06a90668a27144c5a686ed15d1144e37586ef15e5143e1ca87b50dee0882283c03116ba2d843978b00896300c46dc44adacba007a0cac03103290076018801c891310b47b58b0889031cfc4c942d181aa3dba15cc3a30aad06565d0801c80cf00c4033415f8062334a06ec37f0f1a09d40af9698818f0dec4ca4071806236ea028c0e308b500c644c819500621a6406e88cb0d62031c028822d00e20b445c189710902290c49b82b880e3031c02880711921037616880c700a2141c3a880dd19150b460ca80c700a2323ca3998d3018e014415cc51d1919065602880c70a263212063cc7d032a0dfc063851d0a2651cc018848904ca293c34c88cb076615cc02884b10a1e0ae449b80850a365dc458b42b98d621a64018822d179a284466b848105a212b446082b88a1f0e2c5e28aa11a522cda258c0310d321224a39851d04ca232c1c5857300a2618c5508bcd1a522cfa244c5070ea21a6402b851b032a0dfc063857b0912143c2588cd51a860c3413a852a8963154c2588ef71bee2e42287c0c7032a141c3a8850e891351cc28387510d32015c0ca837f0aa60e2c063857b0062143c2a788811182163c3d087a3091226c2287c5131b4615ec77b850e8ad748f46bf452b8af21fca0cac52b28e6141c02b87510a3615c42be98d30d3215ac66c8bcf1a8e1fe4186827506f620a40ca457d8a36147434c8cd7179a16346a24579af7a06522b8c52b0d3251cc28380570ea2146c1c580c7006215e4c69854f179e351c2b88b408af351cc34c850700ae1d4428d851d018e00c41c5854f179a351459f8571904e5ffcba880ef0f7d153e91b923d0ae63754870955d2c6202fc089868d0e4e602c1ee8187134e201a295d4730d32141c3a8851300a214ac6d38573007a558c3258ccf178a2cdc41983d30ea914ae28380570ea2146c289866f006251cc1988a0f07161a642b98051134a29d419880090cce06ec51f8b188a1f144c5e24195affe24e4ba840c780e21a642b980510062143c3cc8513018e232ca39838b04ca153cc318aa10afa065449b87ad110248f4497419580e22f6c34a9138818f51cc287837f0a26154c038852b01fa1d4406381950afa163c44188c30f421b9430980710d325d44b3e40c780e2377c0638bda8a5701440388699006215e429585710c273bdc6e0457180e22f42287d47300e215c42878cf904ea0c3403886990ae61fcc28987f91bc620a428d8d690a0e0fe43a880572b362fc4ba880ef06f644d2287c699006212ec30998d300a200f40388513169e33842878bda8c27141c02b803100e21a6425d85130a3614746b38bef1bc233dc2c6d7512ffe0dec18682750fe61b94c5045718b1a01c434c850700ae153cc6983310cce23fa2a7c0710a3a3712295c39503ce0a940588261044228643b8450f90660f4c69444bb81621c5c33f88ae88a324cc22895f7037206ec00286171432313a23fc1e7076e1f44165845184c6079c1db87d1126606ec23f82d304450f8613184508573370c6a285530a1d065603888a08063226425d82b90a561ac40ca8a9d0a0e015c01883e112fe24dc6188b71129a3054256848087c3153c0cac4bb057215f42958507032a1d4402b8031019a3bcc06287f9247a230c4408571126e1eb43de855307c2184c25689fd14862eac1778d7d20ea32f437283d331251ef628d8d468f5b01c4496858f0aa625f22b8cef30ff2230c01884bb0572146c2b885530a3a2f34beb89911a8916360388dc685732264526852b0976163477987f911860ae428985070ea2015c6d3855307c2184c33784ad1a262a2c69e8c8505de1764667458d80e2144c6d444bb8d3212ec295c0510a5630b42c683af0a56141c3a887ad148e12c44e38945018e2dc23d6c7ad0a5651ccc69897e8f5b14ac526458d8a56) (q (ReplayFast.packedGroup 6 0xe9c13a830d00620b52309c9c7129a184c46289c302ce09d418697ae83ff04644fe81ff1299184e0628612961f464c27290f295e35be470045138a262bc45b246f182361bc22cec59d1c95263612a898d04b12c060918e8495ff0dfc99187a30dda15744ca4aed95da0c7c191875495db2bb44194af9af6635fa413c561104d2bc63cc851316961bcc5784aed865623ea432c3b710c92a5e0f9893b013a2a5a575c62b08b61e249b697b694eb29d40a081371e3129d67e8813b1e2d227631585ff0bfa227475e46af8c7e56dc357477794ea1dda574c5ed28152b9e6b385171aa5020e0419099027a42d256ccfd5026e3f8a56bcc7721a529d6c4f8043308d274653a89d10d6a1adc90d4ad58276113c0a0909e959343e409b90b8958f2b1c86c813b1edd2b1e09e81451ead2aee55d90fb02763e4255dc13d028a3d8242fc85f0bd617b4875813d22ed217e42f85f321de04f48bc485fa21e04f48e745e58bc217942f391848d4f1eac950885f0d4d16361ca98988afb15f42c686ed0cdd2ae61e98f4a808f550c023493b813e02845334739944a1ce4c09892e8cf319e449d4a4781ea291a55bd2a70451226e317889b0c692ad6096946904f52a9687e813b1f252a2e54580ce954719f45514a1b94363cec83081cb20a1286e50d8f33039a3cc250dc1d914352a8e1fd936e953b45648c48c471ef110de21b844b089210c47d14437886e113c21c91fe951b1a4c5a14a7794ee35c2545d3e5289a026ca6a49b390a2136a4d7c9b3135d249e49391d2950f0c94195831319712a0e8e391d908f2404a498c5d7126129de6bb8693184529d6911921d0d7248524a1c21912850bce1799546937f161c1ae81e703d626fca5b4a71874655b252dc4b9098204323a0c3b70e8129461d88277070e1e442b39563164a574498f826a94970de44d686cd149620f2356c5670d59293e8de9697237528ee3498cda844b5a3411249df8a4a4fbc1f449b187ee561408647338742490a392c73300ce0fdc5f18d7f247a20ec3924733877a01d437cd72b0ad620ea1b6c379074615fc192804d0e665fe437c836d0a0926265dc8d7f175d209e1d79840904b0ca4817477187065b3a3a8c881031e23ea386c71704ca007235dc3b3070e09dc51d82ba8c2f037c5e0815083eb12a40fa45b182e24d4a283c59926ed0f6e4448c8a877f0eac06288252cdd09ee7fc814502863d0a117d18721e213a48c841afa58209ea047c171071615d495086610f5660743c88149035e065c1e59743011e0dbc1178331295d06be1c58575254219843d5879102920f2c1ed81af0662634cb028988835f0e2c2ba92a10cc21e441e583db07a603bc3d586e50c9660741838339093e08bc0f88005021a06bc41987ad104e1dc4403828b01423be2117c339093e0f4c1e5838b0aea1eac95085d10c9660743c8814910be0dbc3908273035e20cc3d688270ee2201c1d7878f01420deca5a41af871615d495086610b6203340b8803d00ee06bc11789b10e1a2892117c0c51e6906be0b8981d010a06bc0878621018a28aa087c4a500ce5c7c0988197021a00f41c58575134a22b4117801d25421eac330810f13be209c4d88a25077e1d42117c575071600740ca87ab303a08bc09889a5010a065c0318ffd08b5130e82583d3209106be252942e8273413c526930d0ff620bc3fc8829061a04641d38575035e634c00e8195051e220c30f81390f4106be13a8119074e0c3498687fb105e0b543fc8829102e130c283833900ee06bc6bd80ef0c2e1bbc327801c8c2f065c04c8507035a27bc3b589c30c7a0ecc327860104c2185c4f780708c2f185c35d97792f5a1bba526c27502320e9c186930d0ff220a407a8d7b00ee0a662ba838b032a1eac372829906f6201a525c5232a11291e18682750de653ba521c5cd0ba61b5251fc5412bad0d4e1a9961a8813116401c8408943300d44564095876e1d6404a4a0f84ee2c941d8832d0eb20bf40dd826a86db18ec36b85bf06d9272e06283ab2b0e5b949b440318062272a4e1c03113852496018892493ff00c476949fd80625b424fcc0311929271e01898b4936300c45bb49a780622ae24cdc0311add26560188d90932700c4601497f80622a324bec03118a925e60188ccc92cf00c46604957806233ba4a6c03119e524e60188cdc925f00c461b492d80623762485c0311a0523fe0188b8891f700c465448f5806232aa462c031195922be0188b94914300c45f5489980622f22442c031177d220e0188bd4910300c45f4483380622bb2413c03115b1201e0188ac88fe700c458047bf80622d7a3dec03115751ed60188a828f5f00c455b47ad80622d823d0c031168d1dc60188b2c8eaf00c458e475580622d72259c03109651d4e0188b3a8ea300c46124739806229da38bc03118551bbe0188c448d7700c46fa46998062322234ac0311b6d19be0188d5e8ccf00c46ca4617806237ea309c031189118060188bec8b1f00c46a0458d806235722bec03118e515ee0188c1a8af300c45d842cd87020b3211bc31102320e8406282368a9b0ebc2c186f511a61fe4b18816b0e4e1ce227ac4f50a9a073487f84e5239915c67588f01039a2ca22abd687082e116a2a6d17709ca43a227ad05322791316517810a897b2a7c2518a98894f0e8c262447f8ce23b1423f43c583ce) (ReplayFast.packedGroup 6 0x42c1478cff18de34cc04380bb06fa157c3728d5302aa00c41d787eb197a610491e98d50612098414f428f95320a3c1598cfd30261fac91e801b2ad202ec3258503061235946108c431a750c26145885318310ace1fb801b1916316c6358bf3017631e42c18948851f0fdc1478c5b0542170405c8ae5010a343a147ca990ab6159cc0987eb247a0a7ca8b87b1072e154cae482a1066e1b9468480310a0637548708cbd1a0202fc089874903761a8493d427b98d6604c699424d87ee31b211ec3f7022a0ebc2c18077047a340462d811b063e35ec28180f119fe561454c423d80ee02141fb98d302ae08f402b8c7102160c7c55c8f48847b046c6bd831f0a0631ba0abc1711205045619283bd022a01d209ccbaf2fe22ed208bc3bd1a9201d437c8115062232f419283af2c2a1ffc46c9507247a20ec6618d45022e5eb457282b907ee307a08bc1171646006cc4883ea822f2ecc5da801b176d04561d795132c2903de0b88a9881131fe491e833f1076055c65e402786f20e8c1e1883b246e55742c1923d2cd61b3441e88c30fda4954a42888b2c1e16fc373802701ee045c08a80890e5618ec35140d18a6263aa023c585124100f653c8a171509006e30e803d04f6006c1e9969e80371e6435880d1005a159c01e827b010e55a437d823d02725444c0e80b90ef61dfc330892931a60e341fb861d0f22121404280470566161439d83cb295e09341e9801b12290936304828f083604a200dc471049a06f400d42b3810a04b4147429f817217047ee428f82160a3c14f8ad51ea2110c7a6429f80f204dc7b28f5f0b863d9a147c0b90216170453a427b82e604e601e879901a200b41fb8171066900f63cc80d1005a214ca8883f7122204b44c2829f15d62104042803d2ad205c4aa1810b04f500f60688799005a24444298985053e2bac042951107ee01d40b9803d051e04e430f841f0f12239c3938605197a12ac244830915c90a7e3cc80d1005a0fdca88933d10a6159c2c8812d0a720acc13d8ffd00860a7cbf194cb2d650acea32874d010a1e2c384891a84f72b1c378827a84670c7c1898c4c81a31c5c377866d0cc20aa433a86730e1618743c885f702920e64ac1828f0df6187c09c80d1032e5d0c3c4934503e208cc429890d02561d02119c5f7051e187430f86ef0e2e19d40b8823283e306ec86e82e081a31bbc2fb866d0cc20a3c30f82a90f121c5c159870b0dde19b433085f7051e4c8433a81392b061bec1cc8149055218743c880c901a206ec429890d26be1d02068c70b0dde19d42fb86610e2e0a3c30f813905664c842b3958301920e644d2815b0ce6103401e8171029218743c881f104d20b84b4f9133162e034403c976a8bef1bbc33686610bee0aa4adc878881d3391c18082fd00da03a409545f78dde198433a86732bda17da38ccaf506362c4a38bc6ef02f20cc433686610552635436487888ddf1bbc2b3976e8ddf558ca9b81728d7b031460a469f9f8e13947de461d8c3a5dbc3cc861d005a1b14c6a81788c83281cb43461d8d3e1b14339866d0c82159c429951107ee1af442093f10dde10dc86a86fb0f4e39b440287890e2e05c449489030c391c5e21b83f702e600f48998b168ddf021435ec69f0ce6435438486fb113a08f234fd5371231190630f86c3051e246230ec5c101723f522fbd8d502e5170654b8a6487d735c46a180c381860e840ac8d468573052407f832f08220ae42e0437190a601d2061c0c306e20c6c192892507ee2b921b8c3a1077a0f1c41d923d2c2a01d4429817881871ac400e8d450bee0ef41d0972715320ca41e3883b247a585403a9237095205646a48d4713aa28bc2c18dd521c254a4aae839906e234f406180c1022a1cac394868f07d517de1d09727153205642fb83bb1356351a2fbcd45003a0ca460a83bd129617dc2c080748c27527cbee45f7a62208dc65e45c19d9e1c945dc452987420de4b6e978487d70fac8fa4521a2aa05e2258c07d010a018c22d446184c20e24c1c8e370b922bc20dfc277076206fa0cfc671033e1c64a76434d870e1af21a5c775132d0ae61de86b105710c5e3a9869905df063c44c42d580d2038a14ccda5191a1bcc6e141ff928e0b2c4fb4139873256ec5eb81dd0c39031e04e81e5308900c694b87c8805b00740bc84b1005a607401880670272031c34c85c10b0607fc98687f90fda634c39c8a4d125d07fe2c1830d04ea4c343fd882f0ff220a43f6811931a660741778521110a220c47480f50532299a063c979132625f414587f90fda205c474897f2f3654dc457864b018d04e6016803100ce160cc0e815f261a1fe43f681390dde265447d82ef11d2220432087ae827327bc34c403180ce05d4ac1864f060e571c13283b30e3a08b4016981d071a1e4401898d3051e1dfc1ec810f0d3a04e40cb97432a9204a4a57836f03da032412c93eb0696118c216805712ce60bc492413982ea056c0ee93211402032412c93eb06962834230805713f260bc4b340318672193a016c03102ea00b44a6806702722312016c265071a1a7c9e4802d0bee1b4a018c03103fe0b54033861285ab1d9c0af8317019a019c11a8339207205d4294812c806300c408c89fd129a0d344ab403180ce184c11a803102bd08d6062871680630e9c03381670ffa1fec411882f0062289411a88328063))) (q (ReplayFast.packedGroup 6 0xc400987eb247a163c05d8d491afe08f458d40318026163c6a2803f006202ec6a487eb247a03da01fc7f5119a02249358a98806314346ac401381122a643f7882b002632f40188d450f92163c37286ed010e351a018c96d0026030c65e40138b1e161401f80fd229a0cc43a587890f0a172c1d882832bea1d2c3c487850b9605fc5178089002600c439140fd850603f498887eb15ce0224085858f02ae351408b868b15ad045e2c29569010e174439086db2c7503f625c93110b1e16143f5963b1a9100fe0448a990fea23342c78117007e03f40c4858509720604198874b109e1e220c4c03f0f32004408b858f0fd648f40c48d451d9e35fc6a4418981122a64c0f803e81fb00fc00981890362351428680fc8363062408b858f1d9e352401f8799002215ac3f5418985060224085858f02ae045c0c48177066201fc2e080b91fae02140a28f168313022454c803f0fea23340c0d26b1a8900fe08b858f05061fac91e803f030235440c48d59262235a48708113035a145c6a241ad8b0a0cc43a584f7040626642a281b0831300fc0c085031aa1060614180890216163c0ab9511303a0a7a01fc58f01122a641be87ef10561fac91e8d470176021ca88801b303a1b946a2832301e20a6c4298d49007e063c4c4403f958600fc58a4117997a163c3f5882d01860fa4393836a81871fac91e80c1aeca352204ac0cd1e6d022601381710b1d009e67e8013a7fa004c8a9977c8027352401380132c62236c3ec8cc31755009ebbe8727004e0254009926501860e8c2c18e4301125984b95883b107a305491e923701ee0a446ea90e10f72161465e80bf0182044c34685e924f611a448b92bf1a7a13f425a8f028113004c5d54027812a351a009c0951a8e0604bbe80131532009c1ca811700fe02220c0c0131532009c1bc8117018631d446585831dfe2fca013c379022e009c4b48c6b0b063bfc144402786f20cdcb95883b00262a640a4812124b20de41d1878f0b063bfc0c082891825004e08b8c6d004e32f40098379018620f43f688c32c1e5c84a4280990c9606246b885831dfe1f8c6094189aefa0ef40138cbd107648dca70807f00e9009e1bc83a30f1e06241c78277035a351449e883b107a0604a7d8307004d06b60c4838f06f20e8c19f92688313045c63641558cee1b5208bc0951a8e451c1b9977d1a7a04561d18b85107648dc18d83bd0b063834b18828f0d9902261bc83bd00ea20946a283a30f665df4b0a8089022e2a6204ac3bd012a01d4b15977d02aa351204ac11506ee2a64bbe814906e60dd43c880c30b0605541b08d4510f632f40d6951117022db40c480951586044c711923f21c106b65d98c8b24b2307208ac0c31a865df4a88811502aa159c3c881ad07264a8432583a3175634c42c183611dfe330c0509089197a305441e8a9904ee0edc40b81492d6d06b6bbe9511022a05546a281ad2b0654dc372864b18da2eac6988321014234f407a8326835b17046368a9907460c741f78d30822b26146a180c381862c5c2c197ad182a351c1bc8e951bae0c9408a97f9197a02fc3668a710d1a044c393927b257e13e2061c0c331221ac458b83bd04e226f2061c24d162e0e8cbbe9651064a01dc41d883f247a48dc40980c30b065eb408a885d305605acb18955d182632f405f81130e4e1a3448b927b1a6606b40ef860f1a8a055415c8d391ce631aa1b0d5d91a890cde1488cbc86435df40aa80a286130c2490f876d24510c263b9876b244106c63c28a130f1104e6bf88c7081ef35fc69f40a381ee06c4051803f08e6160c09c8585097258ec3f5830881ef06c4051803f08e6351c09c854d01ed0c26239888902e22a642af944917020a84a888bf31292322a09ccd452fe2004409c951105423554bd68c18836335140d895d9197906c66a280a3007e0acc460883b03620c24c378b9b2f5a3414a8898b11a0d0c262c180c524761c9c39680750b0a278443d8c5b173605cc4eb96768363351405182b3107606c46048e2315a106c66a280a3007e0acc41d87eb024206c41848c5b1736576c92c43098242388cb908ae51532052492c8ac28363028c01f8d45056620ecc378b9b0146351415987eb11d22a640a48121107661bc0f38b09072a0c8445981b08567160c1d7923d246e43843db8837051f044c393891700e9028e01f85830f6635142bc89250506028c485801d088e0dcc2958eff107619442bd40a3924a160c051866f0aba21f4460923d246e3754b7f955d017e39042bd40a38ada065201fc4730b06351415987f9107a00fc492986f2dfe0284485870d014615b41c68925050607cc3ab953b031e0c8467691312a924f7c03b8b5a8147028449282831a8a0c242be88c7119220ac40d863d0ead00fe01f8a992c7a1fc440d80a305661fe4870811311a6160c1d78d45106e1edc393872f122e32f40088075068a55a4638864b1c5e2c6a01fc2b30ff24384089883d11a6160c1d78d45066e0a3c6a28171007e341a19bc7db0f6e3a7402b42b38b1e1fb4b1e8a9902e23514159923d107600fc67e42b38566230c4478d46861311cc33789250cba2bfa159c7ed2c7a2a642c7828f87321e4487081130ade05246bf976500ae32f42c284b9122e1d641b0424da7fe2a620aac3a3077a09341b9831b078620ec91e961506e100c654c83f71206) (q (ReplayFast.packedGroup 6 0x31741ad970b06ba1d741c4817108e20214065831506a200ec2b187110f161e1430f81090eee615c15b410980fe4e54368403b8c2600c401d40cb810a19dc15e80cb0e2252ac01d82208197021415e8677299263b404281750c2600c401d822704420af40ce810901965cfa15ec2bd07821bfc23f812c8077241c01d83c088ff167c93082d288e35a7cbf1930b0c7e117c69343dd80fa50a445683dc88d30e141c18a6688cb02140c0445f8db227b2088c5fd0221113e1ae983d06a111361cb86532c95112e6e388e11861112625486552a01111e80c84e51fcd11167f484e520350fce2b183f288873f8c2729008888313942719120884f109c30a440f884e103a21fc4270b2510f621384b28027111400944398886004a21bc4a3002510d628f8012886712bc00944318882004a216c43f002510ae22580128853142c009441f8a12004a20dc4390025103621a8012881310cc00943f78862004a1fac42b00250fbe214801287d7113c00943df889a004a1e1c44900250e4e0f98a1c837f0cb40df41ff84c607fa1c7c6c7151503761d380dc86ef098c23f42c98b120b221b0c26306c10d2e2f9834a844b52a4112405380a62ba20d5c6c303550dce2e6840886e31ab4033425b8b12096a1b5c3f700cd0d962b088a886c30edc46b4355919e5e42144ce4305110d360918eac8697016c1ef81b686230c9418d831115c10d162e68a08867f003c47743379c4e1c7a193c7cd00e90c86b4d9036826b04d42c4883912da05ca167c43d0025080e1018aa485735c14b5f42af8a2a004a10ac0752ac600420b7c16f2ab9084639e88b08333482c88884f909ce01d40438010820f079c1c483b306dd026e07281290e964d7a003c0071a1a0604072842500da1e241988128800f001c314862b27c61de404d817103321d2c17882a91c4e0ec40728107070e2c9415d96c9042a337c10880cf0a9259720ccc171025a28bc4f5400783320cc4199877f02e2042c0038563131d06660b882b9145e02f4157819919be18ac1d98171057228bc08583f70d0e31743c285852956000cb049381059e132c35d92ff0a8a14dc2a488b6859f188c314812330fa483c17e89010216617c1b2890d0c8a4efa15cce2705710abe8a68585055d066631196e90f0a52ac686809b0c5603940778171033201b495c812b0762384426241998226109c0668199059d0c2679b8f3103923cca167c0cf05f20b3c53b8a5d02a61fac91e90e116850be60628ad2859f42448319085268241e215cc0e5025a05c43e58106855f04b419881711c4e026c8a68ab301a20ae43c282af0e221c7c95742b9a29a14fc29d94290762026c314862b084a0bc417c82a908ba0ae40678c6304d6618c1aa864909265cfa15cc98d07a24eb2157c623001204b419886290c561e1415c8cdf019e0aba15cce27017a04b41d881a7069a1c8cabf987d2e1e01ac32342af86620ec43118cdf18c65ba4c3e890080f301e4009428d8c0e01bc146429fa32a146c7bf429b8d262ac2147cc2f0d26371213dc89b0479080e0a28202849b093409b81411ec5093684e813b1e9d08f64738465002508367c581cb22dd080e09e8f6283bf4c5c498840683631c3c19780d113e2120416741ad8ea21d520c4ca87135d0606231817f886e004a0abc06d01c504e6541900f08ee404208bc45f01fb10b400940c381260aba060c3910b59028e0c383f48113017483e40278e9e58a2009c013004d00c633b93988027163c06080bb0186634c0099891145e03f2009c0891532004c2c780c12ad2192c0518139017600c408b8b81303a23a45d4413987020274ac395770a46316440a411797665eb45dc40c38b1e0304018801301122a640ab8153059a030c13d40a38b1e0304018801301122a640518157059a045c061d891175a604c5c040a38b1e030405d803101122a64c6980c3022e03c463c80a318d5045e009858f01122a640a982cd18260a845d440fd9a8a3524051850d1a69030e06098d31a8a163c05d80310026022454c98910186352407e80f1027103f60448a99059a14345d740c1806231b400980891532605c6a340318062004c2c780891532030405d80fd1aa603ccb1281531772624469d40fd8b1e159ca6f8d450a2e163c0098089153203f4699963d175a54441508d4f2f5a305a07ec58f0ace537c6a280870e0655a4c0e98910cf25764bf88cbd141e352a060c03101122a640098d472c5e34f2018c0c100622c941968277070e004c0448a9924aa0d2c0778d4515de0d3486d8705041a163c6a48525098e38ccaf186bd2d8903de0a290388063022454c8013006203bc92a80c19112351a018ccbd074e163c06080c311120044b2d87ff11b200c46a495071a89030e517858e8183163c0188a2f07d2158c9ce87050dbe135a018c5630e220ccc4cb924b010a2ad2009c01318da163c018856701761fac91b87ed29be22246a28ae72c620d143978cbc806303040188d450a1a34fa060c58f145e34f40448a99018200c4a718d44818300c46a285171aa100fe9b283088063163c3f5923d01861fac91e801112da00c40608cbc80630cc43a587890f0a172c0188b25196e37742fd96e904ca18c2018c74b12da163c00987eb247a31e48708113122e06b2009c7eb247a163c0098031007e0044061d65b1afe32f47678d48807f) (ReplayFast.packedGroup 6 0xc8c0668139a2b20004168904a8263034c06b8f30818f037401e803704ce02242b2981d04ca2514063884b0021031e08d953f0ff21fec3f687e9018e143455e40dd82e2022201ec08902e2099401b981d0112037401e807f002204c40fe8c071d9e312a098c26504ce00dcc0e808901ba01fc00882831b1e046cb3780c50ff21fec3f687e9018e299c5318a6d027e0c7c45e84c2818f03c41668acd00ee0c7c0a3403d806e022403f80dd303a099c13282c50022031c14181710079031e186811d01e216041d380c71af601dc56f40c7874a03c41be8275061631945668527018d0376098816903ca00dc044807f027204b4c0e801104ce0a0c6c780c511e6037408d813f02e229620b4c037011201fc09c812d026200dcc0e80110b02099c04482831b1e099408d813f159e23f40b88a54827f063c18f83d321b104e609880891d9e05c409c813f0ac2561c3f5923d006e607403f80110b02099408d816903fa250209fc037303a022403f801104ca07f453d413981120cc41d8813106fe1e3401b981d00fe004413281e507560314b0a83bf0ff21ff4bf5868d3166208c18c86cb149218ac45e808500f23d02098c037303a022403f801104ce09940988ecf02e2299c09c856118c904e64138b7c826300dcc0e808900fe0044133826502722dac2c08130827300dcc0e808900fe00441338138826323f409841398b0204ce1d5811b07da04c60b88a66812b099406640898266099c04482ef0ea50226133870d026604c41bf8175006e15cc04483cd0716059404c83d305062a841328095100e079406281fb102a48f440f8dd50f59025603b831f1ede507409f408984ce05d41c58133050600dc2b98aa102620dfc38682650112582c50f813900f20f4c04a8aed063e201c3d080c503ca140c7988057050a04d445c87ac812b01e404a413982660a0c1328089143e582c13381a307a604e20d1c17502660a0c576831f061a1e843f985030bb2015a09cca6b2d0902261338175071604cc14180370ae62a84386826501f604e449b8aed07a6022406281a303f2015c28681ac83f30fe422e80cd082e029cb4241a3a2b23dbc82580d7113e3fc209fc235209502260ba93e702720f4c0998283006e24dc576870d018a022209cc079010a04cc386826507a6025418f8752812b031404a413380ce1a62098c267006e607413288a10f7e1c3403b81310ae60e2c0628067154223d418f818f06f604cc04c816507a6130c50f8101115a3dba099c0d90fae5f92098d2b3134d00de1338227026202e41328133006e04e415e893b05f207e47df95ef29821b2a09cc13304ce089c098893b01720994118813f203e035409c93d708fd04e61e98145027104fe01b81a304ce089c09882650d8a149409f42318266099c1138131127602e478d8f2527ae3c8c23b8f290d9208f201bc267044e04c449d80b900ee08c49eb803704ca0f4c7908f231e4a11dc79486c91e4e045c0e88e471e3900de133823127ae530401b84b0846301dc0998267044e04c449d80b91e360af41189438857b0994a0e42318266099c1138131127602e40d180771e36099c05c8001145e5ccc89f41a3826205d2099c267026202e411382650266068c06681f90a4a1d4a0fcc2f912761a343628fcd1f9211ec5698a5d13962b120d1c13304ce089c0988265027f24ec5698a5d16862b142af97bb2f9504ce099813f00ee06341338227026224ec05c826503461ecc05d85870a4a112c5398b7122821b140c7865d17ea3ca4bca83d32e665c220d1c133027e07e403b8267044e04c449d80b904ca29cc6198b710abe5f2c0c783af0b061fac5fa83d3079a48f40d1976502d62ffc0898ddd2f164c620fcc267044e04c413286c92ad214ca0d1cf2103ae3c9a09fc07704ce089c098893b017204fc04284371e4904fe13282270262099c05c893b00ee0f4c09f8f2103ae07241958f271e3a18ac9e7825d1e2904fe49d941d018a3f0c0eb81c91f9613fc7e0413384ce089c098870d00ce0eac0628133039622640f2818f04621ed4b48882082671c3413380c50262089c49d80d90fba1f7c91e87ed05160f34099881f03ca2262099c7bd2c7a1802098c22704ce05c43868067018a04c4576801b02661ff43f0875300ee0c7c06c80a111fd04ce1d580670516585402b813502660c7c462413388be201a098c17104ce04fc13282270e1a0f4c0d180cd018a0eac0338fc31cb229ac098902d1e6e04cc03b8167100e20cc0fc87f88347099c0508898827f099c0b8889902e21c34133806707a60314113826501420af49b881a3273e531cad78f151f7604fc7e142bd844e02840b8870d04ce019c1e980c504ca0af41ad847f819a3efa22fc7ad123a1efa1add6ef14d604c4814813f1e610af682596ef1fe10ade195907c844f0adc133899b164e2eec03b8171153e0e0404e8226856f09946114227818a036476087dd0a4631620fecd7f0ff21fb408d81710b060ebc1338265056e01dc1ad82bd16f60fb492a81fd044d0d6e132817114e507f60778d7f0ffe23643fc87ed01e60af45b98b7b106e56f45bc81fd16dd0af63fe87e10ff21fb404e9655128a036215bcadf14aa595455f422794de2fecb2a8b68833b099c13285b082130994066826504ba3f3a065c78b0f12117c369403b80ce1f3c0bb833304ce))))) (q (q (q (ReplayFast.packedGroup 6 0x39e2d187950dba268a016c197003a07c42cf817900ce02240738781003a05e40448067032e07c407380850cee19c40168799021e0d0c10484070479043e0bc801d0112019c0cb81f101ce021433b86fd044a08f2073c0850b3e19dc08783890c3e26ec16980e707aa0d740b28221123e17720b2c15b019a3d240a1829e81cf12fc042877f02ca1b8c1b1835301ce056c26c832283e3065c0bc801d0712019c04481f103f6187c312877d0efe248c1b181eb0e890596a4a983530660e7c0b241fb82f2007404486d483e305e41c48067003a02241ea831506a260d436a419782f2043c00e808913fa04b40cb930b010a3da20cbc01d02f227f4096847f00ce02240878f5b30520e240f880010c561b4c34686770ce2192c02b819702b64264065830708f6271cb0a87f9118607ec462873512f907ee00e8179005a02241bf828705261e942ae8667061225e20cbc0570b0200740bc8089021e27f4096847f1eb60e24033844f07aa0c1c23d89c71af603bc0b2856f0a0627e40cb982f127107c699a979d0441065e281892c832b08f42e4827a821f05c413240b7a056035485b40a38b6a03540a0902a811f0524a9b819502e20bcc1c585750f5617443c88799005a0ec41ea801d00ce023c04883630cc2006c05180b7024e553c4bb40b7832a05c4033801d07161e64016953705e60ec41ea808f029215d43d585d10f2202440f6981d045a043c06489d2814706540b88067003a0e2c3cc802d2a6e0bcc1d883d5011e05242ba87ab0ba21e4404881ed303a198400d8197069205241c595370aea1eac2e887910f3200b41d883d5003a02440f68661303a1c0405189a1059602dc0f881fa832f127c2ba8791029255240cb83e30b1618dc0ee41958aea05c40ca4093891659e4438408d8126023495144b1806e05ca1c7d7f31ba90d36bc1960e86170fac1e18f84851f3e1c21591b083330a3c6de401383320fac00991f6859f10ac1fb82cf1f310aee15d8eeb07d6386a15dc42b0786387a082ca2106620ec41c3871104ee2c944cb830b020a1f2c3c582bb0e9238d4aaa9461069a0aa466f8549071e5972257c037066627c423844ad874223e2255d11309ce4832065ce690195128e49d8bbb013a2a7a248c0c5128229cc6118bff2eca027c3fc87ed2c7a583c5b8951112890d3e1a78cde874f0e9cb32403b813a027c6b98bbb003600ec6ba981718f512264a080c52a962ffa242c429002111fe214805684ab079c41a8254869b5c2c1a6447b806e18ac19896b913fa04b40668235208911de277818088bf08a42e8894286230aa418241a38622068a095c0b530e604aa228c0791619112e4a289db251e27121fac3f51f36106c8f543f580260fd21bdce170a9e4f9218ec31d1db6235441d85232cd90c8e3e2832306f609347cd949107eb0fd47d0437b87ee0b3c7cc8f4d292204dc7af435b86f635d432c8bce801b16641ad800d25911106b1d8d768873346428b8d1288035e1491e883b078e5b5c194832515950ffe35a85ae87e3166431483fe87db2a3c6d743bfa7e253cc3e343a58b0a4fac73f888686f7195c32a8bba86e335c46df865d17950d6e2cd840107c50c8e0a0801307d610ac86187c521910c6618c91f508563e7a18cc2cf00263eba18bc74b1c210c2e1978711312500fe967803f25910c269a7868d2d3e10a2179c03700390bbeb3180b110ea2a8c1f842d183ce0edc92c8550857b52e412f4285a1f213948d7415f80ce00dc1328861062e44e2038c69500e257640af427585a612b2133c3b7072a079c228426580ee1d4a119c3b703ce5e62118c585300d089e4b284e709c644320fec11b208507eeb04825883f3279c3be9405030107960ad83c0839f02c40b941bf862632d20d6c42900e9068e1198af7061a2b8a0cec3c31e4d06667d884391f3d063e3d483708187158c25c94fd0186152a0b4c16908560b3c7c041699f0a004c8d0413f945e03442c284912d1904e62c292d8826703444434109920a139449340f7991603bcb0e40e9a4de5e2206ec4410331031e258823c807b0f047fe823c806f031c01e80c5011200dcc0e82650b0e161461981fd0021031e01b914d011100f6044803d00fe00da01ec037303a0044044811b2a7e1ff43f0803d025a0f4c0638099033a03dc06c40c784ca00dc044981d0022046c01e812d07a60374084403d806e6074008953f0ffa1f843fc87ed01ba00f4133826501d204cc04c977301b206fc03b80c6826703a401b981d0022046c06e808904ca0f4c084d14d019a14ec81e8fbd2072035c21481431e5e4c4cb99902681d30ec401b981d002254fc3fc87ed01ba00f4044856504ce0994713809507a20f4c45e94291c06042424d86c90302109407441098a8e5ab434b82f31b1e031c03b8308818f295c560965515e5025671397730c8d00f61e98037303a04240088581012a031c01e808904ce099409c813f031e04cc5bc413f95ba2b2c479817114c104e601b981d021204c62868010821300dc03f8088812b00f401b826701120a0c6c7981d04ca04fc04a8a2f0d160a64066825d20a9025609f803704ce0a0c6c79159007a099406e8095000204e409881092ee609747988b3f1bfe073c9759046827f00dc1338265027e031c37680370112099c1418d8f007a6074517868b0646450a09fc2831b1e) (q (ReplayFast.packedGroup 6 0xedc1ca81e70ad20524011858d02021a9a011c01d001654440af833d060223b42db83950f2205240f383b70fa20b140f9803505a204bc0d4809b089a177c2fe8a0b04be01d4456811b21d243fc7ae90d90b7a008a04dc1b7006b0074005815f067a0c040f383b7072a15a401a88ad100a097a01ac01d072a0794c30400b803a002c0af80350b6e0cf41ca9861014a15a42c68149013602ac4db89dc815700741ca800b30c205240af85690b1a029401a833d0b6e026c45f8075312a007417896288137079c1db87d12182026c055942902823e5a055c3b706020f043ad88ad02fd026e86089b700d304dc8824035803a002c152839530c202942b4858d076e079c76780350b0a275c4db874b09f2278420b806304aa01a4389826304be535c11e4035803a3b3c1ca800b054a618404c81e7076e057c03a803502ea60e4131809b015603ec18f832518bd02ae03b80df0fba1f7c3f088c3107e5944c2a8d2d18d22a54688409b8c16059405580db017e097c3468b3d0d7e026c45341759c9206ac12b40ab8156012e2548b3c806b00740af80751d9e0e542b4800b054a618404c858d03ce0edc01a8073285201f4456823300c6097c13182130d1a012c00081750236026c2d7883b0e320f1c5894175823603ec18380c88097007476783b70292037c02581658fba026e91e978530aa2c4a025c1610ae24d8c4e7861b039a08ba01ac01d072a002cc3082a5014a3b3c01a815f00ea0edc0f385690292012ca03822304c6060404d85910a7a0dbc13e8a0507820c1c07dc0ab0952322c8a78d16815735d42948d0a81370934502827d06de38740a08e768097002c00e85690b1a031a01ac3b703ce0ddc10d85412582095a005c14903ce0edc1ca87d10016012c00181010156010401a804302ea088411483430136059407d819700b31e043a48058832f00742b48197003a164422e853b092e28fa0cbd593291103ee1db874b09f21e042fc80fa82cb007471382eb05ba0dbc2a182310f0204e62e486188137010c01a80030272026c3c240fb83ce19ac07d4139800600141db81e7060213743a481970006016407dc1ab0569012e1db83950292012c0b2800b009605240f383b7072a1f440af80fb02fa06b40db8175045204e433581ab02e2097c03a88ad29723c4455d84e502f205147b441b782be4f420d6c00b00961e2c26880c682fb247ca55878a827300741db874906021e143c484cf0bea17e411882bc81fb4cccbbf40c989ea075c0e490ec809700741ca81490192002c168804b0ad2037429c81f109a503768a0801c8193007402580c900160edc0af839503ce15a40a4854306ce00ac06e84d327a20d8422f80c281bb1e5c1b3960b03ba4d6418883050b3200643a58059a596108c07e404b8192057c1ca81e7280e012c06e840a8097002ca0380c9076e057c1ca81e700961e5c02c82a901bb174c0d6405982920e543e8879700b23ff43c0405992020d12025c01d0016501c0648ffd0292079c1db83950fa20b140af81f3045a0dbc9b182dd122e01d409c81fb05a6174ca18868104be18e450c94050096186c06e817d0b8a089c1178059004617b42f885f32411016602c85ed0be63e9202cc1b7101a203c28c88590dae3d9c02c8fa683f7079c1ca940702be06b69e8822882733ff41ca8599080e3af42a093d12c95032600e800b0292079c1db83950fa2057c05880c9045219ac3a4823503f60fe42468121027206b211ac2d126b20d9c16142259656237c71041fb803a02c42b4886f03e31dfc06340c9803a02c41ca8569029200aca50940705b263bc168400b8292079c1db83950fa20b140af81f30016001400181010156010401a804302ea08a40f8867d0192097c71b8893022d07c6345833d0a8216dc4368f6b0a2645ec8a191c91f2a47842f385c6832f079c33580c902ff17f412f400b82be0cf41db83950292002c0b2c2d126b20d9c17d400b82be0cf40b28149072a232c058800b0186092c0bf807501f6065c1808d0d140a0c0c2144197803a02c4465814903ce0edc1ca87d102be17f43b4866b0eb6592c177891f280e02141df80fc82ff007446585690292161452d95a713e6282c4ee86a48187079ca8292748017007419e83b703ce097c45680c301ca4d6400594b908da04e4989812081870edc18082fb06ce09f416880c3133e0c0c31a817e818700742c280c282cb057c19e814903ce0edc1ca87d127a205d40b282fb06ce0b440b885b7067a625403a4179a20a13948ea417592660b2c33882da82cb059431a935901ca34340af93d103ce05c4502818082cb4d640728d0d02be4f441db81e702e252e40b2825e82e300741ca85690292161452d888d156d059600e839503ce28144b782290a8250c40b2837b2581059617888431fbd057e0b8801c821f1c44ba240e78d6e46fa044d13911ba07240ea8f7280e30d943fc4067847a4f5c899402d8006518a00ec01d02f2057c033801d02f2022401681752b8e01c411a907480e30ec41c4826703ce1a0c34e87d106b1019e0bc802d02ea0ec4ae3838900ce007404480cd2c12099c0f388190d3a1f44456934505a60b2c03498390446176c08b402d803a05e4033802d06721d74038402d82ea00740bc8089032e04d40f886650ce2167c016862b0f121b4c3c083cb01ce007c4498a2d3019) (ReplayFast.packedGroup 6 0x444a090c9e9050601a431a82ef312211cc0f9817d03460044096853b01f6172443681332dd609ec2fc821f02425e740008a372536064a0cbc6353122609416783f9032d0b3e2308635059e11640af810b023e03341e989d2859f01a4167989100d20bbc00880b102166244c12832309f6144c869432388c260d408d80af0346172410d96f9019a0c8cb009429206d0c8e28189c4863f021422c8623063719ac0d1431584e2244c1374311806e1b52187cfff04dd0c26c0e8b3101710bfe01b86d285eb17342fc82f32bf6101a179c06930120bbe09780ec85db0edc4c642e9867a260419d42e785ce10ac20d920285cf3ea41fb8fae85c34e943be804685b7577c12642d9a2160fbc88c42bb9522501a090c12109c61394884412191e2441a016ca8d167900360978005a5c603b2001c003005a4b3a001c2d306be048425c812f021a0aec2a5800d080e2824001800485a71f142018897080a1664afd818085a301a4167c4970a7603b2162c085057f0b3c1fa42bd96861cdc57e42b5803e0b2c423428995f62c1c57b828916090ace01a84570da909960628c22800b043413282bb000a21e2156cd731b8636f4bf78aac854301a40a692728527342c2548d16851b1744952425589720952046ca9d1436034c06a8f271e36073478e40198b9600643c2401d811a0072082c10500390a1e248801c85030e9400e4027804e007209fc13f003900c6018801c84cf221c00e426587e6007212ad413003908c6118801c836306c400e424b851a0072003c00700390906159801c822b045400e407f80fe007211bc983003908d61a3801c81a3034400e4047808e0072119c853003908be4df801c8453294400e422393be0072110c237003908764ad801c8427153400e41fb8aaa00720f8c2a1003907964c5801c83bf087400e41dd8dea00720edc90f0039071648b801c837b0ab400e41bb91c200720dcc8e3003906de767801c836b0fa400e41af9d7200720d6c30f003906ae871801c8353244400e41a3a73200720cbd8ed0039021e043801c82ff618400e417da29a00720bdd629003905d6ab4801c82e3544400e4165a73a00720a5d351003902ee05d801c8273149400e4133a5460072097c585003904362b1801c81f7161c00e40ed8b220072072c5690039030e2b3801c80d3159400e4061945e007202cc01d0aca17d40d7404191460072005c01d0ad205240f3839502be002c0208061134a0164c3086f700d20edc3e881bb04fa2c041b7854328aa03b495e8ed9305a16da034c335025a079202cc15f00b20cf4020806126be01d42db989480b300742b4839500c22694020800b02be01a419a839503ce052417081bb27a2048c015814903ce0edc1ca87d106c208a433587c30ba6174402c4069803a0104030935f0ad20e544d2800b02be079c0a480e503460edc3e881bb00d20bd423e86f70186090c07d817d045103ee00e85530f06007c237810106861e12034c3670056048c17f801900d20e542e980db04510396020806126be0e540af80750016079c0a484ef021218140e282f51d921394741406181ca057c00581b903460cd40de806100d601bc007804100ea0e540a4812f01b6042406187652a9a1e5443940e580160184035815f03720cd41e04041803a002c0af83950ad20104c30858d285e03940dc806b066a036a072c01d0dee275c26083a4808300740058041000601bc0358a5b110d010600e80e50016057c1ca81e70ad205244d286f70186098c121824102660104086884d136205c2020c01d02920e540af800b01ca15a44d286f7018609042c280fb0266079c08080410452052c43988e50a861e541d284f709e60d0c17381390f0d052e0f382290486098c1b3828104fe0bb417081bb0cd6080cb42814b19160c7c18d8b0a829712a40ed8d0a82670cf409982ed00b9030e1ca81e7018604044524133867a079c1b785b71db103ee95e93b700b90396005800f2e3e130407280fb038a04cc174805c826700742c284f681f700742c286050c0e13f206dd3d1078101a6277811680170074034800a80bb22d40a282be8017002c096815f00ea036c02e839502920f040978a7d01f604ccbd8807715ee3834570413380ee2bd47069800825f00742a7954d117d03ee0d18f5c81b7002c0af8334814b0294be48f68814b050409d90a080bb0074005815f072a15a40a4976d013601d406d8263066a5c7c4d280030092017403181a30212273419a80a5010a01d4084817b144606a408d90fb10be042487491012072103c42d881100a6022c27a40db82be002cbb6839503ce0cd4074844f27a2020a055c06301c5029649a802281370074034c5691095019603490c0806b04cc00e402380ea04b43af8108801700740f383b7001612ec01195850aa60f6401a84a52c12097c2fa85ff022d00d600e80230016154c25d958507b254dc0a583b7072a079c4d887c130c2086c12b92c7046617d408b4023803a002c0a583b70292079c472815f072a008c01a98610dee0194374821b036900d600e83b70292079c00588e500460bc40a59511072a15a401a88eb10d217e412f94b91d721a9a01ac023001612ec0af814b0292079c1db83950fa200d4104812f03520074686951127a2113400e823d0302077cc068a04806b00741ca856902921a9a011c01d0016))) (q (ReplayFast.packedGroup 6 0xcd20e3c62b06220cd20dec1910569054631587891d7a006c2d1869d03fe0bfc36595b7066a124c15582b110a90116315801b047a116cb4380630156168c36581ff27be0b44adb4043825a18ac021842513f650a40c040438c56010cbb6823c80873af4030807f27025e4a006c62b059e0c3c0de829d03020d3c01b8043001a04b2021c30f019a011c00d80110c560b3c18781bd053a06041a781c70692197c021804502a20a1c15e434f8c5628c4b4f4349861e3af40de82cf006e05cc13480370bae052c0768955209a0cd214ecebd0bae034400d8455007201040a5801101da04b45208037053a05ca0dec2cf0c5608f422d8063069217fc17f93df27ce0cd40de8172869318ac22d823d00c61aa4955803700190c3e315830f05de1d1c3548339806e4b8a187d3952d3e18ac17f894f14460b3c3bd80d125c605cc076829d13ce5ad418796f304d10c3e20595b109ad0a760688269066a2554ad9829c859f18acbf18789059e0bbc0768a23272a253c06582ff02e608641344309a076410481f896b2069086636582ff12aa0c3c10c8ffd02fd0b3e3158789021a01a448d80e50c0612c4354428794362a7427380d501a63c620d2c5d7029651fc74693d3093641320cece3f2c4a36a20bbca9d1436034c06a819c82a305444da80d301ae3cfa0a8cf2b02823f6a04dc03b059d02462b0855f1ae900ee04d8173009600dc048817702a210dc6ba803b1ae6610c63d8b2512a100ee6ba8767034a1fe43f6803b2c1d069601b90e11afe5d940898011075a33220a8c1770122012c01b83af0b06026c0d2801105de14c4143969f02a21a343f5923d246e43843dd81130e4e011a143c06103c6370c100c5171b4d078e09781e32f8258ec6b587eb2b79078e01b85831ae63694ade865b01e625ec3f78c2f19ae20ac1a78b25167e2f3464682990c21069601b83af2c2a1fe43fd87ff0fda20bc46c8151034a56f4a838d72834b35d46e1960711d20d046478731164a33620a8c767095e00ec0a8960f031f0df4647417781220ebc04d804b097a2abc54f855d031e06945548d7f0ff61ffc41788d92a0e2ab4257817714fe0ea454441a5955e00dc0308aa7034a12bc2ec930b14fe2a24325837f148d06960f18aa6831f2a7c5578037075e02e42518a67123a29cc405818f00c22a9c0d281e38a2e2ab20d2caa7155e00dc257930b14fe27d408586f301ea3f620c7ca67153e2abc55487db155a5a7c985862b2d124d52048c09b0096006c0488aad0466143455440918186012c598801b01222f34119850d178d024602580c301360c2459884a302ea19b4325838d010e1e4401b81a90c9e02440c74151ac0e05440788c7a831f012c00d8339031e202c04280791e3d024601b8ec5164a02440d281e30c1a2c9c6768c7a8353030c1848b31094605d401b87b3019a5cfc039838f018a0a1c5928ad3297e33b45fa409b8136057c02b857f01ca05243c7804b0352342c21b8201003618ac07680d11a3614f42ae8d7f075e1fe43fd87ff1002230c41788d9052656cc1f88c5f07520dfc65a83490f761a34365864b0f4a1b943c5878109ae0b7c17282a902ba59221a4c01b1a360dfc2ae84370e4e3af437287a508ea138429642938a06344a100d7f11a3106a602b857f0292012c35883a30352046cbc287f9247a1ffc40b88c310762364a958d7314220a4c6e1879102e20e64a9b8bcd0c9602841ba96272b0208045c28189185e078c2888c8c8353012c02b8d7f247a20ec06883a3029206a4ad98349170a31ea1a4cd7f0ffe236491e883b0ff2230c08d801b074615fc3588b8512e2323c149c55d1c86631cba585af0ec254a20d4cd7f0ffe23643fc801b03520a4c2818da71ad65384b308e43199e2f142088c268527230c2bf8c7b191e32142ae98c7096e297a0d4cd7f247a20ec776404b80e2012c0d48dc105262aac1a48dad2fe236f4ac283518a06368a1a4c23300e10a4e025807101860a4c1778dac8527012c6b8855f00e206a46e08503075e368cc2083da809712a40388351153e023c14981a90692160cbd68217184633240258d7306d608cc63d8e0d1ad9012e2c183a10652586480b883b107e02fc06a923d246e204c87095290f72044c393868d0d6e49ecb52804a86a3053c1a88d7706a702ec0b94351829e030c3cc82ef1ada5fc42818d73127e05ca1a4c4a91aed01c603884a906a201c46df8aab070a581c3f5923d069200442818d7f1b46370408681da869301c46df835115560e14b0387eb247a0d4c6e082132eca43841a48cd502261d2c0234353826a36f403085171b450d46072835106a6057c1498dbf2f0a48f441d89ad064a012a1a9c4a900e10d2603884a912b101c61a4829300e235cc1a980610a2e35aa1a9c071026235ca038cd7502be034454f83531ad6043403081db002235dc0388d7e86a735d41c297810fd60d4c281801086a704bc09a8440869335d41bc834901ca0e84b53883b247a58541a8c2ef00210d266b88d7506f22a7c1a483a12d4e20f43f6960f01a61ccc008813503ba0ab44d48d6a8097012c593434989520e8454f8d751aee15842c18ef11dfa1ad43dc4347928a250428289da868b47fc272911483b33e140ec91b08647046c08c8ce485b34464216911a859f10dc6bb427b9a2e346c32b8b9e843f17d49d8419385b2) (q (ReplayFast.packedGroup 6 0x6c097817d00c20b4c076823325c600dc16281690ece018ca68803e8037006cc04808505cd006e00d82ff27e2119200dc003083e01d2001c027001a00ec0a7800300361212001c00d00c204d403f82d30136011403c8085000501e6967842129220b6a022c00d058900ee013801b007603940768045004e01360068428807705cc006801b02be12140068061055e2a9a013c0271a3200ec0af8aac8077009c68c80370076013403c80b70ff203bc07887ed191a581c4448d731b865954b078bcd0132067c2ca8155304218ca05bc03b004e346403c87f90fda581c92a8d73303a370a03cc04d00c236bc6bf953f1b8a06ec12e404d80763694bc087eb247a01e405b804d1b8902de0138d191b4a00ec06c8bcd013a053c01b97810fd648f403c8b25021632340798dd5017e02dc7a48b3f24724e7c67640d9829e009c68c80371b4a00ecbc087eb247a01e4592810b191a1fd4466855b02e2370c3458299167e62ac28180770fce0abc3258daf2c66044c159407999ae0fb4bb283a7025e3714aba825c8077009c68c83850702370c5e680c31661009e01d8dc5037630bc0138da5009a088466b404da622140c6d74027807637140dd8c2f005201846d797850b021ff43f0825d00f2114411080d9086e335c04c80271ae500ee1de8173009a370c06183a317ae35cc01d8115009a370c0b88bcd0fba58fc59f4115a47a58541778dae809b0de40268c8d1ce604546d2404d86f20134556829119ae390c61780e502920e8c1de83e10802052e1778074809b2cfc1d18ee514220c94b28836d009a20f46d781dd1b49051e61889a9184d0446bf88d1c810303bc0a381c30fc9000e11e8003030101160978010807b042c08f402981f603b4971803d01f603740dd800d006e04e405d81b502be1a6c361828d019a06e40768029008a290c3388557047a02e49f38111212a02041e48fba82230974083c5171389020605c9095079236942648fc48093271407980f5018a29ba01ec0fb007a189c022823501ba0034281850d1b49011617792e3010204e2021c86701a60354796403d8daa00dc290400d8c56003407d813503f6076c06e802906724c2a014d6b525ae5a1a006c00d005200dc198930b2fc617442384029801a0344014806101ba0fc4510853b0a7a14fc0b9803d2fc63af411b82e505be0aa4021815d2fb100f606e8173126e0034030832714420fc4315801b008a0b2c02483950412031c7fe817f020e0444393877b03d6052c01e8073068e02647ac80d8829714fc29e82f705e20dba083c173072a18ac0638ffd02fe14fc29e800d0f12041c10393c7014a033422a81fd044e00ec4a041078c560d3c0c094291481012600d82690d5e4c2a022c0dd02e624dcae2853b144201841f8862b00365a7c3658043020e002c0c2804500925ad47fe824315661d8c501817e820f09a41048219018d0126315801b076e002c0c296b506d20f7423b825e808718ac365969f0e920aa4b5a82750c86071c13483b704be50bc23b402980860034315801b0092166401497e31d7a0c1c197874b05ca0b7c008817325c65a1c07685d30a7a1b2c4d18b8b194d00a60248599005218ac97182ef0c810126014800d0c56006c97180ed0092168c3a48ebd0f120cbc3914049825e5b0a014c00d0c56006c03f817d10ee14ec01481728087006c0b980e505de0a4c008402992aa385401480431d7a1c8c2d1827f00920edc0658181285e5a3a065c24b255601b4182404984d21aa2021c73f0e920aa40de82691cd100a607280ed12aa0cbc0d88269019500360218029001a029417780e500c2042c2578172801b0034021802900fe0bbc072812f042207fc25884a3006a01fc097821103fe0bbc07280b9082e4f9c56c402980860034116862b00361d9c358801102a2288c4a7810702fa0fe41fe814b006e098c9eb81c703f2115403e942f00020124124828303665c3c01486c5047e094c2f2824e84a70d14069908309ca40fa127c5bd084e073444a8851081e41740699180847f11140e6900509ca3f820d9c17307224f448d5895d0d961b84165402982fa18ac3b386b12e1e1b1401484470d3e111421f85e5112a1aac42881b309b64012014c029047e0d142de9391087d092600d8287100508fe069830909ca4214841823f20b907e6315800d008605444a7810707fa288c0a581c704c64f5c0be803702e6006c008822d0ece1ac40c089e709de4aaca20937b0eca012414386e107220b049e8970f0d8a02340fc886701ae034c79e8f331e7608fe2f08535087d07e67e7886701aa046c78c41c7933e22b40c0414b8c5605444a7801b00224c2cb4f80cb0926052c127825301d207e20a5d73f08aa25cc22180d30641041e315800d008605444a78a2301a2041c257814b10165ad420595b302e5052e083862b001a010c0a8894f1446034400d8263030a51049bd81230eca5ad42d4814b08161b2c07684d7049208fc29f93d4830b1a743a141078c5600340218151129e288c00d810704c60a1cbf19441030a1d0a083c62b00364c2cb4f8ec51cd2202c34482cb0246002c370810702e505463158ebd0f1201142eb81512d6a052c076853b038e5e4c82685a7050e39a20e3c1511d7a175c3158789003600440de86ff038e124c143969f053a0b54520429dae7e11545204287806e) (ReplayFast.packedGroup 6 0x7e7cb8013800601fc0428037001e01a401c845b13f60fe41fd807b2e3e50bc54d83e5010605cc04b80d904d6019c1e9989118c6004400f801300fa182204bc1ad01d9020e034814900ae057c1378a4101b206b4c4240818a1a140c6ed407b80fe0214007803908b627ec01b971f283a50bc4b08a9b010201ec033c9fb08b609bc13583d300ce62443c58011034a004a040c07f2e3e2a6c01b89610072021400789fb285e507422d807b04de09ac1e99891002207f4009807d8576059203dd03720d628ac19184e5280e2a4403a403983ee0b4401c803703ee01fc9b3807d247209ac03d815b27c6020a03ec1f701620c7c0b98121032d01ee9b38037001e01f41358a40807307dc057403780d20bbc01c803703ee01ec1688e49034501ee0fb803904c2019c03d407d80ae05f491c8ee2806f00e404b8085001e116c4fd942f006e09849eb8160806f003c01c80972e3e2a6c042845b13f650bc01b807d07f601cc03a82710026501c9e98f0502e60a940408325037d020608d80811fca034c87e403784c600dc9eb801300e9025e01c83d3060e01cc0be853d0a7e05cc04b81e700160a9492c80ef27aa0e6c0be857700d20bbc0188d7a812f00e41e9808d800609c203dc13302be48e202fc4c10501016612c83b7147900e602c807b0072003c042942f00fa22b41fd825900be0b2c263807f00ea2904176973680b30ecc03d8039001e016403480852e3e50bc03e88ad07f20fec0b6887104b2017c0d384c7054628ac4c684f91482085402b80d3092657a456c407b810a003c22d805983ee02bc02c801d04b2178c2fd83b70381016616584c700b101be1778075146a290200ec01d248d00ae89c8b0f03aa3e0c2728f5a802f3e0c2718f8c802b09641db825706c607b493682c2802713d400981d703a203848944013802603240e484e52305004e8a884e521bd003e009806f0056003c03d8017002a1d340be812f049650140464015802601bc3a6802b001e01ec00b86071ed604fc009806f0056003c03d874d002e181c00a80970cfe09c4bc84097812e05ca00ac02b002a05da04bc171072a592a00ac06f0e9a004c015800f00f6005c3038f6b015210641fe93cd0c060fe4034850702e60e540bf801501820d0c3c0833c802b00540f4895f2642143c9ea8247019901ee2fc845302661264235890110d9003e0158013001e114c168400f8056004c03783fb00521054303800e805301a400f846b12e9003e009800d005201bc3a680171ed60cf474b83f907f600ac0d5871b07fa01a404b970f2842003c20c807a812f004c006802900de1d3400b8f6b06760cf413b83f907f600ac0d5871b07fa12340c88603083202cc00a8a0505d20b0c1ae80cd012d02ce7b5833d00f717bc0b9406f80560b42033c53b02f900ae47b80130056048c059807b00ce09a411e83fb09260b2c3654067805602cc03d8013047a0fec24986cf0596391c033402b802602cc00b807b0246055411e848f07f6197c034817109de01bc723802b268a602c0b9417184e244ca0aac4550066031a091c8f7024504fe1e99132805300a417f80370bfe05b43544123802e05f41258354816701ec00980690842114c059815f05de2672059c01308a617e403d801700d202cc00f922f0cc609c4091824b02f9048e21097908167114c057c5c9034501ee03d80af0bf20c6a057c8f700f608f2054c4cd044901ee3a680170026114c03480af01520fec247802b09de02ca015c12f301a105c0918844802f004c034802b033e0ff49eb81b1091e02a400b812f082e211200bc19f27ae06c4105819b002606a40c28017280e0a9c72d83fd07f601ec01581bb02e2501409f815515de0ccc4388223019d06ee05482a508324f3475483cb02e506ce034801f0cd608ea0d8c19f0e9a05dc7469770833f004c0d4819f08324e3c11e419f8026067c0d4801f0baa12640b4c55702d1067e034819e835301a42fc84530b9e007c0cfc46b245e3a3c099418580261e6c11e807b07f60ff48b593d32aaa05deb87817c82e3007c63181a6827f0a940b94013810a04fc1798012827f0bcc0b88069027e05dc2ed93d32e1e03b20bbc74d257e02ca09fc74d257e3a3454e95d1279604fc7658176827f10ac3a683c31c4204fa0b8c74d06160a3a0b4d3df0479057622e82be82a714f40764151870e0ccc1d882770e96294c18b82b92be904c634085970d09003e03481232556007c007846b2f6904562d192aa81cf043496b8a4e81b346e407391ba816f12a404f978302a5026e484828880f30d6c1b8403f95560a6c539403b999e4a3c66c40318236215a00dd7f100e9000e01f80030076018400d80278a2e2a9a00dc003003600a401d8061046601143b380791b4e610c6428027087200dc59295d9199d009e001801b005200c401d80610466009a03cc5170005011628b8da88077011406180310036000c0b9850d0a2e00ea022c131000500c6018801b0052000c03483f905de05ccc0e80112fe214046d44031806200fe072815f05de01d428680028063006c01480d100061d9c0b980310a2e143401d80c3021a00446d38aa703c636a201dc03700520bbc00882151b66367c598866113422f1c40581a8806301a40be803105de14ec099977327be564a013c3290a2e2a9c6d48d6b1b4e027c253401b8006)))) (q (q (ReplayFast.packedGroup 6 0x13401285f908a64aac036806b0efa014409780750a7614bc24b803280d704bc03a804d0a7614bc06d8203092e012a012c067025e01d43c58781004a013a034c12f249e10843268a3280cf019c097807500d6019c097807500d201be00b84e5095501a60338017027a022a033c173025e44b4034801f001a04bc559812d1c4e05744e4818107f6188c037877f00e20a9403386ff26b101c6006812f156609c4b9f93d10bb901be29c848100ce09c44e9406980d204bc896812f025a2884ac285392b6614bc03784d708c61dbc08f406f801a0c0c02585392b6604bc559884910cd01ae0c0800114d101a6097944f003901960018d7080b75ccc02e405581ca018c4d24053809e01d2028d3d10149010e028804310ce035c7a0405180863f3a027c11b002d00d600f800d009600d402780510e9a29a4193818b001d014600f802108b5013e00f800d009603ec01a823d030209341258ffd1cb6003c54e804f06d60cbc19985b30135013e11e800d009609340c0804f02e646cc138800b04dd013e0af804e806b007c0068233006a01fc0384035806a008443f404f82160cfc26892ad0f0100de09697e701d60102014c0031a2d009627893d88003007c01089fb115a005c0108035009e007c22d8037004a27ec029805107a601d427291870bce04dc08e850d218e396c00085bd039a00a2029c13d002d014601a801702f2015c03a800f00460f3444882fb0061013e0108285004200d400f845b004a27ec00b80031b5a293c07380d901da03ec0d692c1006217f443240378042005c847920509ca000c03a80110096034c0ba84932041009601090a3003d0086010806327ce008a010c02100c6005c9f38ac907a6083a010c01f00c6115422b801700fe011c9f380c7271e4f7c01280210046508c09b90cb218a42bc7ee90b3009611e42f381cd0d621c52011c023002d00ce0258204805f0454004402981fa4df2012c1372199008e09e8064803f021400ec2e706320bd400e921108563ec200ec3eb07863eba00bd1190006012c00b910b003a007c0119113081a07dc7b44023803e007400b82f52215007e00e80172216446c1ef84091ed25174889401d88e6005c885807f07f2007488d801f223e008c7b480290301008e00b910b0c9a444c012904501a601547f589ff2356008a012d5e321f1007e88d8025208a007c87c40258d6e005c88580d51ed210f4326886b1366444a00fd11b0d6e005c88580cd048643c400f8f690c9a444c02d89fe803f446c03980d7028206047f5801f2141007600b910b07f20dcc2298f692226013c00e911f0bd6035406b840f21f241147f5885b02c65274066881121ca43c411681cb2979007600b910b07f20dcc7b480d521f2578c8224017802e00941f38431032610847b44017803a3da4015807f004a0f9c0ae8f11002d0076015806908e600941f3845702fa068c889853b01f6125c10f801d1d1e447c82290e50bd6015451b93a1081d0096012802b8006012a012c3e705a20b6403f911b0b760f9c01286b90d6e447487c911f043600ac850802f1c2643c4800911305aa02ac82280d51ed100ae0ad977300a1009688d83e7006611cc03f80371ed2045c01280d5208a0b5488f85e10e2a13bc015403785b200cc03f911b0b760f9c0be845b129e5a1c12580ab2246177c2d18da121e2447c3b68009208a014c9998426806700dc01982d907ce3fd422d40379ed2035c7f580d5208a4d2c052402b83a643c2014c0d505aa4112011c6b92239007e0ad860b047a3da488c83df003e01fc1fc84932bbe042c956911d01c60ac489186b90d961db40408dea803f3da49a5801781aa411200ac4ed2559004e036935e801f01d404380108013003c0098009004601ec181815d030217340dc8017142a18bcb7c801f006e279c19d802927ae44e41068015019a0664083960080530cecc3d80cd039e5cfa00bc013001e01ec0c0800902ba17343118023002e01bc0ae827127ae5e4200bc00900d2052c0078009004601ec009818102ba1734014890107fa00ac95e806b0b56382403e8271002e44e40ea851d268a0a7a03ec07b0026003c0c08623001205742e6806f80ce05ca015c00f0012008c03d8013030205742e68029120206e4034807d18c6033c122815d005601bc13c940680fb09c49eb802a8053188c9f182e1274a01d40b9802900cf02c40d9402984e22902011c013001e0b9c03482ef001e00340dc80090052062419d802280530034009800f030218840ae85cd00520c0c0048067148a563c0be817327a20e444aa895280cf05f4009800f02ba0ff44b78009001a16dc19e81b9030218843ad85cd0052123c0de819100d208540b9810912aa5ba413480888013000c03f807b0026003c0ae83fd00ce1734181817d02be14fc03e89010c460024041812d012a042c052409586660172041c3b1012a31741c382770105025619883b102be25bc085872307821e1495e82f101120f44041d3ad2e1a09aa03ec07b001e004c033830302ba0ff403f817d02be01f409689e91062065c0439725012a5c3a03ec15d0b9a5be404189e900ee01f2041c96f06a901f60188f6880f701fc00180670c6a10a415783271b3d019e009800f030100e60ec9158806f007c19d833d00d2576c13783b704ee054ca15401f80ee007c192832b1a31) (q (ReplayFast.packedGroup 6 0x42c09683d31591003600d815f000e0ccc007810b0662003402f88d1014900360008007079e0f4c00d80190766003c09a801f02fa003419983310046630c01284f9008200dc9c097c70a8a09649d6928312020052012c00707a6006c00c83b302be0ccc007810b026a007c0068331131a22ec0524023800e0f3c1e9801b00320ecc0af8333001e042c09a801f001a0cc420b8415014a22ec95d82591d8a4eb4352401b80320ecc09a8007003e003419883d32eda49bc074842f03de263412c95fd09f100660078135000e0ccc198830702be006402482f900ee122200cc001019a001c00f800d026a033c0af8333001e042c0be833100325db4483801b007e29dc04f8f1502823eea00dcf3d028240c200cc001000e007c0068135019e057c199800f021605f400d803f14ee027c00c950b0049006e8208137206100667de81371f75001e00080dd000d00562058116800f001c00a80192eda047a00cc023000f007c003815f00b5005600a874b0f1200640af80030036054404286310bf206bc01e401b802a1d2c3c48047000e03441188421023d005600a802302be01740079732802b44b408f8e2702be0cdc08280bc801f0374000c001006204bc017800f002203ec00d8c8706d6005438193f528ae2c0c3018a91003e00cc231401b805e04bc02b8aa90006003c372852f042a006c00080fb01e200d43f587ef247a20ac1458dd5185202fc0498bc70c222ce201ac12f005e015c55480f1002223a41668d6d31222f1a018c12f005e003c37280570022006c2bb8031155233441d7816b2bb21fe46d7882906d61f24643402f800600bc000812f23720f4c8ef8145027a050c7d7801728de432a017c04b005e00040af80350866006c6bf87f9118600e40218503154d010e000853b0a72634cb40810f2e8a2abc3258a7f0dca4c8a01cc01b000235fc3fc88c30fda046c2198539008600e4c698e3f021e063a021c3ff290900e600d8d7f0ff21fb42818da731220dac5e284eb190900d600d8aab023635fc3fc87ed06a2006c1d780010aee14bc29c98d31b7e605c07b93ae805f00040af801b0a5e14e42868aad1afe1fe43f684290a0636940178c8d11120d946e1402f86fa23a471f8d728037006c07d80218006370200dc0fb000204bc6d9815f1562046c00d8021005e43d4713812d164a324438f80f1216d00be07d800102be2ac4358853b0a5e14e4025843326264abc1fc96810132134c32586e52f2a371cc488889286d008607d812f1b66140c6d4401b81f600040978db302be2ac4358853b0036012c21980212a7e1fe43f6802f17a262445138dc72c5e36a2017c0fb0002057c55883810339008600080fb025e36cc1e6815f0a7e14f429d852f0a72250413085031b524c4c95783f9277a50dc11584d2803703ec000812f1b66057c558801b128209845a18bd100ee02741c085030c2e0d346d480f11b8e2224648401b81f604bc6d9953f0ffa1f84b508b42802b00041d8812f0a7e37743e58277070e0cb471382968027002458540018006006c0008013002a04bc03a97b119ad0006009812f00ea000457c401b802604bc00d40018026000400a812f00ea03ec393872d0042092c1808113140a09f417e83b7033209740b74021805e044c0108013025e01d439680150aee14fc29e8d19095a38345e6925919190086009812f00ea1cb4010801501f6033c0cc825d09c64212017c013025e01d439687270042000400a80fb005e00e4067819904ba00d42749084807351f42db403581f6033c0cc825d208100be3938001025e042403a4021825e2acc029401daa265e12009c0fb002a04bc03a850d1b8900060b9801f003a004c00a812f00ea14fc29e8003067a0cec010839104ee00bc8d58001008661e40668247285900be0ca805508b63fdc03740258096093200ec01d00060086097812d05ba0b8c55980150a7e14f4896942d13a5007600e852f0a76126c24a8013025e01d49e880a5000300841b98000803b000c09780750096008443f401380060074009812f00ea14ec29c81731382012c0198021804229a200ec0850027004c11e801d07f2007a009c015025e03ec009859d00064f8a009c12f00ea005400980030a5e14e401285f90c5a4b942694025844e057402583f90c69004e009801d802a05cc001833d0096040c4954013825e04b417182dd05d6004c00e812f0bf2032a00ec3030039004e097802500260fe498a8180804b004c0978539004a08dc9af806d0301004e097852f0a7213540098116804b1344015892a802b04bc297853900ce092c00a8025005e007c006804d006a04b4559806d140a055c74f935f05c64aac4b192af062a501c2cc85a1009600e412c843b0262274456d403580ce0054012802f009a007cafc8034805f0094033812f005e493c326894f0f1100be012801500ce28e43c583c109a208f2012c01500ce04bc29d852f0a7217e4210980908a64aac00684d300da1dfc06d82032626012a00ac067025e009400f80150bf210843bf8453255601b4035401580ce009429f853d0a7614bc0178015084a1dec031805c805f019c017804d804200ce097912c805f1e24012812f00ea0134033824b047a00cc713812d156601b40ab935f05c65e4c017831504b2028c17c8f34806704bc0294025803e019c034812f00ea) (ReplayFast.packedGroup 6 0x1e4c0068d1b0032000c5578329078e20fc3ea883b105a0e8400a8bcf072a05240f380510016210c1dd8cd92d3a09cc08c82d70e4e2d04c08860f00121a3401586be801f001c006800500062abc00c8d1b003a01d419483c710760e8400a8bcf2bb25eb4120804b19b2051c2a18050800b0054001801f002e00140478ab10036299cbd6800f14e5007e1cc839714cd005e00b8007000600c400e801f0221007600383290039005e00381730732005c0ef8025173e2f4419483c71076090428b8bc4804b001c1cc81df0f22014400587d3008a001caec8517199d005e00380170b06009401480590652405a012c0072f5a303419483c71076090428b8c26802f03340b98017007a5ca45b84017800e005c5408d1d12820ca41e3883b247a059c0038329312200ac09d90d6802f0e643c880c331224c4402783d92a6e19a433d805d00b6278c02f95d30065005600680150466001c0018031002e2a4c0888399003f0794029401793b2001a00ac007001a07cc0018d1b155e0dd466180e5029220ec41e88632db601d400f8015048212e46e3841308ce005c0249311006e35d466c80a1090e148c10b4023809a1e4c25c97512ffe00b408082c9130d005e25c802b07f25d44bff804127a2015c24c40158402001a006c00700060054006808f004d0036001800c802b001c0018005001a023c55897f100c200c2006c15f155d00160af80bb155d000e001814f009202e42518067006e011c8114003a7fe053c0028353000a012400180211aee34740ba800f0c9601ea001c007000a053c2c195d9002e00540b980390006009451d8bfe80070124036802b001a0b1c001400d80462b4c006806901e22fd201cc0cd0092053c84985af04ca027c03c950b2049005e0038049000a00ac00780291a16027c5858077001a037c0798d1304821f72002c0070092024400b800500720ecc0f3826100c608e4aec92c519b21fac2509449191d018e0108dc72fde35da01cc039003201c46e3403980720194011865b004100e6bf780711aed00160248017029e015400240178052342cbf78d1a800b0134024814f02e60ed40da813900de00140358119002e00e4031406b99920094bf78cd880c71094bb68180800b4c44008811b002e04ac0bd82f107724c44035879307120dbc896800480ab01ac09c81b5076a1e4c1c48cdf04c2018c762805480fb008c02c966f074e0044988802480f7310c6194071af5a001c61897f12f8230a41098c26809b1d9c0034033809a00ca003c071000d01e609d8fb480e30ef40004041829203943cb846b008100160a6926d1c0500060008004805b00041504003800600b2037c00327c901b60018a7680d7000c1174069800608a2031c0030789017e00194b280bb000439d405b800602b202cc00312c1015e00181a080970004b1d404780061a1a020c0010a9500f6001826c802b000c0674007807a01040038014808305cc01e815f005100f602b815f00b600f402f815f2f5a303201ec00300b6015c0af803d0096010458580092d9a002c62f8d8f011a34a45cf404181ca076c68e807500822c2c0048a210525010603a97b1196900f602b805b008e017403180590006015c0af80750b060ebc0338b9f1372346c0208d7f070622ac21487f90ffa1ffc347869111861f5446c87a30f3e1b04b1885590dca16e436b860b1a26596420e83f90a0e05a401e405d8002018c02c815f00ba0844009405d80ce057c08990e10ff21ffc46188d92c621c9c02e806b003e0d5c034406b800204a44f08069973e346c02087711a2501760af80ff024e04940538b9f18be00f601e8b0a808f015c02d806300b2057c02e806b003e057c0348125036e03fc634874b174e011c053803d162501a600081b7042201a2035c15f00ea06dc2818d21144201a60048b1280cf000410e405982be016402fc05f00bb017468e405f836e347202cc06300be057c02c8d0b00061a1c033808d2379016600195831b6a1bec3838b9f1a16028440e80bf04e2016202fc15f00d601a4ac295832a6e1b943258b9f00be32d46858c5f1a26028487080f5061a3be2034cd0b1a3601a45c78b7f2eca1fdcc35406b86d6342c68d8b9f00d3223c460923d2eca32d2033c6591451018e0af800b06d6018c0338d0b0caa346a033c0030c96002c0a48411072a02c443a964b031a017c68e85af21c22c2c65a86b30ffa01dc18981e080c7002c0a4841102be018c033805f002d019e9b38b0b00ee5dc410d8fb280c7002c0a48411072a08b40bf80f902be0174585805f00ee03bc0af805309be005cba788d129ea3ea47be834b318a347202fc1191969017609a8053825a014a02dc05702be346202bc17300b6015c0038aad1b8a5eb4617800f0472370a02dc007155a2f341c080491ae607d403b8b3e80af012400180bb000e0ab202ad363016a5a2a028c14924b2002a027c001072e12e40618183093a168c1eb8f54809b5d3c08b4049800205f2023c1272e35010e128812c806700cc3504041800609ea01fc00308c100f614183928073000cbe14037800601e201ac10d13c900ce06188048063015c554402f8006368a012c00319a9008e0018c2c8037000c5554019800636fa00ac0031b79003ec4881f0801b01dc05b4007801a001c198812d001e013c193400f82be001c1988333001a))) (q (ReplayFast.packedGroup 4 0x6caec8a890942297401f955a8013057c00380090292001401483a106f20ca459089a91db601d4017883b107a090443180210f2600d4233800d0016014408185a52cee003c12a802b01321574241400d800e00a41d08005135200bc19483791db620ec1208021247a1e6403e400982be001c004800d01ca04440a5400d800e00141de83a1065200744d6928f02b201d441d807f1aee09046b54009809a0e540a480050f26057c00481e700a2002c1dd81892d3a00341d0801d02b201d412d839d001f001c1d0928f1ad6332440481190dca292a006c14903ce0e54005969d002600ac6858007000a157432a8cb51616183c22494ff114e1b94375923d1a26596c40480748013001c026815f000a0334004800d0312003c4ed8cb502320e9c3fc87fd0ff6230c3ea882f086a005405882a501de143414a807500e610e40119684802b001c0158d0b0caa554c2ae86c10f3a0d049ab400f809a06240048005003a26b40ac8075107648f40078265074e3322007c007009a062400480cd0f320a944af800f089610d425c81870086105c133400f800e0de43cc83a7063a00ec0818c50801b001c00193110a1a00c2004c3a107563032002c007000a003468d8329003a0f1c03a883b247a003c6e38009128a0e9c9888cd88013001c002800f1b8e) (q (ReplayFast.packedGroup 2 0x1a349248049153d002e003800500060024000815f14ce195c23487992fe2002c00888c1086a223c3cf8991153d002e0039237247a5fc487096310022044c39381c4801300240b980070006002400580cd14e6031483a83d3056e2972005c009000a1e64001800b1562012402a400b809a001c13080030012) (ReplayFast.packedGroup 1 0xc000800502be006a002c0070002000c0af802700060024000815f000a11a40058ab10272)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38110 : (runProg 6 (evenMask 217) (s38110,get4 s38110 0) p38110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h24 h39 h44 h64 h72 h76 h79 h80 h84 h103 h104 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38110 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R (R Z6958 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z1119 u24 24),Z4619,(R Z7774 u104 104),(R Z1119 u24 24)⟩,⟨Z1755,Z5526,Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z5956,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3758,(R (R Z7136 u64 64) u128 128),(R (R Z190 u72 72) u84 84)⟩,⟨Z1304,Z5121,Z1304,Z1304⟩,⟨Z1945,Z5620,Z1945,Z1945⟩,⟨Z2781,Z6250,Z2781,Z2781⟩⟩,⟨⟨Z503,Z4187,Z7349,Z503⟩,⟨Z1410,(R Z5358 u84 84),Z1410,Z1410⟩,⟨(R u44 Z2245 44),Z5711,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2978,(R (R Z6672 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4455,(R Z7597 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1508 29),Z5433,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5800,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z6819 u24 24),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R (R Z7026 u64 64) u128 128),Z35⟩,⟨Z1142,Z4659,(R (R Z7842 u64 64) u128 128),Z1142⟩,⟨(R Z1814 u103 103),Z5550,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2660,Z6008,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z263 8),Z3821,(R (R Z7187 u64 64) u128 128),(R u8 Z263 8)⟩,⟨Z1337,Z5159,Z1337,Z1337⟩,⟨Z2042,Z5640,Z2042,Z2042⟩,⟨Z2828,(R Z6404 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R u15 Z530 15),(R Z4302 u84 84),Z7395,(R u15 Z530 15)⟩,⟨Z1428,(R Z5379 u84 84),Z1428,Z1428⟩,⟨(R u44 Z2263 44),Z5737,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2996,Z6720,Z2996,Z2996⟩⟩,⟨⟨Z929,Z4491,(R (R Z7644 u24 24) u104 104),Z929⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5457,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2511 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3181 u64 64),(R Z6848 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,Z7064,(R u65 Z69 65)⟩,⟨Z1179,Z4710,Z1179,Z1179⟩,⟨Z1831,Z5576,Z1831,Z1831⟩,⟨(R u113 Z2713 113),Z6062,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3873,(R (R Z7247 u64 64) u128 128),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1358,(R Z5314 u84 84),Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z5667,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6484 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4366,Z7517,(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1469 29),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R (R Z5763 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3030,(R (R Z6747 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R Z984 u84 84),Z4530,(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z984 u84 84)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5478,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z5834 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3259 u128 128),Z6888,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,Z7101,(R u65 Z117 65)⟩,⟨Z1229,(R Z5085 u84 84),Z1229,Z1229⟩,⟨(R Z1868 u108 108),Z5601,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2762,(R (R Z6166 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z406,Z4134,Z7315,Z406⟩,⟨Z1391,(R Z5340 u84 84),Z1391,Z1391⟩,⟨(R u44 Z2192 44),Z5692,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u113 Z2934 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z712 80),Z4418,Z7564,(R u80 Z712 80)⟩,⟨(R u93 Z1492 93),(R Z5411 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z5782,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3049,Z6770,Z3049,Z3049⟩⟩,⟨⟨(R Z1015 u24 24),Z4579,Z7720,(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5496,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z5851,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3395,Z6919,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R Z6973 u24 24),(R u65 Z22 65)⟩,⟨Z1125,(R (R Z4627 u39 39) u103 103),Z7792,Z1125⟩,⟨Z1762,Z5532,Z1762,Z1762⟩,⟨Z2626,Z5976,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R Z7147 u104 104),(R u1 Z195 1)⟩,⟨Z1316,(R (R Z5130 u39 39) u103 103),Z1316,Z1316⟩,⟨Z1949,(R (R Z5627 u39 39) u103 103),Z1949,Z1949⟩,⟨Z2785,(R (R Z6290 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R Z507 u76 76),(R Z4265 u84 84),Z7360,(R Z507 u76 76)⟩,⟨Z1414,(R Z5363 u84 84),Z1414,Z1414⟩,⟨(R u44 Z2250 44),Z5716,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2984,(R (R Z6688 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4463,(R Z7606 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),Z5438,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),Z5804,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6824 u24 24),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,Z7039,(R u1 Z41 1)⟩,⟨Z1146,Z4678,(R (R Z7852 u64 64) u128 128),Z1146⟩,⟨Z1819,(R (R Z5560 u39 39) u103 103),Z1819,Z1819⟩,⟨Z2668,Z6024,Z2668,Z2668⟩⟩,⟨⟨Z283,Z3827,Z7206,Z283⟩,⟨Z1345,(R (R Z5166 u39 39) u103 103),Z1345,Z1345⟩,⟨(R u8 Z2046 8),Z5644,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2836 u103 103),Z6426,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4318,Z7492,(R (R Z559 u76 76) u79 79)⟩,⟨(R u12 Z1432 12),(R Z5383 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2303 45),Z5744,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3000,Z6726,Z3000,Z3000⟩⟩,⟨⟨(R Z933 u84 84),Z4502,(R (R Z7652 u24 24) u104 104),(R Z933 u84 84)⟩,⟨(R u29 Z1566 29),Z5464,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3205 u128 128),(R (R Z6855 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R Z7083 u24 24),Z88⟩,⟨Z1183,Z4722,Z1183,Z1183⟩,⟨(R u44 Z1835 44),Z5580,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2731,(R Z6072 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3877,(R Z7266 u104 104),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1368,(R Z5322 u84 84),Z1368,Z1368⟩,⟨(R u44 Z2151 44),(R (R Z5672 u39 39) u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2879,Z6500,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4378,Z7526,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),(R Z5399 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),(R (R Z5767 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3034,(R Z6752 u24 24),Z3034,Z3034⟩⟩,⟨⟨Z991,Z4543,Z7694,Z991⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5483 u39 39) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),Z5838,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3317,(R Z6893 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3679,(R Z7108 u24 24),(R u65 Z127 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5096,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1894 u39 39),Z5607,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2769,Z6172,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),Z4146,Z7321,(R u65 Z446 65)⟩,⟨Z1395,(R Z5345 u84 84),Z1395,Z1395⟩,⟨Z2209,Z5696,Z2209,Z2209⟩,⟨Z2953,(R (R Z6600 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4429,(R (R Z7570 u24 24) u104 104),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1496 93),Z5418,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z5788,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3054,(R (R Z6778 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4590 u39 39) u103 103),(R (R Z7731 u64 64) u128 128),(R u93 Z1076 93)⟩,⟨Z1723,Z5500,Z1723,Z1723⟩,⟨(R u49 Z2586 49),Z5856,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3434,Z6926,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R Z6984 u104 104),(R u65 Z26 65)⟩,⟨Z1132,(R (R Z4637 u39 39) u103 103),(R (R (R Z7807 u64 64) u104 104) u128 128),Z1132⟩,⟨Z1789,Z5541,Z1789,Z1789⟩,⟨Z2647,(R Z5984 u24 24),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3771,Z7168,(R u65 Z232 65)⟩,⟨Z1323,Z5138,Z1323,Z1323⟩,⟨Z1967,(R (R Z5631 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2792,(R Z6356 u24 24),Z2792,Z2792⟩⟩,⟨⟨(R Z511 u76 76),(R Z4280 u84 84),Z7367,(R Z511 u76 76)⟩,⟨(R u12 Z1419 12),(R Z5370 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 Z2254 44),Z5724,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2988,(R (R Z6708 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z895,Z4474,(R (R Z7632 u64 64) u128 128),Z895⟩,⟨(R u93 Z1532 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u128 128),Z5808,(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R (R Z2482 u104 104) u108 108) u128 128)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6830,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7049,(R u1 Z45 1)⟩,⟨(R Z1169 u24 24),Z4687,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z1823 44),(R (R Z5564 u39 39) u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2677 u84 84),Z6032,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z293,Z3847,(R Z7215 u24 24),Z293⟩,⟨Z1349,(R (R Z5171 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u8 Z2050 8),Z5650,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2840,(R (R Z6448 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4338 u39 39) u103 103),(R Z7501 u24 24),(R (R Z563 u76 76) u79 79)⟩,⟨Z1446,(R Z5387 u84 84),Z1446,Z1446⟩,⟨(R u109 Z2314 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3009,Z6734,Z3009,Z3009⟩⟩,⟨⟨Z945,Z4510,(R (R Z7661 u24 24) u104 104),Z945⟩,⟨(R u93 Z1580 93),Z5468,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3209,(R (R Z6873 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,Z7089,(R u1 Z99 1)⟩,⟨Z1193,Z4730,Z1193,Z1193⟩,⟨Z1841,(R (R Z5590 u39 39) u103 103),Z1841,Z1841⟩,⟨Z2743,Z6096,Z2743,Z2743⟩⟩,⟨⟨(R u8 Z354 8),Z3881,(R (R Z7289 u64 64) u128 128),(R u8 Z354 8)⟩,⟨Z1376,(R Z5330 u84 84),Z1376,Z1376⟩,⟨Z2182,(R (R Z5681 u39 39) u103 103),Z2182,Z2182⟩,⟨(R (R Z2890 u104 104) u128 128),Z6520,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4394,Z7533,(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1484 93),(R Z5403 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z5772,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3041,Z6758,Z3041,Z3041⟩⟩,⟨⟨Z998,Z4551,Z7702,Z998⟩,⟨(R u80 Z1646 80),(R (R Z5487 u39 39) u103 103),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2553 113),Z5842,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3327,Z6901,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3719,(R Z7114 u24 24),Z139⟩,⟨(R (R Z1253 u72 72) u84 84),Z5106,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z1920 u103 103),Z5611,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2773,(R Z6188 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4159 u39 39) u103 103),(R (R Z7331 u64 64) u128 128),(R u12 Z471 12)⟩,⟨Z1402,(R Z5349 u84 84),Z1402,Z1402⟩,⟨Z2235,Z5700,Z2235,Z2235⟩,⟨Z2964,(R Z6616 u104 104),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4437 u39 39) u103 103),(R Z7575 u24 24),(R u80 Z819 80)⟩,⟨Z1500,(R (R Z5423 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R (R Z5792 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u44 Z3062 44),(R (R Z6805 u64 64) u128 128),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z1091,Z4595,(R Z7742 u104 104),Z1091⟩,⟨Z1734,Z5508,Z1734,Z1734⟩,⟨(R u49 Z2590 49),Z5860,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3455,Z6948,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3530,(R Z7001 u104 104),(R u65 Z30 65)⟩,⟨Z1136,(R (R Z4643 u39 39) u103 103),(R (R (R Z7817 u64 64) u104 104) u128 128),Z1136⟩,⟨Z1801,Z5545,Z1801,Z1801⟩,⟨Z2652,Z5996,Z2652,Z2652⟩⟩,⟨⟨Z247,Z3799,(R Z7176 u24 24),Z247⟩,⟨Z1330,(R (R Z5149 u39 39) u103 103),Z1330,Z1330⟩,⟨(R Z1973 u104 104),Z5636,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2817,Z6392,Z2817,Z2817⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4288 u84 84),(R (R (R Z7376 u64 64) u104 104) u128 128),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1424,(R Z5375 u84 84),Z1424,Z1424⟩,⟨(R u44 Z2259 44),(R (R Z5729 u39 39) u103 103),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2992,Z6715,Z2992,Z2992⟩⟩,⟨⟨Z907,(R (R Z4483 u39 39) u103 103),(R Z7638 u24 24),Z907⟩,⟨(R u93 Z1536 93),Z5453,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),Z5814,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3158,Z6839,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,Z7057,(R u65 Z65 65)⟩,⟨(R Z1173 u24 24),Z4696,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z1827 44),Z5569,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2681,Z6048,Z2681,Z2681⟩⟩,⟨⟨(R Z297 u72 72),Z3857,(R (R (R Z7237 u24 24) u64 64) u128 128),(R Z297 u72 72)⟩,⟨Z1354,Z5185,Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z5660,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,(R (R Z6464 u24 24) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z573 12),Z4352,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u12 Z573 12)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R (R Z5391 u39 39) u84 84) u103 103),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2318 109),Z5759,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3023,(R Z6740 u104 104),Z3023,Z3023⟩⟩,⟨⟨Z979,(R (R Z4521 u39 39) u103 103),(R (R (R (R Z7666 u24 24) u64 64) u104 104) u128 128),Z979⟩,⟨(R u93 Z1592 93),Z5472,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),(R (R Z5830 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3235 u64 64),(R (R Z6883 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R Z7095 u24 24),(R u1 Z103 1)⟩,⟨Z1197,(R Z5076 u84 84),Z1197,Z1197⟩,⟨Z1860,Z5596,Z1860,Z1860⟩,⟨Z2750,Z6127,Z2750,Z2750⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3885,Z7309,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1386,(R Z5335 u84 84),Z1386,Z1386⟩,⟨(R Z2186 u108 108),(R (R Z5685 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z696 u13 13),Z4404,(R (R (R Z7545 u64 64) u104 104) u128 128),(R Z696 u13 13)⟩,⟨(R u93 Z1488 93),(R Z5407 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z5777,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3045,Z6766,Z3045,Z3045⟩⟩,⟨⟨Z1005,(R (R Z4560 u39 39) u103 103),(R Z7707 u104 104),Z1005⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5491,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z5846,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3339,Z6914,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3738,Z7124,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1286 93),Z5113,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1937,Z5616,Z1937,Z1937⟩,⟨Z2777,Z6224,Z2777,Z2777⟩⟩,⟨⟨Z491,Z4179,(R (R (R Z7342 u24 24) u64 64) u128 128),Z491⟩,⟨Z1406,(R Z5353 u84 84),Z1406,Z1406⟩,⟨(R Z2239 u108 108),Z5707,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2972,Z6656,Z2972,Z2972⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4443,Z7584,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1504 29),Z5428,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z5796,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3080,(R Z6810 u104 104),Z3080,Z3080⟩⟩,⟨⟨Z1114,Z4610,(R (R Z7762 u64 64) u128 128),Z1114⟩,⟨Z1749,Z5516,Z1749,Z1749⟩,⟨(R u113 Z2604 113),Z5865,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3462,Z6954,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R Z6959 u24 24),(R u65 Z19 65)⟩,⟨(R Z1121 u24 24),(R (R Z4623 u39 39) u103 103),(R (R (R Z7775 u64 64) u104 104) u128 128),(R Z1121 u24 24)⟩,⟨Z1759,Z5527,Z1759,Z1759⟩,⟨(R u113 Z2615 113),Z5958,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3759,Z7139,(R (R Z191 u76 76) u84 84)⟩,⟨Z1307,Z5122,Z1307,Z1307⟩,⟨Z1946,Z5624,Z1946,Z1946⟩,⟨Z2782,Z6252,Z2782,Z2782⟩⟩,⟨⟨Z504,(R Z4254 u84 84),Z7351,Z504⟩,⟨Z1411,(R Z5359 u84 84),Z1411,Z1411⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5712,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2979,Z6676,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4458,Z7599,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1509 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5801,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R Z3100 u128 128),(R Z6820 u24 24),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R (R Z7030 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1143,Z4663,(R (R Z7845 u64 64) u128 128),Z1143⟩,⟨Z1815,(R (R Z5551 u39 39) u103 103),Z1815,Z1815⟩,⟨Z2662,Z6012,Z2662,Z2662⟩⟩,⟨⟨Z267,Z3823,Z7202,Z267⟩,⟨Z1341,Z5162,Z1341,Z1341⟩,⟨(R u8 Z2043 8),Z5641,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2831,Z6406,Z2831,Z2831⟩⟩,⟨⟨(R u15 Z531 15),(R Z4306 u84 84),(R (R Z7397 u64 64) u128 128),(R u15 Z531 15)⟩,⟨(R u12 Z1429 12),(R Z5380 u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2297 45),Z5739,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2997,Z6721,Z2997,Z2997⟩⟩,⟨⟨(R Z930 u84 84),Z4494,(R Z7646 u24 24),(R Z930 u84 84)⟩,⟨(R u29 Z1557 29),Z5459,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),(R (R Z5819 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3182 u64 64),Z6850,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,Z7066,(R u65 Z70 65)⟩,⟨Z1180,Z4711,Z1180,Z1180⟩,⟨(R u44 Z1832 44),Z5577,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2714 113),Z6064,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3874,(R Z7249 u104 104),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1359,(R Z5317 u84 84),Z1359,Z1359⟩,⟨Z2133,Z5668,Z2133,Z2133⟩,⟨Z2867,(R Z6488 u24 24),Z2867,Z2867⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4367,Z7519,(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1470 29),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R (R Z5764 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3031,Z6748,Z3031,Z3031⟩⟩,⟨⟨(R Z985 u84 84),Z4531,(R (R (R Z7687 u24 24) u64 64) u128 128),(R Z985 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5480,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z5835 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3260 u128 128),Z6890,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,Z7103,(R u65 Z118 65)⟩,⟨Z1231,(R Z5086 u84 84),Z1231,Z1231⟩,⟨(R (R Z1869 u104 104) u108 108),Z5603,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2763,(R (R Z6167 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),Z4138,Z7318,(R u1 Z408 1)⟩,⟨Z1392,(R Z5341 u84 84),Z1392,Z1392⟩,⟨(R u44 Z2197 44),Z5693,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2942,(R (R Z6568 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z714,Z4422,(R (R Z7565 u64 64) u128 128),Z714⟩,⟨(R u93 Z1493 93),(R Z5413 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z5784,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3050,(R Z6771 u104 104),Z3050,Z3050⟩⟩,⟨⟨Z1042,Z4583,(R (R Z7722 u64 64) u128 128),Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5497,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z5852,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3397,(R Z6920 u24 24),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z6976 u24 24),(R u65 Z23 65)⟩,⟨Z1127,(R (R Z4631 u39 39) u103 103),Z7794,Z1127⟩,⟨Z1763,Z5533,Z1763,Z1763⟩,⟨Z2628,Z5978,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R Z7150 u104 104),(R u1 Z206 1)⟩,⟨Z1317,Z5132,Z1317,Z1317⟩,⟨Z1950,(R (R Z5628 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2786,(R (R Z6292 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R Z508 u76 76),(R Z4266 u84 84),(R (R Z7361 u64 64) u128 128),(R Z508 u76 76)⟩,⟨Z1415,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1415,Z1415⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z5717 u39 39) u103 103),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2985,Z6696,Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4466,(R (R (R Z7611 u64 64) u104 104) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1529 93),Z5441,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5805,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6825 u24 24),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R Z7041 u24 24),(R u1 Z42 1)⟩,⟨Z1147,Z4679,Z1147,Z1147⟩,⟨(R u44 Z1820 44),(R (R Z5561 u39 39) u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2671,(R (R Z6026 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z290,Z3829,Z7209,Z290⟩,⟨Z1346,(R (R Z5168 u39 39) u103 103),Z1346,Z1346⟩,⟨Z2047,Z5645,Z2047,Z2047⟩,⟨(R Z2837 u103 103),Z6428,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4319,Z7495,(R (R Z560 u76 76) u79 79)⟩,⟨(R u12 Z1433 12),(R Z5384 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 Z2304 45),Z5745,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3004,Z6729,Z3004,Z3004⟩⟩,⟨⟨Z934,Z4503,(R Z7654 u24 24),Z934⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5465 u39 39) u103 103),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2516 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3206 u128 128),(R Z6857 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,Z7084,(R u1 Z90 1)⟩,⟨Z1184,Z4723,Z1184,Z1184⟩,⟨(R u44 Z1836 44),Z5586,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2734,Z6080,Z2734,Z2734⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3878,(R (R (R Z7271 u64 64) u104 104) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1369,(R Z5324 u84 84),Z1369,Z1369⟩,⟨(R u44 Z2152 44),Z5674,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6504 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4386,Z7528,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1476 29),(R Z5400 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),Z5768,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3035,Z6753,Z3035,Z3035⟩⟩,⟨⟨Z992,Z4546,(R (R Z7696 u64 64) u128 128),Z992⟩,⟨(R u80 Z1638 80),(R (R Z5484 u39 39) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2550 113),Z5839,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,(R Z7109 u24 24),(R u65 Z128 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5099,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 Z1905 109),Z5608,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z6178,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z447 65),Z4151,Z7323,(R u65 Z447 65)⟩,⟨Z1396,(R Z5346 u84 84),Z1396,Z1396⟩,⟨Z2215,Z5697,Z2215,Z2215⟩,⟨Z2958,(R Z6606 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4431,(R Z7572 u24 24),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1497 93),Z5419,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),(R (R Z5789 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u44 Z3055 44),Z6793,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4591 u39 39) u103 103),(R Z7733 u104 104),(R u93 Z1077 93)⟩,⟨Z1729,Z5501,Z1729,Z1729⟩,⟨(R u49 Z2587 49),Z5857,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3451,(R (R Z6931 u64 64) u128 128),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,Z6987,(R u65 Z27 65)⟩,⟨Z1133,(R (R Z4638 u39 39) u103 103),(R (R (R Z7811 u64 64) u104 104) u128 128),Z1133⟩,⟨(R Z1791 u39 39),Z5542,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2648,Z5986,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R (R Z7169 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1327,(R (R Z5140 u39 39) u103 103),Z1327,Z1327⟩,⟨Z1969,Z5632,Z1969,Z1969⟩,⟨Z2796,Z6358,Z2796,Z2796⟩⟩,⟨⟨Z512,(R (R (R Z4282 u39 39) u84 84) u103 103),(R (R Z7369 u64 64) u128 128),Z512⟩,⟨(R u12 Z1421 12),(R Z5372 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R Z5725 u39 39) u103 103),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2989,(R (R Z6712 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z897,Z4478,(R Z7634 u24 24),Z897⟩,⟨(R u93 Z1533 93),Z5448,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z5809,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6831 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z7054,(R u65 Z62 65)⟩,⟨(R Z1170 u24 24),Z4690,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1824,(R (R Z5565 u39 39) u103 103),Z1824,Z1824⟩,⟨(R Z2678 u84 84),Z6034,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z294 u72 72),Z3848,(R (R Z7226 u64 64) u128 128),(R Z294 u72 72)⟩,⟨Z1350,Z5174,Z1350,Z1350⟩,⟨(R Z2051 u39 39),Z5653,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2841,(R Z6452 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4339 u39 39) u103 103),(R Z7506 u24 24),(R u12 Z567 12)⟩,⟨Z1452,(R Z5388 u84 84),Z1452,Z1452⟩,⟨(R u109 Z2315 109),Z5754,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3012,Z6735,Z3012,Z3012⟩⟩,⟨⟨Z959,Z4515,(R (R Z7662 u24 24) u104 104),Z959⟩,⟨(R u93 Z1581 93),Z5469,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3211,(R (R Z6877 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,Z7091,(R u1 Z100 1)⟩,⟨Z1194,Z4731,Z1194,Z1194⟩,⟨Z1847,Z5592,Z1847,Z1847⟩,⟨Z2746,(R (R Z6100 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R u8 Z357 8),Z3882,(R (R Z7291 u64 64) u128 128),(R u8 Z357 8)⟩,⟨Z1380,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1380,Z1380⟩,⟨(R Z2183 u108 108),(R (R Z5682 u39 39) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z2891 u104 104) u128 128),Z6524,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4398,Z7536,(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),(R Z5404 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z5773,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3042,Z6761,Z3042,Z3042⟩⟩,⟨⟨Z999,Z4555,Z7703,Z999⟩,⟨(R u80 Z1649 80),Z5488,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2554 113),Z5843,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3333,Z6903,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z141,Z3729,(R Z7116 u24 24),Z141⟩,⟨Z1254,(R (R Z5107 u39 39) u103 103),Z1254,Z1254⟩,⟨Z1924,Z5612,Z1924,Z1924⟩,⟨Z2774,Z6190,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z472 12),Z4162,(R Z7332 u24 24),(R u12 Z472 12)⟩,⟨Z1403,(R Z5350 u84 84),Z1403,Z1403⟩,⟨(R Z2236 u108 108),Z5701,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2965,(R Z6620 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4438 u39 39) u103 103),(R Z7576 u24 24),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1501 29),Z5424,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),(R (R Z5793 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u44 Z3066 44),(R Z6806 u24 24),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z1095,Z4599,(R Z7743 u104 104),Z1095⟩,⟨Z1735,Z5511,Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z5861,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3456,Z6949,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3531,Z7003,(R u65 Z31 65)⟩,⟨Z1137,(R (R Z4646 u39 39) u103 103),(R (R Z7836 u64 64) u128 128),Z1137⟩,⟨Z1811,Z5546,Z1811,Z1811⟩,⟨Z2653,(R Z5998 u104 104),Z2653,Z2653⟩⟩,⟨⟨(R u8 Z260 8),Z3800,Z7177,(R u8 Z260 8)⟩,⟨Z1333,Z5150,Z1333,Z1333⟩,⟨(R Z1974 u104 104),Z5637,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2818,(R (R Z6398 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4291 u84 84),(R (R Z7387 u64 64) u128 128),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1425 12),(R Z5376 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z5730 u39 39) u103 103),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2993,Z6717,Z2993,Z2993⟩⟩,⟨⟨Z908,Z4486,(R Z7641 u24 24),Z908⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z5815,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3175,(R Z6840 u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,Z7059,(R u65 Z66 65)⟩,⟨Z1175,Z4698,Z1175,Z1175⟩,⟨Z1828,Z5572,Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z6052,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,Z3861,Z7239,Z298⟩,⟨Z1355,Z5186,Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z5661,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2863 u24 24),(R Z6472 u24 24),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4358,Z7512,(R u44 (R u12 Z574 12) 44)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R (R Z5392 u39 39) u84 84) u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2319 109),Z5760,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3026,Z6742,Z3026,Z3026⟩⟩,⟨⟨Z980,(R (R Z4522 u39 39) u103 103),(R (R (R Z7677 u24 24) u64 64) u128 128),Z980⟩,⟨(R u93 Z1594 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),(R (R Z5831 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3237,Z6884,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z7096,(R u1 Z104 1)⟩,⟨Z1198,(R Z5079 u84 84),Z1198,Z1198⟩,⟨(R (R Z1865 u104 104) u108 108),Z5598,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2751,Z6132,Z2751,Z2751⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3886,Z7310,(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1388,(R Z5336 u84 84),Z1388,Z1388⟩,⟨Z2187,(R (R Z5686 u39 39) u103 103),Z2187,Z2187⟩,⟨(R u113 Z2927 113),(R Z6538 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z708 80),Z4410,(R (R Z7556 u64 64) u128 128),(R u80 Z708 80)⟩,⟨(R u93 Z1489 93),(R Z5408 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z5778,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3046,(R Z6767 u24 24),Z3046,Z3046⟩⟩,⟨⟨Z1009,Z4563,(R Z7709 u104 104),Z1009⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5493,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z5847,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3341,Z6915,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3739,Z7125,(R u8 Z160 8)⟩,⟨(R u93 Z1287 93),Z5114,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1938,(R (R Z5617 u39 39) u103 103),Z1938,Z1938⟩,⟨Z2778,(R (R Z6231 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z492,Z4182,Z7344,Z492⟩,⟨Z1407,(R Z5354 u84 84),Z1407,Z1407⟩,⟨(R Z2240 u108 108),Z5708,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2973,Z6660,Z2973,Z2973⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4446,Z7585,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1505 29),Z5429,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z5797,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3082,Z6812,Z3082,Z3082⟩⟩,⟨⟨(R Z1116 u24 24),Z4611,(R (R Z7765 u64 64) u128 128),(R Z1116 u24 24)⟩,⟨Z1750,Z5519,Z1750,Z1750⟩,⟨(R u113 Z2605 113),Z5867,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3463,Z6955,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3489,Z6962,(R u65 Z20 65)⟩,⟨Z1122,(R (R Z4625 u39 39) u103 103),(R (R Z7786 u64 64) u128 128),Z1122⟩,⟨Z1760,Z5529,Z1760,Z1760⟩,⟨(R u113 Z2616 113),Z5960,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3761,Z7141,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1309,Z5125,Z1309,Z1309⟩,⟨Z1947,(R (R Z5625 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2783,(R Z6264 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z505,(R Z4258 u84 84),(R (R Z7352 u64 64) u128 128),Z505⟩,⟨Z1412,(R Z5361 u84 84),Z1412,Z1412⟩,⟨(R u44 Z2247 44),Z5713,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2982,Z6680,Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4459,Z7601,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1510 29),Z5436,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),Z5802,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z6821 u24 24) u104 104),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R (R Z7033 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1144,Z4670,(R (R Z7847 u64 64) u128 128),Z1144⟩,⟨(R Z1817 u103 103),Z5554,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2665,Z6016,Z2665,Z2665⟩⟩,⟨⟨Z281,Z3824,Z7204,Z281⟩,⟨Z1343,Z5163,Z1343,Z1343⟩,⟨Z2044,Z5642,Z2044,Z2044⟩,⟨(R Z2834 u103 103),Z6412,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z554,(R Z4310 u84 84),(R Z7489 u24 24),Z554⟩,⟨(R u12 Z1430 12),(R Z5381 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2299 45),Z5741,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2998,(R Z6723 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z931 u84 84),Z4496,(R Z7647 u24 24),(R Z931 u84 84)⟩,⟨(R u29 Z1564 29),Z5462,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R (R Z5820 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3183,Z6852,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R (R Z7067 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1181,Z4714,Z1181,Z1181⟩,⟨(R u44 Z1833 44),Z5578,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2719 113),Z6068,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3875,(R (R Z7256 u64 64) u128 128),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1360,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1360,Z1360⟩,⟨Z2136,Z5670,Z2136,Z2136⟩,⟨Z2870,(R (R (R Z6490 u24 24) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4370,(R (R Z7521 u64 64) u128 128),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1472 29),(R Z5397 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),(R (R Z5765 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3032,Z6750,Z3032,Z3032⟩⟩,⟨⟨(R Z986 u84 84),Z4538,(R Z7689 u104 104),(R Z986 u84 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5481 u39 39) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z5836 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3261 u128 128),Z6891,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R (R Z7106 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1236,Z5092,Z1236,Z1236⟩,⟨(R (R Z1870 u104 104) u108 108),Z5604,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2764,(R (R Z6168 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R (R Z7319 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1393,(R Z5342 u84 84),Z1393,Z1393⟩,⟨(R u44 Z2198 44),Z5694,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2946,(R Z6572 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z722,Z4426,(R Z7567 u24 24),Z722⟩,⟨(R u93 Z1494 93),(R Z5415 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z5785,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3051,Z6773,Z3051,Z3051⟩⟩,⟨⟨(R u29 Z1044 29),Z4585,(R (R Z7726 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5498,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z5853,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3432,Z6921,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R (R (R Z6981 u24 24) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1128,(R (R Z4634 u39 39) u103 103),(R (R Z7796 u64 64) u128 128),Z1128⟩,⟨Z1765,(R (R Z5534 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2639,Z5980,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z221 65),Z3767,(R (R (R Z7151 u64 64) u104 104) u128 128),(R u65 Z221 65)⟩,⟨Z1321,Z5133,Z1321,Z1321⟩,⟨Z1956,(R (R Z5629 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2787,Z6350,Z2787,Z2787⟩⟩,⟨⟨(R Z509 u76 76),(R Z4270 u84 84),(R Z7362 u104 104),(R Z509 u76 76)⟩,⟨(R u12 Z1416 12),(R Z5368 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5718,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2986,(R (R Z6700 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z883,Z4467,(R (R Z7622 u64 64) u128 128),Z883⟩,⟨(R u93 Z1530 93),Z5442,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z5806,Z2435,Z2435⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6827 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,Z7042,(R u1 Z43 1)⟩,⟨Z1148,Z4683,Z1148,Z1148⟩,⟨Z1821,(R (R Z5562 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2675,(R (R Z6028 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z291,Z3830,Z7210,Z291⟩,⟨Z1347,(R (R Z5169 u39 39) u103 103),Z1347,Z1347⟩,⟨(R u8 Z2048 8),Z5646,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2838 u103 103),Z6432,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4322,Z7496,(R (R Z561 u76 76) u79 79)⟩,⟨Z1440,(R Z5385 u84 84),Z1440,Z1440⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5749,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3005,(R (R Z6730 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨Z936,Z4506,(R Z7655 u24 24),Z936⟩,⟨(R u29 Z1568 29),Z5466,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3207 u128 128),(R Z6861 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,Z7085,(R u1 Z91 1)⟩,⟨Z1186,Z4726,Z1186,Z1186⟩,⟨Z1837,Z5587,Z1837,Z1837⟩,⟨Z2736,Z6084,Z2736,Z2736⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3879,(R (R Z7282 u64 64) u128 128),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1370,(R Z5325 u84 84),Z1370,Z1370⟩,⟨Z2156,Z5675,Z2156,Z2156⟩,⟨(R Z2888 u128 128),Z6510,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4389 u39 39) u103 103),Z7529,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),(R Z5401 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z5769,Z2329,Z2329⟩,⟨Z3037,Z6754,Z3037,Z3037⟩⟩,⟨⟨Z993,Z4547,Z7699,Z993⟩,⟨(R u80 Z1640 80),(R (R Z5485 u39 39) u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2551 113),Z5840,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3325,Z6896,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R (R Z7110 u24 24) u104 104),(R u65 Z129 65)⟩,⟨(R Z1251 u72 72),Z5100,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z1906 109),(R (R Z5609 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,Z6180,Z2771,Z2771⟩⟩,⟨⟨Z455,Z4155,Z7326,Z455⟩,⟨Z1400,(R Z5347 u84 84),Z1400,Z1400⟩,⟨Z2229,Z5698,Z2229,Z2229⟩,⟨Z2959,(R Z6608 u104 104),Z2959,Z2959⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4434,(R Z7573 u24 24),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1498 93),Z5421,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),(R (R Z5790 u39 39) u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u44 Z3060 44),(R Z6794 u24 24),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4592 u39 39) u103 103),Z7739,(R u93 Z1082 93)⟩,⟨Z1730,Z5502,Z1730,Z1730⟩,⟨(R u49 Z2588 49),Z5858,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3452,Z6946,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,(R (R Z6991 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1134,(R (R Z4639 u39 39) u103 103),(R (R (R Z7814 u64 64) u104 104) u128 128),Z1134⟩,⟨Z1799,(R (R Z5543 u39 39) u103 103),Z1799,Z1799⟩,⟨Z2649,Z5988,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R (R Z7171 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1328,Z5141,Z1328,Z1328⟩,⟨(R Z1971 u104 104),Z5633,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2810 u39 39),Z6360,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4286 u84 84),(R Z7371 u104 104),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1422,(R Z5373 u84 84),Z1422,Z1422⟩,⟨(R u44 (R u12 Z2257 12) 44),(R (R Z5726 u39 39) u103 103),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2990,Z6713,Z2990,Z2990⟩⟩,⟨⟨Z898,Z4479,(R (R Z7635 u24 24) u104 104),Z898⟩,⟨(R u93 Z1534 93),Z5449,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),Z5810,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6836,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,Z7055,(R u65 Z63 65)⟩,⟨(R Z1171 u24 24),Z4691,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1825,Z5566,Z1825,Z1825⟩,⟨(R Z2679 u84 84),Z6035,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z295 u72 72),Z3854,(R Z7227 u24 24),(R Z295 u72 72)⟩,⟨Z1352,Z5182,Z1352,Z1352⟩,⟨Z2083,(R (R Z5655 u39 39) u103 103),Z2083,Z2083⟩,⟨Z2843,(R Z6456 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z568 12),Z4342,(R Z7507 u24 24),(R u12 Z568 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5389 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2316 109),Z5755,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3016,(R Z6736 u24 24),Z3016,Z3016⟩⟩,⟨⟨Z960,Z4518,(R (R Z7663 u24 24) u104 104),Z960⟩,⟨(R u93 Z1583 93),Z5470,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,(R (R Z5828 u39 39) u103 103),Z2522,Z2522⟩,⟨(R Z3233 u64 64),(R (R Z6880 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,Z7092,(R u1 Z101 1)⟩,⟨Z1195,(R Z5074 u84 84),Z1195,Z1195⟩,⟨Z1848,Z5593,Z1848,Z1848⟩,⟨Z2748,Z6120,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z360 8),Z3883,Z7307,(R u8 Z360 8)⟩,⟨Z1381,(R Z5333 u84 84),Z1381,Z1381⟩,⟨(R Z2184 u108 108),(R (R Z5683 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z2892 u104 104) u128 128),Z6528,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4399,Z7537,(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),(R Z5405 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z5775,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3043,(R (R Z6763 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z1003,(R (R Z4557 u39 39) u103 103),(R (R Z7704 u64 64) u128 128),Z1003⟩,⟨(R Z1654 u128 128),Z5489,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2555 113),Z5844,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3335,(R Z6905 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3733,(R (R (R Z7117 u24 24) u64 64) u128 128),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u29 Z1255 29),Z5109,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1927,Z5613,Z1927,Z1927⟩,⟨Z2775,Z6192,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z475 12),Z4163,(R (R Z7335 u24 24) u104 104),(R u12 Z475 12)⟩,⟨Z1404,(R Z5351 u84 84),Z1404,Z1404⟩,⟨(R Z2237 u108 108),Z5705,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2969,(R Z6624 u104 104),Z2969,Z2969⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4439 u39 39) u103 103),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1502 29),Z5425,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),(R (R Z5794 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3067,Z6807,Z3067,Z3067⟩⟩,⟨⟨Z1101,Z4604,(R (R (R Z7747 u64 64) u104 104) u128 128),Z1101⟩,⟨Z1736,(R (R Z5513 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z5863,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3458,Z6950,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3533,(R Z7014 u104 104),(R u65 Z32 65)⟩,⟨Z1139,(R (R Z4647 u39 39) u103 103),(R (R Z7839 u64 64) u128 128),Z1139⟩,⟨(R Z1812 u103 103),Z5547,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2654,(R Z6000 u104 104),Z2654,Z2654⟩⟩,⟨⟨(R u8 Z261 8),Z3813,(R Z7180 u104 104),(R u8 Z261 8)⟩,⟨Z1335,Z5153,Z1335,Z1335⟩,⟨Z1975,Z5638,Z1975,Z1975⟩,⟨Z2820,(R (R Z6400 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z522 12),(R Z4296 u84 84),(R (R Z7391 u64 64) u128 128),(R u12 Z522 12)⟩,⟨Z1426,(R Z5377 u84 84),Z1426,Z1426⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z5731 u39 39) u103 103),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2994,Z6718,Z2994,Z2994⟩⟩,⟨⟨Z926,Z4487,(R (R (R Z7642 u24 24) u64 64) u128 128),Z926⟩,⟨(R u29 Z1554 29),Z5455,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z5816,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3179 u64 64),Z6842,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R Z7060 u104 104),(R u65 Z67 65)⟩,⟨Z1177,Z4702,Z1177,Z1177⟩,⟨(R u44 Z1829 44),Z5574,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2693 49),(R Z6056 u24 24),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3866,(R Z7240 u104 104),(R Z299 u72 72)⟩,⟨Z1356,Z5190,Z1356,Z1356⟩,⟨(R u109 Z2116 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6476 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4359,Z7513,(R u44 (R u12 Z575 12) 44)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R (R Z5393 u39 39) u84 84) u103 103),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2320 109),(R (R Z5761 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3028,Z6744,Z3028,Z3028⟩⟩,⟨⟨Z981,(R (R Z4523 u39 39) u103 103),(R (R (R Z7681 u24 24) u64 64) u128 128),Z981⟩,⟨Z1606,Z5475,Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R (R Z5832 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3254,Z6885,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,Z7098,(R u65 Z115 65)⟩,⟨Z1199,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1199,Z1199⟩,⟨(R (R Z1866 u104 104) u108 108),Z5599,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2754,(R Z6138 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4126 u84 84),Z7311,(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1389,(R Z5337 u84 84),Z1389,Z1389⟩,⟨(R Z2188 u108 108),Z5688,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2928 113),Z6552,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z709 80),Z4411,Z7558,(R u80 Z709 80)⟩,⟨(R u93 Z1490 93),(R Z5409 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z5780,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3047,Z6768,Z3047,Z3047⟩⟩,⟨⟨(R Z1011 u24 24),Z4567,(R Z7710 u104 104),(R Z1011 u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5494,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2574,Z5848,Z2574,Z2574⟩,⟨Z3392,(R (R Z6916 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3741,(R (R Z7127 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1292 93),Z5117,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1940,Z5618,Z1940,Z1940⟩,⟨Z2779,(R (R Z6232 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z495,Z4183,(R Z7345 u104 104),Z495⟩,⟨Z1408,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1408,Z1408⟩,⟨Z2241,(R (R Z5709 u39 39) u103 103),Z2241,Z2241⟩,⟨Z2975,Z6664,Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4450,(R (R Z7587 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),Z5430,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5798,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3087,(R (R Z6817 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R Z1117 u24 24),Z4615,(R (R Z7767 u64 64) u128 128),(R Z1117 u24 24)⟩,⟨Z1751,Z5523,Z1751,Z1751⟩,⟨(R u113 Z2612 113),Z5868,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3464,Z6956,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R Z6971 u24 24),(R u65 Z21 65)⟩,⟨Z1124,(R (R Z4626 u39 39) u103 103),(R (R Z7790 u64 64) u128 128),Z1124⟩,⟨Z1761,Z5530,Z1761,Z1761⟩,⟨(R u113 Z2617 113),Z5974,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3762,(R Z7146 u104 104),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1315,Z5129,Z1315,Z1315⟩,⟨Z1948,(R (R Z5626 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2784,Z6276,Z2784,Z2784⟩⟩,⟨⟨(R Z506 u76 76),(R Z4262 u84 84),Z7353,(R Z506 u76 76)⟩,⟨Z1413,(R Z5362 u84 84),Z1413,Z1413⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5715,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2983,(R (R Z6686 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4462,(R (R Z7604 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),Z5437,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),Z5803,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3102 u108 108),(R Z6823 u24 24),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,Z7037,(R u1 Z40 1)⟩,⟨Z1145,Z4671,(R (R Z7848 u64 64) u128 128),Z1145⟩,⟨Z1818,(R (R Z5559 u39 39) u103 103),Z1818,Z1818⟩,⟨Z2666,Z6020,Z2666,Z2666⟩⟩,⟨⟨Z282,Z3826,Z7205,Z282⟩,⟨Z1344,(R (R Z5165 u39 39) u103 103),Z1344,Z1344⟩,⟨(R u8 Z2045 8),Z5643,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2835,(R Z6420 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z558,Z4314,Z7490,Z558⟩,⟨Z1431,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1431,Z1431⟩,⟨(R u45 Z2300 45),Z5743,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,Z6725,Z2999,Z2999⟩⟩,⟨⟨(R Z932 u84 84),Z4498,(R (R (R Z7651 u24 24) u64 64) u128 128),(R Z932 u84 84)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5463,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2514 113),(R (R Z5821 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3202,Z6854,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z7082,Z87⟩,⟨Z1182,Z4719,Z1182,Z1182⟩,⟨Z1834,Z5579,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R Z6070 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3876,(R (R Z7264 u64 64) u128 128),(R (R Z347 u72 72) u79 79)⟩,⟨Z1362,(R Z5321 u84 84),Z1362,Z1362⟩,⟨(R u44 Z2150 44),Z5671,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2873,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4374,Z7525,(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1473 29),(R Z5398 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R (R Z5766 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3033,Z6751,Z3033,Z3033⟩⟩,⟨⟨Z988,Z4542,Z7692,Z988⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5482 u39 39) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3263,Z6892,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R Z7107 u24 24),(R u65 Z126 65)⟩,⟨Z1242,(R (R Z5094 u39 39) u103 103),Z1242,Z1242⟩,⟨Z1871,Z5605,Z1871,Z1871⟩,⟨Z2768,Z6170,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z440 65),Z4143,(R Z7320 u24 24),(R u65 Z440 65)⟩,⟨Z1394,(R Z5343 u84 84),Z1394,Z1394⟩,⟨(R u44 Z2199 44),Z5695,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2947,Z6584,Z2947,Z2947⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4427,(R Z7568 u24 24),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1495 93),(R Z5417 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z5787,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3052,Z6777,Z3052,Z3052⟩⟩,⟨⟨(R u93 Z1070 93),Z4587,(R (R Z7729 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1712,Z5499,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z5854,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3433,(R Z6924 u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,Z6982,(R u65 Z25 65)⟩,⟨Z1131,(R (R Z4635 u39 39) u103 103),(R Z7806 u104 104),Z1131⟩,⟨(R Z1788 u39 39),Z5538,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2646,(R Z5982 u24 24),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z226 65),Z3769,(R (R Z7162 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1322,Z5136,Z1322,Z1322⟩,⟨Z1957,(R (R Z5630 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2789,(R Z6354 u24 24),Z2789,Z2789⟩⟩,⟨⟨Z510,(R Z4277 u84 84),Z7366,Z510⟩,⟨Z1418,(R Z5369 u84 84),Z1418,Z1418⟩,⟨(R u44 Z2253 44),Z5720,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2987,Z6704,Z2987,Z2987⟩⟩,⟨⟨Z894,Z4470,(R (R Z7626 u64 64) u128 128),Z894⟩,⟨(R u93 Z1531 93),Z5443,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5807,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7045 u104 104),(R u1 Z44 1)⟩,⟨Z1167,Z4686,Z1167,Z1167⟩,⟨Z1822,(R (R Z5563 u39 39) u103 103),Z1822,Z1822⟩,⟨(R Z2676 u84 84),Z6030,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z292,Z3843,(R (R Z7214 u64 64) u128 128),Z292⟩,⟨Z1348,(R (R Z5170 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u8 Z2049 8),Z5647,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2839 u103 103),(R (R Z6446 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4326,(R (R Z7500 u64 64) u128 128),(R Z562 u76 76)⟩,⟨Z1443,(R Z5386 u84 84),Z1443,Z1443⟩,⟨(R u109 Z2313 109),Z5752,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3006,Z6732,Z3006,Z3006⟩⟩,⟨⟨Z941,Z4507,(R (R (R Z7659 u24 24) u64 64) u128 128),Z941⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5467,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2518 113),(R (R Z5825 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3208 u128 128),(R (R (R Z6862 u64 64) u104 104) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z7086,(R u1 Z92 1)⟩,⟨Z1190,Z4727,Z1190,Z1190⟩,⟨(R u44 Z1838 44),Z5588,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2742,Z6092,Z2742,Z2742⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3880,(R (R Z7286 u64 64) u128 128),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1374,(R Z5328 u84 84),Z1374,Z1374⟩,⟨Z2172,(R (R Z5680 u39 39) u103 103),Z2172,Z2172⟩,⟨(R Z2889 u104 104),Z6516,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z671,(R (R Z4390 u39 39) u103 103),(R (R Z7530 u64 64) u128 128),Z671⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5402 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2330 45),Z5770,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3038,(R Z6756 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z997,Z4550,Z7701,Z997⟩,⟨(R u80 Z1644 80),(R (R Z5486 u39 39) u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2552 113),Z5841,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3326,(R (R Z6900 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R Z7112 u24 24),(R u65 Z130 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5102,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z1917 109),Z5610,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2772,Z6184,Z2772,Z2772⟩⟩,⟨⟨Z459,(R (R Z4158 u39 39) u103 103),Z7328,Z459⟩,⟨Z1401,(R Z5348 u84 84),Z1401,Z1401⟩,⟨Z2232,Z5699,Z2232,Z2232⟩,⟨Z2962,(R Z6612 u104 104),Z2962,Z2962⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4435,(R Z7574 u24 24),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1499 93),Z5422,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),(R (R Z5791 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3061,Z6795,Z3061,Z3061⟩⟩,⟨⟨(R u93 Z1083 93),Z4594,(R (R Z7740 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1733,Z5507,Z1733,Z1733⟩,⟨(R u49 Z2589 49),Z5859,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3454,(R Z6947 u24 24),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3528,(R (R Z7000 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1135,(R (R Z4642 u39 39) u103 103),(R (R (R Z7816 u64 64) u104 104) u128 128),Z1135⟩,⟨Z1800,Z5544,Z1800,Z1800⟩,⟨Z2651,Z5992,Z2651,Z2651⟩⟩,⟨⟨Z244,Z3794,Z7174,Z244⟩,⟨Z1329,Z5148,Z1329,Z1329⟩,⟨(R Z1972 u104 104),Z5634,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2815,Z6378,Z2815,Z2815⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4287 u84 84),(R Z7375 u104 104),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u12 Z1423 12),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R (R Z5728 u39 39) u103 103),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2991,Z6714,Z2991,Z2991⟩⟩,⟨⟨Z906,(R (R Z4482 u39 39) u103 103),(R Z7637 u24 24),Z906⟩,⟨(R u93 Z1535 93),Z5451,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z5813,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6838 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R Z7056 u24 24),(R u65 Z64 65)⟩,⟨(R Z1172 u24 24),Z4694,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z1826 44),Z5567,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2680 u84 84),Z6046,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z296 u72 72),Z3855,(R (R Z7230 u24 24) u104 104),(R Z296 u72 72)⟩,⟨Z1353,Z5184,Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z5659,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,(R Z6460 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4350,(R Z7509 u24 24),(R u44 (R u12 Z569 12) 44)⟩,⟨(R Z1462 u76 76),(R (R (R Z5390 u39 39) u84 84) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2317 109),Z5757,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,Z6737,Z3018,Z3018⟩⟩,⟨⟨Z962,Z4519,(R (R Z7664 u24 24) u104 104),Z962⟩,⟨(R u93 Z1590 93),Z5471,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R (R Z5829 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3234 u64 64),(R (R Z6882 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3647,(R (R Z7094 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1196,(R Z5075 u84 84),Z1196,Z1196⟩,⟨Z1854,Z5595,Z1854,Z1854⟩,⟨Z2749,(R Z6124 u24 24),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z366 8),Z3884,(R Z7308 u24 24),(R u8 Z366 8)⟩,⟨Z1383,(R Z5334 u84 84),Z1383,Z1383⟩,⟨(R Z2185 u108 108),(R (R Z5684 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2895 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4402,(R (R Z7538 u64 64) u128 128),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),(R Z5406 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z5776,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3044,Z6765,Z3044,Z3044⟩⟩,⟨⟨Z1004,(R (R Z4559 u39 39) u103 103),(R Z7706 u104 104),Z1004⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5490,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),Z5845,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3337,Z6906,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3735,(R Z7120 u104 104),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u93 Z1281 93),Z5110,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1936,Z5615,Z1936,Z1936⟩,⟨Z2776,(R Z6204 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z478,Z4167,(R Z7341 u24 24),Z478⟩,⟨Z1405,(R Z5352 u84 84),Z1405,Z1405⟩,⟨(R Z2238 u108 108),Z5706,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2970,(R (R (R Z6628 u64 64) u104 104) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4442,Z7579,(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1503 29),Z5426,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R (R Z5795 u39 39) u103 103),Z2382,Z2382⟩,⟨(R u44 Z3072 44),Z6809,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z1105,Z4607,(R (R Z7758 u64 64) u128 128),Z1105⟩,⟨Z1737,Z5515,Z1737,Z1737⟩,⟨(R u113 Z2603 113),Z5864,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3460,Z6953,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3536,(R (R (R Z7015 u64 64) u104 104) u128 128),(R u65 Z34 65)⟩,⟨Z1140,Z4651,(R (R Z7841 u64 64) u128 128),Z1140⟩,⟨(R Z1813 u103 103),Z5549,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2659,Z6006,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z262 8),Z3820,Z7182,(R u8 Z262 8)⟩,⟨Z1336,(R (R Z5157 u39 39) u103 103),Z1336,Z1336⟩,⟨(R Z1976 u104 104),Z5639,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2822,(R Z6402 u24 24),Z2822,Z2822⟩⟩,⟨⟨(R u15 Z525 15),(R Z4298 u84 84),(R (R Z7394 u64 64) u128 128),(R u15 Z525 15)⟩,⟨(R u12 Z1427 12),(R Z5378 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5734,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2995,(R Z6719 u24 24),Z2995,Z2995⟩⟩,⟨⟨Z927,Z4490,(R Z7643 u24 24),Z927⟩,⟨(R u29 Z1555 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3180 u64 64),(R (R Z6847 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,Z7062,(R u65 Z68 65)⟩,⟨Z1178,Z4706,Z1178,Z1178⟩,⟨Z1830,Z5575,Z1830,Z1830⟩,⟨(R u113 Z2708 113),Z6060,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z3868,Z7245,Z300⟩,⟨Z1357,(R Z5313 u84 84),Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z5666,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6480 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z579 12),Z4362,Z7516,(R u12 Z579 12)⟩,⟨(R u29 Z1468 29),(R (R (R Z5394 u39 39) u84 84) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),(R (R Z5762 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3029,Z6746,Z3029,Z3029⟩⟩,⟨⟨(R Z983 u84 84),Z4527,(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z983 u84 84)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5476,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2527 49),(R (R Z5833 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3258 u128 128),Z6887,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R Z7099 u104 104),(R u65 Z116 65)⟩,⟨Z1200,(R Z5081 u84 84),Z1200,Z1200⟩,⟨(R Z1867 u104 104),(R (R Z5600 u39 39) u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2755,Z6152,Z2755,Z2755⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4130,Z7314,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1390,(R Z5338 u84 84),Z1390,Z1390⟩,⟨Z2189,Z5689,Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z6556,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z710 80),Z4414,(R (R Z7560 u64 64) u128 128),(R u80 Z710 80)⟩,⟨(R u93 Z1491 93),(R Z5410 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z5781,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3048,Z6769,Z3048,Z3048⟩⟩,⟨⟨(R Z1014 u24 24),Z4575,(R (R (R Z7711 u64 64) u104 104) u128 128),(R Z1014 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5495,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z5849,Z2575,Z2575⟩,⟨Z3393,Z6918,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3756,(R Z7129 u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1293 93),(R (R Z5119 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1943,Z5619,Z1943,Z1943⟩,⟨Z2780,(R Z6248 u24 24),Z2780,Z2780⟩⟩,⟨⟨Z502,Z4186,Z7347,Z502⟩,⟨Z1409,(R Z5357 u84 84),Z1409,Z1409⟩,⟨(R u44 Z2244 44),Z5710,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2976,Z6668,Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4454,(R (R Z7596 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),Z5432,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z5799,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3093,(R Z6818 u24 24),Z3093,Z3093⟩⟩,⟨⟨(R Z1118 u24 24),Z4618,(R Z7770 u104 104),(R Z1118 u24 24)⟩,⟨Z1752,(R (R Z5524 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u113 Z2613 113),Z5954,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3465,Z6957,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38110 ok38110)
