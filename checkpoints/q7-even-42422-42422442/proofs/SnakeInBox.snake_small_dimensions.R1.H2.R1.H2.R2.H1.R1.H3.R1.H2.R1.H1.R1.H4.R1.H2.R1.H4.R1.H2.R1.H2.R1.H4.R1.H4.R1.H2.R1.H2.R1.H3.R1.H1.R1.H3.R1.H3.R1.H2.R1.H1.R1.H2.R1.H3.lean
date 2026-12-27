import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s17309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543363628) (lf 57349) (lf 57349)) (node (lf 9002857885867424759972) (lf 936826797213990924) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 761939) (lf 3473693)) (node (node (lf 95118293049477) (lf 117661166649416) (lf 95118293049477) (lf 95118293049477)) (node (lf 16980091037) (lf 1071971072872398904) (lf 16980091037) (lf 16980091037)) (lf 942181) (lf 3375457)) (node (node (lf 963870386419851398) (lf 1130493676355878932) (lf 963870386419851398) (lf 963870386419851398)) (lf 57730333745161) (lf 1621357445551784008) (lf 10940039198)) (node (node (lf 15503581351) (lf 138002669551686) (lf 15503581351) (lf 15503581351)) (lf 48933972254741) (lf 139104664576213) (lf 14228414548))) (node (node (node (lf 872488965) (lf 7896107279136445759534) (lf 872488965) (lf 872488965)) (node (lf 101717107859607) (lf 936849887092736014) (lf 101717107859607) (lf 101717107859607)) (lf 6510321749) (lf 3260711)) (node (node (lf 96217938911371) (lf 15033172046) (lf 96217938911371) (lf 96217938911371)) (node (lf 1441187619047702584) (lf 1044949476047650886) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 8929278100447367282850) (lf 3244397)) (node (node (lf 221203) (lf 1130522263792844822) (lf 221203) (lf 221203)) (lf 5302231115) (lf 62129722466349) (lf 95668451000366)) (node (node (lf 1417261) (lf 1130533263338471512) (lf 1417261) (lf 1417261)) (lf 134704470204565) (lf 7986667575) (lf 94568469331996))) (node (node (node (lf 1006706695) (lf 1080962874132135988) (lf 1006706695) (lf 1006706695)) (node (lf 12416639157) (lf 936838892513165334) (lf 12416639157) (lf 12416639157)) (lf 14832803997) (lf 3473729)) (node (node (lf 1220629) (lf 137998641561608) (lf 1220629) (lf 1220629)) (node (lf 97926681115941660810297348) (lf 9076870070726705397868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676933) (lf 3375485)) (node (node (lf 10551960982613777399822) (lf 1130538757407031332) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 130306960629957) (lf 7584211023) (lf 12214362166)) (node (node (lf 11745419407) (lf 114358738862088) (lf 11745419407) (lf 11745419407)) (lf 122610110881991) (lf 16980549869) (lf 131951865233436))) (node (node (node (lf 598025) (lf 954863182198456374) (lf 598025) (lf 598025)) (node (lf 2056347) (lf 1098992669294493732) (lf 2056347) (lf 2056347)) (lf 14967038111) (lf 3457357)) (node (node (lf 1237015) (lf 138005084798984) (lf 1237015) (lf 1237015)) (lf 118210990497927) (lf 16040927463) (lf 85766403784732)) (node (node (lf 1466531) (lf 1130533261190987832) (lf 1466531) (lf 1466531)) (lf 132506252353737) (lf 16175194321) (lf 13423370312)) (node (node (lf 1482805) (lf 972885277557686280) (lf 1482805) (lf 1482805)) (lf 6510288983) (lf 3350935) (lf 116558836432926)))) (node (node (node (node (lf 1106053) (lf 131952938975276) (lf 1106053) (lf 1106053)) (node (lf 9002857885867424645268) (lf 936838891842076684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12765570287955020955674) (lf 3408159)) (node (node (lf 918820095354028164) (lf 9298239987019668127816) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362592287) (lf 936857587298123844) (lf 4362592287) (lf 4362592287)) (lf 1892581) (lf 3490145)) (node (node (lf 5972877333) (lf 1130522263658627092) (lf 5972877333) (lf 5972877333)) (lf 119311039013063) (lf 16175145189) (lf 1134993975838007326)) (node (node (lf 1368229) (lf 1130534361642156102) (lf 1368229) (lf 1368229)) (lf 102762974726248130400632900) (lf 139104664330421) (lf 14362632278))) (node (node (node (lf 2483134469) (lf 112161863598126) (lf 2483134469) (lf 2483134469)) (node (lf 135801968320663) (lf 1062963870799069198) (lf 135801968320663) (lf 135801968320663)) (lf 6241820749) (lf 3457325)) (node (node (lf 95667109314694) (lf 123159530176596) (lf 95667109314694) (lf 95667109314694)) (node (lf 175926223011896) (lf 1107999870830952518) (lf 175926223011896) (lf 175926223011896)) (lf 7047258181) (lf 3482023)) (node (node (lf 1269907) (lf 1130537656955863062) (lf 1269907) (lf 1269907)) (lf 1679437) (lf 132507057873101) (lf 13087653934)) (node (node (lf 11068316684945203691532) (lf 1130533264412213352) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 9002984002601856041108) (lf 135805928259798) (lf 95667980976156))) (node (node (node (lf 2617368583) (lf 112162266251316) (lf 2617368583) (lf 2617368583)) (node (lf 499739) (lf 936856484699471894) (lf 499739) (lf 499739)) (lf 6510338135) (lf 3178821)) (node (node (lf 5704687637) (lf 138001057775624) (lf 5704687637) (lf 5704687637)) (lf 117111747289221) (lf 15369543845) (lf 3473789)) (node (node (lf 8191210140077751713934) (lf 138002669289510) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8117504253868195217548) (lf 7449960495) (lf 10939383872)) (node (node (lf 8781505959233624260750) (lf 747680004065902600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 135804116164807) (lf 210014103650366) (lf 9297933719155262193694))) (node (node (node (lf 13624254603) (lf 138550679928886) (lf 13624254603) (lf 13624254603)) (node (lf 4362575901) (lf 936856485773213734) (lf 4362575901) (lf 4362575901)) (lf 1585320401457348696) (lf 3375445)) (node (node (lf 5838921751) (lf 1130512367516958732) (lf 5838921751) (lf 5838921751)) (lf 8486466154191170060422) (lf 16040911047) (lf 1080949679992627228)) (node (node (lf 12148121765) (lf 891820483057057819) (lf 12148121765) (lf 12148121765)) (lf 131956429430984) (lf 16175145169) (lf 963882476215304259)) (node (node (lf 64324987297813) (lf 972886377069330440) (lf 64324987297813) (lf 64324987297813)) (lf 6510288969) (lf 3514795) (lf 783720897457799212)))) (node (node (node (node (lf 1138823) (lf 98967723868206) (lf 1138823) (lf 1138823)) (node (lf 65424767508519) (lf 1044949472155336716) (lf 65424767508519) (lf 65424767508519)) (lf 2056413) (lf 3178789)) (node (node (lf 1171471) (lf 116561923440716) (lf 1171471) (lf 1171471)) (node (lf 516151) (lf 1044949475913433156) (lf 516151) (lf 516151)) (lf 1876131) (lf 3228003)) (node (node (lf 3825377289) (lf 1130537656821645332) (lf 3825377289) (lf 3825377289)) (lf 128107668906181) (lf 7449976939) (lf 94562496806956)) (node (node (lf 1908901) (lf 138003206504536) (lf 1908901) (lf 1908901)) (lf 102762974726248130400518164) (lf 1103514964915290292) (lf 15033172035))) (node (node (node (lf 4630814725) (lf 9298113871936450363438) (lf 4630814725) (lf 4630814725)) (node (lf 9076626847213796245654) (lf 936831195797438484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241755165) (lf 3391797)) (node (node (lf 18253725708) (lf 131955757547606) (lf 18253725708) (lf 18253725708)) (node (lf 680003) (lf 1062968273274765400) (lf 680003) (lf 680003)) (lf 7852564549) (lf 3162487)) (node (node (lf 10478164980977407000588) (lf 891802896575283236) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12249124504285601153036) (lf 139104396091565) (lf 98961281540148)) (node (node (lf 15906218149) (lf 1130534364192292972) (lf 15906218149) (lf 15906218149)) (lf 65426915254343) (lf 135805122822326) (lf 109961632350236))) (node (node (node (lf 4765048839) (lf 8855401024664405458996) (lf 4765048839) (lf 4765048839)) (node (lf 1564861) (lf 936839992964333604) (lf 1564861) (lf 1564861)) (lf 6376054863) (lf 3162439)) (node (node (lf 117110136283283) (lf 138001997414408) (lf 117110136283283) (lf 117110136283283)) (lf 8412670170696942895236) (lf 7047274567) (lf 3383707)) (node (node (lf 1835166) (lf 1130534359494672422) (lf 1835166) (lf 1835166)) (lf 61028197556295) (lf 1080995317913796782) (lf 123156241842240)) (node (node (lf 1974445) (lf 114360215437320) (lf 1974445) (lf 1974445)) (lf 122609976533143) (lf 2064608) (lf 100066161770526))) (node (node (node (lf 1155085) (lf 116553870327872) (lf 1155085) (lf 1155085)) (node (lf 4094009373) (lf 1071971071664439334) (lf 4094009373) (lf 4094009373)) (lf 1843423) (lf 3424599)) (node (node (lf 100615985488007) (lf 1130537656284774412) (lf 100615985488007) (lf 100615985488007)) (lf 57729259987013) (lf 15503777959) (lf 1134992876326379548)) (node (node (lf 99517413499013) (lf 138002669535300) (lf 99517413499013) (lf 99517413499013)) (lf 7718232147) (lf 1990771) (lf 117653516173379)) (node (node (lf 99517816152213) (lf 129756331606024) (lf 99517816152213) (lf 99517816152213)) (lf 123709622509769) (lf 3457297) (lf 8855247897879028072492)))) (node (node (node (node (lf 1335435) (lf 95662746632238) (lf 1335435) (lf 1335435)) (node (lf 93696104730989123407855638) (lf 9076861010750892507148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056403) (lf 3309861)) (node (node (lf 3154370575) (lf 1080980466318344270) (lf 3154370575) (lf 3154370575)) (node (lf 12819292335) (lf 1107999870696734788) (lf 12819292335) (lf 12819292335)) (lf 1892515) (lf 3211625)) (node (node (lf 1261056277933637652) (lf 1130504671606538262) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 1044949476249747652) (lf 1941613) (lf 11543273516)) (node (node (lf 3154485291) (lf 138004682899566) (lf 3154485291) (lf 3154485291)) (lf 119311307415701) (lf 7986896983) (lf 16107044931))) (node (node (node (lf 11074183301) (lf 138550143057966) (lf 11074183301) (lf 11074183301)) (node (lf 35737953558581) (lf 972891878654148628) (lf 35737953558581) (lf 35737953558581)) (lf 16980386013) (lf 3350935)) (node (node (lf 10134659219) (lf 16844546056) (lf 10134659219) (lf 10134659219)) (node (lf 1728707) (lf 1108015264664830060) (lf 1728707) (lf 1728707)) (lf 16443580645) (lf 3342711)) (node (node (lf 14832345237) (lf 1130522264732368932) (lf 14832345237) (lf 14832345237)) (lf 130305886871693) (lf 9298240007368016167084) (lf 12080930868)) (node (node (lf 61026049777679) (lf 1130538762238869612) (lf 61026049777679) (lf 61026049777679)) (lf 65426780905495) (lf 2056427) (lf 963856087936253980))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (node (lf 1564851) (lf 972891879727890468) (lf 1564851) (lf 1564851)) (lf 6375989279) (lf 3424585)) (node (node (lf 954848892909928580) (lf 138003205521416) (lf 954848892909928580) (lf 954848892909928580)) (lf 98531217821735768226848834) (lf 7449927719) (lf 3539327)) (node (node (lf 319523) (lf 1130512370469748792) (lf 319523) (lf 319523)) (lf 12322848423038629232654) (lf 1974385) (lf 1597504)) (node (node (lf 12282405043) (lf 1062940778772611080) (lf 12282405043) (lf 12282405043)) (lf 9076798002144061571222) (lf 3162371) (lf 7896125284738862252062))) (node (node (node (lf 5167751181) (lf 14362001472) (lf 5167751181) (lf 5167751181)) (node (lf 12685058205) (lf 936856486981173304) (lf 12685058205) (lf 12685058205)) (lf 15101272273) (lf 3391835)) (node (node (lf 819742003734659206) (lf 138002669092878) (lf 819742003734659206) (lf 819742003734659206)) (lf 57729259986953) (lf 1621357445551800420) (lf 86866653634590)) (node (node (lf 10847144907794593103878) (lf 1130533261996294212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14430134419) (lf 16577880275) (lf 639043)) (node (node (lf 134702591025301) (lf 1044953867785797640) (lf 134702591025301) (lf 134702591025301)) (lf 119311374647496) (lf 3424537) (lf 11543248940))))) (node (node (node (node (node (lf 548869) (lf 116559775957036) (lf 548869) (lf 548869)) (node (lf 9002857885867424759956) (lf 5534689831825006821388) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 761931) (lf 3490077)) (node (node (lf 112710479093893) (lf 9298122893429356281928) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564735) (lf 1098992670636671032) (lf 1564735) (lf 1564735)) (lf 843843) (lf 3408225)) (node (node (lf 7896026205551422750854) (lf 1130494775867523092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12101460469257547055112) (lf 132506789404873) (lf 10603749406)) (node (node (lf 12282290311) (lf 1130522267014070342) (lf 12282290311) (lf 12282290311)) (lf 64327403610133) (lf 139104664576181) (lf 14227767363))) (node (node (node (lf 1409359877) (lf 109962840309806) (lf 1409359877) (lf 1409359877)) (node (lf 135802102669463) (lf 936856484162600974) (lf 135802102669463) (lf 135802102669463)) (lf 6510321741) (lf 3309863)) (node (node (lf 96217938911367) (lf 16107044942) (lf 96217938911367) (lf 96217938911367)) (node (lf 1441187619047702584) (lf 1062963874557165638) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1876069) (lf 3285391)) (node (node (lf 221195) (lf 1130531059885998102) (lf 221195) (lf 221195)) (lf 15772262603) (lf 68726792233005) (lf 1008901984982138926)) (node (node (lf 24741897609229) (lf 1130534362850115672) (lf 24741897609229) (lf 24741897609229)) (lf 9003002018649834406084) (lf 13798700558169410289718) (lf 7527055294175667142684))) (node (node (node (lf 1543577607) (lf 12080119860) (lf 1543577607) (lf 1543577607)) (node (lf 12416630964) (lf 7305658333195195957270) (lf 12416630964) (lf 12416630964)) (lf 16980353229) (lf 3506497)) (node (node (lf 5704425491) (lf 137998775795720) (lf 5704425491) (lf 5704425491)) (lf 117111747322053) (lf 15906676901) (lf 3391869)) (node (node (lf 10671546511) (lf 1130504672680280102) (lf 10671546511) (lf 10671546511)) (lf 121509793800333) (lf 7584210991) (lf 13087719478)) (node (node (lf 16040452263) (lf 114359141564424) (lf 16040452263) (lf 16040452263)) (lf 135804250415303) (lf 9335178535360133824700) (lf 138548935098396))) (node (node (node (lf 1138699) (lf 1080963973643878454) (lf 1138699) (lf 1138699)) (node (lf 9224227824150015983770) (lf 1107999868549251108) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1843297) (lf 3359055)) (node (node (lf 5838659603) (lf 138005219033096) (lf 5838659603) (lf 5838659603)) (lf 1035945575462789314) (lf 16577798375) (lf 85767142006812)) (node (node (lf 1351717) (lf 1130534360702631992) (lf 1351717) (lf 1351717)) (lf 123159329734856) (lf 16175177961) (lf 1135017065582231619)) (node (node (lf 31339638464533) (lf 1044942872669356040) (lf 31339638464533) (lf 31339638464533)) (lf 5973401673) (lf 3416479) (lf 117658348077086)))) (node (node (node (node (lf 1138821) (lf 138550008840236) (lf 1138821) (lf 1138821)) (node (lf 1499191) (lf 936849886958518284) (lf 1499191) (lf 1499191)) (lf 1827037) (lf 3440927)) (node (node (lf 918828891447050372) (lf 138551887888456) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 532543) (lf 7969885260326791331908) (lf 532543) (lf 532543)) (lf 1925349) (lf 3514795)) (node (node (lf 3825393673) (lf 1130531059751780372) (lf 3825393673) (lf 3825393673)) (lf 128107132035271) (lf 15638241481) (lf 783720896249823267)) (node (node (lf 1515687) (lf 1130537660177088582) (lf 1515687) (lf 1515687)) (lf 102762089264516544363790356) (lf 1135041812513980628) (lf 14362001475))) (node (node (node (lf 4630618117) (lf 963865983540903982) (lf 4630618117) (lf 4630618117)) (node (lf 7010591510958326464662) (lf 1071971070053826574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389369941) (lf 3359023)) (node (node (lf 95668115988618) (lf 131955623329876) (lf 95668115988618) (lf 95668115988618)) (node (lf 565315) (lf 8560262136579375169606) (lf 565315) (lf 565315)) (lf 7047258149) (lf 3424627)) (node (node (lf 1269899) (lf 1130538756467507222) (lf 1269899) (lf 1269899)) (lf 59928551661581) (lf 139104127639757) (lf 1135002774548742190)) (node (node (lf 11068532865973856059404) (lf 1130534363923857512) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 9003002017000365523092) (lf 135805928259766) (lf 98966515908636))) (node (node (node (lf 4764852231) (lf 1080962874132250676) (lf 4764852231) (lf 4764852231)) (node (lf 516123) (lf 936857584211116054) (lf 516123) (lf 516123)) (lf 6510338127) (lf 3195205)) (node (node (lf 83418980840616371454885892) (lf 107756703145992) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8412670172896167502018) (lf 1892455) (lf 3506557)) (node (node (lf 15100797085) (lf 1130522264866586662) (lf 15100797085) (lf 15100797085)) (lf 8707800064226900869260) (lf 61030076637231) (lf 5235040320)) (node (node (lf 1433773) (lf 891795194289242120) (lf 1433773) (lf 1433773)) (lf 118211661586583) (lf 16980517089) (lf 7895990176750040891422))) (node (node (node (lf 11476787339) (lf 13422362688) (lf 11476787339) (lf 11476787339)) (node (lf 8389140541) (lf 936857585284857894) (lf 8389140541) (lf 8389140541)) (lf 193520556818524) (lf 3391829)) (node (node (lf 100615985488019) (lf 972862741059141644) (lf 100615985488019) (lf 100615985488019)) (lf 1035945575395639430) (lf 16040911015) (lf 10940022812)) (node (node (lf 15369347237) (lf 1130512371275055172) (lf 15369347237) (lf 15369347237)) (lf 1080987069898653896) (lf 1974505) (lf 1080976068271767619)) (node (node (lf 93091568025198314593222676) (lf 1044943972181000200) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12691792317210438565960) (lf 3547567) (lf 7822203208151649861676)))) (node (node (node (node (lf 1204359) (lf 819750793988456494) (lf 1204359) (lf 1204359)) (node (lf 65424767508503) (lf 1071971069919608844) (lf 65424767508503) (lf 65424767508503)) (lf 1827019) (lf 3195173)) (node (node (lf 3154239499) (lf 117661435084876) (lf 3154239499) (lf 3154239499)) (node (lf 4228243487) (lf 1062963874422947908) (lf 4228243487) (lf 4228243487)) (lf 1925351) (lf 3260771)) (node (node (lf 5972860937) (lf 1130538756333289492) (lf 5972860937) (lf 5972860937)) (lf 128107668971721) (lf 16040960235) (lf 954857689941966892)) (node (node (lf 1908921) (lf 127557308735592) (lf 1908921) (lf 1908921)) (lf 134704470319301) (lf 9298262528114529304756) (lf 15033983072))) (node (node (node (lf 10000375941) (lf 117659421818926) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651826838) (lf 936838892378947604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369885) (lf 3424567)) (node (node (lf 18253725704) (lf 138552827412566) (lf 18253725704) (lf 18253725704)) (node (lf 1614019) (lf 1071975472529522776) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 3252619)) (node (node (lf 10478164998020038606868) (lf 1130512369127571492) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 114912724082885) (lf 132507057627309) (lf 954862087988478004)) (node (node (lf 12684992653) (lf 1130537662727225452) (lf 12684992653) (lf 12684992653)) (lf 48934106488855) (lf 1112522164304265398) (lf 7896125283639350624284))) (node (node (node (lf 10134610055) (lf 123157382692916) (lf 10134610055) (lf 10134610055)) (node (lf 1548467) (lf 936849888569131044) (lf 1548467) (lf 1548467)) (lf 778327) (lf 3211591)) (node (node (lf 99516339626117) (lf 13959913480) (lf 99516339626117) (lf 99516339626117)) (lf 8412670172895966150788) (lf 7047274535) (lf 3441023)) (node (node (lf 1835164) (lf 1130537658029604902) (lf 1835164) (lf 1835164)) (lf 43435743043599) (lf 131957436268718) (lf 524323)) (node (node (lf 16107552940) (lf 1062939679260966920) (lf 16107552940) (lf 16107552940)) (lf 135804116066455) (lf 16913400032) (lf 954849988058808350))) (node (node (node (lf 3020005387) (lf 639040) (lf 3020005387) (lf 3020005387)) (node (lf 8389107757) (lf 1098992669428711462) (lf 8389107757) (lf 8389107757)) (lf 15101305041) (lf 3490135)) (node (node (lf 118208171532423) (lf 1130484879860072462) (lf 118208171532423) (lf 118208171532423)) (lf 40136939708425) (lf 9076870068535266164902) (lf 774708756708950046)) (node (node (lf 8412526040113556504708) (lf 972885277557686299) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14430150867) (lf 7986913395) (lf 123156241842254)) (node (node (lf 103916265447573) (lf 130855843250184) (lf 103916265447573) (lf 103916265447573)) (lf 123709622493385) (lf 3424531) (lf 98967589650476)))) (node (node (node (node (lf 1335443) (lf 954858784151830574) (lf 1335443) (lf 1335443)) (node (lf 93696104730988573316399126) (lf 936830095883141134) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 2056395) (lf 3326245)) (node (node (lf 5301854223) (lf 14227767374) (lf 5301854223) (lf 5301854223)) (node (lf 12819292319) (lf 8560262135479863541828) (lf 12819292319) (lf 12819292319)) (lf 1990891) (lf 3260777)) (node (node (lf 1261056277933621256) (lf 1130511268676403222) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 1044953874766045382) (lf 68726792478765) (lf 13087637548)) (node (node (lf 11745468587) (lf 138005085552756) (lf 11745468587) (lf 11745468587)) (lf 134704738771093) (lf 7986896951) (lf 16912769148))) (node (node (node (lf 13221666949) (lf 7379517383576880857140) (lf 13221666949) (lf 13221666949)) (node (lf 3825655861) (lf 1071971070456479764) (lf 3825655861) (lf 3825655861)) (lf 15101304989) (lf 3375425)) (node (node (lf 14161191059) (lf 137999849668635) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 1108016364176457838) (lf 1613893) (lf 1613893)) (lf 15638241477) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 1130533259848810532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 121510062301381) (lf 8855504637150434525356) (lf 12080144436)) (node (node (lf 11142112669538808283150) (lf 1130538762373087342) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 103366625961301253300994070) (lf 1711436585663037500) (lf 10469621788))) (node (node (node (lf 13355901063) (lf 12214337590) (lf 13355901063) (lf 13355901063)) (node (lf 2056383) (lf 1044949473765949476) (lf 2056383) (lf 2056383)) (lf 778271) (lf 3457353)) (node (node (lf 954862087519248530) (lf 138004279394312) (lf 954862087519248530) (lf 954862087519248530)) (lf 98531217785703672605851654) (lf 7986798663) (lf 1335363)) (node (node (lf 1351843) (lf 138002669436984) (lf 1351843) (lf 1351843)) (lf 12322920488879339945998) (lf 62129856946281) (lf 138549404860480)) (node (node (lf 12148170899) (lf 114361557778440) (lf 12148170899) (lf 12148170899)) (lf 1777753) (lf 3195139) (lf 112160789856286))) (node (node (node (lf 42334217805837) (lf 16107044928) (lf 42334217805837) (lf 42334217805837)) (node (lf 16980091061) (lf 936857586492817464) (lf 16980091061) (lf 16980091061)) (lf 1843417) (lf 3440987)) (node (node (lf 963857191810515078) (lf 1130522263255973902) (lf 963857191810515078) (lf 963857191810515078)) (lf 57730333745221) (lf 13282160193960349040712) (lf 954849988058832926)) (node (node (lf 10847144912192639614982) (lf 1130534361507938372) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1744981) (lf 2007157) (lf 1597518)) (node (node (lf 103915996881045) (lf 1062968266563715080) (lf 103915996881045) (lf 103915996881045)) (lf 123159866687688) (lf 3375389) (lf 109962706092076))))) (node (node (node (node (node (lf 548883) (lf 117659287601196) (lf 548883) (lf 548883)) (node (lf 9002839869819446395028) (lf 6789068428839538032652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 761883) (lf 3522845)) (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362592311) (lf 1107999869891428408) (lf 4362592311) (lf 4362592311)) (lf 942147) (lf 3440993)) (node (node (lf 1543675913) (lf 1130504671472320532) (lf 1543675913) (lf 1543675913)) (lf 114912455614661) (lf 16175145191) (lf 13087522846)) (node (node (lf 15503646887) (lf 1130531063107223622) (lf 15503646887) (lf 15503646887)) (lf 51132995510293) (lf 139104664461525) (lf 14228676692))) (node (node (node (lf 2483101701) (lf 9298059828740921819182) (lf 2483101701) (lf 2483101701)) (node (lf 100617327796375) (lf 972891878251495438) (lf 100617327796375) (lf 100617327796375)) (lf 8389402717) (lf 3326247)) (node (node (lf 783713206178758790) (lf 16912449614) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 175926223028284) (lf 1071971073811923014) (lf 175926223028284) (lf 175926223028284)) (lf 7315726437) (lf 3375473)) (node (node (lf 1286299) (lf 1130533258909286422) (lf 1286299) (lf 1286299)) (lf 13758980235) (lf 110016382146554406048989228) (lf 1080959579020197934)) (node (node (lf 33538124849165) (lf 1130537661385048152) (lf 33538124849165) (lf 33538124849165)) (lf 8117540287063797563540) (lf 135805995245751) (lf 7822203199355556839452))) (node (node (node (lf 2617319431) (lf 7896107282434980642868) (lf 2617319431) (lf 2617319431)) (node (lf 516157) (lf 936839992024809494) (lf 516157) (lf 516157)) (lf 14832738461) (lf 3522881)) (node (node (lf 3557007381) (lf 137999715434504) (lf 3557007381) (lf 3557007381)) (lf 112713432342661) (lf 16443547845) (lf 3416479)) (node (node (lf 12819095703) (lf 1130511269750145062) (lf 12819095703) (lf 12819095703)) (lf 130305886822541) (lf 62129856700463) (lf 109955995164736)) (node (node (lf 16040452239) (lf 972858889278226440) (lf 16040452239) (lf 16040452239)) (lf 119311441649815) (lf 210014640652382) (lf 7895981169550786134046))) (node (node (node (lf 9597722763) (lf 12214452278) (lf 9597722763) (lf 9597722763)) (node (lf 4362575925) (lf 9076861023945032040484) (lf 4362575925) (lf 4362575925)) (lf 1585320401457348696) (lf 3457359)) (node (node (lf 3691241495) (lf 1130485979237498892) (lf 3691241495) (lf 3691241495)) (lf 963880284776317062) (lf 15638257863) (lf 954852741669879836)) (node (node (lf 10773348923200854310916) (lf 1130537659237564472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 131955422757064) (lf 1974509) (lf 112155421147203)) (node (node (lf 64325255864357) (lf 1062957271447273480) (lf 64325255864357) (lf 64325255864357)) (lf 6510288981) (lf 3449251) (lf 131951999451166)))) (node (node (node (node (lf 1204357) (lf 810743595673223214) (lf 1204357) (lf 1204357)) (node (lf 31339772796967) (lf 936856484028383244) (lf 31339772796967) (lf 31339772796967)) (lf 1810643) (lf 3473695)) (node (node (lf 918828892453707914) (lf 963882476215320652) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4228309039) (lf 8560181070686570725444) (lf 4228309039) (lf 4228309039)) (lf 1990885) (lf 3539297)) (node (node (lf 5972877321) (lf 1130533258775068692) (lf 5972877321) (lf 5972877321)) (lf 128107668906183) (lf 16175145161) (lf 783720904101576748)) (node (node (lf 1908903) (lf 1130538759688732742) (lf 1908903) (lf 1908903)) (lf 102762974726248130400632852) (lf 1135041812513980596) (lf 14362894422))) (node (node (node (lf 2483200005) (lf 11677581358) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925158) (lf 1107999867072856078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820701) (lf 3457327)) (node (node (lf 95668115988614) (lf 138552693194836) (lf 95668115988614) (lf 95668115988614)) (node (lf 581699) (lf 9076861042636729712710) (lf 581699) (lf 581699)) (lf 7852630117) (lf 3277173)) (node (node (lf 1286173) (lf 1130504672546062372) (lf 1286173) (lf 1286173)) (lf 12249124504285601153092) (lf 132507057823949) (lf 900818886352986164)) (node (node (lf 11611234445) (lf 1130537662458789992) (lf 11611234445) (lf 11611234445)) (lf 9003002018649834291348) (lf 135805928128694) (lf 100066027552796))) (node (node (node (lf 2617434119) (lf 12080234548) (lf 2617434119) (lf 2617434119)) (node (lf 417835) (lf 972891878788366358) (lf 417835) (lf 417835)) (lf 794719) (lf 3293509)) (node (node (lf 99516339626131) (lf 138001863180296) (lf 99516339626131) (lf 99516339626131)) (lf 7822338331541218279556) (lf 7449944167) (lf 3539325)) (node (node (lf 1294492) (lf 1130531060959739942) (lf 1294492) (lf 1294492)) (lf 8707854109071898132620) (lf 7449731119) (lf 116553870237760)) (node (node (lf 16174669997) (lf 114359275798536) (lf 16174669997) (lf 16174669997)) (lf 135804116164759) (lf 16913400032) (lf 95668115193886))) (node (node (node (lf 13624270987) (lf 112155421147200) (lf 13624270987) (lf 13624270987)) (node (lf 4094074909) (lf 972891879862108198) (lf 4094074909) (lf 4094074909)) (lf 193520556818520) (lf 3424597)) (node (node (lf 118208171532435) (lf 1130522263121756172) (lf 118208171532435) (lf 118208171532435)) (lf 1646665) (lf 16577781959) (lf 10469531676)) (node (node (lf 12148056197) (lf 114362363183131) (lf 12148056197) (lf 12148056197)) (lf 1728595) (lf 16175145169) (lf 13690830915)) (node (node (lf 101716973740181) (lf 118761215164424) (lf 101716973740181) (lf 101716973740181)) (lf 123709622509781) (lf 3408145) (lf 95669054717996)))) (node (node (node (node (lf 1335431) (lf 100067235512366) (lf 1335431) (lf 1335431)) (node (lf 65425170161703) (lf 1098992667683880972) (lf 65425170161703) (lf 65425170161703)) (lf 2056415) (lf 3227941)) (node (node (lf 5301723147) (lf 131955086458956) (lf 5301723147) (lf 5301723147)) (node (lf 516143) (lf 1071971073677705284) (lf 516143) (lf 516143)) (lf 1990887) (lf 3342691)) (node (node (lf 5973155861) (lf 1130493676490096662) (lf 5973155861) (lf 5973155861)) (lf 8560262142083443769540) (lf 15906726091) (lf 1008900885470511148)) (node (node (lf 127555698213028) (lf 138004280246376) (lf 127555698213028) (lf 127555698213028)) (lf 117112149942421) (lf 1135041811574325428) (lf 16107044899))) (node (node (node (lf 11074117765) (lf 123156980039726) (lf 11074117765) (lf 11074117765)) (node (lf 9076653868811560468630) (lf 936849887495389204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305045) (lf 3359035)) (node (node (lf 18253709320) (lf 138553498501216) (lf 18253709320) (lf 18253709320)) (node (lf 1630403) (lf 1099005866386817128) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3277175)) (node (node (lf 10478164998020038606860) (lf 114360216412196) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 130305886871749) (lf 139104127590605) (lf 1080962874132160564)) (node (node (lf 8707709974640019669132) (lf 1108015258624950299) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65426915254295) (lf 2072827) (lf 112160655638556))) (node (node (node (lf 11208351879) (lf 131953475846196) (lf 11208351879) (lf 11208351879)) (node (lf 1548459) (lf 936856485638996004) (lf 1548459) (lf 1548459)) (lf 6376054815) (lf 3293511)) (node (node (lf 117110136348821) (lf 16846028808) (lf 117110136348821) (lf 117110136348821)) (lf 1630279) (lf 7986864231) (lf 3473791)) (node (node (lf 1335331) (lf 1130538757541249062) (lf 1335331) (lf 1335331)) (lf 61028197523471) (lf 131957436235950) (lf 1335360)) (node (node (lf 1466419) (lf 891803990382395400) (lf 1466419) (lf 1466419)) (lf 9076798002144061571270) (lf 1966304) (lf 10603724830))) (node (node (node (lf 3020136461) (lf 138546787237952) (lf 3020136461) (lf 3020136461)) (node (lf 8389107741) (lf 1107999868683468838) (lf 8389107741) (lf 8389107741)) (lf 1843421) (lf 3277145)) (node (node (lf 118209782210711) (lf 1130504671069667342) (lf 118209782210711) (lf 118209782210711)) (lf 57730333745223) (lf 1908841) (lf 783715955963707422)) (node (node (lf 1368103) (lf 1130522266879852612) (lf 1368103) (lf 1368103)) (lf 14295916691) (lf 13651122103080490516530) (lf 639011)) (node (node (lf 134702859493557) (lf 134154378182664) (lf 134702859493557) (lf 134702859493557)) (lf 1008925627905638600) (lf 3522835) (lf 100067101294636)))) (node (node (node (node (lf 7158066364012550996100) (lf 11677466670) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101717107957911) (lf 936831195394785294) (lf 101717107957911) (lf 101717107957911)) (lf 1663131) (lf 3162407)) (node (node (lf 5301985295) (lf 1135023662652096590) (lf 5301985295) (lf 5301985295)) (node (lf 12819226783) (lf 9076861041537218084932) (lf 12819226783) (lf 12819226783)) (lf 1990851) (lf 3309929)) (node (node (lf 237595) (lf 1130512368188047382) (lf 237595) (lf 237595)) (lf 1044953874766045380) (lf 68727060930637) (lf 1135001675037114412)) (node (node (lf 11611234443) (lf 138005219770486) (lf 11611234443) (lf 11611234443)) (lf 134705007206597) (lf 7986798679) (lf 16912449603))) (node (node (node (lf 13221798021) (lf 8855256909476329340980) (lf 13221798021) (lf 13221798021)) (node (lf 4362543159) (lf 1098992668220751892) (lf 4362543159) (lf 4362543159)) (lf 14832804045) (lf 3408193)) (node (node (lf 12013723795) (lf 137998104625160) (lf 12013723795) (lf 12013723795)) (node (lf 46734412161093) (lf 9076861052532334362712) (lf 46734412161093) (lf 46734412161093)) (lf 15638241445) (lf 3187075)) (node (node (lf 1302559) (lf 1130534359360454692) (lf 1302559) (lf 1302559)) (lf 130306155323589) (lf 9298226494919463764140) (lf 13087703092)) (node (node (lf 11142328850567594852366) (lf 1130538762775740532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 103367511432038939215151126) (lf 1711436585662906428) (lf 116558702215196))) (node (node (node (lf 13356032135) (lf 109963377180726) (lf 13356032135) (lf 13356032135)) (node (lf 1466539) (lf 1062963872275464228) (lf 1466539) (lf 1466539)) (lf 15101321431) (lf 3375437)) (node (node (lf 954862087049461892) (lf 138004547862536) (lf 954862087049461892) (lf 954862087049461892)) (lf 98531217821732469624815622) (lf 7986798631) (lf 810737553593761820)) (node (node (lf 1368227) (lf 1130522266074546232) (lf 1368227) (lf 1368227)) (lf 123709085556937) (lf 202317723713640) (lf 109956397858883)) (node (node (lf 16308936883) (lf 891820483057057800) (lf 16308936883) (lf 16308936883)) (lf 48934106603593) (lf 3219847) (lf 963857187447881758))) (node (node (node (lf 95118293049483) (lf 16912449600) (lf 95118293049483) (lf 95118293049483)) (node (lf 12684992669) (lf 972891881070067768) (lf 12684992669) (lf 12684992669)) (lf 1843409) (lf 3539291)) (node (node (lf 963870386419851410) (lf 1130531059349127182) (lf 963870386419851410) (lf 963870386419851410)) (lf 48933166948361) (lf 1621353597059760200) (lf 1080953531370700830)) (node (node (lf 88859811120685952352403462) (lf 1130538759554515012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 46734814781461) (lf 68727329169461) (lf 138549404860494)) (node (node (lf 134702322458773) (lf 1099008059235991560) (lf 134702322458773) (lf 134702322458773)) (lf 123159866671304) (lf 3391773) (lf 112161729380396))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123156845821996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002857884217955877012) (lf 7969660049559096819724) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 778323) (lf 3359007)) (node (node (lf 774704907278172292) (lf 131954818023496) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362592303) (lf 9076861034940148318264) (lf 4362592303) (lf 4362592303)) (lf 106994141370981130044981282) (lf 3473761)) (node (node (lf 3825393685) (lf 1130512368053829652) (lf 3825393685) (lf 3825393685)) (lf 119310502125765) (lf 15638257865) (lf 1134996726899245086)) (node (node (lf 8486322024707295297670) (lf 1130533262130511942) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 64327135043605) (lf 139104664461493) (lf 1135023665269669972))) (node (node (node (lf 4630585349) (lf 7896125293534955274286) (lf 4630585349) (lf 4630585349)) (node (lf 105015642742935) (lf 1044949472289554446) (lf 105015642742935) (lf 105015642742935)) (lf 6510321693) (lf 3391789)) (node (node (lf 86871016292486) (lf 117661971955796) (lf 86871016292486) (lf 86871016292486)) (node (lf 175926223028280) (lf 1098992671576195142) (lf 175926223028280) (lf 175926223028280)) (lf 7852597349) (lf 3457393)) (node (node (lf 1302683) (lf 1130534358420930582) (lf 1302683) (lf 1302683)) (lf 1053954476615417994) (lf 139104396091627) (lf 11678277678)) (node (node (lf 59926403915789) (lf 1130538760896692312) (lf 59926403915789) (lf 59926403915789)) (lf 9003002018649834406036) (lf 135805189939383) (lf 7895990175650529263644))) (node (node (node (lf 4764803079) (lf 109963242962996) (lf 4764803079) (lf 4764803079)) (node (lf 499755) (lf 936849887629606934) (lf 499755) (lf 499755)) (lf 16980353181) (lf 3547567)) (node (node (lf 5704491029) (lf 137999849668616) (lf 5704491029) (lf 5704491029)) (lf 125908377247941) (lf 16443547813) (lf 3441021)) (node (node (lf 14966579343) (lf 1130512369261789222) (lf 14966579343) (lf 14966579343)) (lf 8707854109071898132676) (lf 7449960527) (lf 112155286855744)) (node (node (lf 131403384938639) (lf 1062930883167813640) (lf 131403384938639) (lf 131403384938639)) (lf 135804250415255) (lf 210014640521278) (lf 94568603549726))) (node (node (node (lf 11476770955) (lf 131953610063926) (lf 11476770955) (lf 11476770955)) (node (lf 4362575917) (lf 936849888703348774) (lf 4362575917) (lf 4362575917)) (lf 1585320401457348696) (lf 3539279)) (node (node (lf 5838725143) (lf 1130504670935449612) (lf 5838725143) (lf 5838725143)) (lf 1035937878814244998) (lf 16577847527) (lf 954848888547205148)) (node (node (lf 10773348927598900822020) (lf 1130538758749208632) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 131956429430988) (lf 16175177937) (lf 954875276826345539)) (node (node (lf 64325255864341) (lf 114362497417224) (lf 64325255864341) (lf 64325255864341)) (lf 5973385289) (lf 3482023) (lf 138549069316126)))) (node (node (node (node (lf 1335429) (lf 8855247898978539700270) (lf 1335429) (lf 1335429)) (node (lf 31339772698647) (lf 972891878117277708) (lf 31339772698647) (lf 31339772698647)) (lf 1810635) (lf 3490079)) (node (node (lf 918828892453707908) (lf 13690847308) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228309023) (lf 972891881875374148) (lf 4228309023) (lf 4228309023)) (lf 1876163) (lf 3195235)) (node (node (lf 5973155863) (lf 1130534358286712852) (lf 5973155863) (lf 5973155863)) (lf 119311039013061) (lf 1080992019110461640) (lf 94568939257900)) (node (node (lf 1515685) (lf 118761215713368) (lf 1515685) (lf 1515685)) (lf 102762974708232082422267924) (lf 1135041812513849524) (lf 15033720928))) (node (node (node (lf 4630683653) (lf 116559910174766) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925142) (lf 9076861011850404134926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369933) (lf 3522863)) (node (node (lf 1006739465) (lf 123159664394326) (lf 1006739465) (lf 1006739465)) (node (lf 614467) (lf 1044953874765250648) (lf 614467) (lf 614467)) (lf 7315693605) (lf 3342709)) (node (node (lf 10478020865789331144716) (lf 1130511269615927332) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12249052438445024641036) (lf 139104396091597) (lf 918833285130903604)) (node (node (lf 11611185293) (lf 1130538761970434152) (lf 11611185293) (lf 11611185293)) (lf 1761367) (lf 1112522164304265398) (lf 10469507100))) (node (node (node (lf 4764917767) (lf 116560312827956) (lf 4764917767) (lf 4764917767)) (node (lf 11584834534455200006170) (lf 9076861016248450646038) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 6510338079) (lf 3342661)) (node (node (lf 117108525670547) (lf 108856348991496) (lf 117108525670547) (lf 117108525670547)) (lf 8412634141899923931268) (lf 7986815079) (lf 3359103)) (node (node (lf 15033680028) (lf 1130533259983028262) (lf 15033680028) (lf 15033680028)) (lf 8707854109071898083468) (lf 131957436268774) (lf 117653516083264)) (node (node (lf 1974447) (lf 1062931982679457800) (lf 1974447) (lf 1974447)) (lf 135804653068487) (lf 2064624) (lf 98966650126366))) (node (node (node (lf 7453250302387237781643) (lf 13690830912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8389107765) (lf 1062963872409681958) (lf 8389107765) (lf 8389107765)) (lf 193520556802136) (lf 3359063)) (node (node (lf 118209782145171) (lf 1130531059214909452) (lf 118209782145171) (lf 118209782145171)) (lf 48933166964805) (lf 16577781927) (lf 13087506460)) (node (node (lf 15369412773) (lf 114362363895876) (lf 15369412773) (lf 15369412773)) (lf 5839167571) (lf 1974481) (lf 116553870327875)) (node (node (lf 134702591025331) (lf 127557308317704) (lf 134702591025331) (lf 134702591025331)) (lf 119311441764553) (lf 3440913) (lf 810742496161595436)))) (node (node (node (node (lf 1204363) (lf 918829986595995694) (lf 1204363) (lf 1204363)) (node (lf 65424633159703) (lf 1107999866938638348) (lf 65424633159703) (lf 65424633159703)) (lf 1728715) (lf 3260709)) (node (node (lf 5301723143) (lf 138552156323916) (lf 5301723143) (lf 5301723143)) (node (lf 516127) (lf 1098992671441977412) (lf 516127) (lf 516127)) (lf 1892547) (lf 3178857)) (node (node (lf 5973155849) (lf 1130494776001740822) (lf 5973155849) (lf 5973155849)) (lf 972891882211819716) (lf 16040943819) (lf 11543085091)) (node (node (lf 1400875) (lf 129756331991148) (lf 1400875) (lf 1400875)) (lf 134704738771141) (lf 2023543) (lf 16107462768))) (node (node (node (lf 13221601413) (lf 131953073193006) (lf 13221601413) (lf 13221601413)) (node (lf 1515577) (lf 936857584076898324) (lf 1515577) (lf 1515577)) (lf 15101305037) (lf 3473723)) (node (node (lf 82814444134824463330082835) (lf 138554572243056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1663171) (lf 1099008065410072684) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3309943)) (node (node (lf 10537312397) (lf 138002669273124) (lf 10537312397) (lf 10537312397)) (lf 112713566560397) (lf 139104127393965) (lf 12080021539)) (node (node (lf 1433647) (lf 1108015261108060268) (lf 1433647) (lf 1433647)) (lf 65426781003847) (lf 2056435) (lf 9298077833243826683932))) (node (node (node (lf 13355835527) (lf 9298239976024551850036) (lf 13355835527) (lf 13355835527)) (node (lf 2056381) (lf 936857585150640164) (lf 2056381) (lf 2056381)) (lf 778319) (lf 3342663)) (node (node (lf 810733704834072708) (lf 118753161601032) (lf 810733704834072708) (lf 810733704834072708)) (lf 47834058006599) (lf 7449927751) (lf 3506559)) (node (node (lf 303139) (lf 1130511270958104632) (lf 303139) (lf 303139)) (lf 12322920488879339946054) (lf 131407344877742) (lf 548928)) (node (node (lf 3691421747) (lf 114360349671432) (lf 3691421747) (lf 3691421747)) (lf 8191327264458147414166) (lf 16913400032) (lf 109961766567966))) (node (node (node (lf 5167620109) (lf 14227767360) (lf 5167620109) (lf 5167620109)) (node (lf 12685058221) (lf 9076861025044543668262) (lf 12685058221) (lf 12685058221)) (lf 15101272273) (lf 3359067)) (node (node (lf 118209782145159) (lf 1130511268139532302) (lf 118209782145159) (lf 118209782145159)) (lf 48933166964745) (lf 13282160193960349040712) (lf 89620801503262)) (node (node (lf 10847144912193109418018) (lf 1130531062973005892) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 16309215443) (lf 16577896691) (lf 1335374)) (node (node (lf 101716973625493) (lf 135253889826824) (lf 101716973625493) (lf 101716973625493)) (lf 123159866687700) (lf 3178773) (lf 94563235004460)))) (node (node (node (node (lf 1089541) (lf 1135002771931004974) (lf 1089541) (lf 1089541)) (node (lf 105015777091735) (lf 936838891976294414) (lf 105015777091735) (lf 105015777091735)) (lf 9224371956932425629850) (lf 3211559)) (node (node (lf 43433863667727) (lf 14362001486) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015575691422) (lf 972891882009591878) (lf 105015575691422) (lf 105015575691422)) (lf 1990819) (lf 3342697)) (node (node (lf 253979) (lf 138002669158422) (lf 253979) (lf 253979)) (lf 1663051) (lf 68727060930605) (lf 95668450885678)) (node (node (lf 8633859947400709554314) (lf 1130531064315183192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 121510330671253) (lf 7986798647) (lf 16913031292))) (node (node (node (lf 1105927) (lf 100067638165556) (lf 1105927) (lf 1105927)) (node (lf 4362543157) (lf 9076861015148939018260) (lf 4362543157) (lf 4362543157)) (lf 16980353237) (lf 3440961)) (node (node (lf 7748434236364146507923) (lf 137998238859272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97926681079912863791333380) (lf 9076861061328427384936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443613413) (lf 3219847)) (node (node (lf 10551960982613777399830) (lf 1130537657895387172) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 114912724033677) (lf 1957999) (lf 12215148598)) (node (node (lf 16040452267) (lf 114358604627976) (lf 16040452267) (lf 16040452267)) (lf 119311441748167) (lf 1711436585126035516) (lf 117658213859356))) (node (node (node (lf 73733) (lf 112162400469046) (lf 73733) (lf 73733)) (node (lf 2056371) (lf 1071971071530221604) (lf 2056371) (lf 2056371)) (lf 15101321375) (lf 3391821)) (node (node (lf 954862087519248516) (lf 138004682096648) (lf 954862087519248516) (lf 954862087519248516)) (lf 127008023060679) (lf 6912794663) (lf 89620667170844)) (node (node (lf 1400995) (lf 1130531062167699512) (lf 1400995) (lf 1400995)) (lf 132505178579145) (lf 1974511) (lf 13422362691)) (node (node (lf 16308953267) (lf 114362363183112) (lf 16308953267) (lf 16308953267)) (lf 5973401685) (lf 3293443) (lf 10603839518))) (node (node (node (lf 112710479093899) (lf 13422411848) (lf 112710479093899) (lf 112710479093899)) (node (lf 16980091053) (lf 1062963873617641528) (lf 16980091053) (lf 16980091053)) (lf 843877) (lf 3318163)) (node (node (lf 963870385950048390) (lf 1130485979774369812) (lf 963870385950048390) (lf 963870385950048390)) (lf 57729259970569) (lf 1621357445551800392) (lf 1080950779504255006)) (node (node (lf 12282355879) (lf 114362498113606) (lf 12282355879) (lf 12282355879)) (lf 64327403610181) (lf 13724904574675183108148) (lf 1080980466318344259)) (node (node (lf 6936804533563976614036) (lf 1108015258624950280) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778333) (lf 3440925) (lf 963864884029276204))))))
set_option maxRecDepth 524288 in
private def p17309 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x296408b8bc297970ab45e58bc2814f056426d80a70caa19fc3118bad02f2082c10b81b701f22902053c2ad077229040a180a697670d14167439d97660e7452b434386860cdc20f439d97860e7456c43c98792107a5d9c19314a62b640c68a510326294c0858111148228cc1e38bb315ae2f3e5048143015e287a5d9cba5055a01145e68bad0416083c5d94bcd8c3e1afc3258bcb821604445208a33017200cc09b8ba901b1138e0db80a8873b0ad4271830d07392e565ca8a52979304dc0198088978f12c45304bc5866a107a5e1c19314a52f0631c86b88d1f1afc34784868d631af43584bbf80ca02a25dec033026e019c0d68086977705640228b6989ba2da25dcc2ab004e0b025dbc3af176b082c07f431185660c425d9c111148228cc1e38b289763009c1bf4baf82b2137410b817a862300ec1884bad82b2137c0bd4bab87ee2ea61bd8399058229525d3c3c70b592e9600f8027004628cc52a8399056612ec188c31105a12e8e0a18a1e974319545c78178973f045c529408f826e00cc0474b9d855a136c1d882dc96cf05645b34b81970218921fbc47b07ed06ce0d981ad04c50fee23d83fa9737044c51940938126001a5ccc05b17292e5e17f802705562ddc34c810b02221afc5208a330c9604dc160837b011d2e560858a40972718e432b4b918012004c1cd81f901b92e3e33f8622971b129427e455789ce16cc24d8556971713f45ab869686ff0aac258837f05812b6608b8a5880bb017456c4b8986e60f625c3c577098a12825c2c3810581191615986449707085c1734b818c721a7c27c4b7f85da0c1c27e84a914a90ee626d83b905b908ce019801700ce07b41314231846209641194b5382ae2d4a173c15905cd2df60ac821102f62d7c27f4b7b878a0ba2173c4d3009a05ea129c2b505c5082602b82e6840b0824129820482030f0c17140fd8202004c07e45958172035a2c7c595091a163a5bcc35d086e0d3a03cc42f00f22d4429181ab0d9218a6354862896ef134427e4b678c3a19440bc809d16cd2dd62648172872b0e5420f4b738aee163205ec0eb017a081c1214b71853208aa56bc0b901f5059656b81bc8053055c01481a702c92dbe06a82028da7019404545b18b6a17422d6c5ad092a16c20c3c4ef030d086610c86338da61aec3194b6d8b5616a411483d6814f019405341ed83da035a5b5c15f033a00725b4c21102f52d9e26f8b65855a0b6a5b1c2ad00a20b7230bc6170d5b1a8c3564b61807603625afc5550d2d2cde0098b3696bb25940f189108cdb1aec3364579894216dc2bc841e8c6b093c31d86d10c692d6e14382a08bc7178c341846896b30aac15f4b578d7a19425aac15702c92d4e0f184ab005a059a5a5c4a905f613f2047c0b901b10236046800b011d2cce5a58468851f10f4161834881cb047c14780e5027d027e08f8293013e05022c2c287166516062c2858109412d4613985230b7d2d3e135842508922d362358b4b854a037e344868b0c85036e06d800d01bd2d2601d82cc8bbb001c2ee85da85d7016c1754b4788d617245a2c6cf0d0117e635d85f8966b11e41e28b3485d70ad41e984ed05d52d0e25d82ca968312ac0b2461b856a186a59fc5610aa50e761e182e887270e4c1ce841e967b168c24084fc9677050c59cc0fb166f005c0534b3586120fea597c1d9045902960a18b2f01492cce13582a4966300ec1d080dc965f005c07d4b2d8d7a1a5a595c2a90f6a01e43d04b29817203fa593c47d02a12c96159815b007a0072591c373083d11ce239833b06c52c86260834105a52c7e3098698963b132401e82ce963719fc32640f9828603e458cc0170149184e35f8612962f050c0554b158aee16ba589c1e104852c462728b068c370f1418482e88bc3178430d406f825601ba587c6a30ce90b9615a82e4960f0ad41734ad9856a2c3a303cb070c0d0d661ac85e78bce1832332cad90cc9144e289854e961f13c41734b0d82ba061a585c0b901f12c260968152960f1b443404b05887a0e92581c2b505d51f6621b835d06911ace0a587d88cc71b4433146a18d661a82580c5770b152bfe21b834895fb1afc325466f8da219ba57dc5fd0d05179e2f386648c4f1b143134af98d861a0a339c68b0ce517962f2867095ef193433f861895eb192c35f869895e7138c2874af1892a126c2a74aef8912122c2a74aed8bd21b2a353c4e70b5517162f386a68a3f09c428f423588ae15042e241c9846a09740e44aeb82be05841314ac98a822b22574c325083d2b9e2da827f0a6e170a572cadb05452b8e31e85fd8d8a17f2318c63d0d8a18c2570c2b70572107a28fc4330a3e16fa56fc1d9033609dc1314add823a10cc0994adb8d8618f2566c4330b79191626282d08aab1af430e45538aa6124c2aa40ad81362b32055c0ab002202b22f5c5eb0c8918be2f5862e95af2b5c2e44ad98d521b5256bc6d50c5b1aa4316462b8da218aa56ac373074d1b0e36286c295a7047c14482a502822b4631d8acf8da2181a566c459023e150414b85c902822b2e36b860f8d16183a367c6d10d9d2b2614584570b922b1e15286038d9e1b4431d45e98bd2180a2f6c11d00ea04d405885fd0d8a17b2154c07500ee1ff2153c44b08d509161548245054d2b1608e842704d204ca237c323068d11b623783ff08d92b0e11e8285054d) (ReplayFast.packedGroup 6 0x19aa049c9d1037e2944022803f037e2944269821f056a03f41d7809314b227441108a33043a29041e583d307a2016c53186b904162c2c1ca8a5503da1a6c35186750286287c504808f026e0dec0a9846307d50e5601f82ab0952009c5a586990d7e192c0a182c1143e0dec35b41bf831606fa111c2ab09522e1210fc0fd075e024c52c89d1007e13d452b831b055a134402382dd0caa19fc34e8ba9022629845198b771696128c52a82b300762e620f6c03b007e24dc49a84fd171a128c2538a5d14c20e841698b21178903f60498a5913a200fc0df821f01fa298c26781ed0172088c02d818b165229441058159008a05ec31286390d3e2cc2111c03f01fa298c0498a5909ea295c18d83b1110107b64e880931736296207ec21f037e274449b89350446088451980b9165203f4008800900a6051450f8a09026e07b40d980868443024c52c811313a1087e520821d8126296408689d083df0ab45ef41bf81262e7c52c4187826e054a053c39f0729024e4e8803f014e024c1d783c3078a298c52080430216294c05e86b9174102f610b8ba0812727440c38093008a2e82049c187014e274401f81bf148202f453184cf03de28cc0118092818705640dc81788127016c59d8a1f007e298c26781ef1466062c52883fb02b200fc1838b7f14aa1a6434b82ab09521afc35e864b0bb6187416081790186024a0f7c05b007e2ca4105822114a205640bd86250c721a7c27e8b7f178e0fe205ec0a7037e290402d818709da2f4c1118b15165203fc12180bd08f609e40a941c185560b020dfc0a7007e06fc52884d30382298c5c186250c721a7c27e8b7f094e12a45308bdb14a907060df8a5113a2029c0828a33007e0fec1838a55055612a4013803f1756193433f862305ce082c2d641bf8316061e01f8a53014e13d45d2818709e206520c3c0a700b6061c53182b513a20ba408883071466295456b80270286296c35b8a1e830f27440df8045008601045288a41143e07040c341bf814e13b44e8803f0222042c5198a4100b62f4405c8ad7060e03fc0a18a55041608a450f82ab0952009c5288a0902b2134c5e6817a835b05640bd40a793a2295c02380a7007e134415681bf075e0b7432a867f0d3a188c49b8935043a2ea4530818b14a205640bd8179041606dc12181f503de11ec0a88143028a287c13181b9141206b452f855f03a5087652089d114ae011c053803f09a20ab40df83af05ba195433f869d0c46062c528815902f6082c0828a33048607e453084a709f6156423d85d4837f295c05389d1008e0fdc5318ba314822ecc52881bf13a203f410f86550cfe1a7410e8bce843f2744023803f09a20e7450f8a09043a1a5c35e8b66843b00fc5d48b7714c212a452a8397006e2cf20dfc03f09a20ab449b89350416087c10e8bad0c4a18e432b869f05b62ea45bb84ff14c2128c254855914aa15041cb8a5f0aa62bc40df858b0b2209ec1314bb394ae062c053439d80a60e725d1c3f714c6295c05389d1008e2f2c5d0c18b14a10fde52b80a707ee088c2d64b9782b20d540dc8ba087ef0fdc52046b7811e2822053ca5313a2011c01f84d1055a13d40ca8b97075e0b7432a867f0d3a1adc0538a41078e0164531811116ee28cc2408bc70b46023c1058a0917452e5e01f84f5032a294c4e88ba500b204445198ad70286287c5048033011e0e645e38b9714a928260578a08830f01640ae8229030d2cf6159803f09a22ddc5c684a31766297235cc4d302b205ec31286390d3e1ae459e4be1826e035a598cb4b09fa29542538a6103f22cc25cfcb9f13a12f7e1d982dc97bb016c17446718ce21aec33d45e38bc619aa5d4c4a716ed0fde4e8803f09ea041451983fb06320e641fb4a5b807e133c1838a5505560bb45d4864d0cfe1a745bf43c9879e0f22186c05b061900fe52d8193007d2f4615a805b07a60ba25ccc3a105a100fe52989d117a22e645e8803f05da2c4452d4b47889a2d1a5e8cbd10326296a5eaca33020a29025e8ca5717a200fc5ea8a5897a327445e88a5697b70e5c1fc431189760c42357c6250afe18e43574bd9828603ea5e8c03f05da0bcc52a8bd114a60e645ebc11114652f5617b89d086230e641884bd188f60ff25d2ca41172b294c053c10b13a100fe52d80a7007e064c4e8805b17292b661948088807f296c053819314a6274452b8ad914a600fc5ca805900a6294450f84df174a0ab40888a33015e2d9c50486bd011e19245d4cbc717510d5626b835516c92f0e1078bac814f029c4e84ba397462c2a5e0c5a3178218921d6c39b07f90ea61d4840d07592e4e0288b9289b70acc16840a794b6136c0534bb3868a0b4a5bdc2b3006e2eca053ca5717a22f0c053810b0222290451980b9178e023c50480af031a287c528814316f603ec1e38a62978f0e641cd8bc714a92f4e1e3822301f92e4e5ce8b8f16d305645b44b7b808a08445e58bad148218945c9839c967314442924089826e0222053c0a714ae136e26d830d17a1136e520810b17850c3627282b5061a2dea1cec14309b6011c59c40a780be0e745318047031a29445e58a4102b2136c0538a09015e287c0a18b390caa19fc3118bad02f2082c0db80f896730ab416e83af16712f2e156821707722eb45c7cb8f0ca9029e1ce8a6309b6011c0538a1f16ce1af43248bcb17a3)) (q (ReplayFast.packedGroup 6 0x107a044c9ff137226dc0578a2f00ae11e4172847306c60f041df8333083d012e1858abf13fe012c17682f906020bfc55c8aad157a2a7401b833f01120b342448399033e294a0a2ca4f0612023e0868abc80972ae41858abf03e22994255821d00962ab44ff81fb149e05140448a9d011e28fc0898233966a2af2047c033026e023c2ca837b03c227440e041fb93fe04140868a3f0ada2af20a2c48909220ad44ff89b900b6067c55e8113022e28fc5438033026e02e406b801d029a07cc0a2823283e327fc0f88a3f022207de0c78a8683e326e44db81af026e2ef41c481fb03e207dc1318a4f028a0532111c1b90ced08760258aad13fe00940138a65153a132455c8089860a0c42025c9ff008e2b041858abf099a26d4025801f006e00d40198a9d14ca28fc254808909f619ec1c08105043902261858abf13fe011c2548ab90ab2022458d811316b22af4194847906cd02261858abf0ab212a4311861914a2191c54381a103a6062c0db867714ed012e4ff804715820c2c55f84cd011228bc26b804b14ee195434e81890d79022603289ff0446009c0118a9d147e24d4044422380ca27fc1118a9d15720cfc1cf8089157a044c51f439f861e11e419f8362844701941118abd073e2ae451f856d88f2061a1cfc9ff020a293c0a18b271571088e1858abf09522b04266839f04462d6456c8a3e873f2bf434c8b4a86d700ec33f4311806e0e7a186c1e514b90c2e4ff830d14320c4418580af145d0c4e02d8b1086170c4c556830b15710c4e17689ff05ee2ae455e856d14650c46560818d14ee13640c98a87032229944ff830d143200844988ab90ada02bc5178a5b0c92045c0888abd147e0c4c23c831106d62a741948a5f896a2d6252dc55502f2290452d430b89ca0c2a52ec4b302cd296e0db8a57962e293a498c9ff008a063453b430d958227fc0c9818d150e29dc022810b022e044452b8a4f157a28fc517830d00662ab449884d694b304dc0434a5793fe042c0888a4f147e050c09b814c94a7294c5274a5582262af2185c30b041107de4ff810b020a2a1c0fb8a3e926327fc17682f31261294e0828a3e89ef13dc5ac4a51805e078c0b34a41809a083c0d64a3388ee0da250fc03105e2059c58f8b769413122458349d18c9e17840b349378d2e2d5c35d83af05b924d619f8ab892632ae454e84bb073d1b4610780928d8b11f41b446bf867e0daa35eca65095613f21a7c1c5177d0d2e1a5840f069d1aee2aa84e30c36005c5da44e389be01442aa84e302f11ae60e384eb161908be14d822e83df013c0f746b788d2177c34146b587420b4a27bcaf509ed1aae23181508d5310d41d246a3886a107a34fc4d116ca12a45c546958416024a068c437068d02fe06880be8d27129c27e469189620702345c1ad171e0b72344c0e905b914061cc84da89ff12ec1674349874a105c1a4447f8a0211fc27f467f8742191233ec9311266107a0e4c299039119ee33a84a9005e1a6457e81c08cf313445b2467789a605e233ac4a909f50ba627482e8857f15dc15f4233825608ca338c4ef16d919ae2698b7c8bdb09c42f6438980660e2205ec4d30179135e26b8b9680f309cc03c40f980a603e2052c05301490e7e159839e8cc30bd45d4465f85662e1a32dc05117950ee615683b88cb301445e1464782ae2d02099c11d0265050608f814082cf055c0b34135823a04d2097c11d025d04c608e8130827f047c09f417d82b205f216ec2ad05b905e60ac817882ef05640bb422385f6088a05bc647016d181632386048caf1a2c34443558cfe0d5232ac67f0ca9194635486608c9b1aa432d45f18d5217c22bac6bb0ae9176635d85d88c971aec32c45df8d8a177a31cc6c50cbd17ce36885f28c6f1a8c35a40078d7a001a2bac6ab0ae9121e34a84868c4b1a4c243461d8d22121a204c67d081117d633d84088be719dc20445df8cf21022127c637049d02de2fa80b68bb317cc05b40078bb2001a1aac5df000d012e02583548c3701445d64209856a08222edc15b16e900a62578028813f116404f45c385662d22193c2b31685067e02d861a817f04a405f415f82be067a15bc2b7064d04ee092813a82e7056c0b942cd85660b32169c2b305a50ba615a82e88293049c0a444f18b6a170a1fdc27515990b3e15982ce85970acc16543f989da2f421fbc2b316390f462218ae6873f0cfc167439d81ea05fc05542d989a20ab45c582d8843f0dcc1ea417b85f6087a049c4d302b2024c0bd439589da2c1a111c02f04450e2609b80d7002e021a1c2c4e9160d0b4626882d1165a2dda1bec4c116f50b9e14c8ade85c718e431242db853a0542168c159055a1874328817b176e0b72160c32506990afe27385a884432d7c27d421f805e2d2c57a8222843b00bc15686990d2e1afc35e864b0ca20afc16082dd05b60e141be84510642102433883bc817b2da4049cb5f09f900fe4e8803f01260bfc52a82b30602296417c8a5705da087410f839900760b4424484c514c20b8c1d783c3078a298c52084cf017a15cc2d186b50d4618841738ba0843f274401f80930602296417c8a5705da087c1e283fa843f2f544e8410189da040210ec9d1007e024c17f8a5505660c0452c82f914ae0bb410e839900760b442448b9514820f145ee421d94a62f5c4e841ed871206fe34180fd8d8a) (ReplayFast.packedGroup 6 0xd9a2d7c45b0b5d296e0428a5a957b18f4152414185260502051c43304ea2af409940a18146028255ecaed07f52ae627586290c01161e1618586955b162c101465180ee19441984a9d95c60a92543c43d149d29de56882a494cb0b0c1a54a6384f22dba530cad10281297e28c85ba94bb03540a940a1814200724ffc43d058627fc1d14a5b888a04ea52bc57b040d295601b831c94a72b8c12245af81320502246c48d091216ba528c6b901c9293e161834682bf01ac0af4a43813611640a04a3f8afe1ab43124a3381aa04ea517c5eb0545287e2f582a494330a6c13149ff882e0d1a1cfc51d073d2756219850093a3147c2198aed0a0108be0ec822e8adb11142b6467b85e219ea2e0c5650b811afe26986be896b12d450f469f85e21a7a1bfc29506fd272e25386728b2b115c2ca421d84da0872169c27705a5088e0228222816f048405b45d982421762303c2710c0d272622d89c8838f0a440e3497f84ea25fa1dcc03114bd09be215826e83e30bf45d8402f805e07c20abc03b02ad040615a8100809f013c1dc46b5898a1ad22edc03d0bb5181e218860693930a5c2e349b98856031c13a813292df05fc5b841c788a6071a476c43112dd23ae2268468816723b4475841e814b050405280b2936f1154073813e936b0f84236499788d22d142e34409864210a4204497f886604d24b7c07702690d0619a8341083d19ee26884a916ee009c34c869715fa2d5c0e083df0cf519de02286768d6b00ec35a493580122c1a498c18f0405088611081788fbb25fc4b782ef131d135e02884d68f9700c425a8b548d1312d4528433d8aaa2d5c344861a860b0c1419e83f68b8317042e7414f829e265a363c45b02811afe25284fa8d7b10cc13a85be8d732b441514691824a049c0a6468b8f9602743ee4173807205ca33fc4e90a9d19ee02382dc8ce7133c27e463389820c3c19e82ce8c5f124c29e46198ab613e2195c32b05fe2d620a7c125024e11f40a7460d85120a8a303c07b026914b6294852d09411776213821c81e703b4079801c8a070d7c297844306e60fbc1618503074611bc2c045d7889a047421385de8b0f0dcc1f783a482e707f40b945838b06161c25045958332027414a854d02c9164622584270a022bec235456d82760dac1a545038a060b7c18a4413882e104c1ec45518c0e11a2280c27100ea04d227bca9113de0bcc550438d86de0f7c1c644eb84ce13aa0b9c4c702e513ae0cc81aa88e70dbc2f941bd8a9a06f21e0c6030b8d01e60cc8078870b0e1436343bf852e116c2e441c3837a070c1ad439f885e16fa1cec62b03790e1e2178b5086630c8419843858cda0e321c0c28b0b8d0c2e22b830a84df09bc2be85bc8347068c1de437f8a8617221b3c41306990d8e2cb80e10461060e0c1822a869f2b6c2df433f882e0d3219dc6330b8d0cbe26282ce861715042e442d382d20802146c37307ad093e190835a846713b412942278a9a1722112c5a111610876062813283ef1724332835a838f16842e341c5834a0cba0e1c62f0ccd06963288600834719cc36b414580b60b92052c5f10c19010e02180a500a2013c4e440a58086275402689ca8087010c02280471485012e018830d15ee0dfa011c0a50096008c0e28193150e008c4ff810b14ad02ae0db820b075e040a052c0ab155a029453281a503ed02ae4ff8abf05f202940558a648207050c0298b19020504e60298bd88157008c4ff818f03122a1c53b810b0222293c51f8053038502960118163014a01540ca804b004607140298a4f13fe04140868a3f157a2e442af847b03a6054c2eb827d027213c2052c9ff157e02ac55682f909a2011c01181451432029453b81a30c2215545ab861b05ba0ebc07486bb149d02964ff802300961ae40e3818b150e042c527839d01490516011834f009502ae025802303f627fc0e280ab1572050c0a241a58046015c02584e9160627fc08b810b157a0f1452741a3957e27fc0128647034606940d084ab02ce012c01181c5012214fc4da84d3043a155434b84fb0ab2074a10ec4d3008a19dc0d681d7051a06f4316824e83f7015c1c241f1870e1a420e1c0b909be27fc022802302862f6458581b3875e082c3454187836e2cfa039c4d31695008e55c847d13fe28bc0578a19030e008a02cc5610aa1008e4ff8a3f00e628fc4ff802314a9010658981668047064c55f89ff0046016453b8a2f0082012c0578a19157211e42b0815303662a741b384a905fe0ca40428b5903a619240db85550ced06ce18786be81131324044419f806e0b320abc3070a01038e264803d05a50166517804b038613ac4ff89b9136e02bc50c8ab90ac207ec5278059161a089c11281b303a5023e24d848b0b2101ce0888a86809701cc52789ff009628640578ab9145e050c593407393fe01cc532810b03ed022601e84da80e70c2c55f8ac1033e12ac26689ff0096286455c8089155a01cc27d8559021a2af423c85d480e70ab40ab804300421a6434b861316ae191c16e80e300e61772044c9ff011e0c2c55f84ab033e27fc0258a1900422b04266830901122a7423c836906c6156419484f6833f07c40cf8a4e83e30c2c55f89ff15720be455683010465067e176830b157e27fc55c82f9155a0c0455e82ff153a26e44db8105147e0e6423c85c307ea0ccc19d83c1077e))) (q (q (ReplayFast.packedGroup 6 0x188a027c043041e013c08589270ac2247a027c04f0c6e194c252865b82162492329c4cf09f21a5c2aa86531776230c4a846538c46011405e404f899e156431b8653129e245c4a884a5118613f434b8b57009e196a461c2f90cb718844a346538ab218dc267804516d2155434b810b124e24945c682f90c42247231bc5b90b6a194a310c5b90cfd12064c18975134613a45f6420f8322236c46388c3041e120436888df09d2234432d8bf705ea2362240cb830aaa1a5c3108637009a0844269866b09f20bb424084a9094e168c46688e1076a02241cb88d88da316e42da85590ab62374329c1b11695083e5c185550d2e134c2dc85b702b62fb446684a917ca13e44688559056a128426188dd0ab6153c46f40438322097c12d822b0b6e010c1078b1d11c5083e311865309da083a329c045056a16e42db815b17da1284251865311fe1b442d983c312151b46368892a921716dc20a84190b560f6247fc10b1245194e2db8653135e25dc2d982fd0786267a329c5b706020bfc4be8975078616ca021c25f04b608ac02185b70ca616ac4714653821616dc2d5892a8087010c46386238216245a021c04309ce238c107c10b1255010e021819104be096c11584f30c46083c46189230ca616b232ac117022224841cc88fe8ca7247417c8489099616dc20a85b508320ebc1eb82dd0ca6195457e869d0d2624a42c5839706f6246c2548bb88c47132c0c88415083206b431186550b5a0ebc1eb890b123a042c468490b85ba0bb45fb82f912462fa408380890732242a5fbc2ed11b6230c1788107119a23041cc80888c33129430c4bf5933e0be446c4bf3928624644ac865b12cd055e264815697e308f443d4bef89da0f4c2d940f981f223d25f6c5b90b6e056c15984c90941173623e85cc97d71344269894697d326144bb82f311b52f9e2628ad497cb12a41788b7697c7134c27e422189a6088208cc0c702322c525efc543168d0f3e1e7823296c7137c5b14bdd83ca2a5a1e0c28b08a60f045d24b718bfa2b72517ca2f07012b9e2268ae70701103e20b840f0745178e0098b70871b108422485e307192f6e21d813a95ab10d41f68ad48433075c10c4ba19742190a5ecc4e504a50e16137857d07092c362188b0c844f0a5411345dd84da17725ebc025007d0b4602882d08d77014c35d48138522204a5eac20106d607fa5e9c2730b792f4600b80d8979f09c409a4bcd89da16ca5d5c4bb17552f2e1cb8202978f0a244db4141813205025e2c0110012021a4f4c9e113d227e25e1c417081e0e9a573cae70dad2ef62268bb785162d32045c017001a022a05dc0bb01b12ed622384f097670a2c5a34a3384f228ca05fc375017d2ec617f8a8e9433049c50c4bad8a622db25d5c03709b52aae226846a953709a409a4a8b95162a6c1798aaa97532a2c4f089e985e227a2545c2f905fe2a2a5d2c26b16591f2625d84da867709ac13387c884370cec10d499785162ab22c1c27b0b0613c20edc44d132d02fe0ed80be8c5f12243174ba387c20fa44404259953e2abc17c89ec840f0964128820694c30a245304b0388c6054a02ac05300aa2c0a5a0c26704d61c72573c65708d52b6e24a84890b152ab61358adb15cd15de101857716822ab25d0c65708d92e7e1f4806106052e6e218821c9733131c2c64a5b88820e92364c00b0d91179e13e8a5a8b5f0a542d7424f8bce093a5cbc46117112e5656789b6972309ac2df457989da15e255fc29902fe0a5c22d896f157e08b25c7c017002602a219bc43d083e0cdc1d54af5852e2bd25a8c28b16a12b5e1348ad6971708fc58c821c843303a410c4b8788620cc25c2c4e509412c7e1b7838a8d930024054424d85362c7a0e4c17f0391046608c85fe84330a442d08219038d06a612681a88ca319443644a6586be29925bfcb05082e0a3a5bec3730b2e0f625bdc2b905660e8a505ca0b13b602bc5104b7585160c2a498c931040d201e2ea81cf100d2dc600480d8944b289450780af13d92dbe22d8297027d2db613d8589087e13c2363c2970d8d2bd61518ad115e92d9e16f831a96cb0fbc1b98b0585862c125a8ca2f0b912d2e261853896930dcc1f7843d05860e8a5a1c0f101d60072591c43d164505b61bc841e81a709e4069816c94c7099c15248a18b12298a08cc5f9023120d62bd80c10719201e58d8835100e16544504b4183fe131c1014b3d853608b259dc05b01fd060e14d81829433076450c4b31888614bc2784b2d85160a92593c19903512b6e56d82a496432b6c1fd41bd852a02740de4347887a0d1a58fc46101ea052258ec4ed0b55098e0af8262963707442ea40b1813a02c258ccae305452c562168b1483ef115c0fb4b17885a09a458ac0c702652c4e063838c957f165c0708abe961b01dc09848ed84ea23b256ec27515b92c2e17889e69607076411545e980e217a2205c2750866102a57dc293077d17a62f4897e82e309dc0b880d303fd0efe2a185af15960efa0c1c0f103052bde03080b4946711045194af588b60392142c285047a0a8a52bc0c114ad029604d84590149185e30b857e95cf09ac2de4adf88ae171a56cc269050e10b454e813289d713ac133862715792b5e54e88ec82db05b40ff4acd84d223b2113c457044d2b061448a42945f28bc36c4abf93922b2c09f440b8b7e2bb44bf43678816) (ReplayFast.packedGroup 6 0x56c01c80b9035e011408b80930416037406c816f02d214f40d88987026e008447441b18b72106c130841508220ad459d8579078a269a0d7c0b9007216e420d8261082a10440ad894712aa0ad42bc816f01b9055e17f84a904b6097c2cb84cf045a13f434c869715fa15545dd894712a6016c0f8802f1296240c1e28b28821b0bfc25485b70b6a131c08684cf09fa1a6434b8afd0aaa2ee45dd837b0b2607f40ab410d898e0bfc25485b9083616dc1308415082216d40ad810d056a12842bc84cb09fa1a6457e8bb901f2061e1bd81fd0b25043617f84a90b6e16d44a38be30d322bf45dc837b0b1503e60888912815716e420d8261082a10444be896b056a15e201ec059021a02ac07c8187008605cc05c832b007a06bc2538117134906be17c811705a202bc02988fa830f05cc1d08186807b016408680ab01f205cc195804301720be401e841b082a104420c81b1022e0b440598011035e29620d8cbed0b6a129425388f1136606bc1a2862e830f13242db85b50b2607f40b9c1170222242207cc0ab00b203e44a4830f01120e640abc111120503e6055810d17da132402c80430b6e16d407c84e7078e15845f684cb02ae061c17c84d702e61a4c34b86bb022223ca0b9c1111221055e17c80b90732022418789991336135c25388f900a60b4207cc10d01560be402382d517da132c27a805909e603e40ab89bd0d261a5c2aa8179036e2cfc4ce4157899216dc2da856081f30be402380bd0cd6129425385590c6e154c4d981cb02e603e2055c10d0992016402185b70b6a231c055856100a22fb412b825f11c2129c0ab808906f60e64460893103ce176c0e881b111c62da42b986ae836316d42cb84e7078e237c368885710820f044284157861e2352055c05117da132c46c82f51726238c27388df0da2135c23f88bf0d2e15545ab861b02f202ac16e410d97da132c26482b300b216e420d8261082a096c208825f02b6043446388d102b215e4274822d11c6237c10886d102ae23640d8820f0c6e237430c86970aaa05dc2a68862841f07440b98115118106c647188e1094e15cc433874109f2073c34c88150a921a3a0abc25704be055c18388c101120e5c470893103ce176c0e8883c821b083c0868221130d04361078059021a132415985b90836098420a841102b615e40d88221129e008c4d08045060219aa0d8c25704be055c1838089072e24c42ed81b101f1083e02c810d008608ac02d822317da1054264815b056610442dc841b04c215e425284cb060a083c195c11712950c1608b89a68457129402c810d17da132c0218947008a083c4c6822b0d2e15540d6820b174e045c4c1422b97da132c252820f131a139c30c8988841f2e045dd410d97da0aec2ac8637021a251c4c38045094a156c4c484e7131a02f41768301011212041cc8111120d04365f684c9056616e420d8261082a10440ad857909d204344dd855b004504365f684e9057604344d88951094a011405e83010902055c0c3c111121d04362ad81171342055c07cc11112190166021825b04be23244a1805912ae061c4ac810d045a2fb4274896309ca257c265804501f2083a111c3c5060e0b92107cbed09d2258c272895f0996256c182861912c1061e0c3819112bd061e02c895717da132c4648943008a010c17c8187041e256a110c5650c6d083e17c85b90b6a083c35f89610362159c5a5420f85f2011434b855516ae05e416e81b7075e2cfc4b184d70d7623d20c3c4cb0ab218dc4b0855b12c6256c5c686970aaa061c0bc405992862324021805912b2137c179819112be083c4b184d711ea088c02982f309be011449b420f895223241798045041e08840db8b3f12b5083e464867b12ba16d42ac895b08ee174a02cc5b90b6e056c15a805912be12f45c240599286010c464810d12ce137412f825b045a0ad417f805909d2258c10782238cea15642ad863712c1083e02280f98d2e15540bc8223036e03e202cc4a909ba2324155804502b216e42db815b0942130c263816f12c2259419585730d321a5c34785550a2205e44b1895b036e0162086c5b707a6013e27685a8808716dc12d825f0456064402188c91286257c48c84d3041e259c310857712ae013c19e895909da04342d983c312b9013e2db86750ab218dc353804f12c10cf62698045067915de464819112be188426980450b72106c13084150822056c15984c90af225642bb833d867a1a5a2bbcbed09ce258c20a815b056610442dc841b04c213242bc8959007a23240c8895f0c4216dc2da862312ca15dc0b48b988c47134c253866109f625744ad855b0c6625822bbc5db04ae16d412f8173021a25741cb85768c430bfc17c895712b213b45f6420f808623244a189190322257c12b825f1706155434b820f0c420bb418082ff05f225744ab895902ae176c5e580888c43272c4b28173020a2412195c5b70b6a0bfc4e58b9912c9083e0c8804312be250c48c8b830aaa1a5c26988c903a206c44b0820f05f22564310861912c5083e252894312322e0c2aa86970b2e134c5f984fb0c42013e2ad896280430084252832a80870644021820f009e23fa2b0c3970b15013e021820f009e188c2b08637099e083c5dd85550d2e186432d4561841e15642b0847f05da0bfc329856f12e1194e044810b0ca9158634b85551776)) (q (ReplayFast.packedGroup 6 0x8560c58203036e235402d8949042a134c11b85b50ec613f43a2869704d60a842aa863b0cee1b3c113875c84ab166c02d422d8c6a0a8210dc18b0436080c0db88d51292134c27e86970aaa19dc2a4899880b723540db82030316086c01085b5045a24f44a884d3008a06b42aa85cf0d2e156402d422d91aa06dc101802104aa0114116803e84ab062c4a4422d899a06b42aa86970b6a016c115c5590b9d080e0c9803d0405086e2da855f0b9d084601084ab094e24fa101c99511aa0c044c841b7832626520bec37b0b1d05e611f81b082ef0dcc1f683a2816f161456885ae8157097412a81fe813f089c565809e807300e410d86ef02f20f6c05b81b7015502de0bc83db016e02ac06a817c816f1d640bc848f093a02dc2c6821102ee1184101873d0e0a2b3c132863b0c1908a623185d08447118c2ea41798eb2086c377812503661e7c2da81790f0a108447586810d1a1b3c2f5822304ca099c39e871b15861d0c1738729044e1dea111c1b30f3e05e43c2842104430a2c2268b3283670a2c2268425036505e610d86ef051605e4108873d04ca2e8415140df884e23ac06f80f88437118c584417981aa05e20c3c265030d03e613480f884231d6411f873c841f075c10d420d852a2f7a101c77b02461c120fec42508d507ee19081f1852a153404e81f6838b10ac1b780c9070900e63c9847b007107061448a62837f0a1c15241b788822dea0d9c26b166506c65e38ad10c1906be17c89de83230f842a88bc6831f037c15141898aca13c208dc11b0bf218fc1514187847e0a8a0bec2b30572296a09dc281027505ee13d820282f30acc15c8589087e0eaa0bbc5b5024a111c570413395c604ca0b9c26b050905ae14581da82432d1423240398072048423e849702d6123c15a82b3062e143a0b7c269159105ae15982b5007211f418a403980721d8209cc45d07a902f622e83d680c71364520403985660ad401c80bd00c615a415982b5007204e405e4157837e0e2a05eca8b05ee0c0417e8a8c8073018c01c856902d60ad4159815705de0bd44f1406380c602f20b5c2b5056627a201cc2b3056a0bb424b848f00722ea428789f88073123c24b82ed056a00e417782fb0a1e27aa01cc2ed05662784031803906d1055e4ee82fb13d502f64f682b505662a3c1798a9e80730ad41598039017a11f43ee4039856a0acc23e803882730bb424b848f0a1d018e03182b5056604e20a1c2ff161504e64ef82ef13cd018e17e80628127024c56e412381361b1a090c2b505660d842868314821b01dc0e241038bfe19b41c540f985160a8a05ec47108ea2b8205bc3e10f1902ae1f2878481272bb435e40738af60304051406580e2102a031c2b505660bdc544405b895613ea02cc3a5065e0e9a029c0310381013e276865e808f15bc2e6404384ea2b9435e403d88f616c201cc97113220bbc4c0403582b215cc10b848705c605f2010c189004100ae2db84ef045216ca010c18f0041009e2db8b1c80430644015802100b2010c2dc85b702b600d45f689770556009c15a84a10946130c263816b135226b401c83d30b5100e64a6815904b616d412f822d135e13741088bbb0ae60b8c43487f50a36121a013c191004200d45f6894d130a2fa40138038806b00ac0108191129a01640218497091200e427684e7007a16b401a88ef015e23f40a18b37027100d64d58985006a23f426b82ed17d20c444ca4035806a056c0298065003a2d0c59b403d878e045c4cf4039804206444a6805904b6097c11689af042200bc0e7855f135620542a68864805f16d42e7402b8042064446d402789be01442db85a9036616aa010c0590086096c12f803d0042231c46684d30952009c468802b0002012445f82eb045a238c108802f17c613e417686d103f6237a017c8e30952134c2db85b50d321a5c57e85550d6205dc0db8103075e0f142d188d90ae60bec0bd88e10382230426381868057009c46884d30b6e00ac34b855516d206b4471820b17dd00ae01388d100b612a4269807311b20f1401588e3017a13e417686d105d2237a015c5b7009d009e25484d300a20bc405e88e3004e01cc33a869311b21b4447083c7057e237a013c4a905e2014405e88e30556134c0ac88b901c21a6434b869d15fa15545ab8179035a0b7433c81b7041608341d784510aae237c26b83510a9622fc3478053177e138c1b888bd00c600ac1aa81c116b210a420485f5016e00bc2ba4021807a016402180e100420ab4268804705f200e401384a90cf62f9434f86990d2e1a7457e855516ae2ee45ac82dd08520dbc1908451012617d42ef85e50d060ef42338bbb1296252423c88068127048409188bb02b20d5201cc2f9008e13444a2803912fa02ac049847e81570be402384d10d2e15545ab8179035a0b740db820b075e155c4bd84d7020623da01ccbbb16be02aa010c03d00b2010c0ad8021128a25ac02280391776155434b80ab060225c459a89748157134c3358093971a156431b8978807325ac2db897d01560f4c27683f9094616cc17686948043016402184a905fe04340ab802115fa1a6427e8be317d60bac4aa402180860164086815705fe008407c803912a600bc481403985fe12a42db80450126082c0888173120e0f1c5e640218952009c17f8b5906522ee41bd804300b204340ab85b90b6a) (ReplayFast.packedGroup 6 0x1ddc2258bb685431b3c567845b027e0d8c4e4429f86e60fb41ec428388ba2df210cc35d068d07d61408bb483e710f416e417984ca05e20e1c23b0431045e1f6811681db11840764177886a05da0c7c4b916e503ce19c80f2830b0a1c275415d850e0ffc201835b0386199c1238a1e81ff063c23440f98516010a007c00f01f21752007c1d1001e006407f8087056a01c40f9815d0536061418282450c8217c43bb80b10e4d07ce007801901fe021c15a80f905b5061607c87510e1e1d240c28595056a0a7438f41858dbe1c3c2c8874881ff03fc0aec0f902a103fe0ae815b01fe0ad409d829d0536074c2b58195030a06261408447031103fe0a980f98b961d5407f82b503e60a7414c83050506091431d8acf0d9e03e43bb41f381fe0ad40f9829b050607d43cb83bf0e0107d637a8725015a1c820f9c0ff056a052c14f418583f2090a0aac27b143103fe3aa85cb0dd609a4178879681f709a40c240f994862dd437e401b8dd603e43cd801b02b6080200dc79b01f61bac248800f0036127c15040f9846e03ec3758491001e006c24f80f90b1a035c56a80ff0516079c3c340f98dd603ec11b828b01f2079c31e85fd0f3608dc0aa89d504ee07cc0fa8ad50e250b662bd82ea8543163406b8ad501fd08c6216821e81ff0b6407f80a2841f090415042018866265c5d2857b0c7a083c1024161840201cc0ff4155851609a40b0815b08660be452b821081f71bac134849902aa127c2d482ff05161b6c3cd878908a603ec0f3820301f2010c17c863b095a1b3c2e483810a2216742cc8a3e81f7057411b80fb04610bfe375830501f218ec36782fe860b08f439f42ff8f12071c39f42f996420a8a0f3c26903cd0bc6564877685d7030456a42e980ea04ba171c3e502f90afe2128aac81ff0afc07f87328277111c09d42dd86be293a16cc7390afa1e0207fc0c50dc903ee0ae80150036058407d8b3d01fd0b56113860316b50b4609e814c85730a2c15c826e857f031c06486dc84db09b45c542b98d9a17ac0c342b5824a16d41408aea8283116c0a042b394c20912150c17f165d044615089cd148e044451842a18542270c0858a348543041c08289da84c31ae409f425f886a0b0c3ec83f3082e0e9212ec42b0bbd05061448a770281096e291822a84af12e4580425587c211a2076c37901da0f62115c26b069e0a9210fc26900ea2a745e7421b8516061a10ac51916d90846134813301f1083e0608b7084070a2c0f7c26508662e2a0f3cb191629078e18685730c221ac42d1418b94a614020c2c0c5047e294c097418180ae0b920bec42108d1045e22e821e81e7145403482b6807300e42c140a180722d0a029c0390141012e01c80f2808f00e42814041807214b201ec03916d500be01c8580805700e4250401d80720072013cb0709260ada000c03d0001009621583848003080c02e8203004a000420c841b00421054208867d004e0844015859707aa2202015c2030002106401084150b6e19c44a0402780420ebc1d883b3128200ac48a40018072009c0178203009608440ae80210b7216dc12b841504be10642558041098a0dac25081ff099613bc27e83d50d32184c000884502ce0614016883b0b42244a000c039005e12ac0138203042216dc2dc815d0096010426284a1099613f434d8b0f0d2e2d5c34c86130b6a008412f825706d607fc2c9837b0832105427783d50af600940238053173a0ec4000888305b20fac3238181084a2f4c41086c10d9e089a029c95903c6241a023c04712cd010601c802f0956009c1018025009608440ae8175004216e42db8257082a097c20c820100a6130425084cb09de13f41ea86971102211c5ab8453030a01040f7885d07620a4410740538042097c12b80270402084402989611366079442340538042097c12b8027040200bc2558025009608440298041031613445bb803b0d321a5c3098b57005207bc08b88e7123202e45f0411783ca045c47040538042097c12b8027040208444234025809608440178027004224e44ae84ab042a260c5bb86990c262d4c484836b134a0c3401288d880970844101802f004e012c4ba805d004224e425585b70b6a260c25a8b7703c2079c34c8afd0c26014c1dc87cb06f6164c25f89a10a42148c12a899080970844101802f004e085410d804b12ae045c466404b8096256433d88c8809712ac2db84150832012c0be867b131608ac01884ab0b6e16d457e861300a60ee43e5816706f607842c984bf130e1484291898104ab15bc444417d895616d446888e1096a2ddc0f0869915fa05f4029422b8d3219cc338898c8437008420d841508221064497867d004219ec462421580ba080a108c02f0406084402e84f517ea260a108c30105ea01744684203805e13d401380210329079e4ae81e5134901064c581e512b100be020856b005d06de11e8af4831700840c5892d127e079c480418b96ba07940f4890480b712dc2b18538808f00844a081e3122501062da80471329009e013847d0b61009e01081b7004e12ac25282110b8224ea013c8d50316080c0db805b1292082c010821504361a6434b861316ae009c0208940804f008401385ad075e2d8c4998041804a010210dc4d30b6a08ac27d4215836e062c1018949042a1a645f14215842a09540db818b1292134c0ac821b0d1d)))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c2f98639065a14640fa86b512e625a44b6839b06120ff20abc15708da1d9c346829f0bd6061c3974005800a047e00185d4800b1bb409e8757000a05f408f84230ed9047e09e844d023e08420bec28b089a0ac4157825d0d6e09245994005889a07b409d8071088e161c002875e82af0aac158842102ae05f214fc37308820a7c2c48b6d01aa28cc1be83aa853f111c1b9858901aa0fbc1d3411f85620abc08f844f0d6d097621084230ecd05fe0bf82a083db0a0415582b1166215ec3c1842103da11a2082c6ed020a04f412e829f0eae1e0c074828b0e82019c39d8ba1030d0846234868d0bd60ac415786b70496092410882a2853f000c0a8425f8af60f4212ec13d08920ab415883bb0bca1a142364105820a04f2100c265019208fc08d410588a60aac210820104ba0414465425d84021084229837b075e000c12e83f5020a235a12ec2010842114c156825d020b11a415582b1055a1a04341866f01fa0eec082838a84bb233c18388d68403108422982b1055e1ada09ec7910007000c3ab41038d8617f456e82d907f5039e22e829e814716241e840038146000c073813d0ebe052c12e85cb0f3a097c219878b0402040c1f38782851f000420f40a38f32028c3bc40e78e06039c3bc428384a60b942448009059d09ce167817682e7170c0cf8bda822b13b4104410d859a0b2c0048a088207040c376410b80c2046a002c06105560ab405a83030c9617ba001c11500060d84002875706ba1dac085814b0dd1001608a800306ba1d5c00287650216052c371400581461d5a001c75700060014086827302e61be405185cb0dfd028e14580a282e7000c002810d04e61d5c0a585cb02e509ce384814b0de105ce374828b01461b8a086c0050f3a1d5c13485cb0f322b243bc41038f060aac158842d018e040c58b4005800a0a0c1f983db02e61e0a051c30b0cca0432032c2c3014615ec4ff840f0a320194147425f8866047415882af08a617cc31d8ba4800b097c22982d104e60a0c3c1811d025a0012168c25f0eae000c12e845305620abc08e84330be617ec5668add12fe1db4060807116fd097e3c5825f04e60a0c08e812d0f06001422b87788507000c12e4273800610cc21586e702961bea12fc00304be10cc12e425f8eae000c100825d8e06052c3764211847a08fc38186ed0e76019c3a042018516087c1018211046e1c6439d816904010846145826b04220b6417c41f78af616fc28c89fe82e710cc15582b1018e040c4dc411580061c0a086c457055a0abc2a0835682170aac1578acd08620432073c28908b20ab4157809b06b2290a001c0030b960a5c157877901361e64065c54103ed001615882af0be617ec4dc86ec80071e7422d800305a21d5c144826b000a29dc5b7400581ce047c06582dd085e0abc158825d0d8609ac3b68783000a1e2a083c77f01aa1cd2065c28904d62af2002c2c302ee15ec09b85bb0a322de2001c2f1023e0ac41578003052e00142ef860902461d2a002c6e1087611ec217842b0e8e1d3412f85870d822e543a74003800611ec09e80cb000a0532065c289023e0ac415785f30bbe18ec30482ff019604fa002c42b0f0610bc21d8289000611ec002860f027e26dc07080cb05fe18ec36782830b0e290c3b840cb821e042c4e24005851209ac32182a480070bc423d811f090a001400182b109060abc060810716de18243058acf0c1e1b0c12e82dd0bca18ec36b842f04be09ac144817304c2061c08a80cb05d617dc35885a30701097e370874d04be1d1c1ae82c3160a02141d484170e2215ec543827314bd041e0848105020e039c070875708f6047c15882af04d6183431d863d0d9e17cc12e842f060a0a0c15582c313c10c1656781230edd0a0e3b482830701097e3a6825f0e8d0bfe135860c85e3047c15882af086609d42f985df0bf618ec360860915ba2c542de80c10af62dbc07381070c1a1d3456a874e85d70ac415680e707750576230828c81a70e3c2008390817f0274143844b02ba2d341538247073a1a02050c0530291019e51980d503b209e412080d303fe008450c806705d6028405f42eb83b209040698183003908b6145819904ce08b20bdc1d902f507ce0f9840303e10b7615782b10bbd04be13280c5163204ba051c43d01460fec06086cb0bd20d2216dc52b005500961f2826f004a1b2c203865705c508ee11d823d10850ad642988a90afa22d20feca9d026907ce14a854d168d07a62118aaa82cb099c5de415b8c86195c22681fc809f07a430b8166801f003c0274039801e00e2050c00f0141014e00780528097003c0254047801e011a020c00f00810506007865e805f003c017402b801e00aa00ec00f003903960268bae816307cc20b8b0480370a540b2401981ca2b44561401580f62ae4303400f802a073c00785ce802b003c2e781d1002a003c00c870f05b61c7200cc015001e1c9c00c875b0e0e2d040a040198032165405b86f6802b0054387871f003316543a44015802a003c00c87230e2a16543b940198296006a00ac1d30ade1594007801502b6006405480b1056a1cac38e877d013a280451481a7007d0ad63bb8425001e2d042258b4d050e1c342c882b50dd502c65a0807105160a9432085f1016210945de40b18e5602c43be42db8e1a02dc37942b5801e2d040a5878f084a) (ReplayFast.packedGroup 6 0x2864048841b00dd01ae090842303d2059434685eb04360cac03587f103321fba035c32b0242072c21181e90d1a17ac10d806b01ba203a035c1e90d1a17ac10d842300d60834425432b824207a434685eb0436108c0b287f303d21a342f5821b06560cb60e68810865707a434685eb0436060a110c3e1044104861118055000a11340e783e1103a0484439419b8b2e07e2064c0c90335068e2d081a282f716240bd431580aa0012090c42302410c4640e822710e50be63e6854d0fbd0ab631d8a6284931ff413387db10be113c144824885431ed410e884880ab088c0e78054853f145429d4299847a1f4214ac875004a21c2130c859070e1fca097c4270f6901be01e806e815709f4055404d847e04ba001c04d000508661338ac8841f0b0c10c41c587be07120fcc299041d07d613482f883a70a24130400389ba000a0cdc3e10719064622a819082bf09fc29884f0827709ac13487b681bb066440640558d56015441481f3111d015602a80dd0846059404087ec81bb108c040805500f301ac226846b0d1a17ac02b880080d7108c0cd4057850e298a02ac055010201e202ac4631606074c04084470b6a1184093805506e60a7c20f82ad053603d412680170d9201b436980a9056e04ec02b8527052a0a341d681f480ab2c0c0e98081055a0a6c12686c90da604ec02a801701b9015614d82810b6a2864035815f0152149c02a81f903e9074e04081d282430484113407980f207cc150407990ea01e440c42ad81020ab2150c2a1103d0ab615882ad0806108c44781f110510ab618882a70d021a3436785eb048a089c156431182ca2002150c8190fd20a8440b407990da01e43fb430f833a11b2150c44b05410c2627283d4860f228c2a6883681370fa44114099813220b404d87cc860b142401543038846108444842ff86ee0d02178c5a50055005e00b800d171e0412175c383138501f618983d480df007403e806e8133027404c87de85bb0c0417d89de85b3110c01c42d18c061612039cb4900e62d92158c87303e620720b6c86f00ee1eba094c12902d90abe50b89f7015e28b211dc9ef13e6156c4f840f781ee08ec42d40cb81961f8207bc23b055d03be07b80ef00390abe11f883e855b08f440a429d908621f42be8876852b03741f7815c835f0b7c2838314828713dc0a181af151109b614582951025093e2128423112d028614e80a0804b0324012422b804e107a040c463163501f603e8080833b0f9444d418383e62132067c1f31135032e2be87ce8163015c00e4005800a02c42e588b1019621e43df82691592227a065c879000a02c40c1819d0516093c06780b106ba001421c80850a6e072c1a6822b063e032c44f424f8516033c14083d1010a14dc23e856c833b22c443c819d049e1ecc0b7888c849f1efc134828b049d0676058819d111a02b4359419d8162052c44f819d0fc5093e5648ad70f71067604d8459024615041274183829602c605888ae819f0ab440240b18baa21e40678183033a1134002852f05c6229c2368b6d07b602c45d141fd84d207f2067c18310f2033c0cec28b0d1a17ac5318804830717540e6826d1065033e0f488928103020400e40cd86ea033a055c24102d2076450c80ab030605c40ce80cd003909d613a84330a3a19441cf42a1884a11ac57c838684db07cc44f422b84da1a2a002c8b3000a21e4150828b04560ab61568a6284572e9431d8acf04550ab631d8acf0fc60a243f18a43113d0a8612e800510f220140a582a117490aae2158b90854318f42fe89d50f7d08ae15087c4800b00140e685ce842312b40dac57f0d5a06d201ac3ff04210016002887904ba00d441941fb8a4a1a840fd4035855620cc0a587bf0b0a18f42fe8add018210cc54d8071162e0a1c556857b0456146421b847d069a229c23d8bc2800b21e4002825c8007000c01a40078006001a0fdc0030c3906d60018624800b07ec1358005104e223414381b4800b001441941fb83f620cc155c5850c762b3c2d787e283f70aac156814b03f61ee2156c14b0f650aae0a587a68543048c3ff4277853a0522136c099013620aa12ec25d115d02c6058838914c90976459815b10f102fe2a280be84970a1c1364249847a29420fbc1f70b79006e2a6801a802b148c00a416184ee05a40ec816084230a2c563837e83db0a2c13381b5958e089a0cdc54d176506662a08bb282ff07641208abe819f033c582415b82b62e920bec19b0369055e1348284827b13141654003827a1134001842705620abc2eb868308d500161438ad68007000c0028790823f01a400e410788a62d42082c46100960522002c0050dd9020e531817f0c750016002810502f901fe03f808300390416083879d000a055c1f4875f023e1db4211829f089a11ac15882af0d021a342f985eb0496041208fc047023d05f61f28782820f041c002815787c21e2a083c00507b60f94226842505620abc23586810d061a342f986c30bd6092c12485bd0af61e0c2208373074e0354082c73b030e1d5a00dc1990035001609e800503661d5a002c1050f161e7409e86ed000a1d5c0ab82ab055a05f41bd829f08da1a04343868d0d9e19342f5821b0e622dd40838b9f008e1cb20bec46d01821a0c07e878305560ac4210838a82af0a2c060844d00060aac15882ad055e055c21184650d02)) (q (ReplayFast.packedGroup 6 0x5d41b3834d07b20c8c17841a5818e21da074c54301d1013e027831d0191067e0c28878833b22ac06387c08333215411f887a832310e401e418985ae03220c3caf7019106161ef887680830bfc020417b8ac60d2a07fc31b01fe03220a1c319028603220aec2bd019102c603680b0822b03d4126815d022a2e5a03bc077170d0586120816080ab0a2c0c3863b0d9e08fc22d8179139205ec0e9404b8592012a021c23d051609ac0f781e7008607d406e805516a105ee070859701ce0012064c86b030a1ec413480c9110e2b2443f40c9830a1ec4435828b019206243fd821f086605ea0c4c86b0192172c44581cd1046054c43f418590fe03240c48887015a06120c4c0c9030a21ac04f8183104607343fd418582961f5a097c12f0bf505ee2e5888a82e302245ea415385a2089a0a0c2cf17ce0b32035c645098a05041c98323059d01562b985110b3e0842012c055004a054c0a587aa80ab015442c829d04d601aa0a9c29d05162164427842b043e1fcc0a9832d02e1054e14e8859109e10ac0a94171909e0a7458b86050d9a17f431e885910aa161428f881103961fca00cc45b003105ae22b80dc82cb0d4c2f9415f844a219a0adc15b04e5030e26c80c282b705dc01d8ad482a7031c08541478a0a0c12099c53505b5042e1348133037d03fe0b2825906020bdc55040f190360a4c3e940e98a8220b206ec28b145d032e289817a8037115c00d4025804a0ad2064c025110902fe13882e881570fcc1d4409b828e1a8c0a9408f953e0514526408587ae0e541ec4083833e26fa040c5b70b7200aa035c289054a18ec31e8acf0d862b040c888a4809f05ac0278bb101b9015606587e6808f0a2c041403d900e009611181cf011e1aac02a82b1043618f42fe85dd0f52009415886ab00aa086c3218657089a023c035846a804b11340128223007a023c3558055010200140c2821b0c86195c171882f008e026c2364025804a1aac02a80f1030900961f08223007a023c35580550a66179c04280c1017e009453282b104ca08fc14580ab02162092012c08f0d560154012815b04ca03fa05fc03d010a09f41118533075e111404786ab00aa057c2bd80c9105e29942b681990d021a3436785eb04360c42047c1f30d56015404781a510e5023e11181f3007a1aac02a808f017e0f6c1f083e9000a03a44398265043618f436188a510fe10940c440e9808e21fa05fc6ab00aa02fc5d0821a811f07cc0ce81f3089a1aac02a808f02e206cc234408f844607cc01e844d0d5601540f081270b6a0a04598857b011e06ec002808103860b8c234880110e21014074823f10c208b414d824d03aa098a0e1c6ab00aa020434685eb043606120ddc0c9113506ce340868d0d9e17ac113821b052901ae2128838804b01ac40f8025103502ae212823f01561a342f58244834b1eec41684270495068e03f8a6483330d7c5d1846c80af058c02b40ff847e03fa0b4c42d1625013e1ed8168805b00b402740ff889a03fa0c8c84d04de226a07fc28b01fd060e0c18ac083130d7c0fb418590e620742ca87f883072b440e0413b8912122c09d417b88de153a0bac40d067d05c621284211139056e2128421106101ae355805580d6015440e40cf84c2212205fc1f310e501ae0f9805510e5019e25681fa80af099c593405580aa204402a805701021fb4133882d007a2b245de8837084214bc5b6882e80af01540ad883880ab060c040803d00aa2c0c03380bf00ae190c32b806b0842033a05fc1f3100101ae153830e80cf09ec2c48b6d14662cc428c8071030a200405f880880ab2c0c0f9846300aa09740ba828700ce2d3c035886880ab07cc02a817102eb06740d988a482e311840f98287024e118c1b98a5d14662d9400083370af60afc452416b93da05a616e80dc82cb27bc12c82f513cd054601d82ce817302e45b040d78012035a06fc26501be0a8a017c323005d04fe09f8acf055904ee29a82d8825f0c840754121886207f2075c45108e501be217806e81d308e40eb822c81bf18c40f5407b8862148403d8607034a0cc206eca91155e0bf44f7406f850e096a027c4b3009d01ae1f0844d05221684074840103b500f6111806b0606037c075803d00aa001403780dd0b12062206ec8490386217a037c0df00de00f402a800501ba019c42480f18436190c32b89b480df037c075806b00aa00f4002830310de03c40378bad049103c63ed8179109103a60e380e9034503ae127806b81be08a4140803d01ba03ac18a83e1015605ac341868d0b2e168407e85eb10be01bc44881f900d620a402b87fc81d7037401e8055112602ac34685eb0436212206fc03d025e00f43da8055007a0374075889307c202ac34185fd158a0304134868d0bd60a1458b80df046e0a8442f817b112103ae449813b0441037601e886e8157112412a406f83b20904450406b83b209040b481ff106a0b4a01ec12108460154035800515ce05942d08b03007a1fd402a812100d62c0c01e842315ce165c0b2806f00f307e43f6406f884601e201ec423000a2b9c2d0803d00de072c40a406f8846001457385a1041a0744433403d800a108c0c8803d045216d409282e701561f3201ec1e90d1a17ac340862b08462b9c2cb828b08c606fc1238245046e05440ec817104f20a6c1178b2f01d603c40ba803d0376) (ReplayFast.packedGroup 6 0x60c451412b832216d41b9814f02ed02c63648b8f0162086a025c22d0256012a0a1c48909c213a40a1411f88b20264159408b8836107420b8343011600dc08f41b78202083451280af05d506ce1b28108833f0c841ab40ef84160b041a680ef0366169c209418986de0f7c1c540bd833e2c7c43c40bb817602f20bfc7a100361ea20bacbf110cd00ce0198bd1010d053e260822d024e107c1a0829e827300140c48054822f045c09c8bab02e90506109834082472b3c0918054827b0c5c073410d815a21ca02ac87301ae229402a87bb08660a2c10f81d11001015606b88a510e609ac0a587df036e219405b882d027a226c02a810c827b21cc0a587df01ae229405b882d04d606dc43282b9021b05fc4264109809e014407f402d80c600b200ac7bd10ee22b44018891002a20ba072c1d10f8d032610682af144a030c1da80af1399029e105834c810b0954042403d8fbe08a43e6402d849e06e2012c23f0049008e01181c3005a07540e98ab08047008c0e18aa2805b070c4f840238046070c0e989f101922ac2013c28304aa029c0a0800b00122c1c013848905960e4c0ad4023829e01844f288dd044227ec4f8802d13fa0dac4e3803d04160ccc0728023021a095420f83cb0212273a01ec4c5027a0b3c00580090506009c01e402d93e223740a7802d00460f3c07284ed0466029c5838009028103961058333048100b611089fb13e223740a78573005a082c199805d13b204341d78255083e0f2c07289ce821b00140a283b5139d00b646e814f07ee274c086837b005a271c1418255014d08860f289f0814f029c2e1421b83f608220fac2e504a612240fa420784362d4205dc373017506ee40a87f503da21920a8c1bb069903962b980e4827f081c121405180a204fc588405184de0a0c000837304aa08e4028841f04420b3c0a88009045509be19382cb059a122449a80fe84cb05740e68a8e84c721ec44a8ad70f81060e0c1880884c3095420b85170cfe0f5a12bc255079a095c10280e302562c92115c23900b20144005822a8463086c596418d913620043dd823110e504ae105812b15d1018e12a818d00c60c2212ec37304b9030e51380c3138100f612a8392801f003c01e4029805200f202dc05b007907ce0f9803c842f085c01e408f811e00f205ec0bd0079016602c803c84bb1aa401e41f783ee00f2058c0b1007901ae035803c80ab015401e40d181a200f20a1c143007905060a0803c82b7056c01e40ab815600f2081c103007905ce0b9803c841f083c01e4117822e00f20bbc1770079096e5ed803c84b32de401e425588ba00f2127c3ed0079092e1f9803c84930fc401e4239886a00f2116c45f0079052e0a5803c844b0d7401e422388ea00f2109c4710079084621d803c841710dc01e4139827200f20fdc48909b5078e0f1803c83cb11e401e41e388fa08b20e9c47b0079070e23e803c8373084401e41ad807a11ec0d0c1c300790636001850e827f002427f410193ea28940618ab481d303a4183406380062bca028c98f1326030c4694049851204fa007c34d02ea0d2c2098323001e02f2022c4f5009d00c601e814b10fa216440587c300ea03ea014c4370581000e0c684bd049200fc0c984bb096e12e4284850b0912000c53f8a93156e29bc018830d0c221554014820914522bbc0244029849212dc00184bb0a1608e2001c50915de12f4124803f032612ec25c850b0912128c022820917b22c1c1898223075e000c0148051009228845158063143901465338a7313ae29c452280c914da040453a84d50426078a024c04913e62a045dd80c915760404559402994d22a540248a228007187c309816704aa187c3098b550342059c01480511506299c4ed8a811442291c06485110372000c53e8101150901460f28689142a28f409b8bc4808b12f40c984bb0972142c022861f0c260892022c1930976142c0288045049d014612589d6808b039c02889e7154a01145dd84d9035a07ec520820b04b2292a028c0e700a2196430d8b69041607ec24683c7139a074c5244259878e123212acbdd14f1089601f8223044a0c34127ca7914f6074c4ed40e589ba0392073c0e7151e277c0ea8a8881cf039c06481d3153d039e4f380e713d908e611c8a92849729a40e98a6a8493142c28486c484830f2411942399546074c4f840a782a2029c110c48904420044583405b809e016c1a5422f84362b220f9c6c3070e07ca02dcaff0a2a016a116c47b009d08a613582d4844b2a9c4fa81d3152d088e01f8bd70062277a110c48b058e0ada10dc26904ce1e820d2c1a50f5d085e1ae83f30586013a033c3fb0d7a2754033421188fa013a0fec34503f9083650789bf018628420fec563009d07a65068a1103d2283a0fdca991552074c4fb40b1886a0dcc14680b1083d07de22e8b2281cb039410b8bc083eb002426d41f382061e82047c47d08f6023a0f7c1cd10ed016621a805880d71174035828c83d70bb45ac40c985fa03220f4c2fb0191076e1f180c883af0f7406441d585ee03220e9c2f30191039e17780c881870c0406440498092030a01cc1910071035e2e5803c8027004c06b406b886a1174073837315aa13b41d28b07001201aa03ecb8906e601f20e6c3e70191050e07f814307e20fb416541c388fa03fa030c061019106ee191854e8367))) (q (q (ReplayFast.packedGroup 6 0x10c3fa8017137204d440180650551005e009828b00160014229800f0bf617f4367863d0b8e16142cb8078802b004c00580050516114c00a85c90db217ac53181d10f4100560e787a90a9a0152004c013001e002c0028009002a005c10181c50f7a003c00981cf0f52074401287a100de1ed200bc013001e09ac14582a30c7a1b0c2fe800b000a114c06e85990b3a041c2ac87ab0e6e03e42888066802b004c007823f00aa054c00a40098026003c0a58009047e1f3c05b8015839e2042004c14b0026003c135800b000a000c28681b10f9e06e400482170fb5002606b8008801f0054009800b000a035c42c8179001e1f9a00ac0130516005c096801501ae0744405821f085a009445640178026035c3e1814b0fce048c31d81c103a2202a00ac01304d200542fd85fd0d9e18f414281bf0026002c00280d708a60a2c2e38839033621a200ac01301ae2b3444b401383a2004c00b400b802a002c00bc1cf1039005600581d1002703bc3fc400b80aa002c0e781d101ae20e40f6880a801709ac005828b054a18ec5678055039e0a2c04c8a43039e039400d87cc8017004c018823704d6073c0e8814b001601540138015049a09b407b82a5155a18ec31e857b0d9e17f4313801700e200cc4bf82050f42015c3d440178006073c00a824d04da01542b2801f03a6070c12c8029058a0074076859715bd00562b281cf003e070c01f400b8296004c0188237039e07440e980d7011a08f400a8b2b0042093407a829b0122008c00b800b00aa03640bf80c7032100860e88b2b039e00da009c031039e0744009814b004a08f45958021006f09b442f81210f59008610981d1029600940468373039e1a440e98223049a03d4010809b0166043c4724013806208dc13581cf03a2007c06b814d051600f4152863d047a08fc36181bb019e035451981d904f2034c00981fe806300c401b403d8aca007c00180cd034500de02a81cf023e00f2018c055029600dc0128030807f2efc0148022806f052c02a803100aa091431e81cf03a2040c0f987a103da1e8a018c2450c7a1b0c13580270b7a17f431d86cf039e07442ac8457040e05ac11384d50a8e15cc3d4806703161c2a013c1cf03a210cc21587a103da1e92012c56503a2074c001850d0386083c532832514aa021a011c01f0151008600f806d0151007e0e980030a1a070c17080fe8027084c01086910446022c094841f00fe0dcc07140118b6a0552006c21304ed00260e781d10faa1f1c3e6806f0fcd000e00481cf001a053400180110fc2156403080a501f900463f0828901e1003e0e88030801b15ac0d6856b03a600340a581d105ca05141198181178a00140e180c8801b052c0e8800d011a2f14109869103a615ac00081a103c60d0c583803706e607ea006c21302961a440e781d10012070c006805d003e08e4127837301ae0a3c2af85650ad6004402d841b022a008c02583d9001e01ac058808509da16ac009857103c20404512820d095a030c05789d713e627bc0ac84cd0a2206d200fc14b003e07440e181d30aca15ac0f4834b1655007e0068055039e074400481c30112007c0e985650ad6029c011831f007e08340d381f10fd5007e0e181d300a100460e1824f0ad60422006c56b0359002600680090386074c073400d802200941bd81c316220c4c2f1819302210026008837b0f920024588801f01c2003409c800503ae023a006c0110326084c1bd8011064e00943e4801f029a03d401380d70a0a14240408691008200ec004800d0386095c0e98116804f090c07b8026803f0dec00883271756007c0e183230a52029a00fc213004a05341bd80110f9200ec0448147020a077409f81ff04a2007c0a4413f83260042082c011028e064c1098025029a0dec00887c9004e03dc14d81df029225bc364402786f600443e48bab0386282c00fc1cf0d9100460d6805d06f6078c0448195004a0534000869103ea073c008848909b61b24126824303c200dc01d801f004e0ca40e1855901ae157c2b281d300462b6c01f820d095e059c0d386150d4206dc59c8a2a802300940a6837b01122c1c10480110012178c1268645027e0412012c0d70049019e4768066826f082c0a8400f8416003a035c24f00d50196112806480970dcc0254115849e0452092c249035d033612580cc8237082c23740fd80aa226206fc0551145034e127825c819708fc06f407d8416032a012c02500fa01840528054804b01f4030800302961f840e6813704021f3c13c81250fb6052c00187e103a21f1c53186410be218f407e833b039a01840ad82bb02e6096c060811b01a608dc14c802503b205c20b9c06102e5056e0a580030fc207443e38a630c8217c431e86c300c2056c0b9c0710169056e0a581c30696146415587e6824b000c0e1832902e6049209bc14b0fa904960e9826481df165402a407d82960a5c14587d48007074c001805980c2070c00281db13d9000e0e180d7000609740278177026e01f2001c0ef06e6000c09b803700b1000e07781c3021203bc06b800300fa056a077c213038604941088373051e0004030818f02f60b1c164834301de28cc07b824313b505ee0e1825d009e04dc0bd418f8386035c0fe8533066a016a03ec213049e28cc0c7807c83730ae40bc87e083232814501810f140d060e2a08a3a829f) (ReplayFast.packedGroup 5 0xdc0a587af024e21bc0b6827510fa16d401981c30026050c00b40138a822acc4f98a13022601a45e4818280030004009837303a6018c03f40138032052c001816d038621bc030887703de020c00a40018032000c01b814b038600040d281ef03a6006c51c400180c20004093837303ee074c009814100c6012c036823a8037178c00d80b916c20de4042401b827a2c440274011817200ec05d400b8866047406380eb063e009c0c440038032052c00180df0f7609a4008800b0046200403a80fb109a0a2c596818d0c7a19042c485fd0be202fc0c380c1058602aa005c0110032052c00187bb04d2037c14582a50c7a17f458b889b00162294051884d018a0074023400b800600640a587bb04d20a2c152863d0bfa2c5c44d87750406002c426816110c9004600c800302961eec043888e800700640a58021004a0a2c001801b00dd000e017804105160064134814b006208c403a821f0c7618f407d842d0d9e189c01a803d15be2db42c48519000606ac03581970021006e0128021005e010422b828b04d214dc1e8827f0af6006c033803516a2031402680cb00ba01c40b1817c803716d400c814b024e028c01e801b03ce0b9c03e402f88ae0a2c01f84330406010c10f803500a20584018402785760342012c16f004300640a5802f004208ba00cc027004a00643ef8ac916ea086412386d50f8e18b40e581bd0f990066013801915f602b40248047839620b200cc0e1004a009c57d845b015a20b40e5801910022194133804715a608dc0488b5101ba14fc2cb81c88093009c012845b015a0124400408785162b5a040c5b50051000e001812a80ff000c0d9407d800605d203cc003026d018e001806280df000c131406d80060982035c00302bd019e001819880cb000c03e405d800603a202dc2130251015e10980a080ab000c57840518006219a020c003116d00fe0018794807b000c4554037800621ea01ac00310a900ce109841e8063000c404402f80061f02016c0030aa500a600185ce804f000c01287e501be053c04f81cb106d0096001887b021a1f52011c8a50f76274440040218f761ebc1458ac90616091c36a862d037a072c3d4401f80ea200411787f8803b09a401a810a8037000c455819d0f8221ec56c8836802f000c28b854e802b05740e181d3151d004e00183730059003e16182250b6a2d24092802f03ed002e0ab80430c7a114c08180048013092c03240038026003c135800b000a114c14580030296073c596863b159e1b3c4db82f90b91000e00a800903a2000a004c00f002a10cc009828b043d000e0078433002609ac005800508a600240e980030e2e)) (q (ReplayFast.packedGroup 4 0x1c2f081190bb20c340d4400980121b3c00c800300020014439803702961ebc18881c7046a216c2cb81cb03f21fe442180c5017d002600c8003001e21bc0008873006e052c3d786690d4a0024216887703a60164112801185861504022855c80130064001800f10de00040a587af0a0208743fc88430022074c0518059001221f2008c0190006003c4378001000a052c3d781a510ee2b740b4825f10f9003e00c8001000a052c00187af023a21cc01b843104ea21f400780110bf619745cd8077042a210a008c5410642114436786630be608d41db819e801f0064001814b0f5e21cc2188001000a04740d28877025e2c32000c019000621cc0a587af006e003c0d2800110de01ec58687f90bf61b3c0e58310800300a400c814b00020924040822500061ebc0078877085a0694439803708ae004c0088183002a13845b34015844a00b4105811d024e04cc032801700f20b1402d803300e2015c029836d079604c450d8a3702ca17ea008c2250416036c09d8011026600ac191811b00b62d82008c24905be004409240138032000c4398037000208942a0814b0102082c00781a50f5e049c24a849b00aa0ddc0c1803301b600e429b80f3003e284a007c0010032052c00187af024e004c039800f10f9004e1b982390002092400c800310e6) (q (ReplayFast.packedGroup 2 0x21bc00680090bfe19b42fd800502961ebc1bd80c702d2001c2bd83d110fa024c28c800a801b07941128058800f006400180090bfe19b4000800502961ebc43b8169034a10b405e84b106de061430086290be2003c43987530ff201d413885ed030e02d4048809d012a025c02f881d03d60034324864f01c2) (ReplayFast.packedGroup 1 0x600dc4398001001e21bc00486010b8a0034002887703a6004402c40058032000c4398001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17309 : (runProg 6 (evenMask 217) (s17309,get4 s17309 0) p17309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h60 h63 h64 h68 h72 h76 h80 h84 h88 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s17309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1355,(R Z6893 u40 40),Z1355,Z1355⟩,(R u45 Z2298 45),Z3455⟩,⟨⟨Z290,(R (R Z5776 u60 60) u124 124),Z290,Z290⟩,⟨(R u93 Z1536 93),(R Z7708 u40 40),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2492 49),Z3758⟩,⟨⟨(R Z563 u76 76),Z6180,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1838,(R (R Z2654 u20 20) u60 60),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u84 Z969 84),(R Z6572 u40 40),(R u84 Z969 84),(R u84 Z969 84)⟩,Z2151,Z2978,(R (R Z4662 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1394,(R Z7120 u40 40),Z1394,Z1394⟩,(R u45 Z2330 45),Z3503⟩,⟨⟨Z340,(R (R (R Z5829 u60 60) u103 103) u124 124),Z340,Z340⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7770 u40 40),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2521 113),Z3813⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6268,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u45 Z1873 45),Z2750,(R Z4390 u103 103)⟩,⟨⟨Z1095,Z6636,Z1095,Z1095⟩,Z2182,(R u63 Z3018 63),(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5604 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1441 84),(R Z7312 u40 40),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2362 109),Z3617⟩,⟨⟨Z459,(R Z5964 u68 68),Z459,Z459⟩,⟨Z1736,Z7844,Z1736,Z1736⟩,(R u113 Z2554 113),Z3873⟩,⟨⟨(R Z748 u16 16),Z6396,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1967,(R u63 Z2795 63),(R (R Z4503 u60 60) u124 124)⟩,⟨⟨(R u88 Z1180 88),(R (R Z6740 u40 40) u68 68),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2220,(R u128 Z3195 128),(R (R Z5187 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z5680 u103 103),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1498 93),(R Z7543 u40 40),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2421 109),Z3675⟩,⟨⟨Z512,(R Z6020 u68 68),Z512,Z512⟩,Z1800,(R u113 Z2602 113),(R Z4147 u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6516,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2073,(R u88 Z2876 88),(R (R Z4580 u60 60) u124 124)⟩,⟨⟨Z1307,(R Z6841 u68 68),Z1307,Z1307⟩,(R u12 Z2249 12),Z3328,(R (R Z5295 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5503 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1359,(R Z6951 u40 40),Z1359,Z1359⟩,(R (R u45 Z2312 45) u61 61),Z3462⟩,⟨⟨(R Z295 u72 72),Z5784,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1556 29),(R Z7733 u40 40),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2506 113),Z3762⟩,⟨⟨(R u12 Z569 12),Z6208,(R u12 Z569 12),(R u12 Z569 12)⟩,Z1849,(R u84 Z2667 84),Z4247⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z6588,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,Z2157,Z2991,(R (R Z4682 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5556 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1406,(R Z7147 u40 40),Z1406,Z1406⟩,(R u45 Z2334 45),Z3531⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5844 u60 60) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z7774 u40 40),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2525 49),Z3830⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6284,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1924,Z2763,(R (R Z4412 u60 60) u124 124)⟩,⟨⟨(R Z1116 u24 24),Z6656,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2186,(R (R Z3046 u124 124) u127 127),(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5622 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1471 29),(R Z7354 u40 40),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2383 45),Z3632⟩,⟨⟨(R u12 Z475 12),(R Z5988 u68 68),(R u12 Z475 12),(R u12 Z475 12)⟩,Z1756,(R u113 Z2558 113),Z3877⟩,⟨⟨Z776,(R Z6420 u40 40),Z776,Z776⟩,Z1972,(R u63 Z2802 63),(R (R Z4522 u96 96) u103 103)⟩,⟨⟨Z1200,(R Z6766 u68 68),Z1200,Z1200⟩,Z2229,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5220⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5705 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1503 29),(R Z7589 u40 40),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2458 u16 16) u64 64),Z3707⟩,⟨⟨(R u12 Z522 12),Z6068,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1815,(R u113 Z2613 113),Z4175⟩,⟨⟨(R u84 Z920 84),Z6533,(R u84 Z920 84),(R u84 Z920 84)⟩,(R (R Z2081 u72 72) u103 103),(R u128 Z2883 128),Z4599⟩,⟨⟨Z1327,(R Z6849 u68 68),Z1327,Z1327⟩,(R u12 Z2260 12),Z3337,(R Z5420 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5518 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1369,(R Z7010 u40 40),Z1369,Z1369⟩,(R u109 Z2316 109),Z3488⟩,⟨⟨Z300,(R (R Z5799 u60 60) u124 124),Z300,Z300⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z7742 u40 40),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2510 113),Z3769⟩,⟨⟨(R u12 Z579 12),Z6224,(R u12 Z579 12),(R u12 Z579 12)⟩,Z1858,(R u49 Z2682 49),(R Z4327 u96 96)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R Z6604 u40 40),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,Z2162,(R Z2996 u124 124),(R (R Z4699 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5570,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1410,(R Z7180 u40 40),Z1410,Z1410⟩,(R u45 Z2338 45),Z3564⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R Z5857 u60 60) u124 124),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7798 u40 40),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2530 49),Z3850⟩,⟨⟨(R Z693 u16 16),Z6366,(R Z693 u16 16),(R Z693 u16 16)⟩,(R Z1948 u40 40),Z2775,(R Z4439 u103 103)⟩,⟨⟨(R u88 Z1134 88),Z6676,(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2197,(R (R Z3050 u124 124) u127 127),(R (R Z5154 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5639,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1484 93),(R Z7493 u40 40),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2393 45),Z3642⟩,⟨⟨Z495,(R Z5996 u68 68),Z495,Z495⟩,Z1762,(R u49 Z2578 49),Z3881⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z6436,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,Z1989,(R Z2836 u103 103),(R Z4534 u96 96)⟩,⟨⟨(R u88 (R u84 Z1240 84) 88),(R (R Z6798 u40 40) u68 68),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,Z2233,(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128),(R (R Z5255 u60 60) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z5725 u96 96) u103 103),Z247,Z247⟩,⟨(R u29 Z1508 29),(R Z7608 u40 40),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u128 (R u80 Z2471 80) 128),Z3719⟩,⟨⟨Z555,Z6092,Z555,Z555⟩,Z1821,(R u113 Z2617 113),Z4183⟩,⟨⟨Z926,(R Z6540 u40 40),Z926,Z926⟩,(R u45 Z2095 45),Z2893,(R Z4627 u103 103)⟩,⟨⟨Z1341,(R (R Z6858 u40 40) u68 68),Z1341,Z1341⟩,Z2273,Z3395,Z5439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5534 u96 96) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1383,Z7029,Z1383,Z1383⟩,(R u109 Z2323 109),Z3495⟩,⟨⟨(R u8 Z308 8),(R Z5819 u103 103),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1590 93),(R Z7746 u40 40),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2514 113),Z3794⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z6252,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,(R Z1867 u68 68),Z2734,(R (R Z4359 u60 60) u124 124)⟩,⟨⟨(R u29 Z1044 29),(R Z6616 u40 40),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2177,(R u63 Z3011 63),(R (R Z4711 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5584 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1414,(R Z7265 u40 40),Z1414,Z1414⟩,(R u109 Z2358 109),Z3613⟩,⟨⟨(R u65 Z434 65),(R Z5874 u68 68),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7810 u40 40),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2550 113),Z3857⟩,⟨⟨(R u80 Z710 80),Z6376,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1960,Z2782,(R (R Z4458 u60 60) u124 124)⟩,⟨⟨Z1167,Z6684,Z1167,Z1167⟩,Z2209,(R u109 (R u93 Z3151 93) 109),(R Z5166 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5650 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1489 93),(R Z7539 u40 40),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2397 45),Z3654⟩,⟨⟨(R Z507 u76 76),(R Z6004 u68 68),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1786,(R u49 Z2588 49),Z3886⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6500,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1999 u40 40),Z2840,(R (R (R Z4544 u60 60) u96 96) u124 124)⟩,⟨⟨(R u93 Z1281 93),(R Z6813 u68 68),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2238,Z3317,Z5279⟩⟩,⟨⟨⟨(R u8 Z263 8),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1532 93),(R Z7689 u40 40),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u80 Z2479 80),Z3735⟩,⟨⟨(R Z559 u76 76),(R Z6140 u40 40),(R Z559 u76 76),(R Z559 u76 76)⟩,Z1828,(R (R Z2650 u20 20) u60 60),(R Z4223 u103 103)⟩,⟨⟨(R Z959 u20 20),Z6552,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 Z2122 109),(R u113 Z2933 113),(R (R (R Z4639 u60 60) u103 103) u124 124)⟩,⟨⟨Z1349,(R Z6863 u68 68),Z1349,Z1349⟩,(R (R Z2292 u76 76) u124 124),Z3434,(R (R (R Z5461 u60 60) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5491 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1356,Z6901,Z1356,Z1356⟩,(R u45 Z2299 45),Z3456⟩,⟨⟨Z291,Z5777,Z291,Z291⟩,⟨Z1553,(R Z7709 u40 40),Z1553,Z1553⟩,(R u49 Z2497 49),Z3759⟩,⟨⟨Z564,Z6184,Z564,Z564⟩,(R Z1840 u40 40),Z2660,(R (R Z4243 u60 60) u124 124)⟩,⟨⟨(R u84 Z970 84),Z6576,(R u84 Z970 84),(R u84 Z970 84)⟩,Z2152,Z2979,(R (R Z4663 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5548 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1396,(R Z7129 u40 40),Z1396,Z1396⟩,(R u45 Z2331 45),Z3505⟩,⟨⟨Z343,(R (R (R Z5832 u60 60) u103 103) u124 124),Z343,Z343⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7771 u40 40),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2522,Z3823⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6272,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R u109 Z1905 109),Z2754,Z4402⟩,⟨⟨Z1101,Z6640,Z1101,Z1101⟩,Z2183,(R Z3023 u60 60),Z5106⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z7323,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,(R u109 Z2363 109),Z3618⟩,⟨⟨(R u12 Z463 12),(R Z5968 u68 68),(R u12 Z463 12),(R u12 Z463 12)⟩,Z1749,(R u113 Z2555 113),Z3874⟩,⟨⟨(R u80 Z755 80),Z6408,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1968,(R u63 Z2796 63),(R (R Z4504 u60 60) u124 124)⟩,⟨⟨(R u88 Z1181 88),(R (R Z6756 u40 40) u68 68),(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2223,Z3209,(R (R Z5190 u60 60) u124 124)⟩⟩,⟨⟨⟨Z194,(R Z5683 u103 103),Z194,Z194⟩,⟨(R u93 Z1499 93),(R Z7544 u40 40),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2435,Z3680⟩,⟨⟨(R u12 Z516 12),(R Z6024 u68 68),(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1812 u103 103),(R u113 Z2603 113),(R Z4159 u103 103)⟩,⟨⟨Z883,Z6520,Z883,Z883⟩,(R (R Z2078 u72 72) u103 103),(R u128 Z2877 128),Z4583⟩,⟨⟨Z1321,(R Z6842 u68 68),Z1321,Z1321⟩,(R u12 Z2251 12),Z3331,(R (R Z5300 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5506 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1360,(R Z6984 u40 40),Z1360,Z1360⟩,(R u109 Z2313 109),Z3463⟩,⟨⟨(R Z296 u72 72),(R (R Z5786 u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7734,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2507 113),Z3763⟩,⟨⟨(R u12 Z573 12),Z6212,(R u12 Z573 12),(R u12 Z573 12)⟩,Z1850,(R u84 Z2670 84),Z4313⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z6592,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,Z2158,(R Z2993 u124 124),(R (R Z4683 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5560 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1407,(R Z7148 u40 40),Z1407,Z1407⟩,(R u45 Z2335 45),Z3536⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5847 u60 60) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7776,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2526 49),Z3837⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6288,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1943,Z2768,Z4414⟩,⟨⟨(R Z1119 u24 24),Z6660,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2187,(R (R Z3047 u124 124) u127 127),(R (R Z5124 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5628 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1475 29),(R Z7362 u40 40),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u45 Z2384 45),Z3633⟩,⟨⟨Z484,(R Z5989 u68 68),Z484,Z484⟩,Z1759,Z2575,Z3878⟩,⟨⟨(R u80 Z807 80),Z6424,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1973,Z2803,(R (R Z4523 u96 96) u103 103)⟩,⟨⟨(R u88 (R u84 Z1228 84) 88),(R Z6770 u68 68),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,Z2230,(R u128 Z3304 128),Z5229⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1504 29),(R Z7597 u40 40),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3708⟩,⟨⟨Z550,Z6074,Z550,Z550⟩,(R Z1817 u103 103),(R u113 Z2614 113),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨(R u84 Z922 84),Z6536,(R u84 Z922 84),(R u84 Z922 84)⟩,(R Z2082 u72 72),(R u128 (R u88 Z2884 88) 128),Z4607⟩,⟨⟨Z1333,(R Z6850 u68 68),Z1333,Z1333⟩,(R Z2263 u60 60),Z3339,Z5424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5521 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1370,(R Z7012 u40 40),Z1370,Z1370⟩,(R u109 Z2319 109),Z3489⟩,⟨⟨(R u8 Z303 8),(R (R Z5804 u60 60) u124 124),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u29 Z1567 29),(R Z7743 u40 40),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2511 113),Z3771⟩,⟨⟨(R u12 Z580 12),Z6228,(R u12 Z580 12),(R u12 Z580 12)⟩,Z1861,(R u113 Z2708 113),Z4342⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R Z6606 u40 40),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,Z2170,Z2997,(R (R Z4700 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5574 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1411,(R Z7207 u40 40),Z1411,Z1411⟩,(R u45 Z2339 45),Z3575⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R Z5860 u60 60) u124 124),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7799 u40 40),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2531 49),Z3854⟩,⟨⟨(R Z694 u16 16),Z6368,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1951,Z2776,Z4442⟩,⟨⟨(R u88 Z1135 88),Z6680,(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z2198,(R Z3051 u127 127),Z5159⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5644 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1485 93),(R Z7514 u40 40),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u63 (R u45 Z2394 45) 63),Z3644⟩,⟨⟨Z502,(R (R Z5998 u40 40) u68 68),Z502,Z502⟩,Z1763,(R u49 Z2579 49),Z3883⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z6440,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,Z1990,(R (R Z2837 u103 103) u127 127),(R (R (R Z4541 u60 60) u96 96) u124 124)⟩,⟨⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R Z6801 u68 68),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,Z2235,(R u128 (R (R Z3314 u96 96) u127 127) 128),(R Z5261 u96 96)⟩⟩,⟨⟨⟨(R u8 Z250 8),(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u29 Z1509 29),(R Z7609 u40 40),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u80 Z2476 80),Z3722⟩,⟨⟨Z556,Z6104,Z556,Z556⟩,Z1822,Z2626,Z4194⟩,⟨⟨Z934,Z6541,Z934,Z934⟩,(R u109 Z2110 109),(R u49 Z2895 49),(R Z4630 u103 103)⟩,⟨⟨Z1345,(R (R Z6859 u40 40) u68 68),Z1345,Z1345⟩,Z2279,Z3405,(R (R Z5440 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5535 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1386,(R Z7045 u40 40),Z1386,Z1386⟩,(R u109 Z2325 109),Z3496⟩,⟨⟨(R u8 Z309 8),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u93 Z1591 93),Z7748,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2515 113),Z3797⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z6256,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,(R Z1869 u68 68),Z2743,(R (R Z4360 u60 60) u124 124)⟩,⟨⟨(R u93 Z1070 93),(R Z6620 u40 40),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2178,(R u63 Z3012 63),(R (R Z4722 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5588,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u12 Z1416 12),(R Z7268 u40 40),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u109 Z2359 109),Z3614⟩,⟨⟨(R u65 Z441 65),Z5902,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1712,(R Z7813 u40 40),Z1712,Z1712⟩,(R u113 Z2551 113),Z3861⟩,⟨⟨Z722,Z6384,Z722,Z722⟩,Z1961,Z2783,(R (R Z4459 u60 60) u124 124)⟩,⟨⟨(R Z1169 u24 24),Z6696,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2211,(R (R Z3180 u61 61) u64 64),(R (R (R Z5169 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1492 93),(R Z7540 u40 40),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3656⟩,⟨⟨(R Z508 u76 76),(R Z6008 u68 68),(R Z508 u76 76),(R Z508 u76 76)⟩,Z1788,(R u49 Z2589 49),(R (R Z3963 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6504 u40 40),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2001 u40 40),Z2841,(R Z4546 u96 96)⟩,⟨⟨(R u93 Z1286 93),(R (R Z6831 u40 40) u68 68),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2242,Z3319,(R (R Z5282 u60 60) u124 124)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5747 u60 60) u96 96) u124 124),Z267,Z267⟩,⟨(R u93 Z1533 93),(R Z7697 u40 40),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u128 (R u80 Z2480 80) 128),Z3737⟩,⟨⟨(R Z560 u76 76),Z6144,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1832,(R Z2651 u20 20),Z4227⟩,⟨⟨(R Z960 u20 20),Z6556,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2136,Z2946,(R (R (R Z4640 u60 60) u103 103) u124 124)⟩,⟨⟨Z1350,(R Z6864 u68 68),Z1350,Z1350⟩,(R (R Z2293 u76 76) u124 124),Z3451,(R (R Z5470 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5496 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1357,Z6906,Z1357,Z1357⟩,(R u45 Z2301 45),Z3458⟩,⟨⟨Z293,(R (R Z5780 u60 60) u124 124),Z293,Z293⟩,⟨(R u29 Z1554 29),(R Z7710 u40 40),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2502 49),Z3760⟩,⟨⟨(R u12 Z567 12),Z6192,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1845,(R u84 Z2661 84),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨(R u84 Z971 84),Z6580,(R u84 Z971 84),(R u84 Z971 84)⟩,Z2154,Z2989,(R (R Z4664 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5549,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1400,(R Z7145 u40 40),Z1400,Z1400⟩,(R u45 Z2332 45),Z3506⟩,⟨⟨(R Z347 u72 72),(R (R (R Z5835 u60 60) u103 103) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7772 u40 40),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2523 49),Z3826⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6276,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u109 Z1906 109),Z2757,Z4406⟩,⟨⟨Z1112,Z6644,Z1112,Z1112⟩,Z2184,Z3041,Z5108⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5611,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1468 29),(R Z7324 u40 40),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2364 109),Z3619⟩,⟨⟨(R u12 Z471 12),(R Z5976 u68 68),(R u12 Z471 12),(R u12 Z471 12)⟩,Z1751,(R u113 Z2556 113),Z3875⟩,⟨⟨(R u80 Z756 80),Z6412,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1969,Z2797,(R Z4515 u96 96)⟩,⟨⟨(R u88 Z1184 88),(R Z6757 u68 68),(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2224,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5216⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1501 29),Z7559,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2456 u40 40) u64 64),Z3684⟩,⟨⟨(R u12 Z518 12),Z6040,(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1813 u103 103),(R u113 Z2604 113),Z4162⟩,⟨⟨(R Z906 u20 20),Z6524,(R Z906 u20 20),(R Z906 u20 20)⟩,(R (R Z2079 u72 72) u103 103),(R u128 (R u88 Z2881 88) 128),(R Z4591 u103 103)⟩,⟨⟨Z1322,(R Z6843 u68 68),Z1322,Z1322⟩,(R u12 Z2255 12),Z3333,(R (R Z5307 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5513 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1362,(R Z6993 u40 40),Z1362,Z1362⟩,(R u109 Z2314 109),Z3464⟩,⟨⟨(R Z297 u72 72),(R Z5790 u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1564 29),Z7735,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2508 113),Z3764⟩,⟨⟨(R u12 Z574 12),Z6216,(R u12 Z574 12),(R u12 Z574 12)⟩,Z1852,(R u84 Z2673 84),Z4314⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z6596,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,Z2159,(R Z2994 u124 124),(R (R Z4684 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1408,(R Z7150 u40 40),Z1408,Z1408⟩,(R u45 Z2336 45),Z3540⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5850 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7789,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2527 49),Z3847⟩,⟨⟨Z671,Z6360,Z671,Z671⟩,(R Z1945 u40 40),Z2772,Z4431⟩,⟨⟨(R u88 Z1124 88),Z6664,(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z2188,(R (R Z3048 u124 124) u127 127),(R (R Z5135 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1477 29),(R Z7370 u40 40),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u63 (R u45 Z2385 45) 63),Z3639⟩,⟨⟨Z491,(R Z5992 u68 68),Z491,Z491⟩,Z1760,(R u49 Z2576 49),Z3879⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z6428,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,Z1974,(R u63 Z2807 63),(R Z4527 u96 96)⟩,⟨⟨(R u88 Z1231 88),(R (R Z6771 u40 40) u68 68),(R u88 Z1231 88),(R u88 Z1231 88)⟩,Z2231,(R u128 (R (R Z3311 u124 124) u127 127) 128),(R (R Z5232 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5717 u96 96) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1506 29),(R Z7605 u40 40),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3710⟩,⟨⟨Z551,Z6076,Z551,Z551⟩,Z1818,(R u113 Z2615 113),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨(R u84 Z923 84),(R Z6537 u40 40),(R u84 Z923 84),(R u84 Z923 84)⟩,Z2083,(R u88 Z2885 88),(R (R Z4611 u60 60) u124 124)⟩,⟨⟨Z1336,(R (R Z6856 u40 40) u68 68),Z1336,Z1336⟩,Z2269,Z3393,(R (R Z5428 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5529 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1378,(R Z7013 u40 40),Z1378,Z1378⟩,(R u109 Z2320 109),Z3491⟩,⟨⟨(R u8 Z304 8),(R (R Z5811 u60 60) u124 124),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z7744 u40 40),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2512 113),Z3774⟩,⟨⟨(R u12 Z581 12),Z6240,(R u12 Z581 12),(R u12 Z581 12)⟩,Z1865,(R u113 Z2713 113),Z4350⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R Z6608 u40 40),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,Z2171,(R Z2998 u124 124),(R (R Z4709 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5578 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1412,(R Z7240 u40 40),Z1412,Z1412⟩,(R u109 Z2356 109),Z3589⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R Z5866 u60 60) u124 124),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7805 u40 40),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2532 49),Z3855⟩,⟨⟨(R Z695 u16 16),(R Z6370 u40 40),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1956,Z2777,Z4455⟩,⟨⟨Z1146,Z6681,Z1146,Z1146⟩,Z2199,(R u109 (R u93 Z3141 93) 109),(R (R Z5162 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5647 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1486 93),(R Z7523 u40 40),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2395 45),Z3649⟩,⟨⟨Z504,(R (R Z6000 u40 40) u68 68),Z504,Z504⟩,Z1765,(R u49 Z2586 49),Z3884⟩,⟨⟨Z830,Z6444,Z830,Z830⟩,Z1996,(R (R Z2838 u103 103) u127 127),(R (R (R Z4542 u60 60) u96 96) u124 124)⟩,⟨⟨Z1254,(R Z6809 u68 68),Z1254,Z1254⟩,Z2236,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R (R (R Z5265 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z5730 u96 96) u103 103),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u29 Z1510 29),(R Z7610 u40 40),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u128 (R u80 Z2477 80) 128),Z3729⟩,⟨⟨Z557,Z6128,Z557,Z557⟩,Z1826,Z2628,Z4198⟩,⟨⟨Z936,Z6544,Z936,Z936⟩,(R u109 Z2116 109),(R Z2916 u61 61),(R (R (R Z4637 u60 60) u103 103) u124 124)⟩,⟨⟨Z1346,(R (R Z6860 u40 40) u68 68),Z1346,Z1346⟩,(R Z2290 u76 76),Z3410,(R (R Z5451 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1389,(R Z7060 u40 40),Z1389,Z1389⟩,(R u109 Z2326 109),Z3498⟩,⟨⟨(R u8 Z310 8),(R Z5821 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u93 Z1593 93),Z7761,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2518 113),Z3799⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6260,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R Z1870 u68 68),Z2748,Z4362⟩,⟨⟨(R u93 Z1076 93),(R Z6624 u40 40),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2179,(R u63 Z3016 63),(R (R Z4723 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5594,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u12 Z1419 12),(R Z7269 u40 40),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u109 Z2360 109),Z3615⟩,⟨⟨(R u65 Z446 65),(R Z5956 u68 68),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1723,Z7825,Z1723,Z1723⟩,(R u113 Z2552 113),Z3866⟩,⟨⟨Z724,Z6388,Z724,Z724⟩,Z1962,Z2785,(R (R Z4460 u60 60) u124 124)⟩,⟨⟨(R Z1172 u24 24),Z6704,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2212,(R (R Z3181 u61 61) u64 64),(R (R Z5175 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5669 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1493 93),(R Z7541 u40 40),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2409 109),Z3671⟩,⟨⟨(R Z509 u76 76),(R Z6012 u68 68),(R Z509 u76 76),(R Z509 u76 76)⟩,Z1789,(R u49 Z2590 49),Z4138⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6508,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2067,(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z4559 u103 103)⟩,⟨⟨(R u93 Z1287 93),(R Z6839 u68 68),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2244,Z3320,(R Z5286 u103 103)⟩⟩,⟨⟨⟨Z281,(R (R (R Z5750 u60 60) u96 96) u124 124),Z281,Z281⟩,⟨(R u93 Z1534 93),(R Z7705 u40 40),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u128 (R u80 Z2481 80) 128),Z3741⟩,⟨⟨(R Z561 u76 76),Z6148,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1833,(R (R Z2652 u20 20) u60 60),Z4238⟩,⟨⟨Z962,Z6564,Z962,Z962⟩,Z2145,Z2965,(R Z4642 u103 103)⟩,⟨⟨Z1353,(R Z6875 u68 68),Z1353,Z1353⟩,(R (R Z2294 u76 76) u124 124),Z3452,(R (R Z5478 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5500 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1358,Z6910,Z1358,Z1358⟩,(R u45 Z2302 45),Z3460⟩,⟨⟨(R Z294 u72 72),(R (R Z5783 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1555 29),Z7725,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2505 49),Z3761⟩,⟨⟨(R u12 Z568 12),Z6200,(R u12 Z568 12),(R u12 Z568 12)⟩,Z1846,(R u84 Z2664 84),Z4246⟩,⟨⟨Z988,Z6584,Z988,Z988⟩,Z2156,Z2990,Z4666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5553,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1403,(R Z7146 u40 40),Z1403,Z1403⟩,(R u45 Z2333 45),Z3528⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5840 u60 60) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7773 u40 40),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2524 49),Z3829⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6280,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R Z1920 u103 103),Z2762,(R (R Z4410 u60 60) u124 124)⟩,⟨⟨Z1114,Z6648,Z1114,Z1114⟩,Z2185,Z3045,Z5109⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5614 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1470 29),(R Z7345 u40 40),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2365 109),Z3620⟩,⟨⟨(R u12 Z472 12),(R Z5980 u68 68),(R u12 Z472 12),(R u12 Z472 12)⟩,Z1755,(R u113 Z2557 113),Z3876⟩,⟨⟨(R u80 Z759 80),Z6416,(R u80 Z759 80),(R u80 Z759 80)⟩,Z1971,(R u63 Z2801 63),(R Z4519 u96 96)⟩,⟨⟨Z1193,(R Z6759 u68 68),Z1193,Z1193⟩,Z2225,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5702 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1502 29),(R Z7580 u40 40),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2457 u16 16) u40 40),Z3688⟩,⟨⟨(R u12 Z519 12),Z6060,(R u12 Z519 12),(R u12 Z519 12)⟩,(R Z1814 u103 103),(R u113 Z2612 113),Z4163⟩,⟨⟨(R Z907 u20 20),Z6528,(R Z907 u20 20),(R Z907 u20 20)⟩,(R (R Z2080 u72 72) u103 103),(R u88 Z2882 88),Z4595⟩,⟨⟨Z1323,(R (R Z6848 u40 40) u68 68),Z1323,Z1323⟩,(R u12 Z2257 12),Z3335,(R (R Z5310 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1368,(R Z7009 u40 40),Z1368,Z1368⟩,(R u109 Z2315 109),Z3465⟩,⟨⟨(R Z299 u72 72),(R (R (R Z5793 u60 60) u103 103) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1565 29),(R Z7741 u40 40),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2509 113),Z3767⟩,⟨⟨(R u12 Z575 12),Z6220,(R u12 Z575 12),(R u12 Z575 12)⟩,Z1855,(R Z2675 u124 124),(R Z4326 u96 96)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z6602 u40 40),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,Z2160,(R Z2995 u124 124),(R (R Z4698 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5569 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1409,Z7165,Z1409,Z1409⟩,(R u45 Z2337 45),Z3543⟩,⟨⟨(R u8 Z354 8),(R (R Z5854 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7797 u40 40),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2529 49),Z3849⟩,⟨⟨(R Z692 u16 16),Z6364,(R Z692 u16 16),(R Z692 u16 16)⟩,(R Z1946 u40 40),Z2774,Z4435⟩,⟨⟨(R u88 Z1133 88),Z6668,(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2189,(R Z3049 u124 124),(R (R (R Z5145 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5635 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u29 Z1483 29) u61 61),Z7390,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u45 Z2386 45),Z3641⟩,⟨⟨Z492,(R Z5993 u68 68),Z492,Z492⟩,Z1761,(R u49 Z2577 49),Z3880⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z6432,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,Z1976,(R (R Z2834 u103 103) u127 127),(R Z4531 u96 96)⟩,⟨⟨(R u88 (R u84 Z1234 84) 88),(R Z6774 u68 68),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,Z2232,(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128),(R (R Z5244 u60 60) u124 124)⟩⟩,⟨⟨⟨Z244,(R (R (R Z5722 u60 60) u96 96) u124 124),Z244,Z244⟩,⟨(R u29 Z1507 29),(R Z7607 u40 40),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3716⟩,⟨⟨Z554,Z6080,Z554,Z554⟩,Z1820,(R u113 Z2616 113),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨(R u84 Z924 84),(R Z6538 u40 40),(R u84 Z924 84),(R u84 Z924 84)⟩,(R u45 Z2084 45),(R u128 (R u88 Z2886 88) 128),(R Z4623 u103 103)⟩,⟨⟨Z1337,(R (R Z6857 u40 40) u68 68),Z1337,Z1337⟩,Z2270,Z3394,(R Z5435 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5533 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1380,(R Z7014 u40 40),Z1380,Z1380⟩,(R u109 Z2322 109),Z3493⟩,⟨⟨(R u8 Z307 8),(R (R Z5814 u60 60) u124 124),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z7745 u40 40),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2513 113),Z3793⟩,⟨⟨(R u12 Z585 12),Z6244,(R u12 Z585 12),(R u12 Z585 12)⟩,(R Z1866 u68 68),(R u113 Z2719 113),(R (R Z4357 u60 60) u124 124)⟩,⟨⟨Z1042,(R Z6610 u40 40),Z1042,Z1042⟩,Z2176,Z2999,(R (R Z4710 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5581 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1413,(R Z7257 u40 40),Z1413,Z1413⟩,(R u109 Z2357 109),Z3594⟩,⟨⟨Z429,(R (R Z5869 u60 60) u124 124),Z429,Z429⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7809 u40 40),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2549 113),Z3856⟩,⟨⟨(R u80 Z708 80),(R Z6372 u40 40),(R u80 Z708 80),(R u80 Z708 80)⟩,Z1957,Z2780,(R (R Z4457 u60 60) u124 124)⟩,⟨⟨Z1148,Z6682,Z1148,Z1148⟩,Z2203,(R u109 (R u93 Z3150 93) 109),Z5163⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5648,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1488 93),(R Z7531 u40 40),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u63 (R u45 Z2396 45) 63),Z3651⟩,⟨⟨(R Z506 u76 76),(R Z6001 u68 68),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1770,(R u49 Z2587 49),Z3885⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6496,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1998 u40 40),(R (R Z2839 u103 103) u127 127),(R (R (R Z4543 u60 60) u96 96) u124 124)⟩,⟨⟨(R u29 Z1255 29),(R (R Z6810 u40 40) u68 68),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2237,(R u128 (R (R Z3316 u96 96) u124 124) 128),(R (R Z5274 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u8 Z262 8),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1531 93),Z7625,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u128 Z2478 128),Z3733⟩,⟨⟨Z558,Z6132,Z558,Z558⟩,Z1827,(R Z2649 u60 60),(R Z4222 u103 103)⟩,⟨⟨(R Z958 u20 20),Z6548,(R Z958 u20 20),(R Z958 u20 20)⟩,(R u109 Z2121 109),(R u113 Z2921 113),(R (R (R Z4638 u60 60) u103 103) u124 124)⟩,⟨⟨Z1347,(R (R Z6861 u40 40) u68 68),Z1347,Z1347⟩,(R (R Z2291 u76 76) u124 124),Z3412,(R (R Z5456 u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5540 u96 96),Z35,Z35⟩,⟨Z1392,(R Z7087 u40 40),Z1392,Z1392⟩,(R u109 Z2328 109),Z3500⟩,⟨⟨Z320,(R (R (R Z5825 u60 60) u103 103) u124 124),Z320,Z320⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7769 u40 40),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u113 Z2519 113),Z3800⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6264 u40 40),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1871,Z2749,(R Z4378 u96 96)⟩,⟨⟨Z1091,Z6632,Z1091,Z1091⟩,Z2180,(R u63 Z3017 63),(R (R Z4724 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5595 u60 60) u124 124),Z88,Z88⟩,⟨(R u12 Z1425 12),Z7285,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u109 Z2361 109),Z3616⟩,⟨⟨Z455,(R Z5960 u68 68),Z455,Z455⟩,⟨Z1735,Z7835,Z1735,Z1735⟩,(R u113 Z2553 113),Z3868⟩,⟨⟨(R Z747 u16 16),Z6392,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1963,Z2787,(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R u88 Z1178 88),(R (R Z6723 u40 40) u68 68),(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z2217,(R (R Z3182 u61 61) u64 64),(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z5677 u60 60) u124 124),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u93 Z1495 93),(R Z7542 u40 40),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2412 109),Z3672⟩,⟨⟨(R Z511 u76 76),(R Z6016 u68 68),(R Z511 u76 76),(R Z511 u76 76)⟩,Z1799,(R u49 Z2591 49),(R Z4146 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6512,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2068,(R u128 (R u88 Z2875 88) 128),(R (R Z4579 u60 60) u124 124)⟩,⟨⟨(R u93 Z1293 93),(R (R Z6840 u40 40) u68 68),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u12 Z2246 12),Z3325,(R (R (R Z5289 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨Z282,(R (R (R Z5765 u60 60) u103 103) u124 124),Z282,Z282⟩,⟨(R u93 Z1535 93),(R Z7707 u40 40),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2490 49),Z3756⟩,⟨⟨(R Z562 u76 76),Z6172,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1834,(R (R Z2653 u20 20) u60 60),Z4239⟩,⟨⟨(R u84 Z967 84),(R Z6570 u40 40),(R u84 Z967 84),(R u84 Z967 84)⟩,Z2150,(R Z2970 u60 60),Z4659⟩,⟨⟨Z1354,(R Z6876 u68 68),Z1354,Z1354⟩,(R u45 Z2297 45),Z3454,(R Z5482 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17309 ok17309)
