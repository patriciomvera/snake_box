import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s32623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 8707745999584586399782) (lf 57349)) (node (lf 1677893641) (lf 94567664025616) (lf 1677893641) (lf 1677893641)) (node (lf 4228309023) (lf 1130484879457419272) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 1130534361642156102) (lf 942181) (lf 942181))) (node (node (lf 13356032135) (lf 878288798419763216) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 116558433779736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528713) (lf 1130494775464869902) (lf 4899528713) (lf 4899528713)) (node (lf 1908841) (lf 7674728314962298044424) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 864777994370547742) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 864777998329970718) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416017) (lf 1153006726825377814) (lf 5436416017) (lf 5436416017)) (node (lf 13798700558169410289718) (lf 107762072190996) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 83418980732527781374738436) (lf 12885426211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424633258023) (lf 123153758814254) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549291054145634376) (lf 1062940781927301158) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3408145) (lf 140748629475366) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335431) (lf 3490139) (lf 9445624775231123537968) (lf 1335431)) (node (lf 1269907) (lf 7822239221555506102288) (lf 1269907) (lf 1269907)) (node (lf 11806492703664571351088) (lf 1130517864806744072) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1925315) (lf 1130534363923857512) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370119) (lf 9664225296) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637733513) (lf 94568469331996) (lf 15637733513) (lf 15637733513)) (node (lf 114912455614601) (lf 1153059502846640142) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 9445408582657800060940) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 954857684640227372) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605713) (lf 11543101484) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 16845946950) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 8707908119275567382548) (lf 2056435) (lf 2056435))) (node (node (lf 117110136283269) (lf 963886874261880899) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558553) (lf 1008905281033994292) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 1130517867491098672) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 15972810808) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 8560226107782356140102) (lf 2483200005)) (node (lf 10551960965571011592206) (lf 9664708624) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 10403020812) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 78074452492296) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 900809545872900120) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 109961632350236) (lf 11611234443) (lf 11611234443)) (node (lf 14027415749) (lf 936833944576983060) (lf 14027415749) (lf 14027415749)) (node (lf 16040935654) (lf 9445480640251838119948) (lf 16040935654) (lf 16040935654))) (node (node (lf 97316511015053) (lf 864790095440904244) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282388627) (lf 116559775957036) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 17181925504) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8658083937) (lf 792716001547780118) (lf 8658083937) (lf 8658083937))) (node (node (lf 47832447049751) (lf 1032259) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 109964048269376) (lf 1564843) (lf 1564843)) (node (lf 1843421) (lf 127553751547960) (lf 1843421) (lf 1843421)) (node (lf 3244331) (lf 134153707094086) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 963853888912736280) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 1130533258238197772) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 108860778528776) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 819744752848519196) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651620) (lf 864777994169073694) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970471896088716) (lf 85222217941014) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679253) (lf 129751902421006) (lf 7852679253) (lf 7852679253))) (node (node (lf 3422740499) (lf 900827140072210486) (lf 3422740499) (lf 3422740499)) (node (lf 103915996881045) (lf 954868679756480558) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951430) (lf 1098968479434702884) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3482023) (lf 127554355527716) (lf 3482023) (lf 3482023))) (node (node (lf 118208171532423) (lf 7084252365015470014480) (lf 118208171532423) (lf 118208171532423)) (node (lf 499765) (lf 117661971955796) (lf 499765) (lf 499765)) (node (lf 15101321431) (lf 1130533261996294212) (lf 15101321431) (lf 15101321431)) (node (lf 3391803) (lf 140753327095916) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155655) (lf 3408207) (lf 8707908129171172032550) (lf 155655)) (node (lf 84122707067016) (lf 864770297587679248) (lf 84122707067016) (lf 84122707067016)) (node (lf 8523341855) (lf 16845438984) (lf 8523341855) (lf 8523341855)) (node (lf 843843) (lf 1153059506604736582) (lf 843843) (lf 843843))) (node (node (lf 40133315338247) (lf 810737552788455440) (lf 40133315338247) (lf 40133315338247)) (node (lf 10846928735012479320070) (lf 963853891597418520) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 891797947900542990) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353597059760200) (lf 7674737322161552801800) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 25840603750407) (lf 963857187447791646) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049810471) (lf 116558836432926) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027399313) (lf 16845668388) (lf 14027399313) (lf 14027399313)) (node (lf 16577781943) (lf 130851816718356) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235091) (lf 105564056043584) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 7379562419573154644020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549291054011318296) (lf 1098969578946330662) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3195157) (lf 114361021104176) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1153029265336860728) (lf 1597579)) (node (lf 10478164980977407000588) (lf 7379562399781945344016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1153027620231151792) (lf 1071941932593037320) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8929278100447367282850) (lf 1130537662727225452) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778629) (lf 734172511369134104) (lf 10268778629) (lf 10268778629)) (node (lf 15637815433) (lf 954848888547033116) (lf 15637815433) (lf 15637815433)) (node (lf 128106595131529) (lf 10403086356) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693613) (lf 9395699724) (lf 7315693613) (lf 7315693613))) (node (node (lf 44531361898505) (lf 98966985670702) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751766673) (lf 98967589650476) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135043605) (lf 15570526312) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852630077) (lf 10066788374) (lf 7852630077) (lf 7852630077))) (node (node (lf 7822230218758660702340) (lf 116559172321364) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405158271937314840) (lf 105565330604086) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728667) (lf 1130533260654116912) (lf 1728667) (lf 1728667)) (node (lf 3178789) (lf 108864805060676) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 8707908152260916215888) (lf 10000343173)) (node (lf 105014031999119) (lf 711652307095502872) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940565910645915652) (lf 747682759690207244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 8707529810309797806088) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 954846689523949592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 116558702215196) (lf 1417261) (lf 1417261)) (node (lf 13624713357) (lf 1130533258775068692) (lf 13624713357) (lf 13624713357)) (node (lf 16040935654) (lf 9445795892225754628108) (lf 16040935654) (lf 16040935654))) (node (node (lf 114910844559503) (lf 954862087988478004) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325255864371) (lf 1008900882987483180) (lf 64325255864371) (lf 64325255864371)) (node (lf 7986667591) (lf 1130500274499485732) (lf 7986667591) (lf 7986667591)) (node (lf 17248821441) (lf 936831191234314262) (lf 17248821441) (lf 17248821441))) (node (node (lf 87421443301523) (lf 684626311284719632) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056371) (lf 116561118134336) (lf 2056371) (lf 2056371)) (node (lf 1810589) (lf 138004682096696) (lf 1810589) (lf 1810589)) (node (lf 3457327) (lf 129756331606096) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 29140078338053) (lf 7379508360984463310872) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035937878814244998) (lf 1107970729880502284) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 130851011411976) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988683) (lf 954852741669879836) (lf 11610988683) (lf 11610988683)) (node (lf 97318390243469) (lf 1008893184392413214) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747527) (lf 891797948437413910) (lf 7449747527) (lf 7449747527)) (node (lf 13724904574675183108148) (lf 140747018862606) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161191059) (lf 107214598553654) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675319574692) (lf 105561572507694) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553853078) (lf 1153059504323035172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178761) (lf 135250937036836) (lf 3178761) (lf 3178761))) (node (node (lf 7896026205551489900690) (lf 702640715162943504) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559221) (lf 123159664394326) (lf 12953559221) (lf 12953559221)) (node (lf 8657838175) (lf 1130537660042870852) (lf 8657838175) (lf 8657838175)) (node (lf 3350935) (lf 135256305746036) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3424599) (lf 891809487940681776) (lf 548883)) (node (lf 10268885128) (lf 1008885487811018768) (lf 10268885128) (lf 10268885128)) (node (lf 105565935550622) (lf 1130494775062216712) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892581) (lf 1130534362313244752) (lf 1892581) (lf 1892581))) (node (node (lf 9740205138888510980100) (lf 900809545336029200) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282290311) (lf 711654506118758428) (lf 12282290311) (lf 12282290311)) (node (lf 7047094345) (lf 1130531059349127182) (lf 7047094345) (lf 7047094345)) (node (lf 1908967) (lf 8707800026287440527368) (lf 1908967) (lf 1908967))) (node (node (lf 87420906365063) (lf 86869874860062) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957880799342247591950) (lf 123155906297886) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1728595) (lf 16845766704) (lf 1728595) (lf 1728595)) (node (lf 16577896681) (lf 6125057704176870785044) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339658901) (lf 954873085252239432) (lf 99516339658901) (lf 99516339658901)) (node (lf 855784546461073558) (lf 864790092957876276) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765570287955020955674) (lf 1153012774474874918) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3277079) (lf 134152230699056) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1153035862406725688) (lf 1089541)) (node (lf 103914386137229) (lf 7896107262643771342864) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 1130538755527983112) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1130538762373087342) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187435657) (lf 878296495538143256) (lf 110511187435657) (lf 110511187435657)) (node (lf 127554490237064) (lf 85770363060252) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044945627757707400) (lf 1130494775867523092) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307833233580) (lf 127552744914956) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 44533509398541) (lf 109964249595950) (lf 44533509398541) (lf 44533509398541)) (node (lf 3691421747) (lf 7822284272944942678060) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206597) (lf 15973179502) (lf 134705007206597) (lf 134705007206597)) (node (lf 1711438234393477180) (lf 127553416003606) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 17044108140563) (lf 117658683949142) (lf 17044108140563) (lf 17044108140563)) (node (lf 417835) (lf 900819989488533558) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1130538758212337712) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 130855037943876) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3277173) (lf 11074117765) (lf 11074117765)) (node (lf 999903581552459926) (lf 7822194189957278826520) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853765) (lf 85221546852364) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 7305586267904576503816) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740152582149) (lf 10201096216) (lf 24740152582149) (lf 24740152582149)) (node (lf 59926403964941) (lf 123155772080156) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906513037) (lf 1130538756333289492) (lf 15906513037) (lf 15906513037)) (node (lf 16577896691) (lf 90169483231246) (lf 16577896691) (lf 16577896691))) (node (node (lf 792713258540826760) (lf 12080021539) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339638464533) (lf 864791188308672558) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 1130511269615927332) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 9445669796933746163734) (lf 3195139) (lf 3195139))) (node (node (lf 100615985504407) (lf 7822104113566684741648) (lf 100615985504407) (lf 100615985504407)) (node (lf 9224227824150015983770) (lf 123158187999296) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 138005219033144) (lf 8523620447) (lf 8523620447)) (node (lf 3391797) (lf 140751448047696) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 10773348923200854310916) (lf 7896026202248525037592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 698139315632504846) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 7305658325498614562824) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293082253) (lf 85770363232284) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 98966650126366) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449698319) (lf 1044920335768289302) (lf 7449698319) (lf 7449698319)) (node (lf 16443547829) (lf 8560172033800502018062) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944596496403) (lf 954868679756480547) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 109959619084334) (lf 1499191) (lf 1499191)) (node (lf 5839167513) (lf 882796796832153638) (lf 5839167513) (lf 5839167513)) (node (lf 3326217) (lf 107763280150566) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 7084261372214724771856) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 137997836312584) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474257) (lf 1153059506470518852) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506497) (lf 9445525689442251440164) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3293529) (lf 7305793455477668479024) (lf 1204357)) (node (lf 221203) (lf 7822230214356251344912) (lf 221203) (lf 221203)) (node (lf 96718788228421268288241712) (lf 1130511267736879112) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990887) (lf 1153059507275825232) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 963859940119330832) (lf 84122371432583) (lf 84122371432583)) (node (lf 11208532105) (lf 711654511487467548) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614661) (lf 1098963530759962638) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 9445795890026731372552) (lf 7449976939) (lf 7449976939))) (node (node (lf 86871083442314) (lf 819749701120606252) (lf 86871083442314) (lf 86871083442314)) (node (lf 1450033) (lf 819749693805674540) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 13154607172) (lf 14295916691) (lf 14295916691)) (node (lf 17181884660) (lf 936830091722686484) (lf 17181884660) (lf 17181884660))) (node (node (lf 117110136316053) (lf 13423370312) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 900818889976905780) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 1130511270421233712) (lf 2056413) (lf 2056413)) (node (lf 3490077) (lf 13288128568) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 8560226106682844512324) (lf 4630585349)) (node (lf 990895282651873420) (lf 116557896908816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1614019) (lf 698139315498287116) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1153059509691744372) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 878301993096364056) (lf 1138699) (lf 1138699)) (node (lf 3154485291) (lf 100066027552796) (lf 3154485291) (lf 3154485291)) (node (lf 614411) (lf 137998641856532) (lf 614411) (lf 614411)) (node (lf 8523735143) (lf 135249326424076) (lf 8523735143) (lf 8523735143))) (node (node (lf 10035389090457605750796) (lf 548910) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92487031301390908245950482) (lf 109962706092076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990909030104334484) (lf 16509747227) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14093889002893308837950) (lf 140747555733526) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 47832447000599) (lf 15033172035) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548459) (lf 117659958689846) (lf 1548459) (lf 1548459)) (node (lf 761941) (lf 108862053597240) (lf 761941) (lf 761941)) (node (lf 3227943) (lf 114362497499206) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3342711) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 819738698689396760) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 936833944040112140) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 90169080578056) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887580933094851559428) (lf 107212585287704) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926672416781) (lf 6641602572536254922782) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472298791108) (lf 1130493676490096662) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16577880243) (lf 107761669537806) (lf 16577880243) (lf 16577880243))) (node (node (lf 936845489248239752) (lf 98964502765620) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93089501971846011145191444) (lf 1008906378532012078) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164759) (lf 1062939682415673380) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293443) (lf 11006312484) (lf 3293443) (lf 3293443))) (node (node (lf 118209782161559) (lf 5829873768000938803216) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575901) (lf 954873080621727816) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 936856485035114564) (lf 6376054815) (lf 6376054815)) (node (lf 3178809) (lf 140753058660456) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 15369347237) (lf 105563317338136) (lf 15369347237) (lf 15369347237)) (node (lf 5436416071) (lf 16845488142) (lf 5436416071) (lf 5436416071)) (node (lf 16577781959) (lf 891787497708126216) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537246853) (lf 86865915265054) (lf 10537246853) (lf 10537246853)) (node (lf 8707709974640019669132) (lf 819742002056183838) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407022094) (lf 1130534358420930582) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 69826975260759) (lf 90169885884436) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 29138736029701) (lf 963875879145463872) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339772698647) (lf 116556688949294) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510256201) (lf 936839992360697894) (lf 6510256201) (lf 6510256201)) (node (lf 3244301) (lf 129753513033766) (lf 3244301) (lf 3244301))) (node (node (lf 31337759301641) (lf 711647914417700880) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592303) (lf 1130480481410842632) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 1130531063107223622) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195205) (lf 792724797640802342) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 9445615762534310641702) (lf 155653)) (node (lf 3825410069) (lf 774698309201002512) (lf 3825410069) (lf 3825410069)) (node (lf 8523341879) (lf 1130485978969063432) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 1130537660177088582) (lf 827459) (lf 827459))) (node (node (lf 7305658333200028598407) (lf 774708755769425936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 954846692342661144) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 792718756098211854) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 8560172030501967134728) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 25840603766799) (lf 900806791725080606) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060967) (lf 7822320294045380313118) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510223377) (lf 1153059503383511062) (lf 6510223377) (lf 6510223377)) (node (lf 16577880279) (lf 108861583835156) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840614172431630340) (lf 12886237248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633258007) (lf 1032238) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549291054145634328) (lf 1130533259983028262) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3457297) (lf 11811618864) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597575) (lf 3539291) (lf 9445804919216218685488) (lf 1597575)) (node (lf 1269899) (lf 8264961079325340647440) (lf 1269899) (lf 1269899)) (node (lf 141300197744817) (lf 1130531058946473992) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925283) (lf 1130537662458789992) (lf 1925283) (lf 1925283))) (node (node (lf 13490004103) (lf 13087408144) (lf 13490004103) (lf 13490004103)) (node (lf 11879620745) (lf 774704906270769180) (lf 11879620745) (lf 11879620745)) (node (lf 128106595147913) (lf 698140415546802196) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 90169349013516) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854093) (lf 1008900885470511148) (lf 26939175854093) (lf 26939175854093)) (node (lf 1369121227842879504) (lf 94566456082476) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7852433477) (lf 13959913552) (lf 7852433477) (lf 7852433477)) (node (lf 2056427) (lf 9445831925420820168724) (lf 2056427) (lf 2056427))) (node (node (lf 6641530511650192507012) (lf 14228414548) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 12080627764) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 1044931880975925296) (lf 1826971) (lf 1826971)) (node (lf 3473695) (lf 16375513144) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 9445669823322025230406) (lf 4630683653)) (node (lf 10551960982613777399830) (lf 6346382606463792283672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565910847266882) (lf 16845471756) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443580645) (lf 7231763262812585050120) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 900803493190197272) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 900805695837372444) (lf 15772000427) (lf 15772000427)) (node (lf 15906513099) (lf 1130517865612050452) (lf 15906513099) (lf 15906513099)) (node (lf 16040935654) (lf 9002803818478277361676) (lf 16040935654) (lf 16040935654))) (node (node (lf 114908697059469) (lf 878307492533633076) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 954857687458938924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 747687708499165220) (lf 1761367) (lf 1761367)) (node (lf 8658083905) (lf 9076590800270807924758) (lf 8658083905) (lf 8658083905))) (node (node (lf 84023517546408279848181778) (lf 1597566) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1564827) (lf 900825487046672448) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 138004279394360) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 135253218738246) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 1400995) (lf 1008889885857529880) (lf 1400995) (lf 1400995)) (node (lf 127008023044231) (lf 1071941932861472780) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 114358336749576) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731940491) (lf 864780749122306076) (lf 9731940491) (lf 9731940491)) (node (lf 90673421238059478307651596) (lf 900806791724908574) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472298741900) (lf 137998776074262) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7852679221) (lf 130851414065166) (lf 7852679221) (lf 7852679221))) (node (node (lf 82814444134824463330082835) (lf 12215148598) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702859460757) (lf 963875879145439278) (lf 134702859460757) (lf 134702859460757)) (node (lf 999917328870719638) (lf 1130537657895387172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3514795) (lf 129753378816036) (lf 3514795) (lf 3514795))) (node (node (lf 118209782210711) (lf 7379400270195359711248) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 963886876946251860) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 1071964473856475204) (lf 15101321375) (lf 15101321375)) (node (lf 3473723) (lf 134156391448686) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286727) (lf 3457359) (lf 9445795906519405789222) (lf 286727)) (node (lf 84122707067016) (lf 900799095143514128) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575607) (lf 738675560167014408) (lf 12953575607) (lf 12953575607)) (node (lf 942187) (lf 1044949473161969744) (lf 942187) (lf 942187))) (node (node (lf 40133852274697) (lf 810727102260609040) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144912193109418018) (lf 123155503644696) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047028805) (lf 1130512367651176462) (lf 7047028805) (lf 7047028805)) (node (lf 197919140266056) (lf 8560181037701221892104) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 3154370575) (lf 10940039198) (lf 3154370575) (lf 3154370575)) (node (lf 61026049777679) (lf 954849990877544478) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206673) (lf 11141341222) (lf 15101206673) (lf 15101206673)) (node (lf 16577650871) (lf 134150351650836) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626131) (lf 105561572532288) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 7822284277342989189172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761931) (lf 1130537658029604902) (lf 761931) (lf 761931)) (node (lf 3277077) (lf 127555160834096) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3473761) (lf 936857579513495608) (lf 1335443)) (node (lf 10478164998020038606868) (lf 7822284257551779889168) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750441922748) (lf 1130534357481406472) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 1153059509154873452) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370117) (lf 734173610880778264) (lf 110511187370117) (lf 110511187370117)) (node (lf 96768164659336) (lf 963856087935991836) (lf 96768164659336) (lf 96768164659336)) (node (lf 128107132035209) (lf 16845537300) (lf 128107132035209) (lf 128107132035209)) (node (lf 1639370194860933164) (lf 107761535320076) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 44533509398543) (lf 100066497314862) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460881) (lf 7822239236948668891180) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726246480931749908) (lf 16846225512) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1711438234930479196) (lf 107762206408726) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 7822230220957683957892) (lf 116556688949315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516157) (lf 864791192469504054) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 1071953478740197424) (lf 2056395) (lf 2056395)) (node (lf 3195173) (lf 114362363281476) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 9445831958406169002064) (lf 11074084997)) (node (lf 122606218043535) (lf 7822131139562495524888) (lf 122606218043535) (lf 122606218043535)) (node (lf 14295834821) (lf 1130494775330652172) (lf 14295834821) (lf 14295834821)) (node (lf 15906676933) (lf 9445399573259522048008) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 963859940656201752) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 954848891365916700) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832771269) (lf 1071941933398343700) (lf 14832771269) (lf 14832771269)) (node (lf 7986913395) (lf 9445831921022773657612) (lf 7986913395) (lf 7986913395))) (node (node (lf 97316510998665) (lf 954862082686738484) (lf 97316510998665) (lf 97316510998665)) (node (lf 29140480991253) (lf 11543756844) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839052823) (lf 90170355810340) (lf 5839052823) (lf 5839052823)) (node (lf 17248813248) (lf 8707745990788493377558) (lf 17248813248) (lf 17248813248))) (node (node (lf 100615582834835) (lf 6641512492847125954576) (lf 100615582834835) (lf 100615582834835)) (node (lf 1400987) (lf 954868682575216704) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 134150821412920) (lf 1826911) (lf 1826911)) (node (lf 3506479) (lf 130855843250256) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 55528894341157) (lf 98966247473176) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 1130538755796418572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 135249057988616) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321394720901) (lf 10940022812) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577765) (lf 10603577374) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436399631) (lf 1130512368188047382) (lf 5436399631) (lf 5436399631)) (node (lf 16443662549) (lf 8781388847497343172622) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161207443) (lf 900825489529700416) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574676) (lf 963880277192015918) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798001593970114710) (lf 792724804284579878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 140748495257636) (lf 3211529) (lf 3211529))) (node (node (lf 7896026202252887867526) (lf 6346391609265000529936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559213) (lf 1008923972731666518) (lf 12953559213) (lf 12953559213)) (node (lf 8657838161) (lf 1107993270875504708) (lf 8657838161) (lf 8657838161)) (node (lf 3375425) (lf 140753863966836) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 1071953475719856176) (lf 77978150488493595035746308)) (node (lf 10268868744) (lf 9664053264) (lf 10268868744) (lf 10268868744)) (node (lf 1581121) (lf 1130500272620437512) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1130537660848177232) (lf 1876163) (lf 1876163))) (node (node (lf 9740205143286557491204) (lf 900799095143686160) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503646887) (lf 6715326497336932417564) (lf 15503646887) (lf 15503646887)) (node (lf 5436416009) (lf 1062934733740933134) (lf 5436416009) (lf 5436416009)) (node (lf 15638241481) (lf 9445669789237164769288) (lf 15638241481) (lf 15638241481))) (node (node (lf 711647915559436422) (lf 94568939110444) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91277957943850287122169870) (lf 1008893186406088734) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 1269816) (lf 5839167571) (lf 5839167571)) (node (lf 17249001705) (lf 9002758786880050085908) (lf 17249001705) (lf 17249001705))) (node (node (lf 117108525703317) (lf 963880282359513160) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161190) (lf 7822320306140008218676) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 1153059504457252902) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 135251742343216) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3162467) (lf 1153049056546455608) (lf 872488965)) (node (lf 846763051944411276) (lf 109960827043856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 581699) (lf 1153006725885853704) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1153059509289091182) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490069641) (lf 107212584632344) (lf 13490069641) (lf 13490069641)) (node (lf 127555161342088) (lf 8264952078723155656732) (lf 127555161342088) (lf 127555161342088)) (node (lf 1044949476249747592) (lf 792718756500865044) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 129751768203276) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398537) (lf 117658683621422) (lf 44533509398537) (lf 44533509398537)) (node (lf 7717953587) (lf 7896071249239915102252) (lf 7717953587) (lf 7717953587)) (node (lf 121510330671253) (lf 16846274670) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711431637323710524) (lf 130851950936086) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 17044108140551) (lf 117656200593475) (lf 17044108140551) (lf 17044108140551)) (node (lf 11584834534455200006170) (lf 7896161326730020814902) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321749) (lf 1153018272033013808) (lf 6510321749) (lf 6510321749)) (node (lf 3326245) (lf 134153572876356) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3162487) (lf 13221601413) (lf 13221601413)) (node (lf 999903581552459918) (lf 8264916047727113371672) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15369674949) (lf 882790748511567884) (lf 15369674949) (lf 15369674949)) (node (lf 15369543845) (lf 7674521149379438624776) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 13087473688) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350181) (lf 1008892086894460956) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906611397) (lf 10403102742) (lf 15906611397) (lf 15906611397)) (node (lf 16443662547) (lf 91268994875406) (lf 16443662547) (lf 16443662547))) (node (node (lf 936828446616682632) (lf 12080930868) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864357) (lf 900819985864507438) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038389123694614) (lf 891802896575283236) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3219847) (lf 8707908120375079010326) (lf 3219847) (lf 3219847))) (node (node (lf 118208171548823) (lf 8264825971336519286800) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 1008911878103760960) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 140747891277880) (lf 6510338079) (lf 6510338079)) (node (lf 3424565) (lf 129757942218856) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 10773348927598900822020) (lf 8264961083723387158552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4899528773) (lf 698140415144149006) (lf 4899528773) (lf 4899528773)) (node (lf 16577847527) (lf 8707610875103090622472) (lf 16577847527) (lf 16577847527))) (node (node (lf 10537279629) (lf 107212853723164) (lf 10537279629) (lf 10537279629)) (node (lf 8707709976289488486564) (lf 7379517371482252951582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449665551) (lf 1130531059885998102) (lf 7449665551) (lf 7449665551)) (node (lf 16443416757) (lf 8707745986390446866446) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004465171) (lf 954868685058244672) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772796967) (lf 963886874261880878) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272585) (lf 1130511269750145062) (lf 6510272585) (lf 6510272585)) (node (lf 3457291) (lf 108862791794726) (lf 3457291) (lf 3457291))) (node (node (lf 13745439023113) (lf 7379409277394614468624) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 2056219) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 936857584546742342) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522881) (lf 1153011673150717988) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 8560172052492199690288) (lf 1335429)) (node (lf 221195) (lf 8264952072126085890064) (lf 221195) (lf 221195)) (node (lf 11806492703664705601592) (lf 891797947497889800) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892547) (lf 1062977065811017832) (lf 1892547) (lf 1892547))) (node (node (lf 9731907719) (lf 963849490866397200) (lf 9731907719) (lf 9731907719)) (node (lf 15637733541) (lf 7379472334386467536924) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147973) (lf 1107970730014720014) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 9445831918823750402056) (lf 16040960235) (lf 16040960235))) (node (node (lf 86871083442310) (lf 900814494413422636) (lf 86871083442310) (lf 86871083442310)) (node (lf 35737416622125) (lf 864785690750468140) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309215443) (lf 16845930564) (lf 16309215443) (lf 16309215443)) (node (lf 16510779624) (lf 8707745989688981749780) (lf 16510779624) (lf 16510779624))) (node (node (lf 99516339626117) (lf 109962102554696) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 116560312827956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 891809493645049904) (lf 1810587) (lf 1810587)) (node (lf 3522845) (lf 13959299128) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 9445669822222513602628) (lf 1409392645)) (node (lf 8117414155484147122316) (lf 954842294296150032) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 1130484879725854732) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 76974940848136) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 864780748853870616) (lf 1006739467) (lf 1006739467)) (node (lf 3020251147) (lf 7896071240443822080028) (lf 3020251147) (lf 3020251147)) (node (lf 1925323) (lf 882790749048438804) (lf 1925323) (lf 1925323)) (node (lf 69826438291503) (lf 140746884644876) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10035389090457605750792) (lf 1597486) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12282405043) (lf 900814491930394668) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 16510050422) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093889002892771967038) (lf 6494001593950499291158) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 30238650327059) (lf 15033983072) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548443) (lf 123157516910646) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 138001997414456) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 127556637229126) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 352291) (lf 864774695634190360) (lf 352291) (lf 352291)) (node (lf 5839069255) (lf 1044920335097200652) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 96766150443016) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887652990688889487364) (lf 774708756574732316) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477723173) (lf 7084324430306089467934) (lf 59927477723173) (lf 59927477723173)) (node (lf 990906280788394124) (lf 747682760361295894) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16309182643) (lf 108861181181966) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 864791194952532022) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 12214255662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 1130533259848810532) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326211) (lf 107763145932836) (lf 3326211) (lf 3326211))) (node (node (lf 100615985488019) (lf 702640709794234384) (lf 100615985488019) (lf 100615985488019)) (node (lf 532541) (lf 117661166649416) (lf 532541) (lf 532541)) (node (lf 1040479) (lf 1044942876092203076) (lf 1040479) (lf 1040479)) (node (lf 3211577) (lf 130857722298476) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355835527) (lf 734170311808974864) (lf 13355835527) (lf 13355835527)) (node (lf 12148056197) (lf 864774699795087384) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874311) (lf 738675560569667598) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 936823494652919816) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988677) (lf 810737553727979550) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488437388) (lf 7379562407478526738462) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879004368910) (lf 1130537656955863062) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 69826975260727) (lf 91269397528596) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 46732801155093) (lf 963877535526600768) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 14362001454) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510256153) (lf 1130517866820010022) (lf 6510256153) (lf 6510256153)) (node (lf 3293453) (lf 130853024677926) (lf 3293453) (lf 3293453))) (node (node (lf 1677910025) (lf 774698303832293392) (lf 1677910025) (lf 1677910025)) (node (lf 4362592287) (lf 698136016694919176) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668560) (lf 1062958374113345606) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227973) (lf 9076590809066900946982) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 9445624769733565399078) (lf 548869)) (node (lf 3825410057) (lf 810727101253926928) (lf 3825410057) (lf 3825410057)) (node (lf 4228243487) (lf 9127026696) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 1107994370387132486) (lf 827427) (lf 827427))) (node (node (lf 1122313) (lf 89619861717008) (lf 1122313) (lf 1122313)) (node (lf 30239724199943) (lf 8265105198911463276568) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436416069) (lf 85221681070094) (lf 5436416069) (lf 5436416069)) (node (lf 197919140266084) (lf 8707745983091911983112) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 2080514063) (lf 954849988058832926) (lf 2080514063) (lf 2080514063)) (node (lf 61026184060943) (lf 7896107270340352737310) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750363153) (lf 11006148635) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880247) (lf 114359142055956) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657363) (lf 12885450816) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307581975) (lf 7379517383576880857140) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549285556453179416) (lf 1071947981182058534) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3490065) (lf 107763951239216) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204363) (lf 3318163) (lf 9445831940813982957616) (lf 1204363)) (node (lf 1286173) (lf 100065222246416) (lf 1286173) (lf 1286173)) (node (lf 141300197728433) (lf 1062934733338279944) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990851) (lf 1108013062084804712) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432581) (lf 89619862372368) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637815461) (lf 819740897712652316) (lf 15637815461) (lf 15637815461)) (node (lf 128107132035269) (lf 1130485979774369812) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 91268860657676) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898509) (lf 11544059948) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953460909) (lf 7822230229749414133804) (lf 12953460909) (lf 12953460909)) (node (lf 5704818709) (lf 16846028880) (lf 5704818709) (lf 5704818709)) (node (lf 8658002029) (lf 90170020102166) (lf 8658002029) (lf 8658002029))) (node (node (lf 7822122132367603810436) (lf 14227767363) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405154423445291032) (lf 7822284278442500816950) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1728715) (lf 1130531061630828592) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 16509747256) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 9076870049835984470086) (lf 4630814725)) (node (lf 10551960982613777399822) (lf 7379400274593406222360) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940559313576148996) (lf 738675560435449868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241477) (lf 7305550239107557474312) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 900827138058944536) (lf 11476787339) (lf 11476787339)) (node (lf 15771984011) (lf 7896161312436369653788) (lf 15771984011) (lf 15771984011)) (node (lf 14027415693) (lf 1044920335634071572) (lf 14027415693) (lf 14027415693)) (node (lf 1958122) (lf 9445525676248111906828) (lf 1958122) (lf 1958122))) (node (node (lf 97316511015049) (lf 900818892459933748) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 1130494776941264932) (lf 5839151175) (lf 5839151175)) (node (lf 70927023611969) (lf 9445525681745670045718) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 84023517546404981246148614) (lf 5756068777307456864272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056383) (lf 7896161332227578953792) (lf 2056383) (lf 2056383)) (node (lf 1810645) (lf 138004547862584) (lf 1810645) (lf 1810645)) (node (lf 3457325) (lf 140750776959046) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 1466531) (lf 10200924184) (lf 1466531) (lf 1466531)) (node (lf 1035945575462789314) (lf 1130534357749841932) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 127552476479496) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 878307490923020316) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390292645) (lf 954849988058660894) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436432455) (lf 882790749182656534) (lf 5436432455) (lf 5436432455)) (node (lf 7852564533) (lf 134149948997646) (lf 7852564533) (lf 7852564533))) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 1008911876090232878) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 1130538757407031332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 130852890460196) (lf 3547567) (lf 3547567))) (node (node (lf 6715326495144419672198) (lf 7822122127965194256400) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499757) (lf 123159530176596) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 1130534361507938372) (lf 14967038111) (lf 14967038111)) (node (lf 3506491) (lf 135255903092846) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548871) (lf 3424597) (lf 9445831935316424818726) (lf 548871)) (node (lf 10268885140) (lf 954842291477266448) (lf 10268885140) (lf 10268885140)) (node (lf 12953575583) (lf 1130493675550572552) (lf 12953575583) (lf 12953575583)) (node (lf 942147) (lf 1062963871671484496) (lf 942147) (lf 942147))) (node (node (lf 9739988966106397196292) (lf 819744752043212816) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 1008889887871205400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899512329) (lf 936833944174329870) (lf 4899512329) (lf 4899512329)) (node (lf 197919140249672) (lf 9445624753240890982408) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 81604190059559036492267526) (lf 10603749406) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91276186993368266130636814) (lf 117658348077086) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123709085524113) (lf 16845684774) (lf 123709085524113) (lf 123709085524113)) (node (lf 1112522164304265398) (lf 135249863294996) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117108525670547) (lf 107215269642304) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 7896071253637961613364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778267) (lf 1107976778201088038) (lf 778267) (lf 778267)) (node (lf 3162391) (lf 129754184122416) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1153030364848504888) (lf 1597587)) (node (lf 10478164998020038606860) (lf 105562780467216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 140750441922736) (lf 1098963530357309448) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315726437) (lf 1130537662861443182) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004101) (lf 711652308504789016) (lf 13490004101) (lf 13490004101)) (node (lf 127555161342116) (lf 1008892084880785436) (lf 127555161342116) (lf 127555161342116)) (node (lf 1044949476249747652) (lf 1130493676355878932) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726061) (lf 108861046964236) (lf 15906726061) (lf 15906726061))) (node (node (lf 26939175837705) (lf 105564055535662) (lf 26939175837705) (lf 26939175837705)) (node (lf 105564995944592) (lf 8264961094718503436332) (lf 105564995944592) (lf 105564995944592)) (node (lf 134704470319301) (lf 15838961772) (lf 134704470319301) (lf 134704470319301)) (node (lf 1711438234930479164) (lf 108861718052886) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 7822230220957885309060) (lf 14362001475) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499739) (lf 7896107283534492270646) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 1098975076504469552) (lf 1663131) (lf 1663131)) (node (lf 3227941) (lf 127556503011396) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 9003074085033454960744) (lf 13221568645)) (node (lf 855771350710796430) (lf 86871619387416) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369576645) (lf 792718755963994124) (lf 15369576645) (lf 15369576645)) (node (lf 15906676901) (lf 82472499068936) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944059559947) (lf 1008895936929988632) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416811) (lf 117658213859356) (lf 59926672416811) (lf 59926672416811)) (node (lf 15906513093) (lf 1130534358286712852) (lf 15906513093) (lf 15906513093)) (node (lf 7852679219) (lf 82472901722126) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697043081) (lf 1008905283517022260) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412517) (lf 1008905279020367918) (lf 64324987412517) (lf 64324987412517)) (node (lf 7986667543) (lf 137999715598372) (lf 7986667543) (lf 7986667543)) (node (lf 3162371) (lf 9445615753738217619478) (lf 3162371) (lf 3162371))) (node (node (lf 118207768879251) (lf 6715299469142098378768) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 117660629778496) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 138005084799032) (lf 6510338135) (lf 6510338135)) (node (lf 3244337) (lf 134154378182736) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 10773132750418740527108) (lf 7379517368183718068248) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035945575395639430) (lf 1153006726154289164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 140746616209416) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743109) (lf 10469531676) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 86869874688030) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747471) (lf 936833944711200790) (lf 7449747471) (lf 7449747471)) (node (lf 16443662517) (lf 8781442890692871716878) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 900825483422752832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 1008916274136809518) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510272597) (lf 91269867438118) (lf 6510272597) (lf 6510272597)) (node (lf 3260681) (lf 96768163708966) (lf 3260681) (lf 3260681))) (node (node (lf 7896026205551489900678) (lf 711647909048991760) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559197) (lf 14362329174) (lf 12953559197) (lf 12953559197)) (node (lf 12987084341976450695248) (lf 1130538759554515012) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3408193) (lf 9445480653445977653284) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 1107982273275691056) (lf 1106053)) (node (lf 237595) (lf 79173293293584) (lf 237595) (lf 237595)) (node (lf 70922862534705) (lf 137997836550152) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876131) (lf 1130538760359821392) (lf 1876131) (lf 1876131))) (node (node (lf 9740205143287027277830) (lf 900827137522073616) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1035927981061849222) (lf 7379409283991684235292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 1071941932995690510) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908965) (lf 8707908112678497615880) (lf 1908965) (lf 1908965))) (node (node (lf 711647915559436422) (lf 107213926809644) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91277957943850287122137102) (lf 10604232734) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430150867) (lf 2056248) (lf 14430150867) (lf 14430150867)) (node (lf 17248985321) (lf 9076545763175022510100) (lf 17248985321) (lf 17248985321))) (node (node (lf 99516071190661) (lf 963880284506996808) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 7896107282434980642868) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 96767425577008) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 140749300564016) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 7674737355146901635140) (lf 1409359877)) (node (lf 990878240020267148) (lf 900799098767605776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 614467) (lf 1153059502443986952) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1130538762775740532) (lf 7852630117) (lf 7852630117))) (node (node (lf 13490135177) (lf 810737553325326360) (lf 13490135177) (lf 13490135177)) (node (lf 127555161325704) (lf 98966515908636) (lf 127555161325704) (lf 127555161325704)) (node (lf 1044949476249731208) (lf 1130500273425743892) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735147) (lf 130851279847436) (lf 8523735147) (lf 8523735147))) (node (node (lf 10035244958226898321416) (lf 376867) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3691405331) (lf 8265006130714777223212) (lf 3691405331) (lf 3691405331)) (node (lf 134704470204565) (lf 16375832692) (lf 134704470204565) (lf 134704470204565)) (node (lf 70927023792239) (lf 134150485868566) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 30238650343447) (lf 117660831432790) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564861) (lf 116560447045686) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 107762541953080) (lf 794717) (lf 794717)) (node (lf 3162407) (lf 135253084520516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 8191210140077751713934) (lf 94568200896536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14295801989) (lf 891797947766325260) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 8707538817509052563464) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888517) (lf 89620399243288) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055082509) (lf 10470015004) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906414733) (lf 16845553686) (lf 15906414733) (lf 15906414733)) (node (lf 16443662515) (lf 96766553096206) (lf 16443662515) (lf 16443662515))) (node (node (lf 7674638247921714299016) (lf 12080144436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64325255864341) (lf 954863182198259758) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 1130512369127571492) (lf 135804116164807) (lf 135804116164807)) (node (lf 3260675) (lf 91270471270436) (lf 3260675) (lf 3260675))) (node (node (lf 100615582834823) (lf 83572547584016) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575925) (lf 12885934144) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 891820488761327684) (lf 778327) (lf 778327)) (node (lf 3359031) (lf 130857453863016) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 12148121765) (lf 100065759117336) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 1130485979371716622) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 9445480638052814864392) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611021453) (lf 774708756708950046) (lf 11611021453) (lf 11611021453)) (node (lf 8707655931444491223180) (lf 7822239229252087496734) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322848423588385046542) (lf 1130533258909286422) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1103514964915290292) (lf 9445615749340171108366) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29139004497941) (lf 954868679756505152) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796951) (lf 1008922871206674478) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510272537) (lf 891803996086911014) (lf 6510272537) (lf 6510272537)) (node (lf 3178765) (lf 114360350015526) (lf 3178765) (lf 3178765))) (node (node (lf 31337759301653) (lf 7822131135164449013776) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 138004682096667) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 1130517868967493702) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 9445615761434799013924) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 9445615768031868780592) (lf 1138823)) (node (lf 1286299) (lf 98965710602256) (lf 1286299) (lf 1286299)) (node (lf 11806492703664705601584) (lf 1130512367248523272) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1892515) (lf 1130533264412213352) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499207) (lf 1008913528579162128) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879637129) (lf 7822194192156302082076) (lf 11879637129) (lf 11879637129)) (node (lf 110514274869385) (lf 1130538755930636302) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 78074720927756) (lf 15906726091) (lf 15906726091))) (node (node (lf 86871016292486) (lf 900814488306475052) (lf 86871016292486) (lf 86871016292486)) (node (lf 26941189365777) (lf 954857684640055340) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134419) (lf 13288128539) (lf 14430134419) (lf 14430134419)) (node (lf 17181884648) (lf 9445624759837960749076) (lf 17181884648) (lf 17181884648))) (node (node (lf 117108525670533) (lf 109959619084355) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 117659824472116) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 1130512369932877872) (lf 1827027) (lf 1827027)) (node (lf 3359007) (lf 15570108472) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 8707908145663846449220) (lf 2483134469)) (node (lf 1302559) (lf 117657408552976) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 698140415009931276) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 9076428662987640897544) (lf 7852564517) (lf 7852564517))) (node (node (lf 80396297311661228071944203) (lf 864774695835664408) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7181017131) (lf 105563585773596) (lf 7181017131) (lf 7181017131)) (node (lf 1663115) (lf 891797948303196180) (lf 1663115) (lf 1663115)) (node (lf 8523735087) (lf 9002749775282748817420) (lf 8523735087) (lf 8523735087))) (node (node (lf 10035389090457605734408) (lf 8456265774) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12148170899) (lf 7896161321232462676012) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 16846340214) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884494345342271550) (lf 7231871356900223533078) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 47832446984211) (lf 123156242088032) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056381) (lf 1008906380545622070) (lf 2056381) (lf 2056381)) (node (lf 761885) (lf 114359611818040) (lf 761885) (lf 761885)) (node (lf 3309863) (lf 129755660517446) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 417827) (lf 900803493190025240) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 1130531059214909452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 9127264264) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887652997286160605188) (lf 107212853067804) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59926403915789) (lf 94568603549726) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963874826322060) (lf 1130494776001740822) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 9224480056519836713138) (lf 114358739402766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 900819991971561526) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 100064014286894) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 1071946881670430756) (lf 122609976533143) (lf 122609976533143)) (node (lf 3350935) (lf 108862657576996) (lf 3350935) (lf 3350935))) (node (node (lf 118208171532435) (lf 6641530507245635469328) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 963880279876485192) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 1130531062973005892) (lf 778271) (lf 778271)) (node (lf 3277113) (lf 134156257230956) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208417415) (lf 878285499884830736) (lf 11208417415) (lf 11208417415)) (node (lf 15369412773) (lf 109961363914776) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 1130493675953225742) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 1152996279987929096) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611119757) (lf 810734798842003486) (lf 11611119757) (lf 11611119757)) (node (lf 26941189349415) (lf 7896071241543333707806) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1107970730551590934) (lf 1712209) (lf 1712209)) (node (lf 69826975162455) (lf 96766955749396) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 29139004465157) (lf 1008911880586788928) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508503) (lf 117656200593454) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704851481) (lf 1044926383417786406) (lf 5704851481) (lf 5704851481)) (node (lf 3162383) (lf 134151559610406) (lf 3162383) (lf 3162383))) (node (node (lf 3825410071) (lf 6715389541134645952528) (lf 3825410071) (lf 3825410071)) (node (lf 8523358271) (lf 1130481580922486792) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652176) (lf 1130533262130511942) (lf 140752589652176) (lf 140752589652176)) (node (lf 3293509) (lf 9445525690541763067942) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 9445669805729839185958) (lf 90119)) (node (lf 84122774184073) (lf 819734300642885648) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341871) (lf 10402988040) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 1130538759688732742) (lf 942183) (lf 942183))) (node (node (lf 13745036271623) (lf 107212047761424) (lf 13745036271623) (lf 13745036271623)) (node (lf 56628540203047) (lf 117657945423896) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 882790748645785614) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 9445615746041636225032) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3154255887) (lf 963859941058854942) (lf 3154255887) (lf 3154255887)) (node (lf 25841409253391) (lf 109961766567966) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206729) (lf 11007123492) (lf 15101206729) (lf 15101206729)) (node (lf 16577781975) (lf 127553281785876) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516071190675) (lf 13087801408) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 100067638165556) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054145536024) (lf 1130534359494672422) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3490067) (lf 108863462883376) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1335435) (lf 3375457) (lf 9445840948013237714992) (lf 1335435)) (node (lf 10478020865789331144716) (lf 819734305474789392) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115624304816) (lf 1130533257969762312) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990819) (lf 1130538761970434152) (lf 1990819) (lf 1990819))) (node (node (lf 110510650499205) (lf 79173293465616) (lf 110510650499205) (lf 110510650499205)) (node (lf 15637717129) (lf 900805692213280796) (lf 15637717129) (lf 15637717129)) (node (lf 114912455598217) (lf 9932333076) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742765) (lf 96766418878476) (lf 7315742765) (lf 7315742765))) (node (node (lf 26939175854089) (lf 13087637548) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686289) (lf 8264952087519248678956) (lf 11879686289) (lf 11879686289)) (node (lf 7852433429) (lf 15570108443) (lf 7852433429) (lf 7852433429)) (node (lf 7852630109) (lf 91269531746326) (lf 7852630109) (lf 7852630109))) (node (node (lf 7822230220957885309074) (lf 14228676692) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405158271937331224) (lf 7896071254737473241142) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056403) (lf 1062946279485440048) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 17180917816) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9445831952908610863174) (lf 9463472261)) (node (lf 86441664369572064459407374) (lf 85772107743256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 1130493675819008012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 81372987424776) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 954852741401444376) (lf 13624270987) (lf 13624270987)) (node (lf 1053936882281627786) (lf 8265096193911231774748) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906463941) (lf 1130531059751780372) (lf 15906463941) (lf 15906463941)) (node (lf 1958118) (lf 9445624755439914237964) (lf 1958118) (lf 1958118))) (node (node (lf 114908697059465) (lf 900818886352986164) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579221) (lf 123156845821996) (lf 31339638579221) (lf 31339638579221)) (node (lf 6376054855) (lf 792723704772952100) (lf 6376054855) (lf 6376054855)) (node (lf 8657838145) (lf 891795194289520662) (lf 8657838145) (lf 8657838145))) (node (node (lf 84023517546408279848181766) (lf 5829855753602429288464) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466539) (lf 8265096213702441074752) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 130852286480440) (lf 14832803997) (lf 14832803997)) (node (lf 3359023) (lf 127557308317776) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 83571339804696) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 1130537656284774412) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 129751499767816) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537246859) (lf 900827138327379996) (lf 10537246859) (lf 10537246859)) (node (lf 103915728511141) (lf 963857187447619614) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747531) (lf 1130511268676403222) (lf 7449747531) (lf 7449747531)) (node (lf 7852433461) (lf 135249460641806) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 100064014393398) (lf 12013707411) (lf 12013707411)) (node (lf 846776247694688404) (lf 12885426222) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108003719927611542) (lf 1153011674963247140) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3383707) (lf 134151425392676) (lf 3383707) (lf 3383707))) (node (node (lf 7895918115861830975622) (lf 85771570872336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499741) (lf 14228111444) (lf 499741) (lf 499741)) (node (lf 1843297) (lf 1098986071620747332) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 140753461313646) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 882802288551723056) (lf 155659)) (node (lf 84122707067016) (lf 963849490866225168) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819292319) (lf 747682759421771784) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 1071971070926241872) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760533807327459983364) (lf 878307490117713936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144912192639614982) (lf 10201579544) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 1044920335231418382) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 8560226073697495678984) (lf 15638257865) (lf 15638257865))) (node (node (lf 87420906365067) (lf 89620801896478) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169894) (lf 963857190132301854) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123159329702032) (lf 11812429872) (lf 123159329702032) (lf 123159329702032)) (node (lf 17249001717) (lf 140747421515796) (lf 17249001717) (lf 17249001717))) (node (node (lf 86321931657349) (lf 954873077803057219) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 105565196386356) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 1130538757541249062) (lf 680011) (lf 680011)) (node (lf 3211543) (lf 130853695766576) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1107999865461932088) (lf 7158066364012550996100)) (node (lf 85837127663780156267462668) (lf 7822320286348798918672) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441906352) (lf 1130537656016338952) (lf 140750441906352) (lf 140750441906352)) (node (lf 7852597349) (lf 1108016360619688046) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268844169) (lf 774708756306296856) (lf 10268844169) (lf 10268844169)) (node (lf 1044931881714614408) (lf 10469359644) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 936859236700815496) (lf 747682760227078164) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676909) (lf 114358605185036) (lf 15906676909) (lf 15906676909))) (node (node (lf 44531361882121) (lf 109962102112302) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 100067101294636) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 16846258284) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711438234930348092) (lf 114359276273686) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 109963377180726) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 1107982275759226928) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260709) (lf 129755526299716) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3195253) (lf 9076870068527682142312) (lf 10000375941)) (node (lf 999886538786652302) (lf 711652312464211992) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13490495621) (lf 1130500272888872972) (lf 13490495621) (lf 13490495621)) (node (lf 16443547845) (lf 6124994647185017716744) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888523) (lf 10939990040) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403964965) (lf 963856090620674076) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027366541) (lf 1130537656821645332) (lf 14027366541) (lf 14027366541)) (node (lf 7986896947) (lf 9445408583757311688718) (lf 7986896947) (lf 7986896947))) (node (node (lf 114910844559497) (lf 1008913530995081268) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412501) (lf 12080021550) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003799) (lf 882795697320525860) (lf 65426781003799) (lf 65426781003799)) (node (lf 3187075) (lf 9445624760937472376854) (lf 3187075) (lf 3187075))) (node (node (lf 87421443301511) (lf 7379382255796850196496) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056347) (lf 963875881829974080) (lf 2056347) (lf 2056347)) (node (lf 794719) (lf 135250333057080) (lf 794719) (lf 794719)) (node (lf 3195187) (lf 135253889826896) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 10773348927599370608674) (lf 7822239225953552613400) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1646665) (lf 1153059502712422412) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 9445471630853560107016) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940485) (lf 13087506460) (lf 9731940485) (lf 9731940485)) (node (lf 130303739076749) (lf 8264952079822667284510) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449698375) (lf 1130517865746268182) (lf 7449698375) (lf 7449698375)) (node (lf 16443547861) (lf 7305793436785970806798) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 900827140743299136) (lf 1220629) (lf 1220629)) (node (lf 1098981675319459988) (lf 13422362670) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5839167561) (lf 137999849816102) (lf 5839167561) (lf 5839167561)) (node (lf 3293449) (lf 11140530214) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551422750854) (lf 6715326490739862650896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 15033417824) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 1153029267149291588) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473729) (lf 9002803831672416895012) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1153018270220484656) (lf 1138821)) (node (lf 253979) (lf 7084360451406527102992) (lf 253979) (lf 253979)) (node (lf 11806208975238779568176) (lf 882790748243132424) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 1153035864219058256) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143287027277828) (lf 954842291477438480) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879637157) (lf 86871887822876) (lf 11879637157) (lf 11879637157)) (node (lf 7047028745) (lf 1130534357884059662) (lf 7047028745) (lf 7047028745)) (node (lf 1908937) (lf 9003074032256896827400) (lf 1908937) (lf 1908937))) (node (node (lf 79174434898054) (lf 810742501865848876) (lf 79174434898054) (lf 79174434898054)) (node (lf 91277957943849737030778894) (lf 810742494416715820) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309199059) (lf 13153894427) (lf 16309199059) (lf 16309199059)) (node (lf 140753999134952) (lf 9445525680646158417940) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117108257235077) (lf 13422362691) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 109963242962996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 882802294390292528) (lf 1810635) (lf 1810635)) (node (lf 3473693) (lf 13153894456) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 9445624786226239815748) (lf 2483101701)) (node (lf 990895282651873428) (lf 8265096187314162008080) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 680003) (lf 698136016963354636) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1153055655428358260) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379382255801213173892) (lf 819744752580083736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 7822239228152575868956) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 85222083723284) (lf 1663051) (lf 1663051)) (node (lf 69826438324271) (lf 134149814779916) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10035389073414974177288) (lf 1335342) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7717969971) (lf 105564659515436) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269653364932) (lf 16846323828) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14093889002893308969022) (lf 135249997512726) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 47830836387863) (lf 15033720928) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548467) (lf 954863185017077814) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 138001863180344) (lf 6510321693) (lf 6510321693)) (node (lf 3211559) (lf 140750642741316) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3277175) (lf 13221666949) (lf 13221666949)) (node (lf 303139) (lf 774702707247513624) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 1130512367516958732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 9445408580458776805384) (lf 7449944167) (lf 7449944167))) (node (node (lf 80999653353768227677749252) (lf 83571339976728) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416805) (lf 774706000413687838) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611341) (lf 738675561106538518) (lf 15906611341) (lf 15906611341)) (node (lf 16577880275) (lf 9529917454) (lf 16577880275) (lf 16577880275))) (node (node (lf 936845489248256136) (lf 98966986276916) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987297813) (lf 963870381587218478) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 1044925283906158628) (lf 118211661586583) (lf 118211661586583)) (node (lf 3285391) (lf 96768029491236) (lf 3285391) (lf 3285391))) (node (node (lf 118207768879239) (lf 684626316653428752) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575917) (lf 116561655005256) (lf 4362575917) (lf 4362575917)) (node (lf 8523604055) (lf 1130512371275055172) (lf 8523604055) (lf 8523604055)) (node (lf 3424567) (lf 135255500439656) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 11611185285) (lf 7822284261949826400280) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 10403037198) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 9445525674049088651272) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 89620801241118) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 100066161770526) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920488879407054862) (lf 1071941933532561430) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 2023543) (lf 82473304375316) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 954870336271843392) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638441930791) (lf 14227767342) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839069209) (lf 1130512369261789222) (lf 5839069209) (lf 5839069209)) (node (lf 3195149) (lf 127554489745446) (lf 3195149) (lf 3195149))) (node (node (lf 1677910037) (lf 86871082516496) (lf 1677910037) (lf 1677910037)) (node (lf 4362592311) (lf 698134917183275016) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 1044943975603830854) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178821) (lf 9445624768634053771300) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 8560181059691454447664) (lf 1204359)) (node (lf 1302683) (lf 810727106220032016) (lf 1302683) (lf 1302683)) (node (lf 11806492703664705568816) (lf 936833943771676680) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990891) (lf 1071984265065775208) (lf 1990891) (lf 1990891))) (node (node (lf 10268778631) (lf 10939924496) (lf 10268778631) (lf 10268778631)) (node (lf 15637815463) (lf 7895981168451274506268) (lf 15637815463) (lf 15637815463)) (node (lf 128107132035271) (lf 1153006726288506894) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 81373255860236) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 900827139401121836) (lf 1187857) (lf 1187857)) (node (lf 35737416622097) (lf 1008900880973807660) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929188018558074372242) (lf 13288824902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17181868264) (lf 9445669795834234535956) (lf 17181868264) (lf 17181868264))) (node (node (lf 117110136348821) (lf 109964250038344) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813337) (lf 123157382692916) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 936845489918836784) (lf 1827019) (lf 1827019)) (node (lf 3408159) (lf 15838576696) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 9445831951809099235396) (lf 4630618117)) (node (lf 10551816850382935736334) (lf 123154966773776) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1728707) (lf 1130485979237498892) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 9445363544462503018504) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 878307490654584856) (lf 9597722763) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 864776898818342940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772246155) (lf 1130512368053829652) (lf 15772246155) (lf 15772246155)) (node (lf 16040935654) (lf 9445471633052583362572) (lf 16040935654) (lf 16040935654))) (node (node (lf 79724190736521) (lf 819754099167117364) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308936883) (lf 8265096202707324796972) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 17181139072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105473) (lf 7305658333195195957270) (lf 2105473) (lf 2105473))) (node (node (lf 30238650327047) (lf 1335422) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564851) (lf 12214845494) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 138002668585016) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 130855172161606) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 1351843) (lf 954846689523777560) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 1062934733606715404) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 107761266884616) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720907) (lf 810737553593761820) (lf 86321394720907) (lf 86321394720907)) (node (lf 90671650296583557193433100) (lf 774706005782396958) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062970472298791052) (lf 792718756635082774) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 2007157) (lf 127552879132686) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 900819985864613942) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 900825483422728238) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 1130534359360454692) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 114360215797796) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488007) (lf 6715317483540607893520) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074909) (lf 13422805064) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 1062957274601717828) (lf 8523603999) (lf 8523603999)) (node (lf 3359035) (lf 135255768875116) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 711647910458277904) (lf 13355901063) (lf 13355901063)) (node (lf 125906229502117) (lf 900803496814116888) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 747682759824424974) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 7305793433487435923464) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6346382602072256233604) (lf 864780749256523806) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34637904994343) (lf 105563719991326) (lf 34637904994343) (lf 34637904994343)) (node (lf 6510223433) (lf 1130538756467507222) (lf 6510223433) (lf 6510223433)) (node (lf 69826975031351) (lf 9932570644) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801187861) (lf 1008911876090257472) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 15033172014) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510157849) (lf 1130531060959739942) (lf 6510157849) (lf 6510157849)) (node (lf 3375377) (lf 135251071254566) (lf 3375377) (lf 3375377))) (node (node (lf 31337759285257) (lf 7379472327789397770256) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309039) (lf 698139315229851656) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1071965573368102982) (lf 843877) (lf 843877)) (node (lf 3342661) (lf 1153012772662345766) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p32623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x455e0108628a2ab10cc036845ca2a71ebc428c84b10a1454602b81a4a29f098433b8628a29b0a3c8a5c6c70ed138f609881331c79452604887ab8f56451e42f876a8f9b21543e651458d0e0a348a1c6c710794506048913f900221743b4513d803e009408a513b9b9a0d44667480d90b6203289cc04d08ad44de31487210dae16ba89ac86f0fbd44ce1fc8418a2630f6420d512f87b61cb2222c431088944b642e8800a257166c2d684daa253001c06d512784ae09c2892c071016d1b4e39086d2a24710c431884870889448606e911f8ef21eb2369c6d30b5d44761a88633008209ca88dc63109161a22887c3a50f6a21743ec4eaf9d5e04c40918edc9d5f3a740958eaea1cf05940d25087881e421a871c5c50896136a862c217080206d41214f77842e101408582448fbb0fe4887475387b616d42e687518bda1074416882f0fe1094610f825088db1d7c3d0442f97a21d0c5f741ad842a149c11541a7834e00640d6442d885e0ed421643a78ed6046e00987530ea1021e03f8086811317b439d886d104d021e21d855f0cf211b2005c05f00c2018c08f8089010e04b4871811b1e5a3e1c7b983a70caa002a3abc63304e1002e14f8fbb0016000414b8f5d0eae3e621d3c05b053e3eec130800b00020a547cc8297071e3d747e186330cb20e9a08dc11f00be018402e805b08761f746698ecd1e4e19f408d846d2192179420782508fbb10ec097811f00c2017402d87dd1dba3dd433e911d21911f763ee812d0112047c030805d00b63ddc8628f7b0cea439c87584991ee1431602d867d053e432488f838f1dbe3b9c32c90eb093242ec76c4f779daa447c7b647dda1c604b409780870112047c030800b00023ddc7c48f75053e3f1c14b86571f363d7c3abc633074f1a2441f88410ea61d5c3d587dd04e20e9c164841306593dde08f806100ba016c88d90c51eee0a7c88f8ede9eef43e47bb50c58876438c0438089023e018402e805b218a3b4c873811b1ee2126423381e303a629b2862c11f00b619f4862911fa19219f421d911d8236078c23650c5a1d612648628ed8a23704b4044806100b63db433e90f921d63e2c24c90c51f0914c629685310b5d446632b868aa1eb003400090f4a22f171426f51158de61c6a889c33b0725444602b81a8a21f0f6c20e510da1f61f6a885c85d1079205e3ab88170b09442642587dca1c7017c030805b06e2438c88490c91e4d438e1b8812d025e0224030806300b6002c0008fb91f0e3dcc13082950caa19dc33882971f7e3eec7ae8633218a1a24871883f0ea61eac13882dd099a3ef2884c12f0112047c030805d00b610ec8848f751a163b4c686811b022e092c06390e71ee212642338557099616ba873c05b21f23ddc21d910b08da19e4873510b80b643e47bb855f21cf439c7bf510986e2016c86451078872097c02c802ea20b14542d750f3a1e61612881c49b21ed440687e86888f13217c3c450ff992e32542d750fda1f620fa3fec8250ff943ee42f87aaa1f3127c87bc66f21d51ece02a836503511d763ae87b28193088c06450f58c621a2485b8446a1e72104878c84b102d43be0638114a1db10ec23350eb887611a2872c43b21c9436685a8c828ecb1e9c2f6876510611e7686c879ca0ff13d43b087a2901741fc40550e98d361afa873c6592175439633e8468a1c73ea48648f70a1c3098414a50df82ca079286ec5070be941862e19060a1b70fcc11b50d990de209a86bc19d031a00ba86ac189032e00ba11bc5c7046d434e2e28538a1a319e4867c43b08d943361f58325084d432e21d867d08d9430610e90c0a193098433e8294a18f170428384da8ff71fec3bcc8550ef1431632b90baa17f087485f478b90961e2a424c8551091430e42f87f890231e5441447618ec2202a3e1c8650f851d7e3af8810a183172485fc3ed047142f63fe88250f61418e2e49062a17700340008631088a42e634490b78ff2217c41f50b5843e088c08a50b38d361ac2858c6730d7d187e30f86bea15f417443450ad90da2182855c3eb084d42a607c8238a14f098c13283d0a14b28cc1908b38a14712f42d750a1802e045284fd095083504e63b08783027142763f6879590ca1e523c2d09508311d8e3b18784a13709d41f782f082d705ac12847d190ca1f4244ac43d087e16ba448c895112200ba84cc16f0dbe14ea84bc2150b7a08aa84ac8630fd9424e1f890918322107a847c10b13e5423611c823507e206a2845c5bd0e5d42260cc8212a10f087c0e88250a10b193c22b50838f521b1e42e87b48d8b1b1430b86c68233046400e811aa10321e420c87f38eca1fca419c5db0e751d3e3a788330c1d41e683c873aa0ff213443a507d813e0754108507b862641e643a87c9909a1f223e3c86f0f8d41de0b2802e84a7087c12950758a2a14ea431c86510c541ce3f5907190de1e72837c8770f4b20bc3d2486d90de21b2836c0cb05ed1d9e43688750ece1d84430880b0e62162c27b506b87d2109a834c3ef05e5419e20e906590da21bc3f55063843a03f4830c3f30471417e1fc83d9042a0c6c20e80d30fe208b482ec7630f31416e10a80d3045a04e482cc79510ca1e02210c5cf0bd908de10e8193046d107e10e8236875710841d5841ea0af08542db83d90455415610b85d307f6090a829c0b5042541461d083f7083d) (ReplayFast.packedGroup 6 0x1d1c3a9485b843a423242bc3e320b5215632e9144909b1974345484b8cba486a41dc06123e520e603691b8906f11fc902483580ba483a417c37b23c920b603091be8c0b01a43024825887246b2411c06d23a115462198550904301b48f6475784ae1d5a115c215045508fe10b823e848b085c122481f8b9242a2137c25704dd09b612b826c84e7095c139422d842a08b2117c215045d089e10a82268453085411444438862110a224c4310891091e10b82468487085c1214241842e0902144c25905111176219845c851b0964146428b84b20a2a3fac48b23551e9e3fa87a68f371fd43cd47c1905e1f020b1c82f02c51fa6417882c8eb71fa43ad47718fd21dc23acc8250eb120664128818900f2094403477b904a1dea05ec84d01791e0e42687828fa7216c3e9478790ca1e1a3aac8650ea91f3e43787ce8fab21bc3ea481d9096215a15fc855057d0ce642f83388eef217c3bb474d90ba1d32307c83b0c1d206e41c860e8fcb20dc30747e3906a183a2c8c8230b211f8640f85908f9f206c2c847c1904216423c3c81d0b210ece3f283b28ee71f8c1d947558fc20eca19cc7cf06710afe3e082be82c71e1c0b140bd8ee602f2009c75500251d363a680128eb31d64009475b8eb6004a8efc21d23bd48c62e1915ea38301b48e0439988760e628e6c48123990dbe21d836ea2ef097c8bb42718c7209c27bbc5dd1eed418610e906082db08840b646dd8e421b72163c263058d08ce10e8232846b087411a423b843a08ea140c25f05011a8e39186a288d710ec235434384ca0d0a28fc43f0a3d093e10f824e84ab087c12a424d843e0932845c3e7211547e633c91f8a1930204864522f8a2a1582916c1c9005d42de24590b6851f197412c9219051d0bee1af83d085eb0bd41dc82faa4571274875522380ea433a8cac5910766488c410519180d209648ff9191232948a633c90ea88cf10ec2a18466a357010c8d55227804a03fa912c075221719d487547b58cb61ed4885917a8f331e641d99223905e1f92910c6770d7d20061a281a88f7f1fa43df47b584b210cc3da8801051e11741b8854303d5451612c83032289487e3178682a43b104c1d450b78086446c85b91aa81131744044521b812e48668a18688a2fb17248be51ab886218c48d5521188664842865c081219514ce0b485ae8a5f14cc29744478862111a90bc259051d476612c865d23b148560908090852b01f4130838f0529484e01a8201012548462a5845ca36309648d8520f8cba46fa906c0c30b5d482e03d90cea41318c432b8686a40f04b404852058c5e45ea8b6c77122da1a1a901d16d0ee148063fc8092a3ff05740fb81c4a3fb452c04645558ab615528fdc66f08de43aa8fcc43b00fe157c235519380d2464a8fbc5c50a7547d63378469887601d423451e580c2199c8f2484790be211a8f9c37b221e025a3bec85d0ef947c6012811c8fbf21bc3ef83b2a3df1a5431451bf84b246fa8dcc54b086619a48dc91ed86f247028f5c049016d47a634b80b6a3cf10ec33784a308d1479604b86cb23971c048e587be8a831c2c1cb453d8a7a16542a051d780da475a8f1c3eb05e14786385856688af10e422b51b9a37211728efc5c7046947762d2859f0ac11e3642e878ca3b70df438046058c0a17fc8ecc379051d475e8de91b9012f096404b51d582ba07128e9c61b0c3a00ba8e8c433070e15448e091b9a372201a2aac5550b5d473e0ec8210a39b018c8de51cb8fd22162429c85d10a5472605f8141022d000e00181c4a2b3096403080978cce456204ac0950002025a8e3c4310072111a8a3c7950f3d1fe68a387f8a38b00e489c51c384b2199c1c3828ea3830964334828ea29b09640fc8379229a02528dfc301051946f621986650a9211728ddc83d0d0d211642287bea33f443c8cf51b9904a1ef28dbc59f09b146d631686888c3f19cc30f870ca36744b441e51b186060a3289cc4310c76148c22345698876127489c45678ace16742b450e5810243928d7c5150ac946b6368864f0c5146ae2928446a10b10e484251a980be07140018092a34f0e1c8cf48458fd2211434245518cca154422e51a5a2f6018c8d1c8432343024c3b7c8250edd0e6633c807508d50e5e1cb83bf0731447612b911ca33f09648ca519d84b20dec14791430d15466e00c801503c9466600a81e6a32f0964146914b0125465632e8069051d119621d8464a32709640ae81f506f20a3c0e291918f761e46425879086df01ec23441a184f606841b6c36f076e0db28c7c2170ba2102439c906f048546362df918b8bc217d28c4c1d30bca15928c3c1930b8e14ea8c2c50722fd07b610282011dfd07a60f6801f03d1460e8c18eff03fa3bda8c1c20303ee3ca28c0c165034545fe2df85f4a2fb0094073908c8f8b21343e2517b8cb61a228bcc2b9062545de3298280964b0b74592452f8a5e16ba8bac0bf01fd45ce21c86530502062c073802ea2e3189c017516f82ca079a83cd079062545b63f4884484e3095c01e82dd04e145ae0cf836aa2d302fc08b5135876644d4430416b843e05ac2d7516784c20a5633d8294a2cb1d242fd45fd864a10b22fdc5fd0b2617ea8b1c8790fcf0ecc3fa87e6a2c30e3443987d790b61f5a11cc21d0471457e2f185f4909f217c427515d817e04528adc263058200ba8acc37b051d)) (q (ReplayFast.packedGroup 6 0x4f163288280a787064c8ef53ad87e24eb29e0c2b905c54efe0eb8210a77b170c84953bb8d7a0c4a9dcd0650e714ede0798234a0f71af483d873ca76b14740b653b38e9210aa9d8c31923394ea62ef84090dfe4ea29d7c4090bbe1cea9d6c19104654d860b79360a2c7042c77646d7a2c61ce20b4c1690dae147a9d5c3e908554ea60e0873d20de091a3e5c3130f4a1f2a9d3c3ed1e7d4e961f48f3ea74716fc99a53a187da10aa9cfc0f321814e76328871aa73702bc10953998bc217e29cbc75910354e5636f908aa7270ff439c539187c21b9c397538f80fe08429c6c50b0b8217d29c4c0ed27114e2e13a8366a71303840175387864e09d4155538586760daa9c1c4bd09be4e0626d937f8c96115a3c2c7850e5d4df637b81af072d4dee84a8730a6f314ec2d284dea6ef03d40ac5375833214ea9b9c5c320c2107c02780e5030a00ba9b6c3f326d94dc628585f4a6df14640b6536d8b864cb29b5c09f04214da61f385bd0d4a1cc29b3c19106d54d9613a8368a6c714542b153618dbe0daa9afc50b0bf54d7691e84dea6b706641b553598816109a9abc5e3210d4d0637f833126814d56204873926a741bc12253518cf211929a7c6a505ed4d3635e873aa69717740e0845b20fe091a405c175045513de39d880b09ed4d261e382f2a68f145429b5345833e107a9a1c7c110ed4d068b1873ca67f1bfc39c533d8e924cca99dc5bf26664ce62ce8536a66f1cfc21653358bc217da999c5bf0bed4cc6195842ca65f19e4234532d81e208e2995c1af0dee0e52994c5c3217d4c9e2e18238a64b01fc8764f3f881610aa738c7830f45393e79f8e7100da01ac7274e719e7e39c40348e509e7f017c03080631e7d4c8e03084810cd2024c89f845ca64318fc956531f840e45ba91ac9c90216271a3b9c4a3246912e6962835322190e1602e812701190b4e0ff92ab0f560252165c045258a42f489c41bd84ae10cc3b5876921f61b1c89691272382117416982cb070a0dfc0de8773023612e405e507780ee41da98ec66905194c6e956812d22914c663b78094a3e301dc8f881eea62f18cc01b876b0ed243ec363875704e647941ee82b926214c5601b812d22924baa989c5e504a1002e049800b01294c4632e806123ca485c19883ff06261f243b9530f8cba49da986c0910ede210c8bd530b80f6442a984c039040a48069009138960b14a458253078072217a982c65d0d114c0e32e911aa603150c23252ff88460f4297ec4950d1509b61a8826ca5bf194c96f52fb8c7a0d5c04692f98f5609ca400c63f10014bde2f28252a5eb0f4436ac6d506854bce02784390a6a00bc07381aaa5e310541d452ef81224bb63b7884323a14bae31992aca5d3496404a52e7812249663b79258a5cb196c241803725b718cc96d52e38072024a970d16d242b00cc02e9214a5bf016422b52dd8066195c09792dba2da024296cc4c10b5d4b5e18591e4a5ab081404a485d90ba03fa969c1f301254b463188444a59f18fc94b523980ae48e28d8c66323614b3616a80daa597020488152c98cc620b2962c35325894b1e03f90f6a56b19bc95a52b98cc600cc09092b8a58b18f413952c38c7e1112960c4bb0d454afe19d8394a57b09cc886d10d07494aee331806102524ae618592b78122452c14652b5893e0dba959c47b0d0d4ac603792af827e45a2956c03d05aa449a955c04306a209ca954c06906f2485a953c04508ea4a7c13952a5a50e20fa951c5930ac94a860e6816ca28746fc8a1911aa53f43ec41f917aa53b19f4915529b8b3a17d294cc0450c7e4a5c1a887ff0eba09ca94bc525088d4a561a8911d221a0ea2949d0ad0e754a4632e927aa51f44043ab49f39462273c0db89f2902f0fac21383c105ed2016908854b102e2012946d11d251718cc8805289a1f620fc3425287a1f609ca942c07523cd4a0e1bc9256a503064493fc3f124fb172420f527b808a18cc93cc687107e430c22252778c661a22400c045088e09cc2908800a41f197490744e380c2484a26ec4dd0b2e138a929c6c7022e47040129252a4eb103c1ca521180d64842939c40b085149c619d8366a4df1534380526d8e2617ea935c6f30a6d49a633590e88ff718dc05d803f05b2036c3fd8444a4cf14dc0d451b9a3723b42932c3b9047146e68dc92651da1476603491d8a4cb01d47af84ed219e19d47b252638f9e1e4a930c675219d483e90791ec94e307f41be854d14e1497e41f868aa4bb0dc4147525b907a45ea92cc8430d15495e318828ea4ab430c41f911aa4a70dc40f55251807e448a582c63b088d2bce5798b05036a2eb2579c1b9036e2bca927c1b908b949363188854a4970fb420f5249881a0932923d1b30d153c967928f5ca48b0cf40b652438b9208d2920c5c5247f14e42d284daa47b167c2fa468d8f4e1642345c68d0bfe1a2a91dc5e3049d46e68dc8f5e9e4b152c79252398a6a421291bc07521d948d603a905aa46712f4064521b9aa635542d7520fa2864742902d071048547b6033920ea3cb197414651d18c621a1a8dcc4eb1eb946b606f802ea357103c8d2c5e304a546763a4842ca32f00fc85cc6312172448a8b9c5c304693bae27584e91dd545163168684a1531e2c009508d8e2a10b282dc66f08d506b62db81ac90df19748ce486580c2465a42fc4832349217612f91728ea7) (ReplayFast.packedGroup 6 0x441aa00c2d50b5a08842cd8223220e354a9ffce0b1bee088c10f84eb023a323a9fac11b27ea34a29fec2f10d614fde24684931bb14fd62d68bfb0b36440c26d5107a20e136a972c091229646c28fec06123fa46c288fce0f0912378a6d3ce1b02a92fee08d8d2917ee0f2c1dd911f05e2369c9728c1b185213cc70d8bfaa3a736146ba84f318fd369e5fb8e1b1a1e369c1e5822304420eec88f82f104be09dc14d802f1926474a972c25f0442088c21d8277005d474e0a8888698a700cc01c8c52a23f343c88f91d325ca386c687815127d3284c516930d86362802972c3c30776109a8a0c09125aa018c6dc511f97ee30a470d8bfb09e643e460d510ba23e036a60fc6410d61305e02a93e897ef046c5fb8d289817018c8a091cc97ef19ac87480068feb12342408dd48237001c3fa811b17ee1334237910b092e306c23a8c1697ef1fd45fb8491183d2fde24b87f4926b24d424784951bb124d660f8487182d046e3fa84970236343c5fb8c291816195c319928925d5046e3fa82210446441c08d848b182d046e1118221220e097c687848f0906314c6ea843b005e386c02a8cbb025a00cc6f1821d190e02ec02e830512722abc49a827b169e05cc0ba811b0ed60232970c4f3190d4ab63638834a4bf04cc0968c58a3a704b46204e2f80c64b926d3c127025a30da61cc67321d11fd6687822104461fd461c8bf7182e441c7178c0a987330e4629868b0066210c3b7800b188b08146da4c399a1e088410e8223220e369c6228633006e1a2c41f884321f61dbc13993f5068a07c40fd8201187a30e48b8c0572301369e6d38e2fa5d643ec92f4da78446088488392590066002c1028d4a8feb1fd46874c2d985a19dc3398d8c985b38bc33d8d8497ff018c22e47f59a2618c4110821d0fea1a2485b883f1086430c87d876f1b4e2fdc5ff803f2642111c89c8c0b0a4230b402a8c0f86ca06aa3fad25f0cba196c1108223218643ec3fa868b10861dbc6d38bf71836303c5ff932104c2302c02a843b005d369e01c820500164fd26abc6590d11331611082230c4a45c262fc063184b0814049491586a60dec49f48f58442088c8e947fb89e6320a3e6cda704e1001e6878d2d11ea16b42cd8c5f000d0c8e05d812301b5001e0038c0684af347c23a8d2881af11d48bd400798820c8c47a8031025a001c48a87cd01ae05c470d8c8e82e3018c31684832619035e0318433025a0b6401880bb184a1fec6ed805900ae355c662825704e21ea43d687b10e9a1de43b780d702e202323fdc12d08ee1fea612c62d0906196c97047cd80624ab46fb93f70ed6309402b8cbd1c3632243e68384a7ef18b42d682210b46166c2d48223218643ec138921b220e37542478444a55b16b42cd867521d6126427051d5a4b248526d3c7b10ede002a003cda7064623d431c92ad0f621dbc3d68779025a0b6401880db000e02ec98d808d08de12041028db9261632126fdc481092637ca6d3c5ad0442166c1118da727fa021415547f98ff202426d3c29b1c36369c09682d911ea00c463d80bb1bf61dac3bb80da9bf700c410283849b4f0a6c6a549158b5a166c26f47cd83fe36e2191d3ff1a0e369c9ff8d31122a09c43d687cd0646088c10f811d18ed369e47a93ff1a62245434c8c450c7200c489387ad10921aaa6acc05f03e6475262fc04d09c10c8e1828123064523d69ff88f4984b166c2d684e0922b35649fb8c5e91eb309447a83bb07960bdc2d682210b36088c2708439005e098470d8c93122a35646fd8c5e9ab30b5416c8d589927324c18283011b09324e2d685a30b3616a463f830321fd309647a83bb07960bdc2d682210b36088c10f8da7189a36ac6a382dd09c210e401782611ad62454185811d190523d61dd83cb05ee16b4110859b0446087c6128da7189a4ffc6a382dd09c210e401782610c3a23d46b58c9304e2366c3d4866900da1b1c146811d0216320a9ffc5ad0442166c11193fda20e13829fdcd710602321a6fdcc49186e311418082d7122930966128221044637ec16b82d9188a097c01793f98c42186c3614e1b8446087c08e4e0da29602426fdc3bb07960bdc1108223124a249c0174ddf87f6106a6c0c14721693096110822318be3094017825f1ab20b541dd83cb05ee2492649d0eb093a126c1574c25a7f2360462f8223043e10e421d8ddf1bf600fc334806d184a356416a863f224e324c3d44c259b0210ec6fd806d0cd210e46ef803f0446087c7068e1b054e3094096847701221da4649c6c7237e04746494e0d9b0210ec6fd84391bbe00fc23a863127f638343fe84449c1b19a4111821f0f7a210c8f692b3192638340a38112a7f71a0415953f98b5a08842cd822304c200bc21c84e0922b08841118915122600ba9fbc2d718894fd6111821f012a0e1408f8115186d4fce21f843b0ac54fc62f2870b03c61592350c7230d4216ba9f7c5c7018e02fc2d783bd04714fb62db880aa7d707740f0802ea7d30d949e253e7887210f426c53d98572041c9ec53e5881e17940f18250a7c712d4257866f219d4f862db93caa7bf103c0e8824ca7bb17940e9824ea7b717940e98250a7b30c749ebc4070d7a41e29eac40f03be09329e9c5030b9e4f462db93cb279f20442f653cd8b4a167c2b253cb87c6034c11653c983220db29e0c3d706364f029e3c6810e35))) (q (q (ReplayFast.packedGroup 6 0x1a6c003807700f20abc02d811b100e208c62a8d7519d200cc04887690d8e469c8588e049047046c003805b055e020c03c80771a5a1a6c4038c411a5a1a6c01980910ed244b464790b1181633f2403cdf71afa33c441190b11c49020e15780831bee32246cd8c551a5a325490a87690d8e47b46ba942318aa322469690a91be64754247882481070abc003805b0236020c241865b100e01f461b803301221da48968d6b242231ca6b5c00700fa34b42798c8f284633da647c65b242130de32d8483186e30f46d68c4d8ed230b68969210900f196c241800700b634b46168033189a30dc624883509e61ef463188070d361174858854918d130b6003848300b6046c69685ad0b46166c2d480910ed21b1c6168c8318fe46c487f869b181642c464d4c2d8906001c02d811b01221da43638d2d09e630b46d5869b2162302c6d74c2d890634b48f691d30d361b0c6058c2c8107001c02d811b1b46316c6478033090202443b486c7010633c403e8d7d105b19a44164083991e001c1578085035e020c69684f32846387a676c4811bee325624a848f1be620962668dd4855f001c0428081055e001c03d808100b634b4412896f099a32546d58d971ad6320c6d18c4d091e4ae264acced1c1632546478c7f249a321a705cdad0ed21dbc36388431bb620d49648e1e9bb735f46c292091ae133b669684cd092e32662468dda904b0214003807b023605544128c99092e124c7054c9980f601fc040805b1932316c6788c8f1afa42cca094c9980b6020403f807b021a087c64c8c9313da282c2308a0f19da31fc6398c95186e06dc01991fc99db36b42768769255a3612086cc8d19da31646bc8dad006602ec180810c99330084696869b0c9a008c33a862900f601fc040805b257631fc6398c370cba00cc04887690ede1b1c42191a70d0e326c31786d119314aee0408dad0ed21b1c8f68d0a9b5b48546204825800e01ec040807f004234b46b58c831b46313466f8d9f0cba00cc24a92bb242a36ac3b587690ede1a6c33a90c30d8e210c92891a71b2e36bc412921f1b5950a66bc83011919509e30b86b0a84b112c29b4dc7870e15345dc4c85990a371aa11c67721d150860ec820c990b13cc642541f9a2642a4a0ec4f31c1d506e03291fea83304fc0a28006a82f088411186210c4600baa0ac535181d504e019921501760436086876885130c040fc8379070a452c1445083a106449a8a4c22104460984040802e8efb4524893410d84b21df4363828d0512043430481bb0e994b6e24a865d25b550462758d1ea81f177c12252ef802a047249ac93525de3762a06cd9f1c1e46c46bc540b9bfe502667b87fd1b09501e2de83e70e615016839841aa80742a468954018fda105a96ec4950c664b72990c7c50fdd42a62768d8189d637fa689c5ad0b46166c2d48c8d21fe13a46444d07a40646d2662c30316b5306e854818292df19d4874491f899a0bda448c48110711ff60fd854b2645046e0038d0f1882048c0968c7700de301a003c00702361ff46878c4102463602003c11b112202cc0568d0f079608841dd8223000e00bc12f82f11836220a003c7fd023622442508007099a02d405984ab08de343c43e8c411a3234a468f863128020eec1e182991a16109c689806d111e0e841474891800e046c3fe84cd07760f2c44882f104ee23d413c825f198a1ab4314843b054e095c4cc4891800e046c3fe84cd1a1e08841e182231a0e097c326804b05320a9c140802f08762244835825712de0c8448f48918876133411082232642095c4485321828e31dc12b8d0b06022dba683c0070ffa133468c8d0f02361ff4620803f1a0e0b5499087ad0ef20c8c6c054019a0e34649fac0450c7e4fd49904d819b0231da9ffc41512dd4fee6ae84f318f5095e12b8d188ffb046c2d6859b0ffa098461484daa7eb42f4222528ba5164baa92fc1d90e160e52883cd231a3e369e2748d308ffb386c3fe4c1b983631025fdc49d261527fe2d685a30b3616a462a82d524351ff64ff91071a46046c687800717f6369c64992691dd600f416a90b325d61eb43d887790ffa497c92893faa4bf0c8c644804d11ea48aa859cc8f060235f2775cd43060231ea6d3cd0f17f60f2c4ff83bb220e0bc408d8da70c3a244c16a8d53245644aa6d3c11b225630a61108223087201340174bfb93fe348c08d8d0f18aa312461b812b060210ec110822317f623d401790eb016622125fdc5ad0b36013426d49ff9a46386c4ff83cb1c3616b45fd83bb220e0bc4691811b1a1e166c26d8c2902620884111804d11ea00bc3118da70d86324a6d3c885016624ba614c221044611c45fb804d11ea00bc31186c31926244c16a8eea98370b546834bfb8b5a166c21c84da97ef13ac64349ff89d630da08dc223043e2fec9fa811b1be62fdc707811d09e6323208dc00702362fec9fa93ff13fe49a460d84e9185127fe5fd93f51bf64fd44ff8c5509d6386c61b49ff97f616b42cd84db280242cc21c83bb0796099c1788d0f17f6497c110822313fe00bc0ac888293ff0eec1e5826705e2343c5fd925f089e369c4ff50b397f6046c9fa93ff000e16b41e583bb0b46166c2d4940305e2486c32084e92165500e5fd9106a803343c16a82c917f6001c08d93f527fe1904a0084e9220e42ce8598d5ca20f16b4110859b0446) (ReplayFast.packedGroup 6 0x503401c8e0c8da335743688de28ff31fe48d887bd0ede02442768039190d1fe66a18d710da300dc3fc92c2821b07cc68785f3000e046c368805b004637cc8a4807f00f60432368c0070046046c68781f31a5a020c04288030da219bc8a4807b02aa282c8748c928da3001c02d811b0be6343c04186d11a59200e895800700b6046c2f98d0f010634b424d86d198aa00cc04887690d8e49a402d8dff236235d403c94028be7020c69680630be600cc34d86d1023631646288205012a1da489691bd18d219b427490e918c51b4669688030be51a6e26684d118a517ce69686d109a22f1c36884591a1e07cc04185f3283e0a6c13082210446087c03c915d005e047c21c8da700c602443b590c31bb24b0c7af45f380c6087c2f98119023e02443b486c70d3517ce22c8d13280617cc6bc4bc79a5a49a404149c597ee376249ac13318b51d7601191568da334b4041926900c6046c04887690d8e001c68780830eba1b4403e89350bfe1984631931b05364fea49ac06301221da4896845d126a152c67b493589e6152c639475d80c6046c0488769225a1b1c003807900ee1d7422e89352362152c66d4935800e01e403b94088ebb19843348d848da311648e98c9326391a6e69891b11a1517ae696821d044603fc16482ef1a8e18fc169c445217a449a0f9c015000e014c0f98d97091a0054003804f03e632cc0288d4700a6365c94c8d9483e700540038051009e014c01881f30bd61a6c36882d300c6321449a89c50eba4fea4e2d2e11bc524d600a8007009e332c2798c708ebb20940ff91a10f610b4e6ea8cbd1aa632246dc863f024e0b4a368c015000e07cc2f586d1043e4572368c143220d1a6e00a800700a61fd22f5c083002a001c69686410d3617aa2f9c0610506049c04887690d8e46c46c0940c8bd703ec35841f38106005487c81f3002a001c028804f00a617ac09986d08bd7020c00a800700a207cc02980310eba080404a876b0eda430c87d91090bd636d49678d4a8bd700540038053009e014436885a90b3614e401889351a9e14945828d610e2a0eec2d183c30b3610a42f98d67082a17ac5e3493586a220949628de70e2a4bc46f748358c7e0b4a412c63f2555208e41189cb02ee2772411c17f02f627123aec015000e013c65446d19bb233047af92991b7907ce00a91fb010707cc24b81f3010634b426a8c98855f097c028802e83e734a40418d2d055e07cc01c882483e7020c157875d055e07cc0418d2d10461b4402d807b09a2367c41a8d788da307cc49a86d0906b32340938e0d106924d64b78d2c8da3208c3188441055e020c3688c491b3d1b4649a8c930da201746418c8f824e0242641c7690ede1b1c42191e51bb51b4663f86d100c2215249ac085020242d4368811f0286195c6bc80611269208e15781f30106208c0408e1b1892367c62dc127191931262688d2c9047020c0f9843b2292013c1578d2d10461344660482381060abc6968c95100f080404a46d18b5a168c2cd85a921fe201c70742af83e6020c1578823002a312470d801500a6316c028804f087634b46418d4f1976321c319805d01221dac3b790fb108609cc34383570cb2195c6f38deb0da2378a641c01518b6448c10f87ff21861dc441f8091012a474402e805f03e219646398c9b071e466a368c69b0da219248a74c5b843e047c099812922ba320a624c823002a312408f813302524362624c0831046013c1578c49012202540308201195d3126041882300a2013c029801b055e07cc3b788431892316c03092da98b71dbc421876b218610ec6968d711bb632bc34d8675160a47446c486590c92363436886289893353c6a18c0b8c624c12411c2af03e610ec0418d2d0442088c8a484d518b6302c62480910ed61da486186c7191e448c6a78d7104be20d4017807b10453126110822300b60184017825f1a85302e04182af18b607cc21d91491892302a62dcd2d043a088c08f813301fe316c85e8c8e989334b426a876b0ede430c4219123261e35c2605c09100c2342a157c1f3087602140189149056507ce0418d2d055e07cc401c03909aa34623aec8251a5907ce696821d044607cc4018c0b023e134407f8c4905920bbc3ff875d1ebd302e4018d2d1816018c0488c958ed6430c624d2d11049200e09988030ed64502401d0c31006448c68c480389aa34b20f9cd2d002a014c027805101de07cc86192d11baa20946a781331c5d07ce6248221043e1dac40180910126049c0f88d1f0cb611742a190b503ce31c40f98c729893088c10f806300ba044c64442af9a5a366c0318c49055e02443b590c3191f134426a8d9f2246365a62dcd2d05920bbc3ab8d46989334b4157811f1a5a08741118c4909a203fc26a8d9f05920bbc6cb91231a8e1ffc3aec75d0ead31260298d970cb634b426890b91b3d30f641f8c37a1864b42605cd2d09a237ca412c4d109aa3762411c4d5190d201e0a190b4855f00e426a8d96810734b4003811b00b60abc041807900ee201c6768823104a31246ba8cdb0066196c6268090904b001c0418079100e34b41578ced104601dc02d811b0cba20940198c3d229a3142412c00700ee016c08d80910ed21b1c8f288250606366c3fe8cde904b001c03c80772815208e003805b0236368c62d8d7d1c3e00cc9724807855e34b467680831a5a)) (q (ReplayFast.packedGroup 6 0x112c69885368f973ddc20287ca9bab0f942de8d23215e1cc26dec7951a4536e60cc87089b5f062c01747638ec61fc26d6d09d075536ae7578ea71f12049476a4da78206091211fc1c1047d368e1e890a7058618a26cfc25104a601dc08b4d9ba0e6105a6cbc02503d5365625a92230959363607e8ad09b130cb47ca4d85889613626c0c1050bba09126bec321168d35e60cf823a9aeb0c7c3ee4c458b8e31126b8c2c3258135ae3f9841a9ac3422c0b786df0a7935762ec82449aa7040c0da823e9a9f06bc1064c6387e2318a6a3c1c10bb2090a698c5a509b134a60cf87089a4716f49e54709889614f2382c7050e1218a2689c16f065e0daa687c33b24e933f61f8841e99ef09d415a4cf188024d2a676c04125f533a632e914290bb016442e4ce588ea17ca2f5c0410bd50a26030828899bf19748da4cdb843a4fba612c0611849317e2408c5e8f9b00f43e64cd38c7e4a9a665c65b256533062439196997b121c9074cbb8916495a659c01722f9306e3798c1a9417171c5054c9b8c5e355a169c63d05a5326618f930c992b176c9ec4c938bbe4d52646c3f126cd202e1ef880a801700cc0054c8987de4d92271c49709c509b6020826c990f018496b4c8580864a5a10cc067237d058e10c8162817b086c05e433984ba0ce215fc25b057d301e2ef8c06978f100c5e3480187ce2002641c149023131fe02292c298f701b498e4c778b724e42639c48d23892c160218b0498e301c498f4c6987e64cb2631c5c726891546035855098b710348d2481f843a207a62cc3ed046d0146326805098ab01648bb4c51881241c44368c5098a710349ed4c518bbe301c12186f7035e1592624c5e30bed311620f8239017e435a60dc33b22d5301e204873897ff0f9c2de879510c608ac9b0908a97ef16e40bb83e704552f1e2eb933e946316ec9e54a0f8bbe41c4436824306fa1ce2505c19f0de614ea4ffc3f326e527ee07893ac8b1b03cc9e1438190da1cec39b858d07021f7a4f9c2451ce204ea4e4c0bb0076306a4e2c5d9036e090a4b7c6f326e924d60e8840f072124be1e383b704ea0bca443c3ef110d23d61f78275110f4d249b248018b7a08b23fac0570a5e4dfa368c5c904711b0e1fb831b0572105c1d9869b86e60c32269c6bd16d5014602882ef0501131e26384d30b5d17ce01c863110be196c318917b007220fc41e90c3225a111c2b88bfe8bd7149c1ab81828b5b430c87d8800879712a48fa42af8442088c15743bb8cea1afa169c35704e5095e00a90ea83e7112c25a410da4320a3204dc379051d020e03b81ee80b7016c6038083013601bca0c409b9a5a020c086809b08de1fd400388f509a2135487581f31be612146ea41f388e611e46ec410d81061fd469682210446026c00384d1016631dc691810d005e10eca08410d9a1e31dc130892f0602342a041c7f51a5a0884111810d000e13440418261005e10ec2d64083821a001c10f915d021a001c3fa8d2d0da2020c23784d50bd6088c10e80ff0592134411081f304ae3bac4428887005d095e041846f1a5a1fd4086800709a21b4426a8223043a03fc16485eb03e6088434d843b113e00ba0f9c5f305a607ca086c0a3010734b42d185a9021a001c08d807500e601bc038856301060eec1e58da31b36337c12b854b14610f2e0868007023601cc03783bb010601d42d185a900e2158c696821f2166095c1e5809f13e50f2e66d830118e5095e12b84cd09220f2a1ddc0750b4616a403885631416283c04f85771391020e086800700ea168c2d480710ac634b49348083054e0eea041c07501050eee003807500de01cc08d8c930776282c507845b13fd04363fa8d2d0b4616a426886d109aa1b0c47a807500de01c42b191b90d36095c335810c8d37088c10e80ff05920b4c34d46c39a5a1fd436884d1126a1b0c2d6843b22920ab22d6cd2d0446087407f86ad0b590b4e31f82d28d871fd46968223043a03fc35684d100ea01bc36149359a5a1344234893524d201bc08649359a5a1fd42688469043e45746968223043a03fc35686c38d860432401c1b519a51fee00a90f68ff3423c50547f5802a011c00346d1843a088c17780fe8d3727146ea45ad91ea42d42d642d3808a0b4a2f5cd471b2e01142f545ad8d86500c689941d1be50f2ea148d9e8777046c1e583bb13f60a9c178410d821a16b42d1859b0b52383c6ff84eb21fd17ce6ec812b190d07ce7af812b18f5020e6cd8dab00de1fea02dcd2d00b6020c3fa84cd1bf5043610f81192806344c2798df28107343c0f98083010a34b421d9149021a001c08d807b0ff217cc0aa8c93142517ce21d81f3229234b402d84cd0be612346b845f38106343c02d810d023634b43fc84cd0d3612346f18c4523f9043602d8d2d09aa020c08692b527ed043669680830ff2016c69684d51892447c691848909da321a02dcd0f03e634b4041805b021a10ec8a4849f256a25bc6498b6e80b7016c086c5f31a3d016e02d8e1b087607cc8a4810d00c2017463f410d887607cc8a48d0f0446088402d802f04be505c08680831a5a135433786c30da1016e08680831a5a135421d81f32292343c02d807f00f624d43fc8c93100600e4048876b0ed2430c3638445281a17fc1468c7f09da3612401cce51ae2378c6da866322991fe633790e88da324d436887f91bb2) (q (ReplayFast.packedGroup 6 0x4fee1eb82e0a7ef00540d253c986d601541b453978bbe10241214a0f8812283a9c8c409281d14fe2e284e10b4a14fa96bc41b20e64b5a9b0c51526a7112c86952fb885e47563a59016a2ef1924358512ba45a1cea882d3af0812177c9a950df8c9a1ac239ec6ff0e7942e69ec873aa16b145483dc5c52849077e0ef81db005d36be2008d808707100c2ef8c070706090a6bec5c52209354e00a8116996714742d74b4987ae107240fcc6307e208742e49281103e32cc5a44135826a1cfc5bf93c9192a2fba5a4cdaf19f925fe12f826506d124be20792fa833f1bcc2e3819e8f8b177c204907110da4752189c40f072504d649781350f8a047c18947c59afa1f145b2442ba6c21aea0cfc19f20e904d609a83f126aa2c445a4892f026a0fc45a38b7f08564d549ba840b12fe040c15c831d042e07c408f83e5177606d434d8ed71e5201dc8ae90df04652d262168a8b026a0fc40c893ab077e0d9c1518212966b176c83d4b1f855a0ad403990e092ff369c6a98bbc8fab01240d247c5863e0c7459a428787fa107209acad1050e2dfc08f8413125e35f409a85bd065a3e449e490b50e4a417a35dc3fd0e861072143c6bb17a10a161438285272d1e5e03b81e48e6f0ffc43687d50e6e1f7a35dcb7f07d204d449786bb06760da41b5826702de4e441f390970f2e1f145a380d30d870ae416f46bb96fe0fa409a93c90572034c1f1892f2722085469187930f2e1f1416f826717760da41ff912a826b04d456846b7a12a107209ad0b90dbe24bc58f8b4922ee04d2189c32d05c71d2c2178f94826b2fbc06983e3042a0d14691840705720c743c987970f2a41743e387df0f061f143f68313061a097409a82e305be1aec35b80610c7200dc13987a90d8e485c19b86c312fe1d3a8bbc92f0dbe42e40838b4996ca45dc3a18b80963f2cd458f8b4907b235f41fc8743083a425484553bb880e041c9dd53ef8b8a13629e0c3ff080e2ef285cc3e92782103421593c90e7e42e29ecd05d10ed42e636f90b915a14f069e08b7ea79324bc5a343a7874e024a9e0c92f168e4dd45888ad11a461e4c8388da717dd4e4618e8b46a17342e4691469b8f3e1e8c3aa87c90d354de6206906aa6931e6c9a45177955a42e48bb5375880a101c5895373a13a106a82cd05902794d962dd936489ef176c27b53678b760f649b2c17704554d868398da6a6ab1034215510182323b32563c6bd1dc524be563892f17a136361f39096925f44041e08325213610b439f892f1b19379e28d87030dda379a9a6c4090bbe47949d7534b9f020dec7d3529f81964a7a9a4c86b0e654d16128807704a54cfe2ce8250a65b3db476a830b1f1d42ce1818fe4925f09d41f783e7125e32241b386df02de422c8579096925f16f41f383c7125e426c35290b2a6571e544005101958e44041f7842717a14c7e02380b6a63b01bc8b4530f8bb210245e381c123c90d761ae83d0a61b05bc107529fa0ba2002944cbff10e14406563832517a140ce34b82b0a05b01c40f5427f84fe221a7ffc40d084d37ee23786889bc701cc8b34d8980920db25b6d06f275d2b1e20983db17de1d0c70283fd083a1fb44318ac707de09d45b6833b19120d9c36f819f1bf52db66c48bef0e962a2c6f1827507b61d0c70283fd083a1fac43682c9068a3fcc8168fff011649d45b64fffa02e39f4154829d20663ffc319865d251209ba816c7431fe611bc34b9101056240cc8648633205a4a7c137510188de1d0c80b82a9053a40cc7ff86330cba440413752fb8e16078c1ca52f187b60ff49784d798b8e35e2978c74325cb1074970c7eb25b721b493a52d78bbe4312968c50102754b3e1fb83a108354b262e29378a587171483a52bba2a61ba295cc7ed0fb94ace19e816506cd447e1ed872e8e6f447c39b52ad8bb61ce2955c1d304194a9e379819906d94a5e0698ea6a4eb176c9a6525780de01dc105524d8d2e1c7a916cd6b10f1488e0eb84610acd4856190920f883a47f63f590711b0147ee1fd8d80a3cb41bc12151d5980e4cac12151d38b2a169427051c58f2a0c848dfc7ed0839465e1328dd8a2fb0ff48cb50b381961cc4848d0af1001362608f874b085e38146c4842f1c0a0f6c5f783fd083a1fb443183ef0e962b1c9d690911f2a0ba42d890b327912b1e5f7842f1c0a0f6c1fe841d0fda218c563879515a245f484b51a18e460b0c1e8519b87de09fc37883689b4f177c6d347638ec604ea8cbc86110d6283c6b55187839e48b28bec16f1bed323636f8c8c827304e43d15157a2ae116c2c78552a2ef2c7c6918aaca2d707249b751578a02116c27a514d82323b528a4d0730485450e28a9186a22f032c88b51418b7a1cc2895c32f0fbd447e1d883090715441e2028244a1ff16f41f390b90455436608184051ab942e6857908aa16b034c69193c10f8a1e5a859c6df0e5d42a612980bf1b3d423e3f987dc9dd7062c0cd802e9d5f427420e4d858b8a3612717d07308393896839824495d30fe41fd8ae89c3f12f46cf4e1b85620a541084e0f8fba38363f58e0ba0e23dda702c31f16fd37fe34b871a9bf71cbc2dc8be49bef09d41b64df3878e0ee41b44def830e00ba6f5c4b3099a12c20b5c25102d607aa6f3c33f0db9378e54583a11775376e4dd89b70c512b1e36f86f30e5e422c2dc8ac69bb30cf40174d318b8a) (ReplayFast.packedGroup 6 0xcf2587c5d10ba6173458754a187f62712836cbff10020f1c836513187f644c2883c103220d527e41485eca93b01fc2355487803a005407f54758cfa18a2a37c5d30f261e548388829048a04ac2f65443a88651bc720812d1d3928bea438a2ea807500ca3a8e4102663b72351c2c50d45526e2e88750a933184423554978b4a165c29d5495a3f2093aa49c3bf076a0da2a44c25f291152461fe80889af30fc46bc548f8a6a136a517ca2f139d52360f285629dd73bac20f548b87b208b2a44c26305e51aee1ed86baa90f15fc2bc89d0867b147419e54858c8a115aa41c3fd0d6d520620590c8a8ff271c2bd89f4a8fb0fc48cb836b06d2097c775547b84be0984158547384be51ca442c5d30eca0902441d479110a0c6c441547986420c7c48952a181de00ba19ec33d254151de1fd841ca8eb500c093812b1cc5368e1f78da29bdf013c6f7547384c20aaaa38cf5905ba3e7aa37c127024638eaa01ced528063e22a36c3fb1c4951ae319946980d2026aa33c20704a151960e985629bb30fc410e90a71bb20f42a31c30506023dea35bc3db0d6e447a56bc0f30da127b64f68ad7063e27aa4f6c31b064227b2a30c5d307f6517e2f6879d04895176a028244a8b716540b64a2f8af628baa2cc76307552c6e1f28b1a9b2f00746cb5457803e00540d554118dd650428a0d0d504252e861f3879510c620048a080cb174151568568730a8a70cc497d5451a17a2092089d1e9022618a2850c06f214202daa27c07d21c1513662a82810c9a1362041d13d01051e5e89e8796a88f047c19654439d4e396c0908ed49aa7005c6a95439802e005408a41138eba00a408954378502015410946d98db20d0aa1ac6490de90b8e2e4818f05c542068408bc6a12b0f6c1ce8c77212a44caa19c6f326b550ae0eb806f04210ade20182b693e7040c4f94da7880e369aa09c5e5235d381638581e6838f071c5f7434d80aa0bc2171c0f90469071e1a684131c0a0b8ca09834d038e04d4a158b9f0826047c196842f1c0a0ff41ea841d0fda218c86d8c7717c950ae09a9435173d504e1a68413085e3e9a9cac3db0e614dd6381851b0ac14d3e17e8388a26f19e489b4e1f8b3e387a97dc2b907ba1d52972c6c50cfd0d360e392e525f62f42170c8630e5a1f0c3aa834d05c14bee2fe8b11038e0fb45bf9375168e0ae41f28135173e085c5f78da70f3e1d541988f3f17754b965e892e187da4d526d6c3a31b5a202a96dc39d1b354b5e7ac9097a856425a5dec5c509c22ef426f51e9804e0084089512ba86e0f425e9c025003e045a5dec44b0a1d0e361cf838c97431a9417a46db8db614741a14b81a0e20c52589c40925ad2bbe198835a95a70ff48954ab3894202da556d4490e751cf62878fd0885747a4155434b8c3a188c35f41f38d2e07ca15bc5d70e79071e1a581c715d20adc5c08b13082610bc8fe8d74856f2dfc1a581c715d204d418f82b715662bbc1ec842a856f071c1a58ae907aa0c7c209842f25c9071e5f7941306964d3c5bf81c717a22b44556832507d60f7c10a9375177616f419892db1002032c569887110c60adc3aa4ad3a6ea49d2556c325266d1cce35286df0e65071e5e883eb064a4d620e1c1c70012070a1a5c34b16fd1cde84b908b02de50e21a5caad288604d439b8ad3177a2e845e9839d0e960f641a5831f082e1fb43ca909710c610bc97d908b0dbe0d5c38f82a51fe51cde556834b28661cdc39f92e08e6f50cc5569443063e0d2c09a8ad1173e10bc1ec841d0fda218c3f583d9042a2eec198839d0e6e1bdc9ca8718a867510c5e850afa84a42bc63b4aada88604d4a198aad15a62e045d08bd325f70c7c21792fb288e35d2a24c3e72891512e1d19373101509de13b80a905694b6e96d8792a5c34b846ba4aada8662ab2a24c87110f235aea168d6aa573097c13082ac96cb1c2c38e4aada88604d421792b9155a2d345b283df1c0a1aec97d9447a85a1fb295cd443085e04d4a2392fb25722e7aa23ce0517a150cea218135063210bc3a5943315a62e045d08bd307c216f43ee87ed0f2a218ca1690971016422c0b78a8d06ae0744a235433a8861d2c217943328861d2c2178319026a0744a258aad169a2d941ef83fd083a1fb43ca8863285a5122a25c135173e510c217831928964ae65688bd1285a4ae2a25c1d128861d2c217831915a22f441ef87dd0fda1e544319449a12e422c0b78357288f3fcc151820ea867510ca19544597de1af45bf5443a69e5106192840d215550fe0dc83aea87b21843c983df212e0d3c8454865890219a443253bb855a4eec1594beb8bb22faaa1dc2a904254536196914ca78319bc314434ba7822d642018b8085bf0d2c16f54398dbe41d2a16c3e7285950de28c8517068550d61d18a8aa867504c5458bd107463e9a9a7d34f15a14eee02593c4a69f2d1c69187930f8e2dfc18e82b927762fba8b0c2a50e3d0ebe20186ff22c22f1a18ac4091b010c4618a83af06210ade15b934f0e6150c69a985a521c550be36f8718a85b1e54431909706aa422aa15c357211550a6377871ea84b0f7c2dd817f0455507e3f6941d87ee106a6a3c4011a8d5066336870ca82f01bc08b5135a26a422aa09c135173d50463778628a69316f41f393491001503e2cf84daa81b10fc21c8536a817167c1295409899e3e5aa01c1291cb5))))) (q (q (q (ReplayFast.packedGroup 6 0x389c1c9867506f638841818b528f17196c32e8d768ef337f42668df48d7f1b1c8f68d8709e635da31dcdf91bba11dc611460785ae449a302c067060204322f5d3ab0355156e3a2939281af18c406b43a98a4618ec37442578a921994380410d8cba043210cc3fb0ba61d420c1c1050a06518206ec7ed001f1e5443181ad211500262f1840d04a1000e389800300120a847c04009801211bc3898e7d001d00c6a7294e71d19003e389871129b2002400194e52076003c2468e6c801f40fc8018e87206e0a6c14f92b51fea407477a8037070a1eac96240038e2600247db87130e225364004846f091a11cc00191f91d1a411c153863b0a4642f4a6040038e261234001800f054e39b2001c7130e225364004800308e61234823904b29a63a6a007c71329b200242398523001e53047a783530061003e389871129b2002400185230c761234007804506a64b1401887a90f5e3d4472b86c710a24ad415486e91d9e3d143038218801f1c4c237866d08d239ba001c46f09fa40eca6b82a705421dcc8fc8543001e121481f8ff520523d343ec837900d207f43c680030971003e242900280131c4c004800f01ba11e40c18e93054240120c1c3cb09264b2c73a40dda00e0a849658e92801f0024389800f1fa100c60fe821a801f1c4c00784791f89003e00487110e26095c018800f1c2e359c24982a71865003e38987110012003c12b803108de47e40c194d90d2a19b40fe83a909263d7c12f92df0a42086c1aa8f1f08ca10e406e43a9801e0f2c38987110012095c018846f23f2060c21c94d90d2a19b4737825f25be148410d83551c96119406ec7030ab60374314421b86f20e943ec821b0d8e181212bd04b09260f2c74d4031a9b21c4c004846f23f2060c1bc869506a618f41e5803108ae148410d81fd0749086e3ed87d9109e1b1ca6a41839ea2124c1e58e5681bb12ec29740318062015ca7484b8801f002421c846f29b21a54388866d0e260ef439087231c723864314849308f2097c130897f186a38246b48d930ee647e41a9870b1a060de449f400988721a543368713099e002495a80dd001e0ef439083cd0e46328435f86291c66097c13084cd05f235a46c98e2b05ba0c2c489400f81ba002495a846f23f2133ca6c87110e26003c71b8d01193e07f49658d91030630cc1548075000d060e1bc8033051212e46d982a51acd003e2378009001e0024237866d04ad037600484cf0e2603749658ec081bb133c38994d908de00248fc8ea103fa31b43888ecb18de0de4007803100b212e475f400f801e1a54388866d08ae132c260852f29c1003e2ad93508013133c23794d90d2a1c4438980dd009a0a9c15484cd08ae14840048ecb1d7e3b1476483530c7a0b5c2f5826e80131a5423780dd009a115c29084cd054e0aa4389871129b20024007900d1ffa3fb480583530c7a33b2007c0dd054e0aa4026846f29b21c4c0078f9503e23dac7e2803d05aa19a40fe87b91e723ba40388147016d003e06e82a70e26003c01e8f6a801f1a5423780dd009a115c15487130e2253640c18feb0a423e541a992c50f5e4424428878b0f5a1de43d486c71f8a0ea40368c7b063e003a0c1c2a70e263daa06ec0dd1ced003e007828d0bfe181c374400f874a0ddc1b982fd001d037638984811f89003e1d483db0636036c06e821b001e16f43ef81830f2608aa73bc7131cd91ee610c83230ef21ee271fd10f23810026267846f05420a6c14f8ff72086002402b8457099a148471f82051cd938fe71f8037258a1eb43d887790ede120401b90211d8e04b416a9129011938fe1a9863d1cee38fc74c8ced84e20b542f5c7ad0f5e212442886e90c161aaa004d4e90012392c2f582d2801300dc00492c48bd71ebc3c580091c9617ac0ae82951cad00263d8876f0f5e1e2c62f90211e3a3b1c2f5812d001233b2821ce9b0902411a749ce930902124c8214e939d2611e474654e9840a080c7254ff79cde12047fb54d7a9ae410c24290369e470d441a98f22a9cf123481b503ba0763a1c2428e92a077124c246903aa9cb11cc2408e86a9af116423c94d6a9c701bc05b54e1a0ea1192a6fc70b03c9481e0199206a9bb00dc04854db80c202428aac66922a953663898fa6a9af40ec2399042a05340a481f8ff51e9a400c0fe837906a60e92a6ac6e90c0e4aa28a9d15304e53c661ab8f18a9a701d487c4eaf9d5e415a9dcc3fd0bae4ee435d54d18b824cd2a67c5c10bed53363a28ba2a99716942cb8536a99317849b154c78b8a14daa62cf5f20960d4c81853f7803e4fda73ece7d040a12348144e7d9d0e39f423981fd1d1a47e472b50bd808a4b1485e8448a987524c9d554c19fee11cc7fa54bf8b7e41d2a5ec017002a02ac8a054bb9b1a451c121543f866250faa5cc5d107b617b4413882910da218c9c9872f0dee1b7c38d535b86764d6aa5bc39d083152d6337846493bf4f944ef54b38b6e279aa58c3df045552be20482469a531bcc6944c5f806e317a11fc401047d45ae0c4916aa4eb101c93a4c1b87e2306a169c04105a54fb61ef93ec837b01b40de47b580da1ed2929c07724a50e062018380a683100c9a054a388062d42321c3d9294509fe321827ea95b1c2c2b04b5d87fa0fe41fb8b5ca9570f9439754a987c608b2a53c1d923c152969ec9056a9474dcc116433d830e) (ReplayFast.packedGroup 6 0x1e36421876f107a1e3466e837d03f215348d446c98e461b221ddc72307751806152806b1846304460191a70d8e20f43dd881d06f61974342860124dd1b2617590de8ad709f4152806b0ad61b246118c11180630c432e91d90cf21b1c3ec883d22363062364c43b0e4616ac1e785a10b32097c3648d7f19ba363c02f81f90cf244dc3ec86511ae6362c4b0884e8d93018442386550cf2389c67f91d903f21ef4363876f107a125c364484f891e4b8a423c06108761c8c390825f0fb218a43158651108e25fc32e806101361a246738cfb109e20fa4bfc84719e6377471181f9007248024b0c76b109f430c6394847892e12346ee456b84fa0a941e483c5072201ac2b587d90b0a393c4b08847184630449418c18908f2584427884692c31c846798cff19d6339c3c5870d0a8611748d980d6909f0de40fc884f104247646fc484f8e421eec3de87910ede46a4049854300721c346f648479afe33746bb8d7303f218c4983456b80d6393c13e82a50caa15ac6bf8c1119ba35dc2418c4d03f2120c0058093189600d41748cb1182e362c3edd21f0f5b30b441e456b8caa01ac727827d054a15ac3398e27186233fc703848323b207e43de86c70ede20f4364c00b0126487c63580351c6a0ba460b8cd08ad701ac727827d054a0f241e283910ad60de46018cf319d633e424186c9107e210c861876f09d233bc3d68ce7040a002c2678c3e8f5b120c3188039088915ae2d085a70ac6195490b86c7107a0a942b5806b1bf2380488c8497183915ae32a92170d8e20f4152806b0ad61b266018cf319f2120c88c464d8e864ee22b5c54b177109f603582b30d22097c1e483c5072201ac159864704fa1c8c39087d90c5210ec2c286970b42169c21d856b07920f141c88961132a267c37f8dd11b1e0de467f45858b0a30642408dd68b0b11cc2468c1c84fb1c8c39085a10cda1c349f9862880d70a64151806b08de09f42c2864d265e1b22367c06719d11b261e483c507221c842d085a70ac61c3433986bf08fe36746bb8ceb1c020de466246bf88fe36ea326c58504fa01ac14c82a70c9a1e2c237845f08fe4b7c6dd8d7719d6381c2a69193197e14d438d464d8b0a01ac23785a10b4e159491b45858c9a01ac237858523f210ec13e82a305320a9c391872104be1c6c32886290cea122c1e283c9072637b46b98db71b321afc6f2464d879a0a8c14c85850fb219d4035846f0096194c2b491f904fa0a9c1de84910d92133426782f70c991b261e283c9072638546d08d7b1b7e384435fc37b1989193688a82808b0b01ac13e855188fe348222fc47f0916375a221c4cd1c5109f61538d2a80d70a9c035844304fa37e2221c06b054e213c36382991afe0a8c6d2912d00da47048aa91b106e21f6c2a1861f1c4109f61538299054601ac6d287ad0876213c3638dc31afe09f467987230b560f3c2d0859904be110c710866306060a2c22f837b226e389a22fcddd0b32169c3288e230a6e148c5bb4443810e1b3a13ec72300d24aa48d886550d923882035c84f0d8e0a8c14c8723078a0f24688868b107e430c13e839100d619748f6845f0e4216842d38ce318ea01bc2a88cff088633ac2b1806d0e1a46c43398cf888871c8c2d583cf0b42166412f843b0cf244dc3ec864d0ca2339c67a844319f515462d085a70dee0dec8eb8565051633ac181926119f1117e03492a9234e46c46e490b11ba101ae14c83c9078a09f41c882a3109e344489687210b42337422f878b1aee01ac2a8845d1b1e150c38686730d7e361c64084e91af6051c128811888bf09f414c8cdd1ade0f241e28391109e1a2c42090f110a616842d3845f0cf2363c2b2854d06fa29c405a8bac88bf161421d87230e42097c3ec86291ae619446c5845f1b1e0df4395c6cb24dd117e390845f0e19161621d87230e42097c32a86590fb218a46c78d730ca21c346c5845f8a86148c0fe858484fb0a64345883f2186117c32a865d04fa1e2a22fc2a3109e3444363872108be1cac90b83710fb6211c489c6790abe1c32423d12d0d8e46c490b83710e42211c38686731a65211e391854308ba211a3edc84f0d8e46c489687db1ba2372436791bd1b751f6e42786c7012e34f2395c2991a1909f614c843b00961c8c39085990b4e097c3ec86291ae6194413e8d8b160a1f6c658445f88be021c3954847a1623802395c2990c15117e14c845f0c1734840368d0c88bf0a6422f860b1a191b3e21d82a70e461c8412f8675273a18a2305cd1506f634f222fc3c9078a0a641c982a3109e3444363872308be182c36791ed06060eec64b46cf8e46320418283bb1b0d182e1458b53190212840598d7b0256281a22fc299109e1b1c22f828b1a19117e14c82a31a221c8c22f8d8f06060eec718445f8532343414c82a3109e344418183c9078a0e4c03888530c1602d4059843b0e461c8412f81171b2e150c22f87010c521b2436586511c59182e15382990546213c68882fd05fe0c0c1e483c50726040422c868b107e211c429930b17622fd438e871b0e7e1b7c99285db24ea150c43888750e02218c3b0860b0c021b3c27d87550b160f94355872a909f0a9c41e868b1a551f6e103816524cd1f66391872104be10e43298628888718d429184428f5b10ec6bf8dc30e4616ac39083cf0b420f142cc83c904be194c24e91370c52)) (q (ReplayFast.packedGroup 6 0x161669585850d15187e68d828b021a097c3298d210c031c8c390843b28e901ae0358c08851701ac1458c088be716d4a5c428b8516043414d8d2a8517120c345810d05161f6433d883d225a473469e4585807230f2214c7210cf60e3c38642298f3608a20e1c6872406536a086c10d038634aa11ecc170e35070e348825f0c8e0524152823d1a2a01ac39187210fb218a40e18dd7007216142f98d9d077a0f14389869708524ffc70445f39aee381c2b5d1590abf1ef43b78c248387070c23b84678d2e26620e1c1c31bda36641de83c50e261a5c2148df10b0a4ffa0e1c1c31ae508f60868d1500d6097c61182a50c8e1a443ec81490e461c84314823d1862161460983bd078a1c4c34b842927fe30d211ecc1103870f141e486f706f60e4c4b241498e461c8421d93c0821b34540e1806b078a0f2434082b3021a08f46088c190cba18c42338c1d0abe00040338bfd010e0e4c618837b0d0a01ac61886310cba1c8441f883d2186214c0a485430e021b2c24590b7185e111c60086510ad5052603f863100d60ef42cc91231842052499291c90472045c23793c7002e00946cb844704261484607455f80d6119c60e865d0e424c0c41e86c7012e485c61883711225119e03580d70c6211d4036884b1862197441f883d21861b1c896921708ba0dc42a1861f185613cc5fe807723922fe4175c03f088908f6086823d0517120c2f98d1a847b04340358681056634540e1825f047a35cc030828b22b21b1c41e84970cba46d43648de08517375c3908ded0516157c33c91f90c561c34237925c847b34540e18631091e0bac300823d218620fc34493050f16021c6c7423d9a2a0bac2478631047a1dbc421930508cd08f601c8d1505d608f42334601891e18c432c8689107e20f486186c722b2119e6398d8a85d7123c318803905d6196493c42eb8ca2123c31887230b561c841e785a10b32097c233843b0c5244dc32a8689107e210c861876f238e0bac2b5c52106ca1bd2233c48f0c6200e46bb930510861dbc11e42eb9b1e334403081ff109d0a2e39185ab079e16842cc8ded1bae10ec89b410d9a2a01ac34082b3021a0a2c23382eb0ad618b431786c91c5115ae019820510bd119e23385350e4d0bae68a828b0ad60814175456b8c5a18bc63384d51c510bae68a806b0d020acc086828b08ce0bac24180630fb219540e1884b260a20f442088430d8e43c43b7828d012a041c08f856b0ce61c7c3008275064a0ba43a58c6718ca179c35e85890dce2e8a300d3051082442462a83450c7515ae6358c9d00ee4722175c7d905d600cc62582e9182e362c41b883d225a47346c786731b0e13a42678d7a85d70814300885f05d618bc60b8d8a88cf119c65880350d921802233c2050906018c3ec856b08ce120c01a8cc323ae334433984e9199915ae1028729099e15aa394c48300c6119a393c48300c61164329868100d61c8496f86f509660d1413a8365099e14242b5820501261db4884863ba43a0cb2300cd83040a18b442f456b806600d461d4467a3461a2a145c10d00d61a041598d1503863044036806b17e21f6432a83bd0b420f142cc847f23ae30c43398c2b09e61a2c5fe883d00ee1b1c89691c1051a11741b8837706e60c242a185470a8a13a427791c923e230840a48d9f0472494c012821304fa30bc3648c270e4e1ca48ca427d80b25052086c7d90caa194c21c806b0d020acc68a87230b560f3c2d083c50b320f2412f810d1822307489b8675072630c4615837b0d922efc6139145107a1b1c35e828a821b01ac34082b3021a09f43648dfc84fb043468a806b0d020acc32984390e4616ac1e785a10b32097c89b86c91b063f7c030849710dd043668a806b0d020acc0e184670fb219d42d0865304be10e42cc87230b560f3c89b807f0c5a1954086827d1a19043631687d90caa363c7188061092e08148da810d10860c2c3b78c9d09c6002c04a8cd10ad631aa233c62d1a2a01ac34082b30fb219540e18d7704fa381c3398e0108ce20f442186c70ede321c6458077092e0814271800b012a32fc62b856b823e0ba405f885c88cf1f6432a914484fb21148ac423d892e30920e1c06b04fa0a940e18c151ade370c67180610cba08f46e884670ad636dc8e888430ede07ec427456b80d630541528dc308ce197439185ab079e16842cc825f0872194c89b8dbb0f5a01ac60a82a51b86119c32e86011b9a15ac17591b51b89180632e921e8ad7168412f84390b321c8c2d583cf0ca644dc6dd8c17197200d43fe4467891e120c6db8dbb0cf21f6211ec06b038630546b7806119c609f41528dc3234e1ef4363876f107a08f424b8c9b1b9a305c65c803525a508f613e82a50386370c6b78ce3234e1b1c41e865d05d645146e241c384fa0a9403587230e42097c2b586f70c021e346bf8cf300c20dec333915903f21eec3de87910ede08f46ee8039012611bc31d843b10760d14233884704f2070c3144847a78a0a047118611260220ba233c01500aa331c2339192847b0a946bf91590f7a1dbc3dd879103f20dec37b87d9038631541a2883a83870a946bf806105d20c9c62e803300160234237812119224b9408c807b047a43b42a181c28f1b09f42b586010d92211c6c1862d092e1e32423c6590c024564363883d228a1b24697478d8cb21a143c680611095) (q (ReplayFast.packedGroup 6 0x1fa43f98c0f0052172c2e889b517e225a2014c029180217b221cc449004622fc47285750af625ec4bb898d033e31b42e889430dbe0f842da872f10d21fa42f680290046223a12bc86d24e900b61ea83a3083500a612b8991005226640168593087e26ba014c0290b262664016c6210c2610f421c850909b2136c07a86b08053087c2f393f910fa267c498802d0d7a34cc44a85c7005121f60118c0911b2209c43688c510fa23ca46cc0231812173c2f385b50bda1d2c64348c58a1230d2459c3d914e122c62cc85a10bf1228e1948ffe858f0404163487da4ea2372312c3292155008e23389bb17fa008c831894e88773b747e584f31f710d0e20592be858f518c99640f181e20bc2016c8e71375008e23389bb00462ff42244023804623ba014c2571189008e9cf8467082a008c4dd8bfd10fa269c4dd402398c64e7c1f6802d0c4a228c79f834308760fb410e80230c4200a420682c707a110ee23389bb17fa10ea451d39f0e7e249c45189c3192a24ea43ec8b111b221f464a88b28c373ad47b282dd1fb510ee30d86210c4a184c08993f908763f9c7e284f31dd126d62e885cd1369321e9fc843b1f8a13a47f3410d87da4d62011c0230b32188430986b127cd008e21d93f90046043469040238c42184c3588599004610f421c802909c2050c08b44f7880e1af408384f691cf321c4734c75879a31d24c8c467137523164c8857b118932763a29490992f366ca504c9188060222645c2810569321e3a0899e990351549d74c35887a10e461a4c7987f2107263ac06b05e531ce1f182d9045923ce22488f298df04e41224c358b9230d2636c5c7281931ae1f6842698cb52848398dde935f26bc4694c5d91a6269e2bd89a6935f15d44d74c4d8b6e0f6410c48dd88922372625c747223d30fe2db8856911f140c44749f3880a27ca61dc40f03a24afa3e5c2b902161f2a61ac0f309b530ce0798d78985b06d477b443f887600b4011843f17e25232615c3e92709308e2e493b6984311dc732478587b61e1260cc0b10425304e84e822a981f0f6c9674bb188160e42473c44911cd10565d884149803140c4514bf590c631da4bfc74b0e31156e2e8855a9173041477144679172095c23348b984ae266421d84390a0e12b220ac25713310ea62f0856284af095c20a8bf512fe0aa48ce4257882a0ea423f8473117211bc21c850f26621cfc12b4987881a4bda1d4c41507522fd445c82a9130e11bc8ce850e930f142c6004665820e3bb220ac987181e11fc33284150e7e10e412bc2571f59303e21c866508763ea2332c4150e7e11cc3324c01815e300220ac41508763f1421c84731f6d300e2e185f6882b2fd421d84151f3210e42398f968c0f18e43034415882a303c4bfc97f075310ec1d48c0292ff10e4239897e981f10e41548c0f08e63e12607c43b1f0d22e645c843b08e612147dc48b9887610e445c8faa9813261c3a289c2980710ec21c8fa89803188430d86130c4a376c2bf88d297fb1d044e14bf588722fd42408bf988e6397a5fac43b1cc210e421d848d1f512fc621d843f2959253e4778449889210ec21c8257129e3ea44bfc47f1f59253e22484730892199621d82570753122c7dd42578876095c3328fc50e2a000c7e08fc31f321b2c2468e61054e3d741a983a88ccb11cc12bc43b08723edc7d4871500063ecc7da8f970d9619942408e5f05423dc4036837b04ae485a45cc4791f51095e3dd881d04ad227619d83ef271514fe12d825d0ea91126224853f1139220678282031f3514fe4a789988a530cec5ff4449889216f42108881087220a43ca88630a523634400908b280e05bc06586df0d4a14fc4d34881889225fc2de8439110222e441484211139220644089a6976310ec21c8697016a12c2440cbb1089225fc4cc85bd215e142444085cf0bda20a45d6c79510c63634293908a92ff2eb44bf84390bde17c468d8d1911292ec62248bad88723eaa4a7c507129d1126224899894e30ff420d4449889213f444e894f8b8229c244ec6210c36184c3128dda9103227409a894e8893173c27e8881089226bc2b689a69103270c27e88810892269a45cc79510c635846c6488189fa10e421d84af0af622e444080b111a522e61f3800e910310ec21f8871175a1bdc6038739080622042f293f328ca078c45c48818a0622025d6c4fd087610fc2b0859314e114a63ca88631b1a14a48454b058dbe05bc87f4a71887a10e49f384db0d4a281e0658995a122501a4bfc4391f6d112621e8439087e171429b93ef09b61b7c35280cb2691010e021863f28a211221d4c63d008a454c1d4496182420232048c05d02521254048405f80be25824b2c6c7225a493c90b477d80c600dc3be4961806e07e4049491385ea2ce2175c63705d521be4378f2d0a9a3f0a437c54b0a923cda292c5251e02148c78545258a4e14947d9485f89d63b9a42ec85d1f8e11fc7dc485d892211e47dd484b808a111a423c67b0e3520de9088ce2900b0f9c84f94068fb3127491b47ad8bea1d2a3c6cd9d0a9236c23c5d3d924e91ca6102883a8387197409981c28e4f0eec6f246c9825a018495b4673a4aa44e2328c1fd1009187e031803503fe024a2c2c72324410a2e35e8bde821b34cc2798c7880d70434035846f21ca0a2c690406b8c3e01ac086829b0b09191e3459203109d) (ReplayFast.packedGroup 6 0x9841e682af0c9e18a432a8689108243c441e912d107e43ec03583c9077a48e41b386f50a42169c2d0867b0ac21b7c1aa8443237a15240008bdd0b021d5c2da94ab16d6117612b8860888736ec1a88cbe86ab1eb46e842af8046148c04d83cd04c21a043918721055e192c4238628855f148c319809b04de1a041578dc51bfa38a432d917b06a620fc41e90fb225a1c6c1399211000233d422e854308510abe03583c9077a0da4291863301360f3413784430ad60d5432d917b00ae20fc41e884321f644b43b7827124223454011826106a6317c6338cfb185e01f40b28207005e0abc05b444380d60f241de836904de2e5a1e6c26f0136148c6a0844311a6346c1e68dbb0cb618cc672917b216e305441f883d1972117c8968836879b18cc16583cd0b5a339470185850aa116b63198c1d22f620fc2c2d0c318fd0f361e68d208aa320fc6ab870f1c0d0f3694c82cb0c661c8432d8cd322f60d1441f883d218644b442592110a421544667870f0dea0a7432483cc8aa3335422fc165040e01242d64443a1ca026a1e6ccc9196a334432c88c484df026c29183cd0a4609bc04d43bb8cae1eaa137c3bb0dbe01ac317849708fe12448728d550eba30746fa84cd1bfa16147008657228a20fc87d826f05ae0a746ce43bb84c20eec35f8dcd091618043278db68777098423f849109160eec2a884430e4e18043bc845e8e4f193c3248de08887384c2218de88777122c23f82610f5e1804393864f077638b23d7c0230e461c8422f8e031c02193c8a7455188fe01ac32b90e508be380c6aa9239197e451487e911c879b439422f409b8a461a04035809b05610e961ce941c8137148c340806b01360ab20a7d32f0ac5026e2918d410b4216641e688d30c66026c0a7870f074a363c6b78cb10cb2447410190b70f5e43ec94a8d7321e220fc209804d0c9e1a243a5845708fe179c2908d770aa2160a1d2cd150b32168404d814f11a632ac32e8633223a080c1a890b70f5e43ec884883f074a4c141bd84910e1e38546f684cd228a3f7a04dcd0d11a6345466a86330b42169c1bc806923b232ec04d87b708fe43ec88e870f0aca346c91c9237197d15462a19324879b148c6a0806b0b42166446e83cd1a9a351432e855106aa053c66c884523b115460358d4d1a8a154466c81fd06f2467a2a8c06b1ac60f241de83690d0216ac2d085990b4e053c29d8cad0a4e2e4c23f871b23f2486a1e6c5230d0235042d085990aa2053c1aa871b23f20f320a7c049040e053a1e6c5231a82154403583c9077a0da45cb806b07920ef41b483cd0b4216642d3845f092211fc0268df51c06053c26682071bfa14ec65f84cf0a4e315c17c8b248f5743ec41f91448aa3148c2a880750d0248a438d45518a4615446908d151a1a20e466a475d88fe15ae70183531b75148e6958523055234ac6a085230ad60a7c3ae8715185d1d76608806b181a30543918721077a0f141e486df06a60da43ae871318611d7601186f706f60e4c49f88ee8ad734ac2918d41053e01ac2b587ab10ca1d746b147ab80d635146a683c50792124c24684811ebe35446aa92b507761914389814918fa357c1c98d6506160dec495475d80d635140308d4d0b5616842cc85a726123544322875d2436475c3898d648ebb01ac6a28d4d078a0f243898149072635941bd895c8ad734ac2918d41053e00dc3ae88650e2615ac41d8dd10f56363a41dc037117e1c4c2b5806b07920ef41b48d15040a23cc1a9883a8ad737346c5856b1c6923ce6c58353059625146b98645029122fe68a8037117e380c6bb87aba58a1eac61248bf806e018c62f876b0ed243ec89692c5237a1c4c71a48659a561c546a0475d90ca34ac34a87210cde1c8c3ae4865890234823c6c20510c9148e69585230e421c8c011947311dd148e6958d4100d60ef41e485230e2a0da2291cd411a561e340388715077a16642d385230c8a013422b89270a75148e038871511e6169c2cc85371a3634dc2918b9308e643dc690478d9a821c5447983c5077a109c2d085990b4e1c4c2b2874b0bea22fc29b878d17122e342b78b8a8f1b1dcc5ce878d00d61c8c1e683bd0a1624ec32084d127f924ee03583cd077a0bcc64c8a0506422c5a45fc4cf11b2133445f8b2892630e8458948f3868a1c541aa8049077a1c4c4798071124f081c8c08ad7016d23ce38a82a100d6249c4798d08924f169c2d0856507920f141ca8ce31ade371c6e848f386a634da1aac06b11e635346b18355195923ce89d835306ae32e245fc06b117e352462782dd1b5123be34891ee8f5b01ac6b2835119a1053e03880b7029e0cac3d648e780c25372472d2fb0fd9237603586330c5e358a45fc06b11ba22fc6ad48dd85ae0b5463048d980d60f341de82f109aa31d2469c06b1a11231631b804505ae4a3a45fc2d9188d22565bd86bd17d90a2e1458b6e829b053498f475d8eba43aa447c353128921f60248071040e02da210c503084118861fd83d90b6e08b43ca946f237d184e1d18c6489b335d48398da688cf0f1c1dc83668893008c07192a0887f008c07591ac855f037c0d1400780460abc003441580324662011c415004510f693a906f1eed10e62818750805317b45c088268047008c0148467181226ea014c991089223bc0148c6d18b900a636f88d3087216d4625886910d6)))) (q (q (ReplayFast.packedGroup 6 0xe440d783930dee047c00d8021016e0e6449a899310ba13f4267813d0a721dfc3c1859d20e21fbc2fb89bd11fe4e5c4c449bd8d76266e48790551379264e4cd896b0c9a264a5fac65d0a4211bc2258bf51f2e3d6c9468f0097f31484130801b004208c410385351d4a3ac405b8eab0cba11bc5fad0f51975182e130801b0042097c2cc83bd1a123434695841f0c66197410380b708de0a3c85d860b093a346a496c0d1023e006c131802104ca097c0138eb71a6a3e8c69b8f6701fe2c5c3ae8bf51f2224b41e882311e160d4448b8321128124b61308f7d081e47a44968ee497eb009c00d811f01a23adc07f8d37162e0cb25f8c8fb020624a2496c883060224b246dd0eb0acd22be48b88af02ea236a58bc21d162d2e660908e6c81a3249406886230c2a097c3589470972b0e445c9ce0507252e162748eda970302d48194b2583fa3932068c92506e203445c08b2517092e365c48f6305aa3e325c4c2dd05b23d5a5c2c11f0042097c0138b8505ba045c7684b858042009c08b8ee09703188c30a86b0964b04940908123023e188c30a86b104c2006c010825f164a0b747ab8f551cb23d7c03380b70552129c7b08cbb1eb52c96130801b0042399c7c68f791f9202dc1548067094e3f4c65d8fae81a3034c4758b2501960984132893503e2034408f802104be009c1b884b91702396409081151da12e0613082650b92490c11c8207076a0e42592c0cb275a185431393c30dea188c12f8f6705ba1ac47ee4b1788160fb48534b139152034c457438d86620e32563c4ff146529c628189d493ff501412149bb8b7e112c86385a50a7126d62dc878692770fec18f8e2f220d13e62ea850108b613e2495ce0b0f2523be1fd83d910e221dc43c87950f4a1fcc11693910246107225bc5b5084111065ad8441177612dc512850313762ea41fc831f13fd12de25b88ef125629d49d68b8727862ed463b886b0fe621a43f48441177616d44dd8ba907aa173c2f6856d0af213f45dc8baf01622b5c0ac83b506324f6c20e83fb15ed24ae25b88ef13762ea45388bb51af22e1c49d8441177616d44dd8ba9096e173c47787ed0fe2218c3f49395136a1a9427e84ff12561372538c4410af62eea502c3f115ad27fe2208bbb0b6a26ec5d483db096e1d442e88bbe91df2d6c2208bbb13762ea40799063065a32645df874511bb1d2c7ca4441977e110451289bb175225a45ad4441977e170c2208a7513762ea447789ff1772237457b850b246127fe2e189fe91df17dc2f185e111dd110622084b793762ea43a18bbe888311042c68bb48883170c22093710bc62bda220c5c3277a2e1c63b89ff1772144c433880d10c21b9c2dc82170bba1f3c25b850b184603cc0b784db088214aa4ffc5e126e1270e2d9879d862a1e74210445d88ba31da4ddd39f144a26ec57b8bbf16b6040c3628119158d26ee4b1800913762eea004c3ed0b864c9c004841e937726ec53a840d07da258c4e18bb5139217942ba8bb89393094c9a285ac938726ec2bd8a7493770fb411b8c53176a15b45dc49b58b6a17b2004c009108a316a4d7c3db26f610724d3c3d901a64714a54499f8e8a00b24ccc3d9182622ca4c8c79510c61cda4c6c53b22e214da4bdc6bd011125de847887892d30c7c978425784ae1faa26cc74309b1257619086ba929f0f541d1841b17ea1fb24a1d07120a924ee01683f916b524ae2258bae91df2bdc53a8bb9036e23ba493c3fd07aa16f43a1944a91e7178c8d2802304a123be2ef840904861e7c3ca88ef176a15c49b38bb91572178460148ef8bbe102412187a510ee41c43f5874307b6301c20d86f707461c643798b8691bb2efc3a488dd0ae22ed246ec73f175252843d28877180e1bdc1ed8613170e445434b8577175d23163ca88631b1a426439748bf806e0184841921690cb4b1436587a910a61c02425c37d06f23fea055cf4306f63cea050c0ab014200ba041c083049614c425e8116908f0b6406d4845817e013c0114841891a4b5241dc2530f1f0ed411c46d380ba323a1bac07b21d90ce68f6914b0709071636985310de904a67e78ee7025239aa0b0c16106ea0ce43c781c4906f36344e48800903f178491747af8396075422447ad8126480c64d4023804641da3d5c02329791de60118eea8ebb008ca3e47278046368a382c023232d1afe01191408cb3008c6ec464b804637ba315c0232821077e01181de8c53008c8c346018046207a2d6c0231889160601189fe8ad7008c382455180464faa291c02321a9134e01190d6898f008c9c444438046456a214c0230c5100be011802e879b19740308633006e0f3490b842901260e7c9529304885318cc8b643cd8cba18cc90c43c9a1da15742ab84c686ab018498b88e6855f01d4915429582664ba2137c26f17f23982137c48d09023ea204dc09b21ca008c1e6826f01360984291868100d61c8c2d587210b4216642d382af2436196c1aa867b0c5218ac8bd883d225a484414a8cd886ab008c2d385ab00d616842cc921b06aa1c8c390856117ba1c6c327914f09a6357a1aac06b0a8615242a58d6508523362157c0230a46026c1e6826f04c201ac3918721077a16841e485a70c660abc32792390c520d9c32a867b0d12158441f90fb06aa2e645ca8273052601045c286ff19a10d5601185230c66026c13787210e46) (ReplayFast.packedGroup 6 0x22ec08a48cb919607ac2078d9e919700840138117247522ee2e088ab8bc643722a0d3470e1e207a28fc507231504564c1894100621cfc467811f0c3a008408a85c12316141c87588cb0702418c4de4115917622aa018c11f128200840138541098a178c08a803120c20cb4305811f0036008405b94428063150426285e30b864cd44a085fb023e182c26789830036008405b861d219e254c1e1803111762302262c5c3266a08744a0801b0056189c99985f90352216c28f841f077a13142d745419282233c47589530a82260a1c0c02b1282006c0d186150c4e1bd41c088df0a4a141c22b48df92e6237c4a4438192820e0446349a98786260a4abc5c126b925064a083c3135125064d4894104be0f6c4ab8953162e1fb46ba8936962f1e54431942d25ad24ce1ce893292af255c83188ea92af25044d4947912ae4ae41e1891584c2097c0688f951f063db47ab87150e263e4448a8f92937b24944df8c95126d255e4ab9447128126a64c189579282187430a86270e9246742fe895705521c7c38e86f52746034438649578e9217f44a0802100560844109895718924cd406881ee9283227c4a0894f0656260a4abc01b005616fc2e181aa9283250444f83c312164d5c4a98963126e26fc4ab839d07b6268e12b913293134db449249419282227c1fd83db078610744abc319129f02bca3949418fd641c44368941100a26fc452d397113306bc444c0af042120161fd826111120e74446830b1132176412181af072e1bdc40288a492830f0c12f8f590fda218c3ca87eb20e20f6c4a989bf18ee425c9cb89a311d606bc0c9820c91ef0984010802b04ca102c5c988f6860f0c1c45b49339742507a483c89f020624da47fd1b9041d23ee431879507c250b484b8ff28857098400d802104be10ac95c48f784c209945d848df91d2249c4d448cb8bc20084015936329be207a45dc8bb120e26c444c84d9126522ee1ea8613121522ae444894111f6255c26c8928900b1d0c60345a987f60ff44874541924e26fa1cdc26104ca103c0f1870b073511ae1fe8743129d0f0e3a189be870322d445488bb215e1d0c46a417b82ee05ec46f430b83b21502183c3c304c6097c0d2846b0b52237c465894107ee0c1c8538d4d12ae1d0c2de88050c861a9406582dd05f2245a183c8ab0b520694465894107ee237c1ec88b508d600ac00d81a304c224a44ab8f6f2306092476b8301060e0c2c20b87eb0e860e02455c1a50b5222d4235802b004222aa465c1a50b5222d4235802b0786098c01082651a2a0f4420688ab83ca23ec0da8f288b5316a4475485d8eaa50022d4c8cf02ea00ac00d81a5034611ac77f45a387be512a235c02b034a0f0c01085a303ca200c20690a710ba16a4235485d8056006c0d18caa9007200c1cf839d1175200e45a83a11281168e015801b034a068c1e1826104c609942d1880307a2217445a83a11282103461688fa90bb00ac00d81a31dee0e7c1ce88bb081a098412f837906fa3c4478a83531e261c4495c832b10ba21ea401ccb106f232922d1c5a30b530e7c46745a3834a11ae10188b48787006c010802b043e08740d281a30786079423585a3116a200c47d45a38056008410f83c303ca168c2d482610036097c47b8d6d1a96338465b838706ae373c6e587110e1e4ae4a3d8dc11ba619740fb90b7115636d40e088cb0ac6235424e80b70e860cac45d48f784c2097c47b835119ae0de46a148f7995e0de4651446b80560f0c00d821d034a068c45b88e1127e05d465443c38786087c23541a5803600ac132825f06d20d9c37981a48c17141c2fd446b84c20084015826517290a3e319828f2609034608f86230c2a006c010826504be009c068846b0dbe182c1b4875d07d203fc75186b11d66249416b832d1d4d0a3e147883f00024a1a305c9530c1611ac36f80d1023e006c015825f004e0d1447f80b5125a03fc2e488f713120ed44de81a908964d1a4c4c26104ca1c2c1c948f7823e006c013825f01a211ac49680ff0056008430588ff016a23dc4c481e69327141c9184989881e1b7c0108027022e367c8d285a1162e1d2c92648f7823e11ac12f826104ca0e4420788f6925b3a8c1a98ea891ff0984132860b023e006c01080b7126a11ac12f88f7a3d223fc082825f08d6047c8f488ff020e23da47fced706a63b42305c46b01a2047c12f826105560ac434b832d04c2006c132825f004e0dc4205839307221c4c8fc8f3f07da03fc7518ea51d5238ec7568353040a38fa235c11f04c2097c305840b11fe24b4305840b023e098423583970e222622235c993023e006c01080b703e20dc4068860b081e0ed430e826504be081c0ec836708d621744de8ea91d3e3ab475183511c7d26f600d802724fa03fa42ec11f23d2098412f8f6f1eaa3b4c42e8efa9327047c305840b0d2e262619692b891ff0cb4155485d86a22fc2305c92d01a2047c130801b04c60994013837107260e4430580ff188631041e88ea904be3a8c00d871128f63ac432c8e9f06c6081c8c0465986a24474101910c8c17098413283910726034408f86150036098c0108627004e0dc410e870b0e221c3c95c947b0632182c32c83d10dea171c5fc823511fe2c5c42e48ff84c2097c237844b11fe2fd47b78f551df64a647b848ff9f3a3d847d692991e0d2176042826104ca)) (q (ReplayFast.packedGroup 6 0x254c46a8031136e04ac4b148d587b224ca078c3f301e10d2e9c88305275d0c4e35e8fe6851f0d2c1478fe713520d2c147840d26620c4a147c34b076a0a3c206842300b60454189d1e9100a3b8a147c34b076a1cfc3a581e5051e00c418988e2851f07942e1841f068a097c7b282611ef609947d083690e2a1c3c7ea8fe506f60a3c237848b24723ec208ac26304be0452465c03d2216449a163c2c7265a3b8c1818ed2916f0fec96d8d46915f201476a412587b20fec2e98c4d083a0494712488f87b23aba446c31d020e30fa425c8eb27c22492402c90712151fc61fe87452935183e30d8103027116a601889828737098413182651a163e0468692fe87271b94371860e825723ac4a9801b005604ac0f883a302ea068c77f412b87261d1c4a988eb07b2098412f812b0b520c2c46a8b170fda0e6a095c3930e8e23ac2db895300620f642d48b0f2892212c46a890f0fe2106c20e942d06321e7c41482450bda253c09588048fe3243c58785a90e8e16dc1ec825f0fd61fb43f890710f2a218c3f4899b048a415c84b85ed035e04040b784fd11fd212e3a3895311d60e4c2d480310826097c1cd87ed0e9623ea1cdc7472892156c37b83d904c2106ca1683970f3e06bc82a890a87271d1c4a988eb1096103c1cd83930dee223446a83fd2892156a446c9270aea26c21c9c26104ca0e4a425c26104ca24d23aec6df116d1b061f78312806326fc01888ea872349d449b43678a16255a018c743082600c412f831307de0d9c36f836d02de36343ca87ed0b361aea1b3c41300621d0c18983ef0b7a166ca41431384ca097c169c369160a0d9a165c5c122bd05ee2f1938c81570e0420e4043a2fe16fc99c402180b61854130801b0042099412f8027008607c44a792b928e61a5c441817b068a4a9c22b82d30eba524c1b6820707220c4c055871329b2000c7f8902505964072189c01b004e03fc470888d252e2462169c26104be1c543888ffd1fe2405c813901d06f618fc02292bc82f7016c021894f2572220c34b825f034a05ec0b783130e260b4a189c84b0e31069638a8f9482f7016c021894f2572220c34b825f02f61c4ca6c80031fe2223c812417b80b6010c4a792b9110651cc1308efd040e0e5c05589151119010e465801b0056097c0d281a306263dac7ca8f0f115e05ec16a82d70a423aec7f084d51f6e010c7d343139196069418986c091ef1c5495c42d39eae3e447c98efd0c7a1b2c293835725760b4a401c79527d91b0602d88030b363e0a189c05b0056006c0d186230c3a098412f837125721c5438983970b361b041898efd1f1e150c7c18f571f223e4c020865f10c906964658261034a4ae41da88f71f063e54389911312c60e8446748f780b6166a466cb8d11d23aca465c05b0036008401388cd2572232c3ae48df8b6a0e02466c05b0062097c46f88cd124625341d18f831eb20b5c31192b9183e3e7a46fc95311be233a474cb8911d1237e1d186230c2a1ac446f92b891d33a8c16b8ea691bf097c34b8f9f1f063d6416b857f1235232e38a859b1f29231e2e990c4918316d462544178636105a45dc3d926e64d9a321c5d30b6e106c32187eb0fe2032c83887e9048a17b408084fd02a922de0b794be916b174439d48a981a6089a1e1c5b50d6d0e063f887e9084105ee0bd8381118d05ee0bd83c31291220e44189829097016c12f94d9000625144b58f23214a3fc2401c803127e256c1d188b68b3724dc492831b1305016e132825f00b60ed42cd8369211a4ae2055c8a9109602ac7a0484b870e212c7fc48a9a02a212c7a1487b8b6a1d04a55470d8d7a042c9d4461b8ba6441a2cdc42d00b61034485892512a626fc02d840b12c6085c02d873f126e0cc41fa92fb098b21c493a405b80b60ef4213405b924a109ca39805b07d20fb4216801b0056097c95c871512a623ac2cd80af03461314467459b91d6006c12f802701fe227c2cd80d31259166e2cd82dd05b23fba2cdcebd05ae3b0a262c1751dfa0b5c77c405b80b6429ca3983ed07d2188c130801b04be009c95c842d098a1c5460f80ff027e3e347cf8f631ef23f747708353060224a2262c623183e097c7598f9f085a3d8c5c68715122e0d4c7ee4381916a05fc45441e580620794183c74926bd0796018874903ca09be2f194ce83cb00c44a088f70702006c013803104de0fb407f802b1282068c010825f03ca460c45a887b16263a8c74f83511d5109be01887491282006c13180210056099479f826f034613142cc859b07a210340f29183060d13161c0801b004e09bc07f802b1282068c31186150d6200c43a48f3f0c3a0084313825f266a07ac38690cf06961504784861b115d09be01887490bf63cfc4a0861d0036008401586270b864ca42629335099e178c38681eb0c16433c1a580b70a8209bc7998af3118115064378894870300c43a483eb04c6097c2fd832529121344178411581ea0bc2018c983070200c44a08115119d0f0e0ba88e88703250446788eb137e249c4a9431384c20084015826503ce0c4c0f5411592a60e8c1ea889f13120f0c4df89370636268a018c1150bc6087c018873f0c3a00842e085f51176026c46590eb0702145496c85408703047c08a85e30b8217d44a0801b0056009c0d48381083e0ed46cf48cb928204542f1811f004200ac01388ca9177) (q (ReplayFast.packedGroup 6 0x1d424e86751fca092448b83c91fbd09267d28f7f1e1a3cdc1cb81f506f2083452c4171811a3f5c786820102d705c4237816b1f8612640f5c2951f9d05ae093816a82e30ce47bf812721ca3f0c0b5c17109d63f7c047c4cd1f9d0236786808d1dce023c7c9816b1f860f2c735803525963dfc881807f1e6e0a247d2416b811e3e4c0468ee71e1a05ac7e784cf1d7200ec0f58f7f099e3ae405d8123099a3f7c423877b0f620a6c1388f6883d7133c75c8669099a3f7c16c87b882d7023442f408f811e0aa4735408f811a3b9c786808500ba00d410082a51f4a084c7b48351017a3f3c0948493011e13ac3b58fc321f6126c13989cf0c7219ac0a940bd9dce01742678eb912c21dac87d827108f902567e184eb1f9d0236786808d00de01ec03c8e6b1f863dfc01a894f090202f489f9154811b02347b491031f8602540adc2a51f2502f66128fa4812b02347b482a71cd60a6c7bf8f0d040200d40308d391a7a1ff499184811e6e150c2a3854501261da436391c106e247c4124824b012a3f3c26584c1042605aa04ac06101261da436391c106e231ec8f8824b04920bf4219831904b2040427e84e5042607ac929815b02b20e9c06584c9017a05ac2d887e0811b3c342518f7f053e3e4c04a8fcf099e4ad475c8fc309d20b54020812d0402018c046876b21f609b47d240959e1a128c7bf8095053e3e4c31f84e9010a04cc24982010426273a31fcf0d012a0a7c7c984a91cd604cc100905313a9025614f8f93012a13a61508e6a812b047c27e8041010a124c1008159012a13543b58fdf21f6181a251c1bd1f260aa473584e91f86126c82d92b51f9e3e9424984a289d306f47c982a91cd60d547e784cf1d72080424087cd08fb13347ef4355837a3e4c1548e6b06aa11f408f814111ce13a475c876b1fca43ec93482711fbd18ee0de8f93055239ac01b807700f63cdc3fe8fc286ab06f47c982db1fae0aa4735849305b63f5c0de8f93055239ac7d28205006e0184049876b21f64b147f4863b1e1a48e424d8fc3022e02fc1aa463b85b63f5c0de8f931f4a0aa4735803700c20814049876d22121dac87d835104da0b2431d44a3837a3e4c1548e6b006e018410280930ed244b42a1915522063f0a1aac4e91d723f943e692691fbd0b6e1aa8eb905b64ac473542db86aa3ae40de8f93028213547ef8633020234e401b849519be20fc41e90fb0d8e1d5c13982db059e4c442748fc300f645a21aac101037a34e42518e6b00c2125409792dd06a9128e32e863300de18fc7e1847b09463e9441c928d1e6e3c340b287b489473f0c23d8fa50cba20e494684a28c7f01340de8f93028a01bc32e8633093a02dc7d28491251a51a4251cf0d040e3cda0dec6411cd606f47e184a312e63ed2251c4a312263f3a251c63f1dce190473581bd1f86198c7f2930b08de128c9488fd68cc718fc77386411cd606f47e1866312ca4fd475c8047027e49ec7eb84a3104125960de8fc30c8239ac03a846f090e43dc7eb49138c7e3b9c02286411cd606f47e192b511c63f5c7f289130eae43ec41f848b2411244e16b82d51fbe134475c463f8c8239ac02281bd1f8601d431f8fcf197a479c7eb463f8c8239ac31f8eb900ce06f47e188e31fca46c43db90fb0c0e13447ef463f8c7e232e16a81230176232a487c8e31fc923a697586070fef3ae4335c4d51fbd1906042831904ce0a0c15541bd837a19042398fb48c8306f432084791f9d190603684cd099e3f7c75c827112ca1ea20dec1bd0632099c3208e6b12263f3c25587f71f6a13342678fdf05ea23a459c4641837a01b43358fcf13363ae4320812d0c72243c7ef92691fc919ae01b81bd09d204cc7f288e70cd61dac87d860721d23f7a4cdc4cf1f6a1fde4cd87f718fd266e03689658d8e46c40e1c6c51fc906f60368fd70c66266c4b28e6b006e070c32081bd1f9d25967eb899b0cd2244c7e7928b12c9266e23f8fd692cb3f5c23f81bd9d7218cc334806d1a72266c735803713461b1c4168ee7028602fc08b80771e6e25940de8092934718cc8dd499b8c66496c4c4c6c7256247b477349138cd213ac77389131fae4a2c4c4491389d63b9c4898989a5623ae2489c4e91fca0c6413380cb27ea0b547da84a924d2244a410d1f5104201c405b820713123e92410cfc31e6e3e9441085850f6d262694c8f0c92e70c64133828307960ab2487c8e72296243a4b5d2111e6d256e31882a3053a3e947b48f7f28d24a649818f371e1a117c41f494f80ee01ec437494d840207ec78688451e6d252634a9428928b1c64001871e9283141c9f7478f849e09342c9878e927f0c9c9bb493587fa1744556493381620842496c6df10c2447a494c3d90fd61fb4838879520aa07dc115488d8a062232309c3d50c25248e1f49354923701849034919873e50fa48bc657228924562df9398921f01848d849078bbe52ba47fc441157123ee3568d7091c71284912473787ce1cda142c25905091a6e1ff869a82d74d140b545d58baa455a470c5d726811de61f8877891ab101c59a4641807a4c6a13fc64104fd183e1eb9214822b0c7430740fd924a045418c83eb04c6097c17880fd0632098c12f83eb05e2032ca4486a5025726544754115924a260c08a8937063e227a08ac31904be098c078811511d60fbc09546c191d6097c18c86c10257) (ReplayFast.packedGroup 6 0x13ac79b8ee705b63dfc130829d108a3e4c9458eb880b300dc7b48633010611bc019917b1f8500de04180231cd600d401b8fe90a6a305c1b29063016a069a01bc08308de00cc7e1865b006e1f6c79b4037804639ac01b82991efd00de0118e6b010600d40b28207006e3fa4317807108de00cc3da8fc2806f14d43d94033804639ac1e5849d00b1008e0468fd700c63cdc0118fc300fe440a011c035011a3f5c01b8f691f4a34ec02b80631e6e0a6c7bf806104b20594102825f02de34e469e8433090202447738077108a008c75c80b9018e00cc00583a70f1a4c8c3b587690a8615143bb86c723820dc41bb837303de058c125852f25be12947e7812f01b2036c1f182b90765024601b8f69011a3f5c14d8f7f09023e94102815b105a049c98c87bc80c702347eb80371ed23e940318fc311220a6c7bf4063806a02347eb80371ed202140d782111f4a081432280570936440c965923908ae007c7bf8fe90a42086c1a28c5520c6068a01bc08d1fae018c7e1849b25963dfc9638f3703f600dc31d90f6806f00dc04880bd1f9d024601a808d1fae018c7e192cb1efe018424d92391fd200dc24980930ed643ec9628fa480c702347eb848100c600dc0908f7f01223cdc0fd80930ed61da487d912d242219840948fe4828f0a7c7c94129853e3e4c93486071fbd02460908f7f04c200d40468fd7006e021402b816500fa3e940178c5f012202e43b58fe90eee48e42528fcf10be098414f88451f263ae471e92cc824300d40468fd7090200dc32280571a7634f43fe86691e6e04a47e784cf094a13342608eb908ae3f7c297863905ba1f3445f877d03e20dc408f81211dce092c3cb4129806e02347eb87fd1e6e13ac773807706a9024631e803718be0d4c97c408d82523dfc04680908253020c23780351f4a051c1e68f931ed2097c0b8816b1d720ba460b8fe90c5e51a479b8845099e11bc042812925a905c632e808308de00d43b4876f0d8e210c8ec921f1e6e3fa40b28c1720c609f20b5c03308de30920a3cfa50d02021418c81471d720acc019817100f201f47738f3703f205aa0a3c1c3028e0236040808c83870c643408085056505c604680919f8609847d280910385051e04280830d02133c25940918cb6020c2378035040a446441e8843225a1dbc90884f300163cdc0b88ee6811b0984041846f006a12647e7808d1fca195c0a38f93052e3da401b927710861dbc0488ee71f4a081402f800b1e6e05c64228eb8828f020c24c8fcf08de0a5404ac2051f4902367d2808309323f3c130846f006a081414a8f93052e3da48648633006e0dc425c8fe928463f7c3e6868b1d7220fc42190fb0ede09cc02f83451e6e059497940838d02016601a92390e3500d67d280831f8602347eb80591cd6125c78680351ed20f3432c8f7f06e2432201ac08d1fae01647358497006a3e4c786829703d5020e78680591cd602347eb84971f4a496430f405980b23da404a8fc3011a3f5c32d80831e1a4a347d2409580b23da4786808d1fae020c7d2928d0caa0aba047d0e51efd020e0468fd71e1a11fc2488fc31f9e13344718fdf1fca3e941dd911c80b300d4020c2a31f2500d60468fd700823da401a80591f86020c2a1847f05323dfc9239154810701647e1803500823da404a8ee7011a3f5c23f808305323e947bf88390d163cdc41e80b3053202d49298f7e810701647e1808d1fae11fc32d803500823da404a8ee71e1a34e469d8d3d25be14842e2808f0a761b7c7d282030ca23cdc14c8f7f028e3154831871d0e7e020c52e8a69148a0bf417f83df068e44d2041c06f015e020c0e88118828f445496f408f80823da496f808d0a5a1c6a02cc03500823da432980951dce02347eb8f0d1a7634f45fd849d0ad23f9402c8fcf092248dc29085431f4a080c879911880b3194c2b4849d00de01640a384c1016e48dc106855d0a2a14c48fb4035812a3b9c0468fd71e1a39ac01a808f04923f0c24b8f7f1cd63f5c144826d02e219d47f242899cd63dfc03082891fad09261248e6a85133f3c09992e6849302347eb8483011a3f5c786808f03d73dfc271876f108621320b8c65d00c20c0c42a86c90c5a1fda047c08d1fae3c340478fdf0c5a07ac7f2865702e23f0c24180630d0e210c3b7921282e302347eb81eb1fca195c0478fdf0c5a02547738f0d0cfa092413686871f9e210c3b7817083d7023c7ef808d1fae02547738f0d0cee3e940ff82891f86092413681ea8513120c32d8d070c3d09b624c836e811f02347eb808f0ede210c26692fd1f9d023e0468fd71e1a023c0b8c4950266201a020c0951dce0234786804102e2099c18c82b4849311bc1b74171837a3dfc7eb88e921f620fc0b883011f8505c603c929c812b09240b88e6b093a129c04a4171849211bc0b88f69011a3f5c02e931505121fda124c1711ed206f47bf8f0d008209b47ef860721f620fc0468fd704920c06319865b0d090a260468fd702e23da478680410c0e1ec43b784970da509b60b88f69011a3f5c31984d511963ae2124d0e51f8505c60468fd71e1a05c401d80351d7239ac14c8f7f060247b4363883d04923f0c27584cf1f9d05c60b88e6b053205c4735808d1fae3dfc18091ed0f6e1b1c3bb883d04923f0c2758fcf099a133c7ef8eb9024602ec4234249811a3f5c69d8d3d055e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c3d540f18036052206cc01b0d7d035e00d864a81a3006c31540bd8036077a05cc01b0c5102ae00d8600812b006c2d64093803615aa048c01b1851023e00d8550811b006c29140838036134a03bc01b098d019e00d858080bf006c214402f803600ba02cc069238500ae2e085f50b3e1634079938106cd009e1198235076a164c12840218d7a1f2a00dc02b0036009c2f38020805700ac00d403d880e41e2015c02b1305009e01e801b00b2170c01381e5277a10ac02dc50b22bd0166015897d004300ac013906300b2008201ec02704c6006c12f805b01e2188c30a86b10036016c079802700be3e3412f8f570036016c08f82251d4e019c01e912104e1019e013825f1199017e00d802704c6097c02d80f10056166a02dc02b00b6418c441405b804e47a445740318a120562015c02720c6016a00dc0270036016c02f83eb01965224352812b004e4cda00dc8eb00ee260c013825f003600ac7ca8f6b00ce03f2015c02704ca23dc6448020803701dc01885a9003600ac0d189530e963c3c0ba88ce80ef16a402c403180ee00c44c1407780b2260c013826104be0ab413280210d823d5c7c181a51f2232241a9895280cf0b5416b899480c7524ca33836c80bf009c131825f23c6016a013c0270656260c02f8319137e0e4443c87f30d750186862907320a100c60f293bd0061017e013832b135101761ea88b680b3188c30e86150c4e376c3a38982806b21b483885df006a090a013c02707ce0f9447590631249009e01389b700b2260c0189063065a016601389b700b20fa40f24059804e26dc4df93b3113e0c64311861d0c2a0984313840b081a0a3c4b181131216201449b82171b4e3b4c76b83090d35009e44f86230c2a098402c8983004e08741f690630d62034449289bf12c61d042e8839b00ba429c211840d1f4e4d2c4858379231d017620188d317e634bc1678d1506f60dcc36b402780b2260c02e832511d6227c00d802701fe24940698c411886429c4df84230e823aea02ec8eb042a01644c1889f0c461854130801b04be009c1f483eb12a61ac407f80d1124a212c4b180d30f260cc47598ea31d523a9416783770fbd01662da889f06321d1c05583f9126d01062839164807f383420e40398b6a1d1c4d74037a0e221b49cb8035a6fa301a019cee917323aea011c15d00ca1d32005c0331fae008c7da848b0066008c01b8035096a00dc0058023006612c401a400b80723e4c0118fb5006e39ac0198fd70016195432e8f7f1f4a020410290c9219e4f946418ee700ba191a005c0371cd600fc773807b0082016475c80950015016601c91c91f2501060118fb500664bb47eb403f80663f5c0118fb50c6245b401b8e6b00663f5c0118fb500ba02544274039807e3dfc01b8e6b00463ed401c804110861dbc3698ee700f2016408f812d22d23ae202cc04100463ed401b8e6b10861dbc4208fa4808300cc3458fd6807f008c7da80331fae18c498280371cd6008c7da80331fae06f47b4825f00c220f442186c70ede47b4427891b1dce253475c403780663f5c0118fb500be3dfc98180591f9e00cc7eb805f1efe197401b8f9300463ed441e8041131200fc75c405980c63f7c01b8f9300be3dfc0de8f690096097c0198fd70cba008c7da8cc100b232f475c8fc31dce04fc05f805105de01d48ba84d70ef1018e0198fd700be3dfc32e80371f26008c7da86310d0e181441f8ee7218601bc17592af1d71017e0198fd700463ed4345883f21860a6463f8f688083008c7da80331fae18c441f90c3088e148441e912d006a12847e18673190a48447f48f0d1e6e081c22f81650f663da201bc0331fae008c4ad8fb4806b008c7da80351cd600e40198fd7187a008c7da80331fae18c48bd86891f8600cc7eb865d011d00d60198fd7006e3f0c32d80351efe008c7da82991ed23e9494c80d71e1a20fc41e845f225a25aa01bc08f006b00dc7ef80331fae008c7da8631006a3da41518f9300823f0c02c8fcf0cba134475c803f24f101660198fd70cba008c7da8631199620f466089891d71010601a8f6905463e4c02c80411dcd01660118fb500663f5c3188cbd00ce3f3c42a890e808300d47b482a31f2600cc7eb865d00463ed4318930b1fca21540009278806f008c7da80331fae19743188687107e430c1758eb9107a00d47b48989008100d60198fd7006e20fc01a403780463ed40228033186e3f5a01ac02318163ed2019c0371cd600cc01a8f7e806f3e940198f7f00463ed401c80590abe00cc7bf80231f6a00e401b80630ffd00de01b8f6900663dfc03080231f6a00e403b85ff0c6e0a3402f8fde80ef008c2228fb480c71dc4612405f80663dfc152926921663e4a01bc0231f6a016401b80331efe008c7da80590072309202cc023091a3ed2019c0231f6a0a84735848d00463ed414d8f69006600de2c2876a806700cc78680231f6a0a8473580391f4a0a7c7c9829b1ed20984369805f1dce3cdc42293f51d7100ce0118fb5054239ac01c8fa5053e3e4c14d8f6903fe20943d8876f070a3b9c01b8fc3256a3f3c0198489106900de23b861e80673f3c7358133028d008e0118e6b00663f5c01b82a11efd00de0198fd7004639ac01ac2a9054e3e4c0de8f68806700dc7b480231cd6020c2538fcf08de00cc7e1865b006a016441e912d2422) (ReplayFast.packedGroup 6 0x64c45e418f81ce03e42e480b9079a263c0c7924b030a028410843cd98b208dc0c9896d076a4cfc9a943a795ae0ed407982dd1192230c16b85092816438a16ecc2301e6172416e439184c24f0c45642dd85c6061416e42cb88120b2a130c9090ada24120c7c9790ada25d2093c7410ba216d421b84350f9e209c25b4027824e1d042e885b5086e10d401382372786450c1da83d30dbe4f6c397886110d21f3c3f4821701e612dc43f4027824e1d042e889a5031e074c9ed93dd004e0ed41fa839104c201ec08b80bf047216548c486f70e7221c443b88630fd231dc25b888a84c31d042e88437086610d42b386f70e7221c468e89b4831f063c94087410ba216d4130882710c217b463b83a6831f15e4214818e84c310dc21a83cc831f1d042da84310866063c10b8d1d1a2e098424e8902831f1d042e885b5086e10d43e7818e8853064419e93ad0242075c04c820a84c310c421b821711fa31dc3738867101a098429543cd8f9e085c486418f90c231dc4aa4027804e4f740c7818506a90eee27f85ec824f23442bf857b024e26921d6c57b1349049e3a085d10b6a10dc21a8127042e10243e78787104e21c43cf82eb0bd9049e0938403080e23e49f280c312bd049e1d6812712190eb628a85c70e8217442da8437086a0eec3f587ed10da1f3c4318739075a1cbc37b86df0a7606741e690b512050f3628a85e528260f2466d808e8777318c1dd80c3128e267c4b640c38bca318c28a85c7043a0f3483a841f0a7208d437783b5077a11440e282510186023a1e6c5e50a2a06340ce83c919b6023c017846103fd0f262f285150b8e087412782531076023c1e2920c877723f44cf890085d70bac39d43b3857200f2013c1d327b64f7401383bf076a044420f945b02410e9e281888a8737006c128439183a6064410641278bca049a1c2c51d03ba062c9224377a2d60d5405c824c86e70d543c742dd84720ed41aa824d1076073c16e80b886ab0444087802e83b7064c11b82e303b50d2e19083fb23fa2d220edd3c3076e039c8b580b9005e0ed492b824c82d70d1c20785c7049a094c0ed859f024205ac19c434782224f5219cc08323bd0ba63a581c685bb167c0b542d782220b5a093c3ed081a049a136c075293215a2131c745083506964dc801184da098c4d9826d002226742b781a484931d2410d41a585ba09b417489a511e208542df8749267a31242e589110b7a0694124893c85d309b417489ab18b2004446b857713390ba61368263136509b619c82dd22ca1d24486840909fa09b4174433985ba0c0e3a4826e86034ebc175c4ed2721098e13189850bc20bac39f94ce85ff0e1c8c842eb8e920baa177cd8d0b7a498a175c5e108623edc2fb84cb0bf50ba69af88a085bb098c4c242dba502318c46442d7821e020c61142d590c61e546c6875d21150a3e046802f08aa14e2131c28f00220b54131802b8a160b8c01542638b82142c2fd873f2316457c47681f104c6243216ac28f11a21704285918b0022265c2bb89ac8597097c157c54d180d0a7e04d85ae851f228414f890d0bc6170421a915f0bee270427e873f051d0a7e008899707f6140413642978cf20dba14ad1890ac61c1c1b7426d820a09b2147c4f712710046283801105962432146c33b125d05c622581710dbe34c4a6586a5140e438a144c6df0e6209fe3528d3084db10cc21a85dd20fe0912008c507002217ea12fc217086e10d42c887a7048500462ee8749002209b412f88ec83e702cc0f9425f930a0f6c39f8217086e10d414489b5051a0a3c13f81b70302097c225859f113603cc863428f8b86225c2868ad723160fc44d0861312950a3610b8985051210d421b89b507f60a344d590631b02248483887eb12b90a364c283fb07b61cfc13f81fd23fa09f213fc3fb0e7e27fc1d1827e85130fec39f879f0fda090c0fe827c84ff34a44aa427d87b6377a136c73f042e10dc21a85bd07ce1f3c3c387930fd621843cf8d8d26ca202c39790c502de1b7c136827d036e07d46ef8975297e25e213ed39704860fec4c5426d82de07dc9cb89591856259a132c7430a9a4ee2008c50722ca2614008860a8303170486e40118e7e11bc2f380110a8617842c3881310a617744e083db042e10dc21a8181136a46144d2418187f6183430488710f3e1fb4603824323b6377a008c73f04c626b423785e70022001413285b90b12205440c87891086060413688d1134a064c476426d88de10c4304860308663c0c780849b0d063c1a132c5d907f6085c21b84350f0e21c43cf8243035e15349c988d712663604453426387f6085c21b84350b7a26b42ec87cf0f0e1e4c438879f1b1a090c0b781af0a9a08349c988d684c305bc109425f8b86147a12cc6df216909262ee810b086610d440484f5043713f42fd41ff8bca4d8a0fcc107020a2baa0f5c14714b507961fe82b907ae21720efd07110da0d2a0e1c4c10a6644420dec1470b1613da0d2c435086e1e1a0b8c5c521fe422c0b78869253e48fa0b5c12124ca03220b1c5e3017a09420adc69104ea41a413f888705861bb402f414983a24f7c104810f022202320a3c4070a0625ea099c3d70fe104be1f98238825b192434e805e8037006c42240a180360282095c01b0f5d04a600d88f2824f006c4e4400980360022090c01b087d044e00d844881fb)) (q (ReplayFast.packedGroup 6 0x1fcc414879528c207d42b4810b13b507d60d789dd07b2415c6ef816f03ea08344e5464ba0c619dc50e86872966173c2f6882910621e543f9905727da0e940b7864b138e50844f7464b874a1e54a12864b0a2a4fc4a1688b3144d192e3308a2103a6192c8f04687a96627744ec85cf0bda20c43f983a513bd1a1625e808f0d07504c313c7070c4d1a065e58b91284a2afa14ac1d30bca0a5233bc5030bce143c3a58fd08ceb20a441887f30ad119ce3cf90710fd615a2247c48f147519ae585857b149d123e4f490af143d120e241848f08ea3082247cfbb091e3982241cfa91f5a120c72f4669844232ca331ca4d0af62c22311c62301d200ba330c82313ca27440ba8a1887e70fcc20f46598ba6517a32bc31f14c9194e347871a8ca3529c325d0e5061519261fe88271062283c3f982628c8f10f45064641a23e1b7c4bf463f93ae15ec51d426b90f21fcc43888630d764e5446083190d4a1b7c47a412f84d604ba31ec595254518ee35786ad00bd188e311802e8c730ff44cf44df8a1e136c3fa84de86bb01ac1ae463787fa18be20394a28c5b1a3c349805e8c57146c2b246298d4223ea313c51501a2097c22994c68c47110c91946218b2e032230fc51b0db918761ce88fe874b0f541d245e983ae17a230ac28915c909ae072826a8c1b01d4559460997ce15e45ef460787b61fc2302c5150b8a25ba301c05f0c031b1447d45ff80ea159a2f4c1cd005d16c63a08b148b5b118425745a9839a0614106445d88ba29022cdc741148116463a08a8e8b131174540401187e6171c0978011083d161e2e987650c35161600f801503511606543857b17c1157e283844b095d126e2db818285bf1f0c1ea83f905720b7c97d426b81ee00ba134c26904d6126a009c79100250dde28c83768047051c0118319233a157a2b5c5bd0e8623bc603456987b650b46ef455f804628f45bd831f179915761ef822c8aa317042f78507053d151e026821288db1a948e9402388da051c2e084e300450316062912b0b5d138e3a48c48889f0ed48544023979a008c51e844f0fd621b42718b7a8a8b008c5e6453d8b924304171924b01ce061405c936b01f1131e8568c768937126c26344c98f2a41b215fc2bf099114ee8a393e08a6b1a945de42e785ca0b9c1e8451f8e021b9428f452d8c6a12e637488510971148e380851f903a12e227bc6ab10921322279d27517c513a693a8ace89cb022c96844e3a4ea2fb2011c74317d900160028022872700141c944d7800a20da142c0050509004e002801289a700143ad44c9800a1f8a263c005103512e600287e4894700143a7449b800a1d6224cc2c1017912561fd83f915cd122691381e688fb3ddc5b1447782ee52ea236ca3d161a04643628895117104de7388136827304e49c8445f895a19e46ca416387e2058a228c5bd1015113e6ba86bb16f90e361ff838c82670c840994449902212da222c3811ae9051e5f48a3d087e16d45bd814717d910fe3a08bec8513140c0de413185121cba014c5b5005104963a388df1ae9048e3108125024604c4a3041638b864c9c20f804f081e058c05f91a4886f1e7c3d087550fae4d3a21ac31b00410b4e1f7827506760b4a219c275174110c61fe83d724ea0c6c833427f8dbe09fa215c31b1c1d0f36a1e92fa8707102410b907110da0e0c3ef43ad87d20e9e19d8bff05950e6e2de879310c231cca034377831a4d4a175d07110da0baa1a1c3c10f890b2e3cf8871180e4e5c37b81af068509863a48f3e846f113c9f141a58b8a044c22a923e800b08dc1658005034a16dc10a8437086a0f9c1308376846f06942e7800507ce0b2c0d285b7042a10dc21a87cf046e1e4c413886102de20042f6908b0e62032c1c8c4fd0dbe1a9496443778b221f043cd8869211606b44d243578de642d2177c3eb11450b6e3798c2a859706943a089c084c3173c0d2425f8e0e1c0c02f4237800a085421b843505dd08c620685e50736261a0ffc1d501f101ee2849430802308c40ce83c90036025403d81fe800b004400289b8824f11b42a94005800a23b207cc0e701f200ba013c44b0a12532c26d4005800a009c09383ad11a1049e2da82370e7e1d1c2f4898507da3cfc468857f0aea049c21b84351222259c10b868d218908de63185b5086e10d446b857f0aea049c4888959133a26cc10b85d307c21f3c43082590e5d049e4ce80c31365009e00285b5086210dc01381270e8e26ac940857912b226743738c7710ce2034295816f20a5049e093898b1356172417190c10af2492c073899d030a063e05093bf005d049e4d9856d1355009e62c8985032616d401385d307f6353c12f4027846e0ed401393db1221009e2e78747032616d4013844b136615cc4cb4027886210dc21a8d170a7a1f3c4964005804e0012006c23727860edc1da80eb01be0dda002c9ad0ae615b42ba8261000a0f340c788d0800b26b42ba856d0ae609841d382db20c61d042da843107fa049c68b800508960b2c46140058862345c2198d1d07fa1d040068005112e263c4908321093612749dc83c31a4e1eb460242cba0c610c468b8c551a0a064c2258ca7112624744a3835106ae0c843c24127824e2282130c5b50ba21d044d682cb0ae615d4218839104c2240c079844b10fe345c09342cb886e10d410b934305950f36860924312ea) (ReplayFast.packedGroup 6 0xd72340c44b128110be091842e83070fec0c1467f800e008a136c49d04d9193e1f38b16838b193c0e2467787ce2642330c3fb13fd03761f380dc8c43040401e460787f20fec575437387420dca2e3c285061e13b418644c987460f5456941eb880a07aa1e4c31b14a90e161fc831b16910dce1ec941c8287179428a823319b604440a183388467171c2f283c901d620ea0cdc5e5070a066c07580df06aa023e047824e833717941c2819b06e6023c1aa82f283370fc40cd8232897f16d4303430596ce0c7459b42f384a60f04310883a85e312fc35142c799320c845904299942a042c4fc40cd90c64da42644007819a17f400380cd064a0fac213840d0231001e066832507d64d6418280cd064a0fac163800721920a64150842707820bc417984d509a212b2163c305019a001c864832507d617cc21384b309620f04267891e800f033419280070d8a0b1c5094305819a0c9400385e7158e143c3628a131f963b741828f888c970d4c78c46298b2646da2b1c5950b26158a30fd1d3298d185613a84672135097e28a860304be02da064c2c10191180e02680490a71097e038807526c5001e066800704be10b22ffca470acb15ec56442f5820a041c57642798e822f7a13bc74117cd097e19280cc84ab041c46a41eda58e158207dc3e1156902b6161873a80f307b472382031cb901ce3258aea800f01cc066800718a604641928697016a0ad413c82b304ee0fac362807908c24324a40925f0682188a03cc4b10966133c47d84cd04be0bdc2b39223039a110a003c0cd064a01cc1f580fb26b2033403c80ad01460fac19282f50d2e191c156827504f2001c08c8bd30bca103422186290cee15920eec4fd0cb101e61f5832505ea1a5c159807926b2191a07dc0730d2e033419283eb26b217fc05180ad01f6378c14c90e10c8e1c6c30c86110c464acc0b293610de903ee06686c500e617fc05680a307d60c949ac86970e7e0ab4035827504f2001c0ee850301f623ec12f85670e3619fc0d780d10b6a198430a40fb893a128407d41dd87d61794206825503ba18a422192f50e3517fe1f5832526b21a5c15990c90d2e0c9425884b3099e510a007c00f0f3d0bd62139359081a1e5a039c0cd0d0201cc343832507d63ffc85040738d0201cc054809f0c46073417a87130d22236a17ac0730d0202a404f8623039a0094066832507d6179c9ac820d0c8e023415692df0a1e140c07dcfc71f563dd47c486cf1db901ce34080cd064a0fac03987150e261a4415382f501f617fa17ac2f505e218ec1e3861e80e71a0406683250bce1a1407d80b700ea01cc0388567055a1c1c38182790c051a16192850f1b551a0606686810d0a1a1e62981188d0b0c941f586850e2a1c4c34a86910c06146c36e83bf084d1a1619283eb056601e42139359081a1e5c3234681819a0c942f3850f280519ae13a8df32135191e86491670acd185633586150c96191a33bc5a70db60f42330c1051109192e1448b148c8f15ec524462984be1b648d045ff816e01c42ff45f3a1921c4c338944f0acd0e0624b848b1d010afe3a38a2c819b0334091c7470e822f52066c123145a0afc066435f96ce186c57f42c387ce0d7a066c123019a28b20f5c10b0cb103362f380cd02460b0c2da86c511f607ac1c0862883d707ac2bd8bc8870317cc1c04629823209ac77446018af629e21afc00f10e107ae0f58a7a8587179c3a5426b820a041c57041a1895a01342594123819a179c091874b1a7e35040d0874b04d610440eccb6506160764150821084d709d46f383ef04d61c1c2f9863b0586468417c80e901f617a49b5870484d71c6438e86f10d2218ec393815b06be50ea0d0c3810c0217ca091c0cd20c6048c2f3874b0342046477492350af615fc3fc83570c7e191ca3f41a1a9661b1447d8de7034209ac517862d0e3909ae37b863f04d6156a2f9c74b04be1bc434a871e8703462428d81d30ace1d2c38c871d0de219bc30141a18bca087c3798515216a47dc2e294c70342026c29786290d090afe2f3874b019a1bcc2f390b50a061cf20c1c3fd07ee2be2091c2bf030616dc09183d90702098c5754381830616dc1c042bf830616dc210882910621fcc1ec80cd051a2d7420e81f5863210ca0c1d0630b6a108441887f3030506f618f8aae830735d455740cd83ea060c3209063019a279a0c1d063019a060c4f390af1471060e50e80cd83ea03342f9864b0b6e10844148795296205bc9b040cda0c6060c2f985030592179c32582150b6e0f7c210882710521e5443194b1284a08b44b880cd0d0206f439786df0dc61b941a782bf174a1c2c4bf42bf880632443ef86b50d720afa325d06303062af22f9c183171d098e18f8c788307140c0fa90630be6098c0c185b70246108441488310f2a1fcc82b942527da0e940b793611496508457a4641a16a2c149b041838b6a173c0c185ed105220c443187f3223e0e9436f8a930e1637fa131c5f303ea192c2db842110521e5482b816f26c216dc21088290f2a20c43f983a5284a218c1ea85e70c820ff4a1682628c832edc38586408c9716d42f9842110621fcc1d293e511fd17ce0fa8ba30d2e17ca0fad0630cee52cc0fa8a29142e278427f85cf0bda20a43ca942514560f7c2e2899083eb19dc56390630cee192ca5985d30bda209c83890551062))) (q (q (ReplayFast.packedGroup 6 0x45ac04681a506a9035e5358575173900e606b80390b8e049431347ab96ee1e9e2b68b7a8f3321b43a9cb83178e2d6a313c6c50c4e104c2f3874b1fce225407587458ada2dda361c3ef057d171e01c80d70b8e281455745c781ae00e42e386c30e8e1c5e38b850914ca15d42bf8b6a8d871b0c2ba857b16e51c5e38b8a6102e215cc52e47178aea15fc0b88b6a8d87297c2b68a608b8f035c9f285c70c4f1d145c145c78c4e415c0b78b5d0f3605bc1ec85c70836080c53245c78b8e1a0e2bd8b768c4f1e543f68a6506e62d6a2e3c79b01ba297a279c4ff293d13a607a82c082db0c6c55040f78a1205c2070c3d706361b0a06fc4311541035e209812301be00e407b80d702da2b5407082c0876f1b3c27440ed87de033426240e181c203b405c820d042202640c342c1864e119a07bc16d01be104c2f3874b0d8a23ec34580f7151e15d45f6415f858248ca07bc5e50de61a0c28a83570c4e1c5c0f090f70ac1037e3a380de81d702bc84440df807203dc0af80d7a1264eb407580df01ad057e0af8b4b02db104c2f3874b078d04960b681950249057e1fc831b08622b5420985e70b6e223c0b786b70dbe0db43a591611f2904960b681d3014a082a07bc039140a03dc092843115a90496521857f0aea15ec54d8a9f06ae2a7207bc3db01ee2d2c0928a5481ef0fe418d82b9070a223c3f580f702be1e62092c3f90d7a04920afc431070a15d41fc831b111e05dc2db87ed0f2a522c067803b0fd61f1c436816f057208540af828d0f362edc35b89af0b9e1f7c31a86cd0d4e171c3a8415f89e61bcc384857f17b904962e88ad3116a080ca5240f7842a057c3ef40e590c604c201cc3b700722d3c3a380f7024a0394003867f07de104c2f38aaf17061d2c5ad82bf178e0b0c5bb412587de087c207833b1876466c8d0809281ef284c59085b50e8e4a0455789a707fa2e0a01cc1250cfe03dc50e83f9063e16d43a387530d6e00e427e85050dbe1a942b68b971a622e6a07bc1250cfe0edc07b8275254e0cfe2b68a38857f1bcca19935b0e3e1c6419f9418841305c451a40f7824a0afc33f40e583224eb467e80f701ca164c05c824f282e082215fc3f9063e140c3a94125824a287409283db07f20edc20982bf0dd210742da86b70dbe4a044f385cf0ea203745638db914711e6e37992c28f3310c4547478f85122e8a1dbc78f07b61d1c2da85e7076e29ac4ea8a65051a195c6ba83f9028e1d4c3f684fd0a0a218c53e856d02622a021dbc78f076e1e6c5a743b78bce0edc3cc8a1c876f1d1c2f38d750fd621b42ba83b7028e0a345d1479b8bce1e661468575028d1e3e3c789d5024a29923c7c7470b6a1e3c51288ff16b6417c59787978aea19fa3c7c4130aea19fc374832d0e8e0e842f391d48f1b2d541ab8b528f13171433b43b78e8e49d21caca73151a1bfc542438fa6b20edc20681d1071e0e523acc0af0556438408881cf24910ace1fd8c9685570acc1558695286d0e3e05793310e261d6415980af1112084c1c7823c851f1714147478586561e145e842e187c20b823c3c44b21c612ec26e9177004d1e16193842f168e2dfc2188bee8a5b1a9488b423385ae08ca1c0c785070214b23c2c4850922124c741477d9dee07ec723437f9d1e11fc744434380fe079a053c01725dd0276053809d005d0c5e0b29150834700540d1416da7ba0cf41aa40d7817216542c98251049e0efc088835501ae05b2148c40905721af4085875506fe0c5a01ad071068600d49c882910202044c919802e8ecb0f7415c876486830d040c4936e8ef712d462a82b4811f1794047477989fa054a3bbc32b26b11dc628a898c8edf1424698476d810e1c6a3b5c5df17d50d3e1a792fa8ed30ae41c2932127f50a5614a93dc8ecb1af44704149815e0522310d08727be172c310475d87fa42021e3c6c506250d0e1e3834282b70c9c057815b19ed1d6e04c802e8eb31c4c70d4757835e08420c3c187032a00ba12ec1af2619096e12d825d0fbd1d3e083810514911d3639f93348e7b0ae418d93d6807b0ae418d85df00790f261e48a78807b1af401e437f86fe241a382c3e71189119e13a909b0cd62c1423341df87fa1e4c3ca81df237d05ae1fc839d066223940b541e586360e7419881e48de348b49c9452da072123474744d7896a19bc25744178012105a0aec15d09ad12663a18a78882f2934547843d14c90da62da9394868f1a64296416b87ae0fe420b412183f2284a05ec74115a902561a3816b021e025419c8083076e03ac09080bd26dd0d761f7821f081e0cec9c293c906d246848cd835d01261262114c229101d1ba618293e8871b06e41c642e585ca119a372c31f1705126624c8d0e8dc71bdc36ec3db285e1cba36dd32b10511b6693a8a128daf0cac08646d383fa3e82367cbc724ea2a9225cc6fd09711b263f5839b16911b063a08b4a8d0b0f6436086851bbe1e4c0fe89428d83415c1ec86850406377a01ec10b00791afe3a08b828d5f06bca5d46ab842a1e649e546a3880e514a350c3eb06524d6234ece69040a3e8234dc6bd09fe0222349c6bd16291a3e524857f15c503ee1f380fa8d1b0cac835468b951e1a1e2bd8be685eb2abc35e8ad485330bd414c45518e7e1542013c5c5004d0f0e3a383c28d0b16dc4944305860a0b1e08f82c686c3140c563435d86c2) (ReplayFast.packedGroup 6 0xe40668023179a2c340b08acd085613a45a2416198664a042c0415b82c21f7a06fcac90af22b02066c03901ae0b4417384451bce0e6c06f80cd1c1a1f7418c80af02b6065467b86710c75033621e8f770f3e1e54066879b02de415c56a40cd9c1e0c641f78f770f3e03342ff40df87b6037c3028e0d070a2a845a08f770f3e1e5443181ad1181037e1fc83c30f3605bc06f888f0d0a0f2206fc0df15a9111601c80d705a20b9c0cf839b085203cc1e18e0f06323ddc3cf886311821b7c33543c39c1e0c6c1e4857b16810e6e2e983f9000e3264085824520e21fac3ee4369887a2f9a173c2d105ce2a5c1b483830c0a2c2406e838509d22b721c1c5b7149a15ec58485150b8a1c142628b1486d316dc00389f720be2b72173c19f05ce10a433142e785a2067c58485b3088a27da168caff05a22af47bb83e70b6e1e7c3ca88630f1206b439742d195fe067c5e482d108521802168c19f179216cc20285d3042e001c5168b37220e0ae41f2879f0af61d544318a79065e323439742cb887a2f52160c43d157d0976430886920e24174121825d1b1909f657f831b15b9076628189f6821b171438240d7806a2d3a018c0b1006100d606b8039006a07641f486bf17062bac08689fb06522abc066879f114904365758b830d7e07641f4867f021a0e9c35f930f16b5043633f930f07d215b408682e715520ceca19410d98b204345aa41d995d6076413e80eb16ed09f60ec84a317062c8435f827d09fa284c5bb850502e22dba0ecc5d3094607645c184090af22dbc15fcc19016205bc357821084fb0f9c11285d30d7e16d42f68827105219ec3ca886316b62004a0382d10705076635f8b211426174c28193d0832315b42bc8b6a806b035c01c839b006a2d9c30382c1057e06441f785e70e9609f40ec8b5a857f2e0c01c80d7073600d45b382c10c0e0afc1ed917d06d21a940ad42bf83220fbc00385e70e9609f615f8b76832306442f3874b16b615b40ec8b7a832306444fd8aaf0322174c1ed83ef058603742bc827d083a0c64066879f20aa0df439c8b71015e1a5c67b42c18072035c1cd803516ce2bb416087b715c90b061cd819113f62a44161856d0af2156c5738ae30dee0cf49118077058106560579386832315b433f40358bce00d4379874b249a25145b740358a52035c5b38b7703221e9c5bb833d08522abc06e913116420fec3648b8320e2283c82a8b5b015e06bc01a8195041d06462f3874b07f61ba419683c30596149c0c88f168c8313c43e745c78b6a1e72294c03915d50b9e558930f154904368498599032208741f4840b06760434173927085d709140aec06502ba08aa165cb67155e126c50941478ba60baa06bcb4f0d7e035c01c8a6515d6171c2ba857b028e0b2c5b9871715550b2e2bd857f0b8e14a42bd857f07d20b2a294cab116f219045b841478af615fc2ba85c707d2179c0a38b8305971b343c682cb0a522aba366c57b0afe231c3cf8b770de6171433b90b5154d19ee414882707d2102c19d85290f8a2ac22e3c5e7273e15d42bd8147033e2dda06bc0d707371d1c5b340d794ca00e406b8aeb16ce1a1455741258dd20cb446e40d798c61a0a01cc0d7073600e45a7812501d61eaa01cc03901ae0e6c5a78b6709465104509840d20d61ee49d5873f18a6008c1f485030b6e17349e885ed16462c7441482c30a522f1c58c44a3a5022aba1cdc03901ae0e6c5a7879716cd0e6e06b8b4f0736035c53286bf1426171c33d8007094519ee55785b7084220a43ca93e11641171e1f48c6304621d1401144a38aea2dea1cdc0d700722d9a177c2932225035e2e38ba30b8e1f2c3e1878f05de171c3c787cb273e2ad410a80d70f9649d4438886310f21af42038c530f1e1b142e3895116522e7415c83e310f6501c3f386350d9a1a9c19580af071e1d641558b870caa1a44864867b0dfe128c822904f107a116c90f40d78f96171c3c782ef0f864e7c5d1839b0202261c06b439ba4ea1af443a886d0f922ca4203917907362ad23e5c5c700722e3a3e3c57514791e3e2e387c30f1e28723e1c74117451f0698e92488f6f06643798df688db2004a0380cb08d91ebe00585491f0d171e01c85c70f5e1e5c3db47bd978e2ea23dbc12501d62f343d9c56d17911ebe01c85c70f5e1ecc3db8a4128821edc4468b4a8f6f1edc206906b18a6008c3dc833e8f6f10349d5873f05111ece01c8bd502461eda3d7c7af25022b54a209281081a4eac39f8c53004641ac4f387b30f734a9c15190888f6715b464a8a9c8f5f4a0455e45c78072171c3d78797140a2af23d7c5c700721ebc39f89230072171c09187af8f5e1ecc3dbc28914591ece5ea87af87d21ebc5478a47046227540118c6320c632542b68a508f6313842ce90a88f5f0fa43d787b118c608c401182890ae228e23d8c7af0512279a3d7c3e90f5a08c456a47ad8aea008a118c5c9249608c411c45c78b8e1cfc49181228b8f00e42e387ad0f2e29e23d6c79717aa49d4438857b0aea1e265e4878917991e5e206868c8b8f171c2cd85c70b222234313c7970d81171e2e38a41080e1af44ea85b70bce15d42bd8089028e28e41ab8ac68b8f0a245478289111a1e5c5a542ed9b0a0bb487144f78c6a13da0d2c50527a100e601c8b4f0072533420985e70e961b1401c8fe70d7a2e8a087c111021e)) (q (ReplayFast.packedGroup 6 0x5ac43888630e621cbc35286df0ede161e2b98ac08a7b038416e814900720f84218853d0ea616d4438886321161cc436f86a50ede156e2b98b6e8a7b150c2da816b10e2218c398872f0d4a1b7c3b78573154d10c60708149177e03845c1803908622d2c1ff8331042a0f842da82b90fbe218484587310dbe1a943b7857317bd10c616e8ad4821f4f6c9ee83bf021d0b0e28a829484cb15cc59c419187aa0b0a099d095088103862c3843101c2064429e855b0a0609942da81328b0f06445f34431832210c451c455b96c2325459844c78d8a1ba4196874b204608e635e8a12832310c407085c903224f749ed8bd3076a08e421cd42b01f110c616e80e0876f0c7c21c438fa7a62b22133c035165106462b6802281c30e3c0c880e127a62d02132c289163907969e98b4281c306440708a3882d70edc3678aaa81c30e9c0c8838f02d603841c7416b842a00e40f2816b179609945b0416b807205ac133839d0861099e9ed83bf03a64f742db899902de4ed4160820a82d708545bc8b4302d62eda0f2c039042a07945e58b6104ce2cc20f2c215098e2f8c5d98b3d03ca2dca263cbe7098a10c6595843116a913165e3906507490e3e5648191807242bc0c842c1814a0d520c8c19118a60b042b68aaa832315b40c88abb15562b3c2188a9e85870e743ae421990da05720c8d3e504310386070821505862f9c0c88b4105721af43108319071d06465f38c53032200e2161c0e10072314c16143a783a22222161c5cf0586101c2b68895098e1cea161c56d17d906465a08bb50eca2f82070cb770072314c5c180e103a224cc0c840e18b9e15b45ab889501c231da160cac915aa49d4438886318ee00e213fc11302a1099613284c484cf2f143b28ba484cb2cc43518ba484332af401c8b5d15aa057443c87f3043205b60b68aae84330f5430e841882bb49d455740e188064a4a01ac5b502ba0d1405680390ada2c241a280ad0ae6099401a821902ba173401c82c303321bcc953949704ce09f413f83f907ae1d443b480e109fa14b213fc70915f509960ae8345015a00e4161826501d6150c294426587d20d1401a82190572057401c82c304ca3164a198a97065e0f9458a84070d5627da132c345015a15b40ae8039161108660ae834500722b720aec34505864a042da855b068a00d420280ad0b9a0e9c2b9856d02ba0f94160831b043209944d786b709fa2b2c13f8ac285830d14160803482bb0d14056856d0ae600d420285cd058607c41f3858121161b7c0ae8345006a0b0c21e8bcb1b722f0a0aec385213a05721d3c55b068a02b41d385730ada0fa41a282c3067650cc01a80ad0b0e2b241a282c307d20ceca198035080a02b42e683ad057e2f622c3ca390a762b221d3c345015a15b42b983e90ab60b0c01a83a728660cbc07582b9080a085c1f287550f3e351c86c8a24874f10142e6834505860e9c29d8bd7057e28e22adc345015a0b0c2b9855b03321bcc3848b3881c30e1499080e08a7714ec86c458190c221a4838905d0b0105762da83fb0ba61b240ae89428b03090c0aed071042e091412d815c8ab715b45a04529961215b458641478ba616dc32485ed07f6051a166c56d1599056e1f1908b280e1b84166815a8a4f1e745a544e98f3a2b52268c18308390d8e0e0866085f70d8c17d443f816a1a5c108876d1bd50e9e565930f156d0d5e28490e285cf0d14161427b84f6362216dc15709a20542161c3570b2200e406b80ad05ce0d5c16d82c3273e0fa45268a8f074e291a161c43f05862934523857301ee29fc9878a6c887f318c161c56d05850b6e526843f08160cec27487930ada2a0416d8c1b02de3634523443f949a173421f90710b6a209c53885ec89d341c43e290d913ad128e3a7923485870b0c525443f9a8e186c4e644298d3e1ac21abc575015909961fc831b070a09948a442e7815a00e42ba835714f20b9c5268a47093627542b683838ae62a0407b8a7c86d31a5c15a43578e8e29e2173c56d18c62a02161ca6f261e2a0a086c1c114e902b601c80d7019a02b4586810d080a174c0cf8023159a0afc5ed857901d62f82086c0cd015a10fc086419fa73e008a086c10d00462a1c2c0857f01ee2f6a086c023273e2b32056c10d015a033406b819f05860b4639f93308587001c2e992810b36441c360879f0f2a4f8405e419f821a02b406b819f0c0a10a41b4829103d710f456a419f81ae02b408692810c0a16d40cf829106d1067e4f381958a06161a086c0cd015a065406b810d0b2215fc0cf835704f1067e3a0868a821b4e7c2da843d1eee2b543cf868b0a2a04320cac0d70072001c0ca859b0d82174c883879f0f2a4f841618c63017906562f38119033e06541ab83610a1e07ac76e810329650b0e18e80210d15067e0cf81958b6a065421e863e832b161c538857b06d102b606b8039070602b421486050b621a4c58a8407116a2a5c1618b08815b4a0430280070b621a4c2e7819505ce0b444fc89d9080e02b2222d28924e90f0e60c8509016200c40ab839b803608421c1c0cd01ae00e41cd85b1273e0e0c54b439b8b62001c1cd82e705a227da1cdc19f0cc50b9e4f5828915bd0b462e7850327a20a2454c42919eee003e1f3800e835b085c93a887110ea21dc3e487a5052106564fa82891615033609180cc82c31d1c57f40cd81ae) (q (ReplayFast.packedGroup 6 0x43040738505083e2f5c0c2818f014203e40118211261e07545da425183960304584420f83960e3c0ecc1cb009e28e20e5c00f03b2072c027856d004616a417190c101ce063a0ecc20f27a6076410785b309d1083e01a804f03b228742e985b3091e279c0b6942483b300d40608af1215e2a5a0e5c0c1009e15e45198b07138618220b9c39b0425013e007939f009d037e0b98b06809f013c0e585d315922f9c204805591124e6c0d7816f2975013e0278251001e00d406f80b100a9037e85780de8397030458480c104a215e410780b1009e003c01a8055983208440e681ab00aa0cac1b4404f84a609441ee80c1006a072c85785b5009e2f842b98bd683970b34564404f8162174c0ec8c19042205bc0d781cb0356013c11587930f2a41c441482410bda04043bc4253818214a2128c0c1006a2bc42e98ab517462e6c2048579057e2e5a125d1cf0616529c05890e4841f2a548578b0283b330640589457042205940f740298ba600a208ec3f7296d003e08e81d9001e12dc51641d9818204740ec882720e20d7a08ec11d096e083a08ec20f023a0304413907123f62b72107c11d001e280208ec11d06960762104caef0df609a20ecc00f0bce131c520411d8182003c4fb832103b212fc58a4099899e14e2007c00f0b1a02642da80c10b9e2b5c1dc8c23030a0b8c079803517922bfc5c78c7710c221a483887e90bda15e427e8bc1041202c40808757048102660078ad707720f4c611818505c603cc2c685c90182083c2e983fb0b6a092c08082450cb241c427e87eb083a0c64018815901324e0c08e424ba466082401784fd01321d4418c8150841f0304007858d0b6a088401a8b0915e21b9c30386b6841348cc3ad815283bf10242028b688393030456e417d83960d0203dc4ff161201ec583416d8f261e540e4949e801f003c0b6817d157a05b6007816d03be00d424d8a1d215e28e424d85d30b6e19d42f684fd02e22b1a0efc0c115ba076e9e989f682db05b40ed417d966e4f4c516416d95420d2c4f3415b887a2d7a046cb6902122f0a009c4070d35003e009800f05962d9a032c1d5041d004e0608aff001f056c0078b4b087a2c82007c00f02b605b401a85c502fa004c032808d0896142407184bd09b501960be806480272dec5ce801317d9019621580d716f62e0c328806516b505f62b980f702e72f7c21e8b6e82db2abc2158aa081fb088c07e408d8162112c2849361095e1184046415b818200d41108af115ba2a5c3038aeb07aa08542db841d111e1fb41a786b68213101408584ff0cb1003e00781091791051e838886d055e4e5a084c00f157a00d48578b8e81bb19cc7bb401380ca0f642db83fb0ba6085c1c2831b03be1fac447822d20e221b412d817d02e6033c82a82450e721534084801323fd01961ec83a5028e1faa01fc39d06c5003e104803f001e01945a085b707f6174c01a942502fe15e43ca888f10520c642f684fd167202bc0b64065841200fc00790af08562dda007c035165200d45cd83d907f6174c10b81f10ada15e45cb80b1001e03743649055048a377c5a4806504ba056a0b6c6970ef500fe104843107aa0fec0b6803f155d07ae0f58aae8413030401a8af103b62c24a1287950fda082456e422184fa2baa104c38515d5076e0608a96839341c44368300829306ac1108532824b474c86940fd8b8a16bc25e828e81830524060812518a6008a070c331073a0eba062c5ed0ae613f410440c181c2076c06285cd018207442db8149041a08440b7803929621e5441485ed016a0d82060c0c50b6e030407085c50292179c512842110521b6c43187050196501c06cc5a50a69031607080c10292179c06c803911fe074484393df0422167c8ba8bbd0d4a2b5405a85b504ca0f74398886110da49d42ad40c186e2052407080350bce036406293c50182112c05a86970562432425840c1818a0524092840d1c3e00e42f380e101b210a42db83710b8a00d4287836108aa0304924820d22ea523a060c0d9278a143c7af809b0dde0f7c2068543043e072405c93250daa03f406580c1045e10b41a8870f205e152481540fd8b8a087c07e84db049614c2060c3df0196030411783d106a2109481840c5885200e40a48125081a03842db80c504a208342ce816f298e112c1b0843e818b00e40a48125081a387c2f380e101b210a42db8543039e02e40628fff077a094c225870902de081c9f184fd087f1154a58425387be16dc2e2821f006a179c2878361289a3d7c22a8253049602fc26f864b1f9903162f380e10292049406c80b9081a387c01c84290b8a0314225843f0f6214da062c3df081a16dc1b885c5043e00d42f3809b0a1e0d84a2694c5084a1154129824b0189094e129859d23ee531c0b78453045e032c07e44558b6e17349e741258292179c092442982922abc4f38ad5192a2a8207ecbbd085248ca06cc017002a065c22a80fd01b2143c0239240886300d455a416b89fa055a0a4c0e1029205ac0878bb908620b74070803902d6043c5f68407112a22d44388b450d460854566443181c2043c0b58b7a821f0b0c284810e84cb15cc54d416b8862038401c814907c20b740b5826501c205242b980f7175d099607082dd029200e41f084310a7a05ac10a85b5178e21c443186a321161cc436f86a50ede09920b5c5430b6a) (ReplayFast.packedGroup 6 0x19604f806480e7001c050807313ee028600381130b8e2e0c05081139426001c21e8a4080fb001c0898360800b0f842da8007000a179c0918a2d0b8a12dc414879510c61c142ae807d0e61048e0038005001e1ecc33f40d986422b72066c00721b6003a05ec0070395027651c83211681020e1ab84bd26c2112c1bb809d0b5a020a056c67f001d02862da8195000f001c05680a100720582056c1230e7e001c49185b0800f048c05680cd05ce1cfc00386c301b219fa056c6c1019a048c2cd82e7014202b406b853b250202f2091c0a10f85045639f93a48143048c05080cd0b22189c066859b0a06049439f92e10b620fb435f8405019a166c18e861b0f461f2408182b9061a0a0c16485d3014216442e489f3022a021404580cb04f208ec34b815b0561049609286be82b7305c9264125819a166c05e873f0bfa0492050c0cd0e7e166c0508c59274210b4970827707ea16c435f861b02061e8c3e4857904f2056c2fe86c082b70c6416482b9061a414c9268283182e2e02050c73f017a03342cd86bf01424d541f58125911a1b02050c5b10ba616dc066859b0e7e1afc883879f0f2a52c49f0855d284a05bc36080cb04ee19fc2b9827908964d4c09285170a320464356863b0c5a039c38e80a10cf212c209bc105026e36ba0aac32d0dd23b520a8c79f1b7a2952096c40d262503662b68276819b0b44091405d9a8e070410b83d500ba0e7419880d8812b15d4027c039025a15b456b83b520c64e7c2e685430076033412681af044a2a0404a804e825b00ec523856d00760e0a084c50903e5034610a887110da0f32066c10105ae294453b8a5f0e7a2a0a05dc10b28b9023601d8a4c809f2a1c53c8a8f01c223fa01dc0af02a200ec007800506520fac21383c101ea0bdc1fa85b705b6056408081dc8077003c002832907d6109c1e080f505ee1a941fa8fff02a2501c430886d006e22d458a40378d262baa018c0f50199001601b8005006205445b38291179100de00780f5019a00c400281510b6e02342db800f0b8a174c2f3815b0d8a1d2c47d803717524c3c1dd8827105241c433b847c806f251436f86ef01a2422c04988610e3a19c401b402981ae42bc5bb402797ce05fc5d1400580620fec0a883d90ba616dc10a8029023e001401481510062003c01d84fd01ea0fec2e98027017602c40278155020209143cf942d175a10cc5cd40bb821202ea013c03100520544007803b09fa03d406d8027021316dc08481c31eee2e5c088c4330f3d036e27e8171017713fc5b7403b87f60f642e985b7042a0442002c319111e10743f587ed20e21e5482a8245291602ec01d800501b50446a308c4d0bda209c41490710f2a4154a459057017600ec19180058eea14fc00240278162009a018c00f064e00c2066c0b10a12009e225802706ae137426b86eb025901ee5bb927517cd01de2db81eb0bd900c60188aff0062173c00780f502a216dc3038aeb0d262c5464e873b10e21e5403b905703b603340b7856d00f501de5758693034a2c52018c00f01ea054411285e700720d14018809b00ee1d2c3628fe7051615cc44a4077852a4f7403b851d0581043e31b8b6907fe2eaa03bc29527b64f742f2810f03b216542d2851d076a0f04088814900ee0d320f5c3df105235ac41841df8d7a2d9a0edc03915e107660e9820a83870f6420285d31eee042c3cf942d28b905460e1939f001e070c1f583291ffe109c54b8ad5077e174c0ec80fb015e2abc19480f5127e205c0a884fd24ea1a9408086bd0ecd076605694330ada2b220e1c1c30397418c00741c983d62a5a0e1caaf0bce1d2c1e38ad481fb03f414741a58e8624d208ec3d5023906161fd81de82d70fb4118415f8ba61daa074c0d7169900a61648028815b0d1405640e781d2057a06cc3ff086d030626581c2809f0f64321403586360b7a007c0c101b2003c2db804f005200d4073844b0b6e10842e288290f2a218c0b54035806a00a450040e78f3a2cea06cc04f006a003c2db85c50ae6008c2e783bb0cee20a203ec0cb01b100d602780c10ba6003c2db8029006a03dc5948b3900fa13ca060c0c100522b7203ec5c50f2a218c38280e70c9d003e014800f009e31645504029839201f42db804f0052174c08985ed10521e5443185c5089605ae2368704822713f40b8407d801e013c62c8ad50392171c027800f00fa31644f3407d809e00a40588c1904220624284844b0f0e12bc03f8112805300a49e9807c81cf3154236407d80fa28cc0e4802900fa013c2e981a501ce15cc01140e78b8a16dc33b8829158e17b2014c00f009e3164560800f00fa07240278c5913ce14140148ad480fb003c0e485d3009e030401a832b015e039c1e98889273606bc0b7807d0b6e08ac3c9879520e220a412085ed020205aa03ec04f001e02bc01a832b0556222403e939b18b22b040c282b50d22072c870418598aa061414d91f90905072e125858715990726007804f18b203040e481db152d0726007804f18b2030454b80f701822c1c007804f18b22a5c2db8b1500262baa0c2c29b0479039e998832b015e1ddc1558889273601f40cb818903de43842f986111915013e0278b4101ce16cc02781850a4e28020c2c185273e003a0c2c04f04ce42bc55040e78392013e0ec82510396003c10783ed009e2f9c01485c905c6))))) (q (q (q (ReplayFast.packedGroup 6 0x170c004935718921cfc3748132810700d40038009010601cc0c98bc88107001c01a80090bc615bc0c08bc080e7170c2f19173089e107a027c31d0572095201dc2e9147d001e0028035044a01ec17481c718b21cfc00388ff00262f1c438886318ee00e201ac0350076013c01f90db13da019c58a819100e62bda027c0350076019c0278aea80cf1d0c58a404f8076013c18f8035007e104c03e811d00ce0cb408c86930d8a1992033c06720fa2bda03ec7ed10c631dc584404f806a27da01fc005162100d601a803f0076104c1f090db0dd202541fd841d0fd641c40a382991ab900d61f0803b009e020c046803f0076013c86d8413065a1ba40c9917301960f84041803480e7064c03e9172806b0fec10b8efd083a1fac3f68147006a280a027c0050bb20f84039403f87c200ec044804f010600fc04ac743170500fe1f0803b0112013c1fd85d9007e483c20986e9088241f4033408387f617642098103063e020c06590612299013e03b803b011217641f0804e811300ec0468089142502363a18a408113117451c4083820624ec18f8c6f0e7e086a03ec17d03fe083201dc08915d6022401d807d042e176404183ed18b22e0c5bb85130e923cfc0fc84412752070437f823f0f3e1e844da875f09de154a044c07d0112023462c8b090e92182c2b78b06811b2bfc044c03b00fa085c081840501060fb43a48f3f20c61104198823f0f3e4bec3868b4a810700a45ea403b93ee284c10b807d07c228b41f687491e7e418c520823900760ae44708a2480fb0014588800516fe001403e8c5917a101f603d8039000a101408185d9038e1cfc63b886120e221b4123854d180e2fba03dc005147d01de0028b7e80e728fc027c005038e1cfc49d403b8e1a27f201cc00517c900a683186e9065a046436281df1dda09ac4f886c5141208e48b14013800a2fba007c00517a1001e0e890870b2642fc3e08210800b020c2e8800f000a01cc01c8007002616dc9f68795105217b406d8028802702340078013273e01cc0b587ac8027003c0398039007601f431c87ed0f2a4fb4009800704321faa01dc013001e07c400280730072001c0898b6916fa2ac42db85a316ba078c2bd870b28262de2009c00f000a01cc00385e70d8a004c01d874b1fce225411986828077004c007800500e600e400385e70cfe1ba4196874b16ce0e8c80b40138aea003e009800f000a2992007c007001e00ec33f4013811201cc03b840d000e013c2e680390bce004c03d85031c3e02342db85ed10521e54431855d01964da45de408d800a2aba03bc00700e6013c04480830b9a001401c807d07fa01ec2818077155d01ee0028a12802701ec0094089800a02f45324083800a2e0a03ec00516cd01ee08f8005000e299405680050e89004e0028073000e013c2b68a0c800b001c0028289002600140398039000e01f403d81230ba2001c93a887110ee218c3f485b5000e17b42bf84fd15820f84098407b802601cc01c80070aca4fb43c9886d0af601ea03ec07300fa004c0b5939f0f8d01f63628005000e179c3a5831280270014003828900e600e41f085b5000e0014041801300fa174493a8a4710e221dc3ca88630fd21574a58872f0e6217b4065816f072101f6009800500e600e400385888027020c002840700e600e4003803b296602241f0801300fa25ea044c0070076001c007833f0cfd004ea598407000e1af493a8013011221c407289e2810700140038289011a4e7c041408d800a001c041803b20c6001c93a8a79079225da041c0bd13a900160398039000e00142bd83e1011a047c04185750cfe008c04a80a108924fb2050c5b5000e12dc55188291056041c18e88630f06139439782591585025600381e51595020e0398005010605ac2ba819e81070234039803907c216d40418bd4811b0284046800700e600e4002857b03e20d145f385c5012a2b540ba90ff0dbe2fb43b8812c812b01cc0038095148102860468073007200142da800717aa0fe42d18ad4811b023400280730aea29041198bec811b1a1c002ca8f00e6001c007944100e600e4046800507f202841f085b501050286003803b001e19fc2e685b5068a123c4f481eb0189001604680730072001455f408d811a0334547408d80e600e400380bd150615b463b8a8910d605ac3f98a7b070a418c52b40838b9e0fe400383b680e7001c039803b0106023452480a1152215ec57280f70d1d0286041808d15da174400380730076292406b939f15c20f541d1803715a50236041800700e600ec1738af10176023405084070106001c01b88b510e2200c54b41238f164fb205dc073000e00ec173808301762bc2072c4fd01c902ee04680a10ba2020c003807301764e7c57f40bb8d7a1322046c0730106001c04640a1962a020e09180bb01ae174c0038125010616dc0504083810602ec557408380e602ec09181250d06035c2e98007273e056c0b0808302da0f541d18ad30afe0a2a0b6d39f16cd05869cf80d7000e2d8c1ea83a3112a2b4a0adc0d7000e184c5b341258176001c039803b14c9048e5c180bb800e10f4003807300760b9c05d8123174624ac9f640bb95aa001c21e8073273e001c01d82e701762f52041c0f30a12020a05dc1231746001c20285d307aa0e8c05d4123800e00ec54741138aea299a050c16d27d9) (ReplayFast.packedGroup 6 0x2e6c061801102862e5c12f832d0dd228740458e5a815b01f455a803514d6020c0068af1132615f45cb407d97461cfc0068af101064f945c38403022600d4535808307420dcc45d80e50fd900d60068af1010600d450e803d01f601f439f80ad171e2e8c5a780d784ae098a056c0f500fb020c006826f15e100f60048098806b020c06c800d81ae2ad40568b8f07f60f640c7873f00fa2e740068b9b032229ac01e8a1d006a2d3a0c8c5d9036e11da006c18f015a2e8c06b807d173a176439f8b8f07f62ad44a88521001a29ac0db89c5269a1e7c3d2886310ee501c84593930d321b2c31a84b8831f063c50e80ad171e47ec5d1818f143a02b45c780d7156a1e7c43185bd0e861b8c2b5418fa6be020a056c083015a0c1c50e4005800a0e520c1c005288905fe002878482ef00145294175800a288a0b8c005142105b60028a6282c300142c1415f800a2d620adc005146d051e0028b74826b00145f44133800a2c9a098c0051435049e0028a8c824b00145454123800a2cb208ec005167d046e00289d2820700145dd40ad9746035c55a8409020629ac08d8b9d023a00346c0879f0f2a348c59483eb015904765cd8b4f01ae2ad407a8da70f3e1e5451885fd1651046e0028b9f0bc203d4a674103800a2e7c3a4840901ae2ad40828d810f3e1e8c3d087950f061d843af8d8d02de05dc5cd8d2310022ca406583eb13762e5c272831924e6046c5c381b502062e7437f85d4820716fc2f089150a2a52fc29c88d90982071207bc3e31151035e00280f7173e170c99a8ba3173a035c0818743171d040e5d18b9d01ee0fb405640d781ee2e8c9878b8701ae4e9c5c740f781ea2e3c06bcba301ae00145cf80f7171e1d240028b9f01ee2e3c28585c3174617e45a785e102161af45ce93a90dae2e1a07bcb4f000a2e7c2e18c69165210d45d140ad9e7e02b45a7407d971e2e8c03e80d7943a13645a7407d800a2e7c02dc5e1271900f601e80f5020500f60028b9f05ba2bc43a4803c801b01f402d800d18b200f4578407d8a4207c439f8951143a03dc578807d004617640038ab501ea2e3c1fd83d901ae2e8c2de856b0b0223bc37e86f921160d1c9d740f5800a1d245cf407d800a03dc5788b9f0b7e14840f8873f12a2178428a807d171e31645d18ab501f616f42ef84090e0a31443cf879305d6090a03ec0050a2a2e7c2f080f715e228742df852103e21cfc20983fb00fa2ad41ec8ba30b7a177c07a40f7800a2e7c07b81138e922e3a07bc113058603da089c005173e16fc45540f7800a008c50e8b9f26ae2e1c5d186ff0c9a0c7c5a7405b800a2e7c2df80f700b62bc2081c031171d03de0028b9f0e9200145cf85bf0bba148455a81f10e7e2e3c01883fb07b2178428a8ba30b7a03d62c08c510f261cda01ec03d000a2e7c04c8a1c807b00145cf85c317462e3c39f8c69165200f45a740e585aa2e6a070c743179103765e0874317bd02662e190930131036e2f08180819b1c84391805e817b536436e4031800a02f40188ad1173e10bc8578be4817b00140188785000a4e6c444816f035e015405e8ae9007e057ca5d40bda736065c0c48889015e073c1aa827e80ab00145684031806202f40668bed00aa05ec58a405587f6176402a40cd806202f406680db02f62c3206dc3fd0bbe0152066c0cd07fa08541eb82c90e8603640bd8aeb044249d4438887910c64bec3f9908b0692106206cc17b15e103362eb83fd042a16f43a186c920e221b49cb9391180e4ebc2a78640817b2b5456680bd019a2a5a05ec743007a2aba018c0310a1617ec39f817b017a2ca456e80dd164102f628580bc81af0f6457885bd0b02501a018c031159a03361d38ad5156a23fc3a1889901c100c65668a97156a0f5428585fb0e7e2b5455080f506ce1a9455785d902161af493a8c8110ea162c2dc8761159213ec018845b158102f6057893e8133418c03e8b37019a026403e80bd15fd02660038099004502f60038023017a03342f081810ca217242fb873f00fa085c5c783dd17aa10242208331020a2f244c086e718ee2184433907110da1f7c3e98907180e4ebc15d82bd037e06ec1be865f04110336007807d800e008c062807d01334f749ed8bd3076a10e4993407d800e008c06285c3231602642f081810ca2418c2fb83db0e7e033406c8af100fa134204cc515013103360628007004617840c086510306418c2e185f70e7e089406691fd16520e9447f40cd818a001c01185e1030219440c185c30bee1cfc30740c5800a0ba205ec193278616a410681d701f102ee2f4802f031e159c108846308d100ee002803a8133170c0c98099278502862c78126812b00140e34029800a2d1a003c095277a001c5a78095277a001c014800907da4ecc20580a115e202b63868b86805302542e193bd000e02840148c4920c61cfc50e8c95165100a683180ad014202549de800700521d0c26c8c9515b102b604a93bd000e2872050c095277a001c5d14095800a001c041813500f5020e0028b9e80e7001409a40358bb224ea003c035000e4d5c00485c30106025462490630e7e1ba4039819316c22de40c88b54812b020c00385c3006a4d5c624873f18ee1e64430408996a22f1c5b44083800e170c01a800926ae418c041808918921cfc374807303262f9c0c88bb48113020c8318035000e)) (q (ReplayFast.packedGroup 6 0x1ac96f84c11af9035e22d807681ab12cc099807681a3120c03b40c58b8a16f41f3879510c61c1411694070b4a14b203bc0c500ed033ea68800e818b003c8b285c10a16138c14586c5023204e477140ad8e92003a03bc07717810256183800e80ef2f7c03b896916dd01de004841301ba037c039c17b001d016e02d800e80c30a94a6140558a963f0201fd18b001d00ee08e800e807317d4007402d8bc2003a014c50d01ad004e2ef8060801f004c01480390e7e00ec0818125005a00fc0da8401042e003c1cf8331269a4e5c3cf87a10fae0f841c48755061201da01cc039026100b6098802d0e7e00e604a8038805b004c098800500aa01dc93a88710f2a003c01484510249003e006800f005a1cfc0398039a6620022016c073001200b401c803f07d2004c9cb879f0d1a0efc5ff816c807301cc3cb8008805b00a4092803b020606bc0da81b9007e04b409a400f801a003c1ed802d007204d2016c0730012003c1ed803b020600a409283a100261d2c2178931181e00fc3f6819b10c6015484585bd0dbe00b201cc03b020600a4092800f0742004c21786ff0bae0082014c0770026034409a8039000e033c01d81030012025439f8bc710e2015410a80c5005200ec0818fff26f20fac05640cf8012025439f803b02064c3c01f40298072002404a873f01a204d400380550b7a0f9c01d810300262f1c43888630e5e1b7c0628423084a033c8668028819f1e5410a84030572034c3518755045e344c0064039807205fc08a403980ee04c40688135002600ec081803900521894206870d007d00e601d81030026034409a8bc710ea1f2443888630f2a04c42eb840305720f949cf8055042a16f4a03908b0eaa1a8c35486a70dbe0cbc19b8335001a0fa41b5816f033208bc01c80cf05b203542898285136a0c34278830e81a301dc068810127ba042c01f40d181a20c6408a8183024d045639f8114824f056c01f8c53024d056e882801281a3004c0c180d118a600fc0ad8009012a1cfc882415b85a2004c2ef803b02064ebc1d9887510ee00a43e487a5064e0c4448386c506f2404a068c1830026003c062874b085e002436285db0e7a408c1938028815b00343518028807700ec01f817102b500ee03b803b00aa004c0b880ad001a1b140c192751f4250b4438403b81a2001401d40d1826202b40bf8013081e05c40068c6b0d4201dc0c180550bb600a420380d10e7505c639f8095001205fc08ac42d085d02b60398009022a10bc0398009022a1d2c056415b82b6004a08ac013022a01dc1f4833b02e200fc002844500a905c61d6816da73e01520b5c1fb1e51056e21e807681af056c05880d702ad00d6333803482c7080c7cc415f82be3d1c0fd8e7882bf07f41028e5082b702c42868158828f3d240fd8e7a8287299421e8a4c82732dbc0858b06826704cc249849108f23a2a099c37f092e120482041318306049e362874b085e3f9a03ec07d1dc5048e0ef8bd482431b4c799411d8b2a4a6a08dd37f06cd044e3be820103ee393207dcaff17aa10142ee810b048e1af45b640f5a58e0842076cb6715fe2f345ea870d175103660c28246817b165c91e40938c7a462a046c5c1281e4e3203dc927001900b605e871e80430ff43784009804228b404680090fd621b436c8a40801329040108a2d07b601ec1fe86bb08360c640048a2507420e944ea800d277a279c50980ed0dd100260108a2d07fa1aec18c800913ee01ec9ab89d5005a00340b1828d13ce28f42eb80930dee1ce4438886d08661b2450040938676103c88982930dd2024c8cd80cc804300244fb830300f5002603d80d90e92467418c8a410bfa00240108a0081d30fb413040e58a2a14740d440d9945a29043a1843d1425024e19d840f043e0fbc1ae91a123361bb404982ef0e4d035e09f817281871a042cf9184809f1844a13400986560c9418c86c516422e0c2ed8a130012087c2f18c5b000a10348548d9f02022abc063821501a616f469188571d6a310c3c984e70f9e14442e085ae80132e0c5098aeb02420c543cf87951a462abc99480cb049204e2002c16b00124e7c01180070186418c06b816d0236049c002804f02ed035e061939f0046002407480d702ea05c437f86bd056e15c4439815b0fae318c1c6813081af03a49cf80230186002406b873f01ca03640af40e581ae1cfc074906301864e7c0118009192a048c48c85710266318c07240e98012004a072cc950239036648c80e918c615c40a340d780120252061d39f00120fb48318f3f0e7e004c03b8029192a01ea056c6c503063f9a041c4a9009a115a034c06905523f52034cfa1028a01bc02480831f7e0a747bd80ad08de122c05b887d1f620a8c0f88f3324720dbc7b280691fc619e41a991f3001502b67d080831f7e0a747bd865d015a128424e8fcb1f6218c488d9469107e3ccc861801b24a23ad2056c29d1ef63e840a2887d05463ccca358f648107196c1518f650c6611fc344863300de196c41e912d24223ccc1038165053a1ed47bd407d89d63efa01ac37b0d962194380800110b21efc04b40118a963eea006c083001a2bc4008817b143900465a780830022003457885e3267a2e3c1ed93330e7e035c5d1401180222e745cd80350ae229aa008c08329a200d45358083001a2bc42f1807d156a170c004918b015a) (q (ReplayFast.packedGroup 6 0x151418c80730086016c00980b107b6125420e87ed001e029c28580c50391004e02d8043064e2d1405880a718c600c4093805b008602542a280a718c6003402d80730162010c24a802100262c32010c05b00862fb2009c217063202c41d587ed0fa21fac436907107b6010c01885df002600849cb93af04b606c40d9865f01b21a6435480df0fbe0ccc29140df87620aec167835b02f20d6206cc86305c21cb415e86cb0a3d02c6021809500b62f32053c0b1014d02f62768b848163016c021803101661b1444a869c814f010c02d8be100da00c2052d3a3001d02369428f98811301fc8b78078808700c404480a50de6010c225819e8087003c28580428113003c0528a050a1600c42a18089011a029c058866f02050236044800f02960232044c0a70062150c0528a0504da432c05e8345011206dc0f88079062e002c7938e4d0e523ca2058c1f1016102f601881f10cf202c603c93f7219d029e00780a5140a142c2a1803103e201cc2fd80a7082a439c03c82a306da1c3c005854902c63c0a053c00f0a1600c404481b7014e03540a28f2d1e5e13ac76640a7801e142c936886e814b0c640188089001e0254052854300e64d7c39f80de814b0f6c09382b2811301cc0448b090ae200c2044c109033e00c201bc499151d00c60028031140a003c285938d006e18a405380e301de03ac052817701aa1a5ca424037801e142c2fd80eb014a029c26a81030282032c01b873f271a172c2e0918b012a036410880f5035e04ac08791e5012a043c10881af240a0254109816f00e60c9c3c980890216053a044c08907b6089c55740899636022407640a7801e142c07580a50b82462c0398327014d0296007850b017a17040a580b1014a136c9bf8956806f003c2e0850b231601cc1938037014f255c0a980a702361a5c259804f241500de007850b0bf61cfc9c685cb0196061c1ed8073273600dc303816f152e2c5485c8226830f01cc04a8afe82ef4e6c9c7818681db2e9c5e78afd166606b45b140d9895e4e3c9f14031801e17042858327017a00c4058918b02ee513434b80d521962e02018c00f0a1617048c58073012a00ac01880af042206bc06c812b01d9036604a800f0246142c2fd873f271a172c03983270632054c080819501b21e9443b93af17a906565708adb07662c020c8c1971cc104fe0f28e64825b04fc0964183838617c40e381c4821b04340c88fad03063eea0c8c1a5032a3ea20a8d46d226104367dc8fab03223f1a002ca8f000a29e4086800912d229920a1d08b280e348c27b410d80e6050c002c00f0e922a3c0078005148e078c526935f001204340a88314821b170499a802302860fac362811909463cfc0f48ee32202043401b4143951e12640a141eb898214ba0dec0090cae29e20ddc1bd036a06ea0f3c0d71f0d05e61c9817909a507960da8e5e83bb39840c78e5e823f01dc0cc817f1dde43dc7784007800e008a050c0d71f7100f6007803d023e0c640ee86e903ca028401141e5a7ba354c5e993db078a0f049ee81d30bc650ac9558211005e45a405a80c7213606fc16181488143077408f86e9001e4d5c01e831903c61cfc0f281e7063e02843a9843310e1079e0ee81e503c61cfc0079357007a2af45d48bd5178e21c408f81f50dd107960f1873f001e4d5c0f2831f001a2d6c2628b8283cb003c0f1873f26ae0774087803d157a08545b38ba9001a2f541988bc707ce1bfc43888730eaa1f5c17e942d0715078e137800e83bb4ec400741db8382015c2a340998132003a06dc0db001d06060c0800e83b317846be41d780b20e1c8e541c5838a3eb20e8d23706ea055a0b5c16b1cb9073e20a94870911072e28390e280ab015479a41c183823eec0c78fac838f06d40bd8faa838b051c7e341c39f6e06d47ec41c1832e06d47d441bf8b2a18f499783a8829f3b6c0c78ed8823b153479840938bc204740a780928237046c04641bda036063c80f41bb832e4062033c06715fd00460088f30837311bc2234077891a01da0dac48b00ed069624380768347124c03b419f8aee01da0cdc56f00ed06662408076832f11fc03b419588f601da0c9c47900ed064623a8076831f11cc03b418388e201da0bfc49700ed05ee2488076811b142c0464031882600c201ec11f0079026608f8098821f2d7408740838c8a020a0bbc015046d05d62e191730092216a0b9c01f0345051e242807681bb03740a34171a35e14540f6406d8afa01da001c0031db201dc239848d1db64a14720400380ee000c15382a107960aa47688ed31db63b5403684791dba13342678ee11d3a09c43d486c723621b14771400380ee39042408edb02e2000c39f800f27461192001ce4100ee120476d8ee900061c540058ee51dae4b2c769882f0a8652d20b8c6450ff6115a0b6c7030c55056e2fd800e81d3141c00740a1837a2af2045c08b00ed001600285c3265203cc0748a8f22ca13f4283807702b629342ef8105082e1cfc99a80230dfe116c0e08cf1014208fa0add32901e6002209cc50100ed03a60748a74826b13e403b41338b82462a098c5c1001d0206007867d01021784867412d803601e2093c3a300190496038902d2356079a08ad0ed264a08449fb40dd840a037207dc17302b1037e5b380df01f5040e1c084b500ed037e57f81b7179903760fe8e5280d7) (ReplayFast.packedGroup 6 0x16c8729001026201cc696816f03f6017c27085af0aaa032c2888fdf070e016402187bb0d9643c40b08397041623fa02fc02d02da12ec34a805e80e738746f0864501e1016e0188e851d2a19146138d2d296a43dc00a845703b2130409540319a5a05fc7428c27003605ec748805b1d2e48e47248131098200ac8728fdf1ce600c42a1802d0b5e155c17f8e5480b705ec7488c271a5a016c7ef802b82621304015405b82f63a4400d8c271a5a04c426090e51ce600c42a1802d0b5e155c04e8e548063008c992854d1ca9006e00d805b246e00c406c814080a70f6456940318d8a00c201dc77310dd00c600d80af000a0364039805b006231c43b9815b0e26024a018c0310036020c0a3859d23ee036438a815a803703640098157006203640628131012a0354029803b02b6004c38a80fb23ee001400d815f03260372018c0d9014a00c40988094814b03640a2928501b204340ad80950e7e060a04fc0d902b502763658042812b03640098039005a0742049c541024102460cb8d1e811b39940cc8fba80d704fc0bf80771f5901a60bf819080c700b40bc825e8063038c018404fa472084a017c02908b200b4098818102c600bc39f85150c0607dc0e3809b00d100be06780ad009e00a422c80cf005e085a027c063009e033a031c1cd00e2081c07c9242809f00a422c802f03820a842a187130e2a002c02782a9054e0864053404f805a051c0148459005e07043898561007613f410387150a4a1cfc32881d3039a06bc9ba804f015202ea027cb09010a1a54153869106da017c162804f0d6643a49a691d3091e2edc0658136809f23ec960809d0d4a07fc515402f826200b401f84c102c61cfc04d8669009a013c04f802e809f013496f9085026200fc26784c1005a058c39f809b01fa013c034820d026200b40a3806303120522031c02d028e018c6f98119246501a601685e90ab2080a027c04d009d00d60568162805300b40988163015a00a404f809100d6020c01a806880d70694052851509820792034c029016a194404f80a9005a051c22b92df0262184401f81f30982026c3348623065a2c7a027c083210a1c6a01ac02d028e046404f8029012202d4054802d028e074c9ed829527ba024c1da851522d201ac84286d103fa4aaa014c0b5013e00b40a38029006a314c0e993db27ba05b40df83b522d2045c36880b1009e1c1c997863b011a037a027c03527ba00b40a380a9013e045c05a81d3037e04cc05886a50d8a4f6c1da91690da2314c0f983c50ca2191c16192ab005213f438d810f0dbe0ab4004831902020214034813b02461e04431912e806b00a409980b50ca2027c054802d028e03f409881f30136033406381c1265e11a438d804f012a0a6401a40c7818e06d404f80b5026600a407e802d026207cc04d80cd09fa19440548147010a07e499790e508d21c6c30c8611009e1bd404a833d005e188c101855723a60834065816f021e0ab418c813d0f021e0c3ca87ef04122af407b8b3683f302d401481c0809f00b409884c30cd200bc11182030a36155c027820d286a110c10741b581fa00b40a3818981320022087c02d0e364f341b2814881fb02b406740f383f20022066c02d0a2a434c0c480fc811b00b4098816305464aac07981d303fa1c3c2b340359db206d476f4029811a1a5434880cd055206b415082a7026602d404f80a9005a150c06781530e261c54087800b0cd200bc11180290a36017c10c821b05e2238c7b98f5d006a3f0210dc02d028e1ba428d863a84333d5c7b680351f21085e0e087130acd083e20882fa841716ec114852a84130f6c143420582720022101c1310446428a100c3d928ed07fe55e8dd5166d07f6103802d028e0124127806317a606aa063c02d028e0022007c0c7001d00a6014800e8043008400741838306003a0dfc1bf001d07dea64800e83eb0ea400741cb8396003a0ecc1d9001d0106020800e82eb05d40074125824a003a049c093001d030e061800e826704cc00741f38e9a003a0f6c4e3001d07962a8800e83bb255c00741d79892003a0e3c81f001d0716305800e83874cec00741bb98b6003a0d9d335001d06c69ab800e835b467400741a5a31a003a0cad17f001d061e8b2800e82f316fc00741778bc6003a0b1c5f7001d054e2f8800e829f17bc007414b8b86003a0a3d38d001d05160a28fb9031e3eaa0a2c193028e3ea20a0c1411f7205ec7dd41418326065c7e3412b801e178448a871302e104a6387886e824f003c2d583cf0b4e16842cc85510bed046e007809b0e7e22c2087d0f923b9042e794854b1f3104262a68f3c81a312c4068410381da03ba07ac55f001d014ea428013009a014a00bc017002a011c19c40f383a64d8a077ce4d03fa05aa076c085040a05aa075d0591001038e0d18193028e39fa06fc6e90375014e029815880af130402b852f29090366285800e818f04cc91b40c58026056205fc1dd00ee06647d440b1818e02fc27040a7a01e063c8084095a2ba43bc27040438cce075a018c0311d02066481a403180ee063c744402b8aaa4d42014c73f0be20a7a010ca0500420c1c5e68bed00522f84235800c8053170c6348b4517da0c1c5e680f3046a06340ce8029161a10d45bd4029a64e0ed42e182350bc60d54179812880432a1c00980290055004e021805b012a)))) (q (q (ReplayFast.packedGroup 6 0x440ae91050246003c18c801b0dd10046009802d004606140bb80f31aba1e843af87a30ec2011c008800b802605dc14c802d0002001c362811900160bd4771400b8042004c0bb82990d8a04640054021802600840bb802d000206142e58299048a1e7c43187950232008c2ce83d901ce2e0c2de88011b1a032c0b78025068a01740138bbf02fa01941474025801a0fbc30a82751bee0b9439982f88043004c0bb82990232055200dd0710fd61e7c2b481110019004600980010e7e056c27e802d0046172c0e280d7026a13d439a858f0aa606bc001400b82463b8a000c00b00020044040802d0b3e164c2ce801b246e1f642508d950a6e49ac30b81cb018601448bb82ed0559006e0088005005a05dc044810280170044002802d0cde4a14867807f0205000600880010016006c0008021002200140168079022a4fdc86790d10ca500860088005005a05dc93f818b0686040c005c02d0041000600d8011000a00b40bb800124fe062c1a1810300ea02aa000c013003600440408005005a008c0bb8001082a07a403f8343010e4c948739113219e01e41da86170fb21284959889d21be073c26e40018206004c1a28081005a05dc91b92850fb2128422f8d950016195408e918300920d943ea913d237218cc6fd883f107a43ec36382730002011402d401b800a00bc0d3918300360044016807f004900be002802f00f2004c017859307e6006c0088081250a0cb49dd402f803600440168585004b433c30c86110de9006e008802d0036161486790d10ca643b200dc011000a00b400d8113004348dc94287d90942117c38d401b802200b40438dff264900460098041005a008c00d814f00660044002857100cd006e0098041005a008c00d812902b5006e009801100820014016802302ee00840ad886f00aa1c4c8c1810b01aa12b40d0844d0036069c0d49063227a0a0401f91b88037004c010815b005a008c020886f0e260354008800523060684051817701561f54012913d02ce322407f81dd1872006a010c013008200b4011815b10de1c4c0a0401180260104016802300221674437815b0e1e1c4c83d81408023004c0208005005a008c2c9859d01da0084592801124d6129c0cf4011802600140209183002205cc07491ea8023004c0a7802d004601044a4800501da460c01981770b261674505818d033a00dc7268f2d033e129c2558f2b0022067c051802f025e0a047924041802601040168177000a008c2b88b090012017c5e44041802600b40208177005a167407a8c7126a5017e5f384d916ed006e00d843a80a704e40839458808f004c004401b817a01f2009c047002603b400d804701de004e00d8013008d006e059801a802703640098157025a0562023c0530009010e0158004805f011432d86312236334c41f8345218600bc0dc85210ae2010c0d340198032011c0ba4059843a133c368924307e207ac060404f800a006c02f404180be001201ac131006900ee9fb91ea805f03940fa4029816a00a4017923700d100a60298029005e008a014c0290a861dcc0f340298956150c3b9815b0e261eba001c0030421003e1ec8201050e2c52001c0b5000611640149236800702bc0178023000600ec057802f004621bc1068003015e003c017802302a6053c39f809b0382004404884c10b5e07ac0b4403b8e2621ba019cfc50a963ce2001c09f000600a40d984590ac5000e011800300761c72001c0b5041a0e6409881d70006070491c871e8007046405a866d01e6000a018c131007100ae01580b5026207b4018802b015e046407e923701e63b6c0cb8ede806306b4154802b815a010401580fd009d00ae03b802b015a1c641098041247202fa015c1ad01fa061c06c8007005600c420581b1042608440b281d5015a1c4402081c30bd650e4079811f00b100c601580fd030e036400380ad0e22070c109821102ca0184a2b81ab006207ba015c18701b2133c25280ad0e22078c26681190056002407980330e4a3b9203bc077093e061a03bc66f01fa52741084061815a0182034cf87032e3e2a031c0690119014e00983c300350126794810b0a9a4a143ec8048804305ac00f80db01d2008422580b300463ca4085854d250a012622f800a8043007c0c081770b9603a40e280db00923ca47cd80210ae206dc58440218e7e00840568053159a2f3424a88ba80a700845848be3158a2f140a884ed00a501260bb80230ae22c240db8f28803f04c40cf816b003607c403b802d0072018c8c1804923d6183400f93f71f32216c0c7940880ef006c011407382ee538c05b824f003e0492033c0e117cd017e0cf802280b7025c08440599c86063c722404f8e3a1c7c9a8804f01a100fe1a9800c801f006c098803f0046003c050801b040900de01b8544808700840114037806e06dc03340319aa606ea015c02b1cce06647de402b805601dc733402b806201cc02d804300be439480481311a5a006c0d19049098200ac7ef8059264a008c2a68f5280b3199c6968543005a16bc2ab8f53070e01643dd8791103a35643958f212472413202fc043006201cc69694b521ee0054a4281d909820692021c03100e640f40218f1b0cde0dbc77992c7296a43948008f4b0a8619bc0988d2d00be15547ef8059070e1eec3c8941a808700c481e866f258e3d2ca5a802d0a86) (ReplayFast.packedGroup 4 0x1c4c0128297292900960098001026200e40c0821f00c60704260804d0b5e538c0398559049d006e0008007001e060402380010036087c0168021005e021404581310072009401880190426009c0f580be8063011c0458004804b00140098019004a066c011402f803600b40048031008e00bc009804702761dfc4368005036200643de80228063011c009802d01d6032c2de800903e200c409d87810f2a218c5fb8d8d1016422ca03816f0dbe1a9403c918300e202dc026827b0c3e2e2a018c047001200be0838b66803708541fe83d9050e1fac3f6886d04b61e5443192ad003620ca007c047001e25a4557402d800213f4018400f80122af2003c1c9001e00b40238009000e2bfa016c047042a102418a810507ce1e7c8828c930a7e1e54431801b8d721ad4023908b0d96050a007cad50012011c5ea8b1507f636041a5907116961fac00d8319001d009e00080268023000409880390022018c035855725b100ae3728046803f011c009808b1cba21f400f402786ea4c94127401983a6000a00bc017003100960158bc88043049c6924011824e046a005c02b0131002601a8001802600b401180010086067c07481870003004c004817700022bfc58a800792d22baa000c013001606140168001000e008c0bb80f31aba41c43d287eb10ee)) (q (ReplayFast.packedGroup 3 0x18c05f813100ae00e2006c02b005a011c04585bd01d636b4069800d16960b4c5df8b830742014a007c047000e00b4010800f003600f40178005006200cc0128015008e004c000808b043e39740cf806d07422c9401193e5002205c45da4015808e004c018803d006a007400a806f011e01ca01ac047006200f40028319029a0b1c233807a8067011c000801301160654440803b1cc500c60008180805f00040c08013008e002401e8319005e008c018830527ca002431780470026022c00481df0d8a20cc0908e6910e2078405b804b174100c6023803d000900be0238013001200f40cf81bc804b000409881630302) (q (ReplayFast.packedGroup 2 0x1e00080470026022c0a5803902c6002c8c1801f164a005c3068217009d000e004800f17aa003c56a8001000e003c0c083d90056003454780110262000400980470052021400c8027000606c4016800900720aa40e081db099e130405c832d16ba032420e81010ec500460008019004e087c01680210426) (ReplayFast.packedGroup 1 0xc39f81310002058a001c003008e00040a58039001600b4010818100b20014003800900d64b1c05f4009808e004c00580172249)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32623 : (runProg 6 (evenMask 217) (s32623,get4 s32623 0) p32623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h62 h80 h84 h87 h92 h102 h103 h108 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s32623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7592,(R u1 Z3 1)⟩,⟨(R u44 Z580 44),(R (R Z4809 u56 56) u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1565 29),Z5964,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),Z6588,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3984,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z934,(R (R Z5038 u56 56) u120 120),Z934,Z934⟩,⟨(R u44 Z1827 44),Z6120,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2628,Z6840,Z2628,Z2628⟩⟩,⟨⟨Z300,Z4211,Z300,Z300⟩,⟨Z1154,(R Z5267 u127 127),Z1154,Z1154⟩,⟨(R u39 Z2037 39),Z6290,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z3023 u60 60),(R (R Z7192 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z481,(R (R Z4537 u56 56) u120 120),Z481,Z481⟩,⟨Z1375,(R (R Z5580 u87 87) u127 127),Z1375,Z1375⟩,⟨(R (R u44 Z2263 44) u60 60),Z6430,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3393,(R (R Z7422 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,Z7659,(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4842,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1632 u16 16),Z6000,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2516 113),Z6660,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z176,(R (R Z4035 u56 56) u120 120),Z176,Z176⟩,⟨(R u84 Z1025 84),(R (R Z5098 u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1851,Z6168,Z1851,Z1851⟩,⟨(R u113 Z2719 113),Z6931,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z4343,Z354,Z354⟩,⟨Z1215,(R (R (R Z5427 u56 56) u87 87) u120 120),Z1215,Z1215⟩,⟨Z2136,(R (R Z6316 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7278,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z505,Z4651,Z505,Z505⟩,⟨Z1419,(R Z5646 u127 127),Z1419,Z1419⟩,⟨(R u109 Z2320 109),Z6464,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,Z7770,(R u1 Z43 1)⟩,⟨(R Z746 u16 16),(R (R (R Z4900 u56 56) u120 120) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,(R (R Z6042 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4082,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1951 102),Z6202,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z6970,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z382,Z4426,Z382,Z382⟩,⟨(R u93 Z1292 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2188 u108 108),(R (R Z6348 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 Z3267 62),(R Z7332 u92 92),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z531,(R (R (R Z4719 u56 56) u120 120) u127 127),Z531,Z531⟩,⟨(R u93 Z1490 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6510 u92 92),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3521,(R (R Z7458 u16 16) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4973 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,Z6084,Z1800,Z1800⟩,⟨(R u49 Z2587 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,Z4142,Z276,Z276⟩,⟨Z1117,(R Z5224 u87 87),Z1117,Z1117⟩,⟨(R u102 Z1975 102),(R Z6250 u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u62 Z2952 62),(R (R Z7077 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u1 Z420 1),Z4476,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1350,(R Z5535 u87 87),Z1350,Z1350⟩,⟨(R Z2236 u108 108),Z6390,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3335,(R (R Z7405 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z556,Z4757,Z556,Z556⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5839 u56 56) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2409 109),Z6552,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3591,(R (R Z7482 u16 16) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3682,Z7618,(R u1 Z9 1)⟩,⟨(R (R Z612 u80 80) u92 92),(R Z4815 u87 87),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1569 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2497 49),Z6600,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z148,Z3998,Z148,Z148⟩,⟨(R Z957 u20 20),(R Z5046 u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1831,Z6134,Z1831,Z1831⟩,⟨(R (R Z2652 u20 20) u60 60),Z6848,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z317,Z4231,Z317,Z317⟩,⟨Z1161,(R (R Z5294 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u102 Z2069 102),(R (R Z6296 u16 16) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u124 Z3034 124),(R (R Z7198 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z489,(R Z4550 u127 127),Z489,Z489⟩,⟨Z1381,Z5598,Z1381,Z1381⟩,⟨(R (R u44 Z2268 44) u60 60),Z6438,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3413,(R (R Z7426 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7696 u92 92),(R u65 Z30 65)⟩,⟨(R Z693 u16 16),Z4849,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1654 u92 92),Z6014,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2521 113),Z6680,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4050,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1034 84),(R Z5108 u87 87),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1860,(R (R Z6174 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u62 Z2752 62),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z360,(R Z4370 u87 87),Z360,Z360⟩,⟨Z1241,(R (R Z5439 u56 56) u120 120),Z1241,Z1241⟩,⟨Z2156,(R (R Z6326 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u62 Z3176 62),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z509,(R Z4670 u127 127),Z509,Z509⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5659 u56 56) u120 120),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2324 109),Z6476,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3488,(R (R Z7444 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,Z7803,(R u65 Z63 65)⟩,⟨Z767,(R Z4923 u87 87),Z767,Z767⟩,⟨(R Z1737 u38 38),Z6050,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2553 113),Z6759,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z4095,Z244,Z244⟩,⟨Z1095,(R (R Z5174 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u102 Z1957 102),Z6216,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2839 u87 87) u103 103) u127 127),Z7030,(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z2839 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z389,Z4442,Z389,Z389⟩,⟨Z1311,(R Z5502 u127 127),Z1311,Z1311⟩,⟨(R u44 Z2197 44),Z6356,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3309 124),(R Z7345 u92 92),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z539,(R Z4737 u87 87),Z539,Z539⟩,⟨(R u93 Z1495 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6520 u92 92),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3540,(R (R Z7463 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z900,Z4981,Z900,Z900⟩,⟨(R Z1814 u103 103),Z6094,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u102 Z283 102),Z4162,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1133,(R Z5230 u87 87),Z1133,Z1133⟩,⟨(R u39 Z1983 39),Z6258,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2970 u60 60),(R (R Z7081 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4512 u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1355 u92 92),(R (R Z5541 u87 87) u127 127),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2240 u108 108),Z6400,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3351,(R (R Z7409 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z561,(R Z4767 u127 127),Z561,Z561⟩,⟨(R u93 Z1527 93),(R (R Z5853 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u44 Z2441 44),Z6560,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3613,(R (R Z7486 u16 16) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R Z7634 u92 92),(R u1 Z16 1)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z4821 u87 87),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5980,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u113 Z2506 113),Z6616,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4010,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z970 84),(R Z5059 u87 87),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u44 Z1835 44),Z6148,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6858,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z331,(R Z4251 u127 127),Z331,Z331⟩,⟨Z1171,(R (R Z5303 u56 56) u120 120),Z1171,Z1171⟩,⟨Z2083,(R (R Z6304 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u124 Z3080 124),Z7202,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z497,Z4564,Z497,Z497⟩,⟨(R Z1407 u92 92),(R Z5607 u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6446,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3427,(R (R Z7431 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R Z7711 u92 92),Z35⟩,⟨Z714,Z4862,Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6024,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z6696,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z185,Z4064,Z185,Z185⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z5114 u87 87) u127 127),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R Z1868 u108 108),Z6184,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6940 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z369,(R Z4384 u87 87),Z369,Z369⟩,⟨(R u29 Z1255 29),Z5457,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2179,(R (R Z6334 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7301 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z513,(R Z4690 u127 127),Z513,Z513⟩,⟨(R u29 Z1477 29),(R Z5671 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6488,Z2329,Z2329⟩,⟨Z3495,(R (R Z7449 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z773 u80 80),Z4959,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1753,(R Z6058 u92 92),Z1753,Z1753⟩,⟨(R u113 Z2557 113),Z6770,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z259,(R (R Z4107 u56 56) u120 120),Z259,Z259⟩,⟨Z1105,(R (R Z5183 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u102 Z1966 102),Z6228,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2921 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4453 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1321,(R Z5521 u87 87),Z1321,Z1321⟩,⟨Z2209,Z6364,Z2209,Z2209⟩,⟨Z3319,Z7376,Z3319,Z3319⟩⟩,⟨⟨Z544,Z4744,Z544,Z544⟩,⟨(R u93 Z1499 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),(R Z6528 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3564,(R (R Z7467 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z906 u20 20),Z4996,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1819,Z6102,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6809,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z287,(R Z4187 u127 127),Z287,Z287⟩,⟨Z1142,(R (R Z5243 u56 56) u120 120),Z1142,Z1142⟩,⟨(R u39 Z1993 39),Z6270,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z2987 124),Z7131,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z460,Z4525,Z460,Z460⟩,⟨Z1360,(R (R Z5550 u87 87) u127 127),Z1360,Z1360⟩,⟨(R u44 Z2246 44),Z6410,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3359,(R (R Z7413 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z565,Z4773,Z565,Z565⟩,⟨(R u93 Z1532 93),Z5874,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2475,Z6568,Z2475,Z2475⟩,⟨Z3618,Z7511,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3730,Z7643,(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4831,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1628,Z5992,Z1628,Z1628⟩,⟨(R u113 Z2512 113),Z6628,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z172,Z4026,Z172,Z172⟩,⟨(R u84 Z1018 84),(R Z5072 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1845,Z6158,Z1845,Z1845⟩,⟨(R u49 Z2682 49),Z6877,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4322,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1201,(R Z5419 u87 87),Z1201,Z1201⟩,⟨(R u109 Z2116 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7240 u92 92),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z501,(R (R Z4576 u56 56) u120 120),Z501,Z501⟩,⟨(R Z1411 u92 92),(R Z5616 u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),Z6456,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3456,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,Z7742,(R u1 Z39 1)⟩,⟨(R Z721 u80 80),(R (R Z4885 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6034,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z6708,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z4076,Z194,Z194⟩,⟨(R u29 Z1044 29),(R (R Z5134 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6192 u92 92),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u39 Z2804 39),(R (R Z6944 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4407 u56 56) u87 87) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1278,(R (R Z5469 u56 56) u120 120),Z1278,Z1278⟩,⟨(R Z2184 u108 108),(R (R Z6341 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3234 u61 61),(R (R Z7306 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z522,(R (R Z4695 u56 56) u120 120),Z522,Z522⟩,⟨(R u93 Z1486 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6498 u92 92),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3501,(R (R Z7453 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3857,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4967 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4120 u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1111,Z5209,Z1111,Z1111⟩,⟨(R u102 Z1971 102),Z6240,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u113 Z2934 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4467 u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1328,(R Z5527 u87 87),Z1328,Z1328⟩,⟨Z2231,Z6382,Z2231,Z2231⟩,⟨Z3325,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z548,Z4751,Z548,Z548⟩,⟨(R u29 Z1503 29),(R Z5773 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),Z6538,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3581,(R (R Z7478 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z922 84),(R (R Z5008 u56 56) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u44 Z1823 44),(R (R Z6112 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2615 113),(R Z6830 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4199 u87 87),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1146,(R Z5257 u127 127),Z1146,Z1146⟩,⟨(R u39 Z2002 39),Z6280,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z3011,(R (R Z7188 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z473,Z4531,Z473,Z473⟩,⟨Z1368,(R (R Z5571 u87 87) u127 127),Z1368,Z1368⟩,⟨(R u44 Z2253 44),Z6418,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3375,(R (R Z7418 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z573,(R Z4783 u127 127),Z573,Z573⟩,⟨(R u29 Z1555 29),Z5956,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2485 u80 80),Z6580,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3633,(R Z7567 u92 92),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7596,(R u1 Z5 1)⟩,⟨(R u44 Z581 44),(R Z4812 u127 127),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1566 29),Z5968,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),Z6592,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z139,Z3990,Z139,Z139⟩,⟨Z936,(R Z5041 u127 127),Z936,Z936⟩,⟨Z1828,Z6122,Z1828,Z1828⟩,⟨(R (R Z2649 u56 56) u60 60),Z6842,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z308,Z4215,Z308,Z308⟩,⟨Z1155,Z5270,Z1155,Z1155⟩,⟨(R u39 Z2039 39),Z6292,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3028 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z483,(R (R Z4538 u56 56) u120 120),Z483,Z483⟩,⟨Z1376,(R (R (R (R Z5583 u56 56) u87 87) u120 120) u127 127),Z1376,Z1376⟩,⟨(R (R u44 Z2265 44) u60 60),Z6432,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3395,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,Z7684,(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4844,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1641,Z6008,Z1641,Z1641⟩,⟨(R u113 Z2517 113),Z6664,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4036 u56 56) u120 120),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1027 84),(R Z5101 u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1854,Z6170,Z1854,Z1854⟩,⟨Z2731,(R (R Z6932 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z356,Z4350,Z356,Z356⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5430 u87 87) u127 127),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u44 Z2150 44),(R (R Z6318 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7291,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z506,(R (R Z4658 u56 56) u120 120),Z506,Z506⟩,⟨Z1425,(R (R (R Z5649 u56 56) u120 120) u127 127),Z1425,Z1425⟩,⟨(R u109 Z2321 109),Z6470,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3464,(R (R (R Z7441 u16 16) u80 80) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7775,(R u1 Z44 1)⟩,⟨(R Z747 u16 16),Z4906,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1733 u38 38),(R (R Z6044 u16 16) u80 80),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2550 113),Z6738,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4083,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R Z5156 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1953 102),Z6204,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z6979,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z383,Z4428,Z383,Z383⟩,⟨Z1304,(R Z5493 u127 127),Z1304,Z1304⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨(R u62 Z3268 62),Z7341,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨Z535,(R (R (R Z4720 u56 56) u120 120) u127 127),Z535,Z535⟩,⟨(R u93 Z1491 93),(R Z5716 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R Z6512 u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3528,(R (R Z7459 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4974 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1811,Z6086,Z1811,Z1811⟩,⟨(R u49 Z2588 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4146,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1119,(R Z5225 u87 87),Z1119,Z1119⟩,⟨(R u102 Z1976 102),(R Z6252 u92 92),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u62 Z2953 62),(R (R Z7078 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z429,(R (R Z4498 u56 56) u120 120),Z429,Z429⟩,⟨Z1352,(R Z5536 u87 87),Z1352,Z1352⟩,⟨(R Z2237 u108 108),Z6392,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3337,(R (R Z7406 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z557,Z4758,Z557,Z557⟩,⟨(R u29 Z1508 29),(R Z5842 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),Z6554,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3594,(R (R Z7483 u16 16) u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3684,Z7626,(R u1 Z10 1)⟩,⟨(R (R Z613 u80 80) u108 108),(R Z4816 u87 87),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),Z5974,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2499 49),Z6606,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z159,Z3999,Z159,Z159⟩,⟨(R Z958 u20 20),(R (R Z5047 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1832 44),Z6136,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6850,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4238 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1167,(R Z5297 u127 127),Z1167,Z1167⟩,⟨(R u102 Z2071 102),(R (R Z6298 u16 16) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 Z3035 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z491,(R Z4551 u127 127),Z491,Z491⟩,⟨Z1382,Z5601,Z1382,Z1382⟩,⟨(R u45 Z2299 45),Z6440,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3417,(R (R Z7428 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R Z7697 u92 92),(R u65 Z31 65)⟩,⟨(R Z694 u16 16),Z4852,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6016,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨Z2522,Z6688,Z2522,Z2522⟩⟩,⟨⟨Z182,Z4054,Z182,Z182⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z5109 u87 87),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1863,(R (R Z6176 u16 16) u80 80),Z1863,Z1863⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z6936 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z363,(R Z4374 u87 87),Z363,Z363⟩,⟨(R u84 Z1244 84),Z5447,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2161,(R (R Z6328 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u62 (R Z3179 u61 61) 62),(R (R Z7297 u16 16) u80 80),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z510,(R Z4671 u127 127),Z510,Z510⟩,⟨(R u29 Z1468 29),(R Z5662 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6478,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3489,(R (R Z7445 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7816,(R u65 Z64 65)⟩,⟨Z768,Z4930,Z768,Z768⟩,⟨(R u102 Z1749 102),Z6052,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2554 113),Z6763,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z4098,Z247,Z247⟩,⟨Z1096,(R Z5177 u127 127),Z1096,Z1096⟩,⟨(R u102 Z1961 102),Z6218,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u49 Z2895 49),Z7035,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z391,Z4443,Z391,Z391⟩,⟨Z1315,(R (R (R Z5505 u56 56) u120 120) u127 127),Z1315,Z1315⟩,⟨(R u44 Z2198 44),(R Z6358 u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),Z7357,(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z541,Z4738,Z541,Z541⟩,⟨(R u93 Z1496 93),(R Z5737 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,(R Z6522 u92 92),Z2382,Z2382⟩,⟨Z3542,(R (R Z7464 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z901,(R (R Z4987 u56 56) u120 120),Z901,Z901⟩,⟨Z1815,Z6096,Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z284,(R (R Z4174 u56 56) u120 120),Z284,Z284⟩,⟨Z1134,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1134,Z1134⟩,⟨(R u39 Z1984 39),Z6260,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2975 124),Z7091,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4514,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1356 u92 92),(R Z5545 u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2241,Z6402,Z2241,Z2241⟩,⟨Z3352,(R (R Z7410 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z562,Z4769,Z562,Z562⟩,⟨(R u93 Z1528 93),(R Z5856 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u44 Z2452 44),Z6562,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3614,(R (R Z7487 u16 16) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R Z7639 u92 92),(R u1 Z18 1)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z4822 u56 56) u87 87) u120 120),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1606,Z5984,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6620,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4011,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z971 84),Z5061,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u44 Z1836 44),Z6150,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u124 Z2668 124),Z6862,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4314 u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1172,(R Z5306 u127 127),Z1172,Z1172⟩,⟨(R u45 Z2084 45),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3083 124),Z7224,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z498,Z4566,Z498,Z498⟩,⟨(R Z1408 u92 92),Z5610,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),Z6448,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3451,(R (R Z7432 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R Z7722 u92 92),(R u1 Z36 1)⟩,⟨(R Z718 u80 80),(R (R Z4864 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6026,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6700,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4068 u87 87),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1040 84) u92 92),Z5122,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R Z1869 u108 108),Z6186,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,(R (R Z6941 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z372,(R Z4398 u87 87),Z372,Z372⟩,⟨(R u29 Z1261 29),Z5458,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2180,(R (R Z6336 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7303 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z517,(R Z4691 u127 127),Z517,Z517⟩,⟨(R (R u29 Z1483 29) u61 61),Z5687,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2330 45),Z6490,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3496,(R (R Z7450 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3850,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z774 u80 80),Z4961,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u102 Z1755 102),Z6062,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2558 113),Z6771,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,(R (R Z4108 u56 56) u120 120),Z261,Z261⟩,⟨Z1106,(R Z5186 u127 127),Z1106,Z1106⟩,⟨(R u102 Z1967 102),(R (R Z6234 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2927 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4454 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1322,(R Z5522 u87 87),Z1322,Z1322⟩,⟨Z2215,Z6366,Z2215,Z2215⟩,⟨Z3320,Z7383,Z3320,Z3320⟩⟩,⟨⟨Z545,Z4746,Z545,Z545⟩,⟨Z1500,(R Z5746 u127 127),Z1500,Z1500⟩,⟨(R u45 Z2386 45),(R Z6530 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3566,(R (R Z7474 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z907 u20 20),Z4997,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u44 Z1820 44),Z6106,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2612 113),Z6813,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4188 u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1143,Z5248,Z1143,Z1143⟩,⟨(R u39 Z1996 39),Z6272,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2988 124),Z7132,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z465,Z4526,Z465,Z465⟩,⟨Z1362,(R Z5566 u87 87),Z1362,Z1362⟩,⟨(R u44 Z2247 44),Z6412,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3366,(R (R Z7414 u16 16) u80 80),Z3366,Z3366⟩⟩,⟨⟨Z567,Z4774,Z567,Z567⟩,⟨(R u93 Z1534 93),(R (R Z5894 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u108 108),Z6570,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3619,(R Z7521 u92 92),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7646,(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4833,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1629 u16 16),Z5994,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2513 113),Z6654,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4027,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1019 84),Z5092,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1847,Z6162,Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6882,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4330,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨Z1203,(R Z5420 u87 87),Z1203,Z1203⟩,⟨(R u109 Z2121 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7252,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z502,(R Z4586 u127 127),Z502,Z502⟩,⟨Z1412,(R (R Z5634 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z6458,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3458,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,Z7747,(R u1 Z40 1)⟩,⟨Z722,(R Z4888 u127 127),Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6036,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4078,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1050 29),Z5142,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6194,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2805,(R (R Z6945 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4408 u56 56) u87 87) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1281 93),(R Z5472 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2185 u108 108),(R (R Z6342 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3235 u61 61),Z7320,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z524,(R (R Z4696 u56 56) u120 120),Z524,Z524⟩,⟨(R u93 Z1487 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),(R Z6500 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3503,(R (R Z7455 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4968 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u39 Z1770 39),Z6078,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4130,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1113,Z5211,Z1113,Z1113⟩,⟨(R u102 Z1972 102),Z6242,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2939 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z406,Z4470,Z406,Z406⟩,⟨Z1329,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1329,Z1329⟩,⟨Z2232,Z6384,Z2232,Z2232⟩,⟨Z3327,(R (R Z7401 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z550,(R Z4754 u87 87),Z550,Z550⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5775 u56 56) u120 120),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6546,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3582,(R (R Z7479 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3974,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z923 84),(R Z5011 u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1824,Z6114,Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z6831 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4202,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1147,Z5258,Z1147,Z1147⟩,⟨(R u39 Z2003 39),Z6284,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z3012,(R (R Z7189 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z475,Z4532,Z475,Z475⟩,⟨Z1369,(R (R (R Z5573 u56 56) u87 87) u120 120),Z1369,Z1369⟩,⟨(R u44 Z2255 44),Z6420,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3378,(R (R Z7419 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u44 Z574 44),(R Z4799 u87 87),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1556 29),Z5958,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6582,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3635,Z7576,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,Z7604,(R u1 Z7 1)⟩,⟨(R u44 Z585 44),(R Z4813 u87 87),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1567 29),(R (R Z5969 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),Z6594,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z141,(R Z3994 u87 87),Z141,Z141⟩,⟨Z953,Z5042,Z953,Z953⟩,⟨(R u44 Z1829 44),(R Z6126 u92 92),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6843,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z309 39),Z4227,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1158,Z5271,Z1158,Z1158⟩,⟨Z2048,(R (R Z6293 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u124 Z3029 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z486,(R (R Z4539 u56 56) u120 120),Z486,Z486⟩,⟨Z1377,Z5588,Z1377,Z1377⟩,⟨(R (R u44 Z2266 44) u60 60),Z6434,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3397,(R (R Z7424 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,Z7686,(R u65 Z28 65)⟩,⟨Z671,(R (R Z4845 u56 56) u120 120),Z671,Z671⟩,⟨Z1647,Z6010,Z1647,Z1647⟩,⟨(R u113 Z2518 113),Z6666,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z178,(R Z4046 u127 127),Z178,Z178⟩,⟨(R u84 Z1028 84),(R Z5103 u87 87),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1856,Z6172,Z1856,Z1856⟩,⟨Z2734,(R (R Z6933 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z357,(R (R Z4354 u56 56) u120 120),Z357,Z357⟩,⟨(R u84 Z1238 84),Z5436,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u44 Z2151 44),(R (R Z6320 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u62 Z3169 62),(R (R Z7293 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z507,(R (R Z4659 u56 56) u120 120),Z507,Z507⟩,⟨(R (R Z1437 u20 20) u60 60),Z5656,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),Z6472,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,Z7792,(R u1 Z45 1)⟩,⟨(R Z748 u16 16),Z4911,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1735 u38 38),Z6046,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2551 113),Z6739,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4084,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),Z5172,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1954 102),Z6210,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),Z6981,(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z385,Z4430,Z385,Z385⟩,⟨Z1307,(R (R Z5495 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u44 Z2191 44),Z6352,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3274,Z7342,Z3274,Z3274⟩⟩,⟨⟨Z536,Z4733,Z536,Z536⟩,⟨(R u93 Z1492 93),Z5732,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6516 u92 92),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3531,(R (R Z7460 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4975 u56 56) u87 87) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1812 u103 103),Z6088,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z281,Z4148,Z281,Z281⟩,⟨Z1122,(R Z5228 u87 87),Z1122,Z1122⟩,⟨(R u39 Z1978 39),Z6254,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u62 Z2964 62),(R (R Z7079 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4500 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R Z5537 u87 87),Z1353,Z1353⟩,⟨(R Z2238 u108 108),Z6396,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,(R (R Z7407 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z559,Z4761,Z559,Z559⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5843 u56 56) u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2421 109),Z6556,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3595,(R (R Z7484 u16 16) u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,Z7631,(R u1 Z11 1)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z4819 u87 87),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1582 93),Z5976,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2502 49),Z6610,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z162 u20 20),Z4002,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z959 u20 20),(R Z5050 u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u44 Z1833 44),Z6138,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6855,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z321,(R (R Z4239 u56 56) u120 120),Z321,Z321⟩,⟨Z1169,(R (R Z5299 u56 56) u120 120),Z1169,Z1169⟩,⟨Z2074,(R (R Z6300 u16 16) u80 80),Z2074,Z2074⟩,⟨(R Z3051 u127 127),(R (R Z7200 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z492,(R Z4552 u127 127),Z492,Z492⟩,⟨Z1383,Z5602,Z1383,Z1383⟩,⟨(R u45 Z2305 45),Z6442,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3422,(R (R Z7429 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R Z7704 u92 92),(R u65 Z32 65)⟩,⟨(R Z695 u16 16),(R (R Z4855 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6018,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2523 49),Z6692,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4055,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z5110 u87 87),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z1865 u108 108),Z6180,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u102 Z2770 102),(R (R Z6937 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z365,(R Z4378 u87 87),Z365,Z365⟩,⟨(R (R Z1251 u87 87) u120 120),Z5449,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2170,(R (R Z6330 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7298 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z511,(R (R Z4679 u56 56) u120 120),Z511,Z511⟩,⟨(R u29 Z1471 29),Z5666,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),Z6482,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3491,(R (R Z7447 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z7834,(R u65 Z65 65)⟩,⟨(R Z771 u80 80),(R (R Z4933 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u102 Z1750 102),Z6054,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2555 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z249,Z4102,Z249,Z249⟩,⟨Z1099,(R (R Z5179 u56 56) u120 120),Z1099,Z1099⟩,⟨(R u102 Z1962 102),Z6220,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u49 Z2902 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z392,Z4450,Z392,Z392⟩,⟨Z1316,(R Z5516 u87 87),Z1316,Z1316⟩,⟨(R u44 Z2199 44),(R Z6360 u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3317,Z7361,Z3317,Z3317⟩⟩,⟨⟨Z542,Z4739,Z542,Z542⟩,⟨(R u93 Z1497 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R Z6524 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3547,(R (R Z7465 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z904 u20 20),Z4992,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1817 u103 103),Z6098,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z285,(R (R Z4175 u56 56) u120 120),Z285,Z285⟩,⟨Z1137,(R (R Z5234 u87 87) u127 127),Z1137,Z1137⟩,⟨(R u39 Z1987 39),Z6262,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2976 124),Z7114,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z455,Z4515,Z455,Z455⟩,⟨(R Z1357 u92 92),(R Z5546 u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2243 44),(R Z6406 u92 92),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3355,(R (R Z7411 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z563,(R Z4770 u87 87),Z563,Z563⟩,⟨(R u93 Z1529 93),(R (R (R Z5859 u56 56) u120 120) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2459 u16 16),Z6564,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3615,Z7500,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R Z7641 u92 92),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4825 u87 87) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1624,(R Z5988 u92 92),Z1624,Z1624⟩,⟨(R u113 Z2510 113),Z6624,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4012,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z988 u87 87),Z5063,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1837,Z6154,Z1837,Z1837⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6869,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4316 u87 87),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1173,(R (R (R Z5309 u56 56) u120 120) u127 127),Z1173,Z1173⟩,⟨(R u109 Z2110 109),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3089 124),Z7225,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z499,Z4568,Z499,Z499⟩,⟨(R Z1409 u92 92),Z5611,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6450 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,(R (R Z7433 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,Z7733,(R u1 Z37 1)⟩,⟨(R Z719 u80 80),(R Z4867 u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6028,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6704,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 Z187 84),Z4070,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z5123 u56 56) u120 120),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R Z1870 u108 108),Z6188,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u39 Z2801 39),(R (R Z6942 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z374 u16 16),(R (R (R Z4405 u56 56) u87 87) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u29 Z1266 29),Z5459,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2182,(R (R Z6338 u16 16) u80 80),Z2182,Z2182⟩,⟨Z3216,(R (R Z7304 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨Z518,(R Z4692 u127 127),Z518,Z518⟩,⟨(R u93 Z1484 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6494 u92 92),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3498,(R (R Z7451 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z776,(R (R Z4962 u56 56) u120 120),Z776,Z776⟩,⟨(R u102 Z1756 102),Z6066,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2575,Z6774,Z2575,Z2575⟩⟩,⟨⟨Z264,(R Z4118 u127 127),Z264,Z264⟩,⟨Z1107,(R (R (R Z5189 u56 56) u120 120) u127 127),Z1107,Z1107⟩,⟨(R u102 Z1969 102),(R (R Z6236 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2928 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z402,(R (R Z4455 u56 56) u120 120),Z402,Z402⟩,⟨Z1323,(R Z5525 u87 87),Z1323,Z1323⟩,⟨Z2229,Z6368,Z2229,Z2229⟩,⟨Z3323,(R (R Z7398 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z546,(R (R Z4747 u56 56) u120 120),Z546,Z546⟩,⟨(R u29 Z1501 29),(R (R (R Z5749 u56 56) u120 120) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6534,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3572,(R (R Z7475 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z920 84),(R (R Z4998 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1821,Z6108,Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z6817,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4194,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1144,Z5251,Z1144,Z1144⟩,⟨(R u39 Z1999 39),Z6276,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2997 u126 126),Z7136,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z471,Z4527,Z471,Z471⟩,⟨Z1363,(R Z5567 u87 87),Z1363,Z1363⟩,⟨(R u44 Z2249 44),Z6414,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3372,(R (R Z7415 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z568,Z4777,Z568,Z568⟩,⟨Z1553,Z5938,Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u108 108),Z6572,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3620,Z7530,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,Z7651,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4834 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1630 u16 16),Z5996,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2514 113),Z6656,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z174,Z4032,Z174,Z174⟩,⟨(R u84 Z1021 84),Z5095,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1848,Z6164,Z1848,Z1848⟩,⟨(R u113 Z2713 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4331,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1204,(R Z5424 u87 87),Z1204,Z1204⟩,⟨(R u109 Z2122 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7264,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z503,(R Z4587 u127 127),Z503,Z503⟩,⟨Z1414,(R (R Z5639 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6460,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3460,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,Z7754,(R u1 Z41 1)⟩,⟨Z724,(R (R Z4890 u56 56) u120 120),Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6038,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6729,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z218,Z4079,Z218,Z218⟩,⟨(R u29 Z1051 29),(R (R Z5144 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6198,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u39 Z2807 39),Z6956,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4419 u87 87) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1286 93),Z5488,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u108 108),(R (R Z6344 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3237 u61 61),Z7322,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z528,(R Z4706 u127 127),Z528,Z528⟩,⟨(R u93 Z1488 93),(R Z5701 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6502 u92 92),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3505,(R (R Z7456 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4969 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,Z6080,Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4136 u87 87),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1114,(R (R Z5218 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u102 Z1973 102),Z6244,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2942,(R (R Z7074 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),Z4474,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,(R (R Z5531 u87 87) u127 127),Z1341,Z1341⟩,⟨Z2233,Z6386,Z2233,Z2233⟩,⟨Z3328,(R (R Z7402 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z551,Z4755,Z551,Z551⟩,⟨(R u29 Z1505 29),(R Z5778 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6548,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3585,(R (R Z7480 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3976,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z924 84),(R (R Z5017 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1825,Z6116,Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R Z6838 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4203,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1149,Z5262,Z1149,Z1149⟩,⟨Z2030,Z6286,Z2030,Z2030⟩,⟨Z3016,(R (R Z7190 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z476,Z4534,Z476,Z476⟩,⟨Z1370,(R (R Z5576 u87 87) u127 127),Z1370,Z1370⟩,⟨(R u44 Z2257 44),Z6426,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3382,(R (R Z7420 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u44 Z575 44),Z4801,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1557 29),Z5960,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6584,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3639,Z7577,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,Z7611,(R u1 Z8 1)⟩,⟨Z593,(R Z4814 u87 87),Z593,Z593⟩,⟨(R u29 Z1568 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),Z6596,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z146,(R Z3996 u87 87),Z146,Z146⟩,⟨Z954,(R (R Z5043 u56 56) u120 120),Z954,Z954⟩,⟨Z1830,Z6130,Z1830,Z1830⟩,⟨(R (R Z2651 u20 20) u56 56),Z6847,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u39 Z310 39),Z4230,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1160,(R (R Z5273 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u102 Z2067 102),(R (R Z6294 u16 16) u80 80),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z3033 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z488,(R (R Z4540 u56 56) u120 120),Z488,Z488⟩,⟨Z1380,(R (R Z5594 u56 56) u120 120),Z1380,Z1380⟩,⟨(R (R u44 Z2267 44) u60 60),Z6436,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3408,(R (R Z7425 u16 16) u80 80),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,Z7687,(R u65 Z29 65)⟩,⟨(R Z692 u16 16),(R Z4848 u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6012,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2519 113),Z6668,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z180,(R Z4047 u127 127),Z180,Z180⟩,⟨(R u84 Z1031 84),(R Z5105 u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1857,(R (R Z6173 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u62 Z2743 62),(R (R Z6934 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z359,(R (R Z4356 u56 56) u120 120),Z359,Z359⟩,⟨(R u84 Z1239 84),Z5438,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u44 Z2152 44),(R (R Z6325 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u62 Z3175 62),(R (R Z7294 u16 16) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z508,(R (R Z4660 u56 56) u120 120),Z508,Z508⟩,⟨(R (R Z1438 u20 20) u60 60),Z5657,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),Z6474,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,(R (R (R Z7443 u16 16) u80 80) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,Z7795,(R u65 Z62 65)⟩,⟨Z750,(R (R Z4917 u56 56) u120 120),Z750,Z750⟩,⟨Z1736,Z6048,Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4094,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1091 u87 87),Z5173,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1956 102),Z6212,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),Z7008,(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z386,Z4431,Z386,Z386⟩,⟨Z1310,(R (R Z5499 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u44 Z2194 44),Z6354,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u62 Z3280 62),(R Z7344 u92 92),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z537,Z4734,Z537,Z537⟩,⟨(R u93 Z1493 93),Z5733,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),(R Z6518 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3536,(R (R Z7462 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,(R (R Z4978 u87 87) u127 127),Z883,Z883⟩,⟨(R Z1813 u103 103),Z6092,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4152,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1132,(R Z5229 u87 87),Z1132,Z1132⟩,⟨(R u39 Z1980 39),Z6256,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u62 Z2965 62),(R (R Z7080 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4511 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1354 u92 92),(R (R (R Z5538 u56 56) u87 87) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2239 u108 108),Z6398,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3341,(R (R Z7408 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z560,(R (R Z4764 u56 56) u120 120),Z560,Z560⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z5849 u56 56) u120 120) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2435,Z6558,Z2435,Z2435⟩,⟨Z3596,(R (R Z7485 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R Z7633 u92 92),(R u1 Z12 1)⟩,⟨(R (R Z615 u92 92) u108 108),(R Z4820 u87 87),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1591 93),Z5978,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z6614,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z163,Z4008,Z163,Z163⟩,⟨(R Z960 u20 20),(R (R (R Z5053 u56 56) u120 120) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1834,Z6146,Z1834,Z1834⟩,⟨(R u124 Z2662 124),Z6857,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z328,(R Z4250 u127 127),Z328,Z328⟩,⟨Z1170,(R Z5302 u127 127),Z1170,Z1170⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6302 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3079 124),(R (R Z7201 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z496,Z4563,Z496,Z496⟩,⟨Z1406,(R (R Z5604 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u45 Z2306 45),Z6444,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3424,(R (R Z7430 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7710 u92 92),(R u65 Z34 65)⟩,⟨Z696,Z4861,Z696,Z696⟩,⟨(R (R Z1658 u80 80) u92 92),Z6020,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2524 49),Z6694,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4062,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1038 84),(R (R (R Z5111 u56 56) u87 87) u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1866 u108 108),Z6182,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u102 Z2779 102),(R (R Z6938 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z366,(R Z4382 u87 87),Z366,Z366⟩,⟨Z1254,(R (R Z5450 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2171,(R (R Z6332 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7299 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z512,(R (R Z4680 u56 56) u120 120),Z512,Z512⟩,⟨(R u29 Z1474 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),Z6486,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3493,(R (R Z7448 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3843,Z7838,(R u65 Z66 65)⟩,⟨(R Z772 u80 80),(R Z4936 u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u102 Z1751 102),Z6056,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2556 113),Z6766,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z255,(R (R Z4106 u56 56) u120 120),Z255,Z255⟩,⟨Z1102,(R Z5182 u127 127),Z1102,Z1102⟩,⟨(R u102 Z1963 102),Z6224,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2908 49),Z7067,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z398,Z4452,Z398,Z398⟩,⟨Z1317,(R (R (R Z5517 u56 56) u87 87) u120 120),Z1317,Z1317⟩,⟨Z2205,Z6362,Z2205,Z2205⟩,⟨Z3318,Z7369,Z3318,Z3318⟩⟩,⟨⟨Z543,Z4741,Z543,Z543⟩,⟨(R u93 Z1498 93),(R Z5742 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6526 u92 92),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3555,(R (R Z7466 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z905 u20 20),Z4995,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1818,Z6100,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6805,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4176 u56 56) u120 120),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1140,Z5242,Z1140,Z1140⟩,⟨(R u39 Z1989 39),Z6264,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2986 124),Z7128,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z459,Z4516,Z459,Z459⟩,⟨(R Z1359 u92 92),(R (R (R Z5547 u56 56) u87 87) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2244 44),(R Z6408 u92 92),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3357,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z564,Z4772,Z564,Z564⟩,⟨(R u93 Z1531 93),(R (R (R Z5865 u56 56) u120 120) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,Z6566,Z2469,Z2469⟩,⟨Z3617,Z7509,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R Z7642 u92 92),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4827,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1627 u16 16),Z5990,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),Z6626,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4023,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1016 84),(R (R Z5069 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u44 Z1838 44),Z6156,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6875,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4318,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1174,(R Z5418 u87 87),Z1174,Z1174⟩,⟨(R u109 Z2115 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7237,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z500,(R (R Z4575 u56 56) u120 120),Z500,Z500⟩,⟨(R Z1410 u92 92),(R (R Z5613 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),Z6454,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3455,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,Z7740,(R u1 Z38 1)⟩,⟨(R Z720 u80 80),Z4884,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6030,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6706,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z189,Z4074,Z189,Z189⟩,⟨Z1042,Z5131,Z1042,Z1042⟩,⟨Z1871,(R Z6190 u92 92),Z1871,Z1871⟩,⟨Z2802,(R (R Z6943 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4406 u56 56) u87 87) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1267 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2183 u108 108),(R (R Z6340 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3233 u61 61),(R (R Z7305 u16 16) u80 80),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z519,(R (R Z4694 u56 56) u120 120),Z519,Z519⟩,⟨(R u93 Z1485 93),(R Z5692 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R Z6496 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3500,(R (R Z7452 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4965 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1762,Z6068,Z1762,Z1762⟩,⟨(R u49 Z2576 49),Z6778,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z268,(R Z4119 u127 127),Z268,Z268⟩,⟨Z1108,(R Z5208 u87 87),Z1108,Z1108⟩,⟨(R u102 Z1970 102),Z6238,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2933 113),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4466 u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1327,(R Z5526 u87 87),Z1327,Z1327⟩,⟨Z2230,Z6378,Z2230,Z2230⟩,⟨Z3324,(R (R Z7399 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z547,(R Z4750 u127 127),Z547,Z547⟩,⟨(R u29 Z1502 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2394 45),Z6536,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3575,(R (R Z7477 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z921 84),Z5005,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1822,(R (R Z6110 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z6828,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z290,(R Z4198 u87 87),Z290,Z290⟩,⟨Z1145,(R (R Z5254 u56 56) u120 120),Z1145,Z1145⟩,⟨(R u39 Z2001 39),Z6278,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2999,(R (R Z7173 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z472,Z4528,Z472,Z472⟩,⟨Z1365,(R (R (R Z5568 u56 56) u87 87) u120 120),Z1365,Z1365⟩,⟨(R u44 Z2251 44),Z6416,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3373,(R (R Z7417 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4780 u56 56) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1554 29),Z5954,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6578,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3632,Z7538,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,Z7654,(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4837 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1631 u16 16),Z5998,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2515 113),Z6658,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4034 u56 56) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1022 84),Z5096,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1850,Z6166,Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z4332,Z353,Z353⟩,⟨Z1209,(R Z5426 u87 87),Z1209,Z1209⟩,⟨Z2133,(R (R Z6314 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z7271,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z504,(R Z4588 u127 127),Z504,Z504⟩,⟨Z1416,(R (R Z5643 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u109 Z2319 109),Z6462,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3462,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,Z7767,(R u1 Z42 1)⟩,⟨(R Z745 u16 16),(R (R Z4894 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6040,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6730,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4080,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1065,(R Z5147 u127 127),Z1065,Z1065⟩,⟨(R u109 Z1917 109),Z6200,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6958,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z380,Z4422,Z380,Z380⟩,⟨(R u93 Z1287 93),Z5489,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,(R (R Z6346 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3264,Z7323,Z3264,Z3264⟩⟩,⟨⟨Z529,(R (R (R Z4718 u56 56) u120 120) u127 127),Z529,Z529⟩,⟨(R u93 Z1489 93),(R (R (R Z5704 u56 56) u120 120) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),(R Z6504 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3506,(R (R Z7457 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4972 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,Z6082,Z1799,Z1799⟩,⟨(R u49 Z2586 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z275,Z4138,Z275,Z275⟩,⟨Z1116,(R Z5221 u127 127),Z1116,Z1116⟩,⟨(R u102 Z1974 102),Z6246,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2946,(R (R Z7076 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z414 1),Z4475,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R Z5532 u87 87),Z1343,Z1343⟩,⟨Z2235,Z6388,Z2235,Z2235⟩,⟨Z3333,(R (R Z7403 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z555,Z4756,Z555,Z555⟩,⟨(R u29 Z1506 29),(R (R (R Z5785 u56 56) u120 120) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2398 45),Z6550,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3589,(R (R Z7481 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3983,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z927,(R Z5020 u127 127),Z927,Z927⟩,⟨(R u44 Z1826 44),Z6118,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2626,Z6839,Z2626,Z2626⟩⟩,⟨⟨Z294,Z4210,Z294,Z294⟩,⟨Z1153,(R (R Z5264 u56 56) u120 120),Z1153,Z1153⟩,⟨(R u39 Z2035 39),Z6288,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3018,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z478,Z4535,Z478,Z478⟩,⟨Z1374,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1374,Z1374⟩,⟨(R u44 Z2260 44),Z6428,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3392,(R (R Z7421 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z579,Z4803,Z579,Z579⟩,⟨(R u29 Z1564 29),Z5962,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6586,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3641,(R Z7587 u92 92),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32623 ok32623)
