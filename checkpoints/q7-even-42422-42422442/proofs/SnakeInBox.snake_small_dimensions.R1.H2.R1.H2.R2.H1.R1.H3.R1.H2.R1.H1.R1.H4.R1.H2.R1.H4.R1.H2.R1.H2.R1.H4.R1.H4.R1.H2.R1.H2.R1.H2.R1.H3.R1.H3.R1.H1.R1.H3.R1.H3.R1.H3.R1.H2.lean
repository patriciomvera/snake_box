import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s40608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440943) (lf 129756331606096) (lf 57349)) (node (lf 846763051944411276) (lf 963870386754863158) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926223028284) (lf 6715425586424339398702) (lf 175926223028284) (lf 175926223028284)) (node (lf 1153045214564942032) (lf 8559964864919107715080) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1677860873) (lf 3473761) (lf 1098975077242667046) (lf 1677860873)) (node (lf 11611234443) (lf 7379472327789397770256) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485861384) (lf 1130493675550572552) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 9076734907762302648328) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745239183) (lf 864780748316999696) (lf 972885277557686328) (lf 11745239183)) (node (lf 1080969475564880044) (lf 6715425574329711493144) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1843409) (lf 13154607172) (lf 1843409) (lf 1843409)) (node (lf 141303419347153) (lf 6125057704176870785044) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 47832447000599) (lf 1008913529384468508) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 8855401011470265925660) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401673) (lf 127553751547960) (lf 5973401673) (lf 5973401673)) (node (lf 208914994790460) (lf 1153029266813255702) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1597575) (lf 3440955) (lf 135255903092846) (lf 1597575)) (node (lf 1351843) (lf 1080971125838446656) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 8265042160611307880494) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 6125057697579801018376) (lf 1892515) (lf 1892515))) (node (node (lf 900803498022609030) (lf 3244397) (lf 1153035864956862502) (lf 900803498022609030)) (node (lf 103915728511141) (lf 7084369458605781860368) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668971721) (lf 1130537656016338952) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 8559955859918876213260) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250851336) (lf 774708756306296856) (lf 140753863868472) (lf 1225023080250851336)) (node (lf 1482805) (lf 8265042148516679974936) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 16846274670) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662515) (lf 1098975076034707476) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532423) (lf 109961766568003) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 1080959578684653614) (lf 1564861) (lf 1564861)) (node (lf 15101272265) (lf 1130537660042870852) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 11140530214) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 972867685371543588) (lf 9463472261)) (node (lf 1368103) (lf 711652313672122384) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 8855401024664405458996) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 891809492369981448) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887652990688889487364) (lf 3449251) (lf 135251742343224) (lf 9887652990688889487364)) (node (lf 61026049777679) (lf 6346382606463792283672) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906611397) (lf 138000521658388) (lf 15906611397) (lf 15906611397)) (node (lf 7584211051) (lf 9076842996352382992396) (lf 7584211051) (lf 7584211051))) (node (node (lf 936845489248239752) (lf 963853888912908312) (lf 8560226107782356140102) (lf 936845489248239752)) (node (lf 1098981675319574676) (lf 6715389547731715719196) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1531287650483863572) (lf 1071946881670430756) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 7986798679) (lf 8560226080294565445652) (lf 7986798679) (lf 7986798679))) (node (node (lf 31337759285257) (lf 900827139401121836) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575901) (lf 963880282023968840) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 1130531064315183192) (lf 1728667) (lf 1728667)) (node (lf 3293455) (lf 15839133804) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 1153040262869221412) (lf 2617368583)) (node (lf 7046750245) (lf 7379400270195359711248) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453641) (lf 8855401031261475225664) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 7305793433487435923464) (lf 7047274535) (lf 7047274535))) (node (node (lf 11611119757) (lf 3539327) (lf 1044953872617767000) (lf 11611119757)) (node (lf 8781505959783715651750) (lf 1080950782188978200) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122059750949006) (lf 1130533258909286422) (lf 122059750949006) (lf 122059750949006)) (node (lf 1657386792662171752) (lf 140747018272782) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3557007381) (lf 878300893853155356) (lf 9076843033735778336848) (lf 3557007381)) (node (lf 93696104730989123407855654) (lf 7896017197248293535772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1130537658029604902) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248985305) (lf 17181098006) (lf 17248985305) (lf 17248985305))) (node (node (lf 972861642219094152) (lf 900818886352986164) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592303) (lf 8855247897879028072492) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018385) (lf 81372987424776) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 114362363281476) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548871) (lf 3326259) (lf 129756868477016) (lf 548871)) (node (lf 8117414155484147122316) (lf 1080963977066709046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728433) (lf 8264952088618760306734) (lf 141300197728433) (lf 141300197728433)) (node (lf 827459) (lf 91268592222216) (lf 827459) (lf 827459))) (node (node (lf 79791760533807327459983364) (lf 3162467) (lf 891803990382542886) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 6641611572038928285712) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 85221278416904) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 9002983960264349253640) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911367) (lf 900827137522073616) (lf 1098987168514752568) (lf 96217938911367)) (node (lf 1080969475564863632) (lf 8264952076524132401176) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16174948553) (lf 16845946950) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314353) (lf 7969732111551181389844) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 100615582834835) (lf 1080971123422527516) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543157) (lf 819749700785061932) (lf 4362543157) (lf 4362543157)) (node (lf 48934106505241) (lf 138004682096696) (lf 48934106505241) (lf 48934106505241)) (node (lf 210014640652350) (lf 11006312484) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1335443) (lf 3350935) (lf 17181884534) (lf 1335443)) (node (lf 1351717) (lf 1080973869248479267) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 7084369478396991160372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990851) (lf 8781388844198808289288) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3211631) (lf 1153049059096592422) (lf 2885787659)) (node (lf 130304007577741) (lf 8855256889685120040976) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769540) (lf 10403020812) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194605) (lf 11812306956) (lf 7584194605) (lf 7584194605))) (node (node (lf 114908697059469) (lf 810737553325326360) (lf 8560181070686570725444) (lf 114908697059469)) (node (lf 64324987297813) (lf 8855446045267516456984) (lf 64324987297813) (lf 64324987297813)) (node (lf 679955) (lf 16846340214) (lf 679955) (lf 679955)) (node (lf 2007157) (lf 936830091722686484) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 123155906297891) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056381) (lf 963869286907691060) (lf 2056381) (lf 2056381)) (node (lf 1008925627905540248) (lf 972886377069330459) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3482023) (lf 127554489745446) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 7305793448880598712356) (lf 10000375941)) (node (lf 30239724199943) (lf 6715299469142098378768) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503909063) (lf 8265006136212335362102) (lf 15503909063) (lf 15503909063)) (node (lf 15638241477) (lf 1098975075229401096) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 3391869) (lf 972885283463430212) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 7379400274593406222360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 129757137731780) (lf 1130522263658627092) (lf 129757137731780) (lf 129757137731780)) (node (lf 13503521126143666995246) (lf 11812323342) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10134659219) (lf 1008913529116033048) (lf 8560262136579375169606) (lf 10134659219)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 138000521805862) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880279) (lf 9076897043945958047764) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428896601853558792) (lf 1080958479508570156) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499765) (lf 1080981568917209174) (lf 499765) (lf 499765)) (node (lf 1810589) (lf 1130533264412213352) (lf 1810589) (lf 1810589)) (node (lf 3522833) (lf 2097328) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 1153051257985663012) (lf 9597689991)) (node (lf 3825508361) (lf 774706006990356496) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852101) (lf 8855446071655795523656) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 8707745983091911983112) (lf 7986798663) (lf 7986798663))) (node (node (lf 25839664226311) (lf 684626312694005776) (lf 1071984266475061352) (lf 25839664226311)) (node (lf 8781505959233624260750) (lf 7084324427007554584600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 11006148635) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 7674521155976508391444) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321931657349) (lf 864780749122306076) (lf 1153051261475323992) (lf 86321931657349)) (node (lf 93696104730988573316399126) (lf 7379517370382741323804) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164759) (lf 16845766712) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753999134952) (lf 9076536757075279380502) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 221203) (lf 963877534721294388) (lf 221203) (lf 221203)) (node (lf 516143) (lf 8264961094718503436332) (lf 516143) (lf 516143)) (node (lf 193520556818512) (lf 7231790284410349322248) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227943) (lf 134153572876356) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 17181638744) (lf 1106053)) (node (lf 999903581552459926) (lf 963875884313002048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151792) (lf 7896026214343152943150) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892581) (lf 108860778528776) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432581) (lf 3309923) (lf 1098969576328593446) (lf 84122371432581)) (node (lf 11068316684945203691532) (lf 7895990169053459496976) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502125705) (lf 936833943771676680) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241481) (lf 9076842994153359736840) (lf 15638241481) (lf 15638241481))) (node (node (lf 6420178585566483398790) (lf 1008885487811190800) (lf 1071975465952673848) (lf 6420178585566483398790)) (node (lf 92487031301390908245950482) (lf 7896026202248525037592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16174948497) (lf 14496235547) (lf 16174948497) (lf 16174948497)) (node (lf 8892402629997261095088) (lf 7231871355800711905300) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118208171548823) (lf 107214061944878) (lf 118208171548823) (lf 118208171548823)) (node (lf 516157) (lf 1008900885134966828) (lf 516157) (lf 516157)) (node (lf 53332287234073) (lf 891820483057057819) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248952545) (lf 118758262374436) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 872488965) (lf 3473729) (lf 8560036937906308562980) (lf 872488965)) (node (lf 125906229502117) (lf 1008923970718318659) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543813) (lf 7379562419573154644020) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 747672308692598792) (lf 1876069) (lf 1876069))) (node (node (lf 765696608578928779) (lf 3457393) (lf 1153055656166457382) (lf 765696608578928779)) (node (lf 8707709976289488486564) (lf 8855301925681393827856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443769480) (lf 9529679886) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057873069) (lf 135249326424076) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 97316510998665) (lf 864780748853870616) (lf 1153035866970128452) (lf 97316510998665)) (node (lf 93091568025196665124454420) (lf 819742004069449756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1089988771729391762) (lf 747687708499165220) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852564533) (lf 1107966880112902164) (lf 7852564533) (lf 7852564533))) (node (node (lf 7896026205551422750854) (lf 131951999451171) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 900819991636017206) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 1130537660177088582) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 135251071254566) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3539273) (lf 9076680879959936892964) (lf 13221666949)) (node (lf 127005875364007) (lf 8264825971336519286800) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 8855337975369133785142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 891787497708126216) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 3506557) (lf 1044943977013116998) (lf 95117487743109)) (node (lf 97318524477583) (lf 774706007527227416) (lf 97318524477583) (lf 97318524477583)) (node (lf 129757137633420) (lf 1130537656821645332) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040943791) (lf 17181032462) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 86871888125980) (lf 9076843028238220197958) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 7084333436405832597532) (lf 34638441930791) (lf 34638441930791)) (node (lf 103366625961301253300994070) (lf 1130512369261789222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 10066788374) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330573028832560971784) (lf 1008901984982138926) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559221) (lf 7084333445201925619756) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 1130537662727225452) (lf 778327) (lf 778327)) (node (lf 3326231) (lf 14496235576) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 1153055656032239652) (lf 10134610055)) (node (lf 1333096278577676296) (lf 864777999537930256) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 48933166948361) (lf 1130480481410842632) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 8560181037701221892104) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 89620802043920) (lf 140753327489132) (lf 87420906365067)) (node (lf 106114751783057) (lf 8855211858086892765208) (lf 106114751783057) (lf 106114751783057)) (node (lf 62128917192721) (lf 11141341222) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 9932570644) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6641530511650192507012) (lf 900805692213452828) (lf 1153052362329145452) (lf 6641530511650192507012)) (node (lf 855784546461073558) (lf 7379562406379015110684) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061571270) (lf 138003206242392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753864818904) (lf 891809493309505558) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1269899) (lf 1080962877555081268) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 8265006130714777223212) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490641) (lf 8559955857719852957704) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 118760544075846) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 17181769832) (lf 1597573)) (node (lf 303139) (lf 1008911880586788928) (lf 303139) (lf 303139)) (node (lf 565315) (lf 7896071250339426730030) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131))) (node (node (lf 684626317392527492) (lf 3228009) (lf 1153029267886997542) (lf 684626317392527492)) (node (lf 11068532865973856010252) (lf 7084360451406527102992) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455598217) (lf 1044920334828765192) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 1153055654153191432) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361898505) (lf 702645109250031640) (lf 140753058463800) (lf 44531361898505)) (node (lf 12282388627) (lf 7896071238244798824472) (lf 12282388627) (lf 12282388627)) (node (lf 16175079633) (lf 15570526312) (lf 16175079633) (lf 16175079633)) (node (lf 7986913395) (lf 9076545763175022510100) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 107214598815798) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 864786796570476590) (lf 516139) (lf 516139)) (node (lf 123709622509721) (lf 1130522266879852612) (lf 123709622509721) (lf 123709622509721)) (node (lf 141303352131776) (lf 134151425392676) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 891809494249029668) (lf 2483134469)) (node (lf 1026919682631049378) (lf 1080987063388209187) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027664485213765386246) (lf 7896107282434980642868) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047258149) (lf 9002758780282980319240) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957888523) (lf 3252619) (lf 118759067680824) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 8265105194513416765456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906513093) (lf 10403086356) (lf 15906513093) (lf 15906513093)) (node (lf 16175177901) (lf 9076545758776975998988) (lf 16175177901) (lf 16175177901))) (node (node (lf 936828446616682632) (lf 900809545872900120) (lf 9003083072441500418116) (lf 936828446616682632)) (node (lf 103915996881045) (lf 1008893188419354652) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852302357) (lf 137999715598372) (lf 7852302357) (lf 7852302357)) (node (lf 134706416615604) (lf 9076680871163843870740) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 48929945346069) (lf 810742501865848876) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056363) (lf 900825489194156096) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 1044949473161969744) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 13288996934) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 9002902910864219226148) (lf 1006706695)) (node (lf 1035927981061849222) (lf 6420169578360718196752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 7896107289032050409536) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 1062924286098341896) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11611021453) (lf 3408255) (lf 1044949474571255888) (lf 11611021453)) (node (lf 96218744414351) (lf 864778000074801176) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730767) (lf 1130494776001740822) (lf 16040730767) (lf 16040730767)) (node (lf 62129856946281) (lf 7969732108252646506510) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944596496389) (lf 783712101566103580) (lf 8560262142076933308496) (lf 15944596496389)) (node (lf 30239992635415) (lf 8855220867485170778140) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415315) (lf 1130531060959739942) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249001705) (lf 118757322850326) (lf 17249001705) (lf 17249001705))) (node (node (lf 119307280490633) (lf 878301994975412276) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 8855220876281263800364) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 5460866824533992112136) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 16375513144) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 936845490657034278) (lf 13355901063)) (node (lf 3154485291) (lf 1080950781652107280) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 9127026696) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1153030365385375752) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387271) (lf 878296495001272336) (lf 1108019660563857524) (lf 96216999387271)) (node (lf 132504104607917) (lf 7379481339386699038744) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513271053890756624) (lf 458779) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507191877809) (lf 129752305074196) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810733704834072708) (lf 963856087936163868) (lf 1153056760509939822) (lf 810733704834072708)) (node (lf 1107989974220062870) (lf 7896107269240841109532) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061472918) (lf 138001863180344) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25502318700) (lf 1107982275423682582) (lf 25502318700) (lf 25502318700))) (node (node (lf 1279055281468424212) (lf 878307492667850806) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1581121) (lf 8855337969871575646252) (lf 1581121) (lf 1581121)) (node (lf 141302345441489) (lf 82472499068936) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457325) (lf 135253218738246) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 135253889826896) (lf 155653)) (node (lf 990878240020267148) (lf 1008906383028650038) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 175926223028280) (lf 7084360467899201519662) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564909264) (lf 9002686722688942260232) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 40133852274697) (lf 3490145) (lf 1107982276497424422) (lf 40133852274697)) (node (lf 15772000427) (lf 7895981161854204739600) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 747682759421771784) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 1153035862943596552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 864770297789153296) (lf 1044942872669356088) (lf 96217938911371)) (node (lf 1080961229026328720) (lf 7084360455804573614104) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1974481) (lf 16845930564) (lf 1974481) (lf 1974481)) (node (lf 141303419347121) (lf 738671706507608084) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 84023517546404981246148614) (lf 1080949679992365084) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543159) (lf 8855446047466539712540) (lf 4362543159) (lf 4362543159)) (node (lf 5973401625) (lf 138004279394360) (lf 5973401625) (lf 5973401625)) (node (lf 7986864223) (lf 1153051257046138902) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 1204363) (lf 3473723) (lf 17181818990) (lf 1204363)) (node (lf 1368227) (lf 963880277192015939) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 738665109437841416) (lf 1990891) (lf 1990891))) (node (node (lf 900803498022609028) (lf 3309933) (lf 9002983976757023670310) (lf 900803498022609028)) (node (lf 97318390243469) (lf 7379517363785671557136) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013001) (lf 1130538755527983112) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584194667) (lf 6051207673089068548108) (lf 7584194667) (lf 7584194667))) (node (node (lf 1225023080250834952) (lf 774702703288090648) (lf 140753998102584) (lf 1225023080250834952)) (node (lf 31339638464533) (lf 8855337958876459368472) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178546321) (lf 16375513115) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577880275) (lf 1107982275289464852) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 109964250300488) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 819754098831573044) (lf 1548467) (lf 1548467)) (node (lf 123709622395033) (lf 1130538759554515012) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326211) (lf 108862791794726) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 1044925280483213348) (lf 10000343173)) (node (lf 3691372583) (lf 6346364587667236257808) (lf 3691372583) (lf 3691372583)) (node (lf 15503794375) (lf 8855446060660679245876) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 936845488643768328) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720907) (lf 3187075) (lf 17181311032) (lf 86321394720907)) (node (lf 11142112669538808283150) (lf 6420169582758764707864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14832672909) (lf 85222083723284) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 9076897039547911536652) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 963877532842246168) (lf 8707800060372300988486) (lf 1543675923)) (node (lf 1098977826827436180) (lf 7084324429206577840156) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761367) (lf 1130534359360454692) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 1153040261795479572) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945329673) (lf 963864889196724268) (lf 48929945329673) (lf 48929945329673)) (node (lf 532541) (lf 1008916278297755720) (lf 532541) (lf 532541)) (node (lf 1126021967398977690) (lf 1130533263338471512) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3408145) (lf 15973351534) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764852231) (lf 3539285) (lf 8781695104366632828964) (lf 4764852231)) (node (lf 3825524745) (lf 7895909104260166680592) (lf 3825524745) (lf 3825524745)) (node (lf 57730333745223) (lf 8855446067257749012544) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 7674728314962298044424) (lf 7986864231) (lf 7986864231))) (node (node (lf 6346382602072256233604) (lf 131954482479139) (lf 1108004267401068632) (lf 6346382602072256233604)) (node (lf 8781442908838841073806) (lf 6420241640352802766872) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130855843971214) (lf 1130534358420930582) (lf 130855843971214) (lf 130855843971214)) (node (lf 1657386792662171728) (lf 1153029266276384782) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 86321931657363) (lf 819744752848519196) (lf 1153055658985029712) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 8264952078723155656732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1130538757541249062) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443580633) (lf 7231862349700968775702) (lf 16443580633) (lf 16443580633))) (node (node (lf 118757524684936) (lf 900827139937992756) (lf 118757524684936) (lf 118757524684936)) (node (lf 532543) (lf 7084369473998944649260) (lf 532543) (lf 532543)) (node (lf 1585320401457315920) (lf 6124985639985762959368) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178789) (lf 118760409858116) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 130856380121176) (lf 155659)) (node (lf 105014031999119) (lf 900825489529700416) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624304816) (lf 8855247898978539700270) (lf 106115624304816) (lf 106115624304816)) (node (lf 827427) (lf 11812274184) (lf 827427) (lf 827427))) (node (node (lf 84122371432583) (lf 3195235) (lf 972868784883171366) (lf 84122371432583)) (node (lf 59926403964965) (lf 6715398548333900709904) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013063) (lf 137997836550152) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175145191) (lf 9076770936559321677832) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671480967) (lf 963859940119330832) (lf 140750776483896) (lf 10671480967)) (node (lf 1466419) (lf 8855247886883911794712) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 13959299099) (lf 14027399313) (lf 14027399313)) (node (lf 132506789224625) (lf 9002749779680795328532) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118207768879251) (lf 94568940027948) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542169) (lf 864785697058848812) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288969) (lf 138005084799032) (lf 6510288969) (lf 6510288969)) (node (lf 210014640521278) (lf 107763145932836) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1597587) (lf 3375425) (lf 747687701855387684) (lf 1597587)) (node (lf 3557138469) (lf 1080973872671359048) (lf 3557138469) (lf 3557138469)) (node (lf 15369576645) (lf 7379517383576880857140) (lf 15369576645) (lf 15369576645)) (node (lf 1990819) (lf 9002749773083725561864) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3285391) (lf 1153051258119880742) (lf 9597722763)) (node (lf 130304812884133) (lf 7379562399781945344016) (lf 130304812884133) (lf 130304812884133)) (node (lf 7969930299079227113608) (lf 16845471756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693613) (lf 9395699724) (lf 7315693613) (lf 7315693613))) (node (node (lf 97316511015049) (lf 810731500307120152) (lf 1153030369411907652) (lf 97316511015049)) (node (lf 93089501971846011145191444) (lf 774706007795662876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 2097179) (lf 16309215443) (lf 16309215443)) (node (lf 958579) (lf 972858889278521364) (lf 958579) (lf 958579))) (node (node (lf 7896026205551489900690) (lf 123156242350176) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564851) (lf 1008905283181477940) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 1130522267014070342) (lf 778323) (lf 778323)) (node (lf 3514795) (lf 129753513033766) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 7969876235535350530084) (lf 11074117765)) (node (lf 56628540203047) (lf 7084234350616960499728) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430036103) (lf 8855301946572114755638) (lf 14430036103) (lf 14430036103)) (node (lf 15638241445) (lf 1107982274484158472) (lf 15638241445) (lf 15638241445))) (node (node (lf 10537246859) (lf 3416479) (lf 1044942877501489220) (lf 10537246859)) (node (lf 11142328850567594819598) (lf 7895909108658213191704) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120960239304844) (lf 1130531059751780372) (lf 120960239304844) (lf 120960239304844)) (node (lf 16175194347) (lf 9529917454) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 1080953530968047640) (lf 8707836089169320017990) (lf 14161191059)) (node (lf 31339772796967) (lf 8855211860285916020764) (lf 31339772796967) (lf 31339772796967)) (node (lf 65427317907479) (lf 91269867438118) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577880247) (lf 90170020102166) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573011789929414664) (lf 878307492130979886) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094009373) (lf 1080987066475348064) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 1130534363923857512) (lf 1826911) (lf 1826911)) (node (lf 3391763) (lf 13153894456) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 9003083054849314373668) (lf 10134560903)) (node (lf 7046897701) (lf 783713206245113872) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874309) (lf 8855446079352376918102) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 1153029265873731592) (lf 7986798631) (lf 7986798631))) (node (node (lf 1215980696489771014) (lf 734172510832263184) (lf 1108013063494090856) (lf 1215980696489771014)) (node (lf 106114751783085) (lf 7379472332187444281368) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 11007123492) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363565) (lf 90169885884436) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516339658901) (lf 864776894858919964) (lf 1153052360986968152) (lf 99516339658901)) (node (lf 100617327796375) (lf 7896026204447548293148) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 138001864065092) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753999134936) (lf 792724803948953622) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1286299) (lf 1008905283517022260) (lf 1286299) (lf 1286299)) (node (lf 12953575607) (lf 8855256905078282829868) (lf 12953575607) (lf 12953575607)) (node (lf 193520556769360) (lf 7305577260705321746440) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326247) (lf 135253084520516) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 129757942218856) (lf 1138821)) (node (lf 999903581552459918) (lf 963875879145463872) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922736) (lf 8264961095818015064110) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925349) (lf 114358336749576) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499205) (lf 3342691) (lf 140748628885542) (lf 110510650499205)) (node (lf 11068532865973856059428) (lf 8264925050528321617936) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147913) (lf 1130517864806744072) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 1153049057083326472) (lf 16175145161) (lf 16175145161))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 1098997064119550008) (lf 1187857)) (node (lf 12282405043) (lf 8264961083723387158552) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 14496784472) (lf 15101206729) (lf 15101206729)) (node (lf 9445818464107209818288) (lf 7305658332095684329492) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 100615582834823) (lf 98966986539060) (lf 100615582834823) (lf 100615582834823)) (node (lf 499755) (lf 1080958479173025836) (lf 499755) (lf 499755)) (node (lf 12691792317210438467608) (lf 1130512371275055172) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248952513) (lf 127554355527716) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 9002758795676143108132) (lf 1409359877)) (node (lf 125905692565637) (lf 1008923977362178134) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026930679425286276) (lf 7896071253637961613364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 7969741112153366380552) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3482023) (lf 107763951239224) (lf 1155085)) (node (lf 8707655931444491223180) (lf 7896107262643771342864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443753096) (lf 1130522263255973902) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726061) (lf 17181016076) (lf 15906726061) (lf 15906726061))) (node (node (lf 114908697043081) (lf 864774695835664408) (lf 8560262135479863541828) (lf 114908697043081)) (node (lf 93091568025198314593222676) (lf 864778000343236636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7852466245) (lf 138000521789476) (lf 7852466245) (lf 7852466245)) (node (lf 958517) (lf 140747420925972) (lf 958517) (lf 958517))) (node (node (lf 1253401) (lf 131952335372400) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 963870386419318838) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 140750776483867) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 17181229094) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3293515) (lf 1153029267752779812) (lf 13221798021)) (node (lf 819750800901554310) (lf 8855121781696298680336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 8265105215404137693238) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 936823494652919816) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731940485) (lf 3539325) (lf 1107994371796418630) (lf 9731940485)) (node (lf 131403519221927) (lf 783713206781984792) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730823) (lf 140754333892628) (lf 16040730823) (lf 16040730823)) (node (lf 16040911023) (lf 792723703900438542) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 107212988186652) (lf 1153051260267364422) (lf 1220629)) (node (lf 31339772698647) (lf 7379481341585722294300) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 1130517866820010022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1112522164304265398) (lf 107762206408726) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84122774184073) (lf 1008913530592428078) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 7379481350381815316524) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 140754334613612) (lf 15101321431) (lf 15101321431)) (node (lf 3408153) (lf 15570108472) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 96768163774502) (lf 11208351879)) (node (lf 1333122668064718856) (lf 900806796556959760) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 57729259970569) (lf 1130481580922486792) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 8707754990291166740488) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387275) (lf 86871082819600) (lf 1099009162774216814) (lf 96216999387275)) (node (lf 132504104607919) (lf 6641611576436974796824) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271053890756680) (lf 16845684774) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192074417) (lf 107762072190996) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 702645114753925252) (lf 900827138327379996) (lf 1153055660864077932) (lf 702645114753925252)) (node (lf 1107989974220161190) (lf 7896071240443822080028) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8191327264458147414166) (lf 138004279984232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 972874286602321942) (lf 2056435) (lf 2056435))) (node (node (lf 1286173) (lf 1080971125033140276) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 8855301941074556616748) (lf 12819292319) (lf 12819292319)) (node (lf 123709890961617) (lf 9002677715489687502856) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326251) (lf 127556637229126) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 135255768875116) (lf 1138823)) (node (lf 319523) (lf 1008911876090257472) (lf 319523) (lf 319523)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 134149546344456) (lf 1925351) (lf 1925351))) (node (node (lf 7379382255801213173892) (lf 3309929) (lf 9002902911963730853926) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 7379508356586416799760) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906181) (lf 1130531058946473992) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 78074720927756) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 89620802109464) (lf 140753326932024) (lf 44531361882121)) (node (lf 16308953267) (lf 8265006119719660945432) (lf 16308953267) (lf 16308953267)) (node (lf 15101206673) (lf 16846225512) (lf 15101206673) (lf 15101206673)) (node (lf 7852679219) (lf 96766955814932) (lf 7852679219) (lf 7852679219))) (node (node (lf 118208171532435) (lf 105564056305728) (lf 118208171532435) (lf 118208171532435)) (node (lf 516123) (lf 900815593589506094) (lf 516123) (lf 516123)) (node (lf 14564384969) (lf 1130531062973005892) (lf 14564384969) (lf 14564384969)) (node (lf 3187075) (lf 135250937036836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 972874287541846052) (lf 4630618117)) (node (lf 1026915284114751620) (lf 1080987066810892384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736542807803314182) (lf 8265042163909842763828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852630117) (lf 1153012773199069192) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740152582149) (lf 3277175) (lf 127555160834104) (lf 24740152582149)) (node (lf 1433647) (lf 8855401004873196158992) (lf 1433647) (lf 1433647)) (node (lf 14027366541) (lf 16845537300) (lf 14027366541) (lf 14027366541)) (node (lf 15906676909) (lf 1153012773467504652) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638247921714299016) (lf 900803493190197272) (lf 1153052359644790852) (lf 7674638247921714299016)) (node (lf 134702322458773) (lf 1080950782457413660) (lf 134702322458773) (lf 134702322458773)) (node (lf 1531287650886631492) (lf 1130511269615927332) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 2023543) (lf 7674737328758622568468) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 810742495423397932) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 963875883977457728) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 1130531063778312272) (lf 2056415) (lf 2056415)) (node (lf 3293453) (lf 13960085584) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543577607) (lf 3260753) (lf 8781623046772594769956) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 6641530507245635469328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1071931485487300616) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3441023) (lf 1062963873080770640) (lf 95118293049477)) (node (lf 131403384971431) (lf 900806797093830680) (lf 131403384971431) (lf 131403384971431)) (node (lf 14966907023) (lf 138000521674774) (lf 14966907023) (lf 14966907023)) (node (lf 62129856946257) (lf 8560027918612425900046) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139004497941) (lf 878297595318222876) (lf 8707836094666878156880) (lf 29139004497941)) (node (lf 65424633258023) (lf 6715425576528734748700) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 1130533259983028262) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249001689) (lf 127553416003606) (lf 17249001689) (lf 17249001689))) (node (node (lf 84122707067016) (lf 864790095440904244) (lf 84122707067016) (lf 84122707067016)) (node (lf 12684992669) (lf 7084360466799689891884) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 76974940848136) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 16509747256) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 972874287676063782) (lf 13356032135)) (node (lf 7181033515) (lf 6420241635954756255760) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745161) (lf 10402988040) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 7969930263337716285448) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956871) (lf 783715955024183312) (lf 140753864360052) (lf 9731956871)) (node (lf 132503030833297) (lf 7895990173451506008088) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716473473078722576) (lf 1269816) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419347177) (lf 134150351650836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 810733705035423876) (lf 963877533110681628) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076653868811560468630) (lf 8265042150715703230492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 138001997414456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994790460) (lf 891795194289520662) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1279055281468424204) (lf 900819985864507427) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1441187619047702584) (lf 8265105209906579554348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9445746397716005191888) (lf 792716006916276232) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3506477) (lf 17181491270) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 548869) (lf 3162419) (lf 17181573200) (lf 548869)) (node (lf 990895282651873428) (lf 1008906378532118582) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 175926223011896) (lf 7379508373079091216430) (lf 175926223011896) (lf 175926223011896)) (node (lf 1153045214430691536) (lf 1153003977105915912) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 4899086345) (lf 3514795) (lf 140749300875302) (lf 4899086345)) (node (lf 11745452171) (lf 8264916043329066860560) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125765) (lf 1130494775062216712) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 8560262102494514708488) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 878307490117713936) (lf 1098986069003108408) (lf 10671480971)) (node (lf 8855301943827497320592) (lf 7379508360984463310872) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1712273) (lf 13288128539) (lf 1712273) (lf 1712273)) (node (lf 132507057660081) (lf 7231862348601457147924) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256777044238822162438) (lf 1080953531236483100) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35737953558553) (lf 783720903766032428) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348809) (lf 138004547862584) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986864191) (lf 91270471270436) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 1335435) (lf 3506491) (lf 135256305746036) (lf 1335435)) (node (lf 1400995) (lf 963880284506996808) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 8855401021365870575662) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 7969732104954111623176) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3342701) (lf 1153040263003439142) (lf 1138699)) (node (lf 130304007577765) (lf 7896026197850478526480) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 140754333794312) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742765) (lf 90169349013516) (lf 7315742765) (lf 7315742765))) (node (node (lf 79724190736521) (lf 783715955561054232) (lf 7674737355146901635140) (lf 79724190736521)) (node (lf 64325255864357) (lf 8265105198911463276568) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 16846323828) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 882786895388934164) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145159) (lf 117658348077091) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 864790095105359924) (lf 1548459) (lf 1548459)) (node (lf 15101272217) (lf 140754334285892) (lf 15101272217) (lf 15101272217)) (node (lf 3416479) (lf 114360350015526) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 1098968476816965668) (lf 11074084997)) (node (lf 3691307015) (lf 6420151563962208682000) (lf 3691307015) (lf 3691307015)) (node (lf 13490512007) (lf 7379562420672666271798) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 972874285662797832) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3219847) (lf 891820490170613828) (lf 95117487743115)) (node (lf 11142328850567594852390) (lf 6641530511643681980440) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15906414733) (lf 137998641856532) (lf 15906414733) (lf 15906414733)) (node (lf 7449960495) (lf 90169483231246) (lf 7449960495) (lf 7449960495))) (node (node (lf 3422724115) (lf 1008889885857439768) (lf 9076734941847163109446) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 7379472334386467536924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 1130537657895387172) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 9003056024455457079316) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846101) (lf 1008900885470511148) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074925) (lf 1080973872335814728) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 1130534362850115672) (lf 1843421) (lf 1843421)) (node (lf 3440913) (lf 16376004724) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 9076843009546522525732) (lf 4764917767)) (node (lf 7046897703) (lf 8264843985735028801552) (lf 7046897703) (lf 7046897703)) (node (lf 48933166964745) (lf 8265105225299742343240) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 7969876220142187741192) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 131952334995523) (lf 140751985311832) (lf 1171471)) (node (lf 8781505959783715651726) (lf 6641602569237720039448) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130856783577230) (lf 1130537656955863062) (lf 130856783577230) (lf 130856783577230)) (node (lf 1657386792662138960) (lf 9076897040647423164430) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 99516071190675) (lf 819740898585133084) (lf 8707908156658962727000) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 8855247889082935050268) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164807) (lf 140754334040102) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248887001) (lf 8560027923010472411158) (lf 17248887001) (lf 17248887001))) (node (node (lf 118757524668552) (lf 963869287243235380) (lf 118757524668552) (lf 118757524668552)) (node (lf 4228309039) (lf 7379517379178834346028) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457315920) (lf 792714907404632072) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195173) (lf 127556503011396) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 134154915053656) (lf 286739)) (node (lf 855771350710796430) (lf 900825483422752832) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151792) (lf 7084369475098456277038) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 843843) (lf 9127264264) (lf 843843) (lf 843843))) (node (node (lf 110510650499207) (lf 3228003) (lf 1044926379994841126) (lf 110510650499207)) (node (lf 59926403964941) (lf 7084333429808762830864) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614601) (lf 1130511267736879112) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 1153040260990173192) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745222791) (lf 963849490866397200) (lf 1044949469739221048) (lf 11745222791)) (node (lf 3691421747) (lf 7084369463003828371480) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 13959913552) (lf 16175079633) (lf 16175079633)) (node (lf 141303419117745) (lf 792724803814735892) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 87421443301511) (lf 107213927727148) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825639449) (lf 900814494077878316) (lf 3825639449) (lf 3825639449)) (node (lf 6510288921) (lf 138005219033144) (lf 6510288921) (lf 6510288921)) (node (lf 210014103650366) (lf 108862657576996) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7231871364596804927524) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 1080973869248479299) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490495621) (lf 8264961099116549947444) (lf 13490495621) (lf 13490495621)) (node (lf 1597603) (lf 1153011673687425032) (lf 1597603) (lf 1597603))) (node (node (lf 11476770955) (lf 3375473) (lf 1153052357631524902) (lf 11476770955)) (node (lf 130303739076749) (lf 7896071233846752313360) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 140754333827084) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429734148749317144620) (lf 114358605185036) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114908697059465) (lf 819744752580083736) (lf 7969930296323065118788) (lf 114908697059465)) (node (lf 93091568025198314593337380) (lf 783713207050420252) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 2097307) (lf 14430134419) (lf 14430134419)) (node (lf 7852679221) (lf 1071938082557067284) (lf 7852679221) (lf 7852679221))) (node (node (lf 7896026202252887867526) (lf 123155906297923) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564843) (lf 1080962877219536948) (lf 1564843) (lf 1564843)) (node (lf 778267) (lf 1130531063107223622) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 8560172045895129923620) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 7379382255796850196496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777927) (lf 7896107283534492270646) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 140749300629512) (lf 16443613413) (lf 16443613413))) (node (node (lf 11610988683) (lf 3441021) (lf 140750643134532) (lf 11610988683)) (node (lf 97318524510375) (lf 8264843990133075312664) (lf 97318524510375) (lf 97318524510375)) (node (lf 129756332327052) (lf 1130533258775068692) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175194343) (lf 114358739402766) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 1080947480969371672) (lf 1153040265150922822) (lf 12013723795)) (node (lf 31339772796951) (lf 6641611578635998052380) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 137999849816102) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 91269531746326) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573028832560988180) (lf 900815587817930787) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499757) (lf 6641611587432091074604) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 1130537662458789992) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 13288128568) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 1153052357497307172) (lf 11208302727)) (node (lf 7046733833) (lf 810734804009386000) (lf 7046733833) (lf 7046733833)) (node (lf 44535120437257) (lf 2056219) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 7674737322161552801800) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448974183116652550) (lf 702640711203520528) (lf 140753059053672) (lf 9961448974183116652550)) (node (lf 97318524526737) (lf 7895981166252251250712) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750363153) (lf 16845668388) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107185) (lf 91269397528596) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516071190661) (lf 878307490923020316) (lf 9076897081329353392216) (lf 99516071190661)) (node (lf 105015642742935) (lf 8264961085922410414108) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 138001998282822) (lf 135804653068439) (lf 135804653068439)) (node (lf 135256306680024) (lf 7305658333195195957270) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1302683) (lf 1008905279020490804) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 7379562415175108132908) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179345) (lf 7674512142180183867400) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375401) (lf 17181474884) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 134155988795496) (lf 1204357)) (node (lf 8191210140077751713934) (lf 963877535526600768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441906352) (lf 8855256906177794457646) (lf 140750441906352) (lf 140750441906352)) (node (lf 1990885) (lf 118756383326216) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3178857) (lf 7305793449980110340134) (lf 110511187370117)) (node (lf 11068532857727317475340) (lf 8855220860888101011472) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311039013061) (lf 972862740790706184) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992019110461640) (lf 1153051256106614792) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9346855575561) (lf 1080953530431176720) (lf 140751984590904) (lf 9346855575561)) (node (lf 12148170899) (lf 8855256894083166552088) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 16846094424) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464106941382832) (lf 7969741118750436147220) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118207768879239) (lf 98966650249268) (lf 118207768879239) (lf 118207768879239)) (node (lf 499739) (lf 810743601041932334) (lf 499739) (lf 499739)) (node (lf 123709622509769) (lf 1130517868833275972) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 129753378816036) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 1153012775078117412) (lf 4630585349)) (node (lf 125906229436549) (lf 1080981569252753494) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559947) (lf 3539313) (lf 108863462883384) (lf 15944059559947)) (node (lf 8707709976289488486540) (lf 8265042144118633463824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1486246156182241290) (lf 1130531059349127182) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175177957) (lf 7231862344203410636812) (lf 16175177957) (lf 16175177957))) (node (node (lf 114910844559497) (lf 878307490654584856) (lf 1153040265016705092) (lf 114910844559497)) (node (lf 99517816152213) (lf 900806797362266140) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973254165) (lf 90163711868955) (lf 5973254165) (lf 5973254165)) (node (lf 16443662517) (lf 7305793440084505690132) (lf 16443662517) (lf 16443662517))) (node (node (lf 13745439023113) (lf 131951999451203) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466523) (lf 1008906382693105718) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 972891879123910736) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 1441848) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 7969885242734605287460) (lf 7231862348606289805445)) (node (lf 1035927981531652258) (lf 711654512695410704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 8855401025763917086774) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 972852292208754696) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293082253) (lf 3359103) (lf 140750777352262) (lf 95118293082253)) (node (lf 131404458762415) (lf 810734804546256920) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027382927) (lf 10066550806) (lf 14027382927) (lf 14027382927)) (node (lf 1080995317913796782) (lf 7231862345302922264590) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1677893651) (lf 774708756574732316) (lf 1153052359779008582) (lf 1677893651)) (node (lf 65424767508519) (lf 7895990175650529263644) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 1130522264866586662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001717) (lf 108861718052886) (lf 17249001717) (lf 17249001717))) (node (node (lf 119307280507029) (lf 1080959579020197934) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559197) (lf 7895990184446622285868) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 1130537662861443182) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 15838576696) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 882802295128490022) (lf 13355835527)) (node (lf 1333122668064702472) (lf 963857191340261392) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 57730333810761) (lf 1130484879457419272) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 9002902895471056437256) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956875) (lf 107212988088336) (lf 1108016362028974190) (lf 9731956875)) (node (lf 132503030849681) (lf 6715398552731947221016) (lf 132503030849681) (lf 132503030849681)) (node (lf 1513262256791027728) (lf 1441947) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 141303419363537) (lf 114359142055956) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 810733705035423890) (lf 963856087935901724) (lf 9076897093423981297774) (lf 810733705035423890)) (node (lf 1107989974220161174) (lf 8265006121918684200988) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571222) (lf 138005085290612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 1044931880640380950) (lf 2056427) (lf 2056427))) (node (node (lf 10478020865789331144716) (lf 864791194952532022) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819226783) (lf 7896107278036934131756) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474265) (lf 9076464691784659927048) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375405) (lf 129755660517446) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 17181802604) (lf 1204359)) (node (lf 352291) (lf 1008913531800387648) (lf 352291) (lf 352291)) (node (lf 614467) (lf 8855301942174068244526) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 135249057988616) (lf 1990887) (lf 1990887))) (node (node (lf 900799099506311300) (lf 3178861) (lf 9076689888258703278118) (lf 900799099506311300)) (node (lf 97318390292621) (lf 8264952072126085890064) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 1130533257969762312) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 81373255860236) (lf 15906726059) (lf 15906726059))) (node (node (lf 1224988445433233416) (lf 86871619690520) (lf 140753461166136) (lf 1224988445433233416)) (node (lf 16308920467) (lf 8855301930079440338968) (lf 16308920467) (lf 16308920467)) (node (lf 16174948497) (lf 15838961772) (lf 16174948497) (lf 16174948497)) (node (lf 7986896947) (lf 972874286468104212) (lf 7986896947) (lf 7986896947))) (node (node (lf 118209782145171) (lf 105563720015936) (lf 118209782145171) (lf 118209782145171)) (node (lf 417835) (lf 963865988372807726) (lf 417835) (lf 417835)) (node (lf 119311441666201) (lf 1130533261996294212) (lf 119311441666201) (lf 119311441666201)) (node (lf 3195139) (lf 17181212708) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 1062946280089419812) (lf 4630683653)) (node (lf 1026919682161262724) (lf 1080987068958376032) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 8855337974269622157364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 96766150508552) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957921293) (lf 3309943) (lf 129754184122424) (lf 24740957921293)) (node (lf 61026049810471) (lf 8855446040869469945872) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832771213) (lf 1130493676355878932) (lf 14832771213) (lf 14832771213)) (node (lf 1080994218402152620) (lf 1062946278478807052) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 936845489248256140) (lf 900827138058944536) (lf 1153055658179723332) (lf 936845489248256140)) (node (lf 846776247694688404) (lf 6420241642551826022428) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1531272257321074708) (lf 1130522264732368932) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 7986896983) (lf 8560181044298291658772) (lf 7986896983) (lf 7986896983))) (node (node (lf 48929945346057) (lf 878300894926897196) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575925) (lf 1008911880251244608) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 1130533262801600592) (lf 1826971) (lf 1826971)) (node (lf 3211535) (lf 14496956504) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764803079) (lf 3375445) (lf 9002983975657512042532) (lf 4764803079)) (node (lf 3825524773) (lf 6715317483540607893520) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852103) (lf 8855337980866691924032) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944167) (lf 1098953083654176776) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537246853) (lf 3473791) (lf 1071971072335528016) (lf 10537246853)) (node (lf 131403384938639) (lf 963857191877132312) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 1130511268676403222) (lf 16040648847) (lf 16040648847)) (node (lf 62129856913489) (lf 1153012773601722382) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946361877) (lf 810737553593761820) (lf 1153040265822011472) (lf 1946361877)) (node (lf 65424633159703) (lf 7084360458003596869660) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 1071947981182058534) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577798361) (lf 134150485868566) (lf 16577798361) (lf 16577798361))) (node (node (lf 972861642219094152) (lf 864790088998453300) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 7896017206044386557996) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 9076428662987640897544) (lf 1826975) (lf 1826975)) (node (lf 3473693) (lf 2097208) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 1044931881714122790) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 6641602564839673528336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135164195684672269221896) (lf 16845438984) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 8560226073697495678984) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938927759) (lf 810737552788455440) (lf 891820483057057848) (lf 96217938927759)) (node (lf 132504104607889) (lf 8264925054926368129048) (lf 132504104607889) (lf 132504104607889)) (node (lf 12396716473473078722576) (lf 2056248) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057856721) (lf 135249863294996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 1008895937198424092) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 8855337961075482624028) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 138002668585016) (lf 1777753) (lf 1777753)) (node (lf 25502318652) (lf 936831191234314262) (lf 25502318652) (lf 25502318652))) (node (node (lf 103914386137229) (lf 900819985864613942) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047702584) (lf 8855401020266358947884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714764496) (lf 7305586267904576503816) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359023) (lf 118761215164496) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286727) (lf 3277107) (lf 127557845188696) (lf 286727)) (node (lf 990895282651873420) (lf 1008913531129298998) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197744817) (lf 7896017207143898185774) (lf 141300197744817) (lf 141300197744817)) (node (lf 843877) (lf 90169080578056) (lf 843877) (lf 843877))) (node (node (lf 4899151881) (lf 3539297) (lf 882796790993584166) (lf 4899151881)) (node (lf 15772016811) (lf 8855211853688846254096) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 138000521560072) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161865) (lf 8707836055084459556872) (lf 7584161865) (lf 7584161865))) (node (node (lf 11745222795) (lf 900809545336029200) (lf 140750642249784) (lf 11745222795)) (node (lf 1080969475564880016) (lf 7896017195049270280216) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101206729) (lf 13288824902) (lf 15101206729) (lf 15101206729)) (node (lf 141303419314385) (lf 7305649324896429572116) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 87421443301523) (lf 1080949679992627228) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655833) (lf 810742501530304556) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348761) (lf 130852286480440) (lf 53332287348761) (lf 53332287348761)) (node (lf 210014640652382) (lf 11812503588) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1597579) (lf 3522875) (lf 17181868148) (lf 1597579)) (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 8855446057362144362542) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 8560027915313891016712) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3162479) (lf 8707908129171172032550) (lf 1006739467)) (node (lf 103915728511117) (lf 8264961079325340647440) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107668906121) (lf 1130484879725854732) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584194661) (lf 91268860657676) (lf 7584194661) (lf 7584194661))) (node (node (lf 97316511015053) (lf 783709902542848024) (lf 7969885260326791331908) (lf 97316511015053)) (node (lf 64325255864341) (lf 8855401009271242670104) (lf 64325255864341) (lf 64325255864341)) (node (lf 712787) (lf 16510050422) (lf 712787) (lf 712787)) (node (lf 9224480056519836713138) (lf 891794094777892884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6715326495144419672198) (lf 117658348077123) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548443) (lf 900818892124389428) (lf 1548443) (lf 1548443)) (node (lf 14564270233) (lf 1130517868967493702) (lf 14564270233) (lf 14564270233)) (node (lf 3449251) (lf 118758396592166) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 140748494667812) (lf 13221568645)) (node (lf 6912663591) (lf 6641512492847125954576) (lf 6912663591) (lf 6912663591)) (node (lf 118210990497927) (lf 7896071254737473241142) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 1044931879700856840) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731940491) (lf 3375485) (lf 936856486444400708) (lf 9731940491)) (node (lf 11142328842320922066958) (lf 7084252369413516525592) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15906611341) (lf 1130512368053829652) (lf 15906611341) (lf 15906611341)) (node (lf 7449927727) (lf 91268994875406) (lf 7449927727) (lf 7449927727))) (node (node (lf 82814444134824463330082835) (lf 1008889885857701912) (lf 1153035867104346182) (lf 82814444134824463330082835)) (node (lf 1098981675319459988) (lf 7895981168451274506268) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48934106488855) (lf 140754334023716) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798700558169410289718) (lf 1153051256911921172) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48932092846089) (lf 1008913530458210348) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074909) (lf 1008923974879150166) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 1130538760896692312) (lf 15101304989) (lf 15101304989)) (node (lf 3457297) (lf 16510222454) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 1153049058962374692) (lf 4765048839)) (node (lf 7046750217) (lf 8855139796094808195088) (lf 7046750217) (lf 7046750217)) (node (lf 57729259986953) (lf 8855401035659521736776) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 8560172030501967134728) (lf 7449927719) (lf 7449927719))) (node (node (lf 25839664226315) (lf 734170311808974864) (lf 1062977067220303976) (lf 25839664226315)) (node (lf 8781505959783715618958) (lf 6715389545532692463640) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130856783495310) (lf 140754333909014) (lf 130856783495310) (lf 130856783495310)) (node (lf 1657386792527921232) (lf 82473304375316) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 99516339626131) (lf 878301993364799516) (lf 1153049062452035672) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 7084369465202851627036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 11812429880) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153056760913527000) (lf 8781388851895389683734) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 237595) (lf 963869282075697204) (lf 237595) (lf 237595)) (node (lf 516151) (lf 7896026213243641315372) (lf 516151) (lf 516151)) (node (lf 193520556818520) (lf 666607515399782408) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309861) (lf 129755526299716) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 135254426697816) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 900827140743299136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922748) (lf 7379517380278345973806) (lf 140750441922748) (lf 140750441922748)) (node (lf 106994141370981130044981282) (lf 107761266884616) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370119) (lf 3260771) (lf 1062940778772758566) (lf 110511187370119)) (node (lf 59926403915789) (lf 7379481334988652527632) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 1130512367248523272) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175145189) (lf 8707908112678497615880) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745353871) (lf 963877532305375248) (lf 140751447654456) (lf 11745353871)) (node (lf 3691405331) (lf 7379517368183718068248) (lf 3691405331) (lf 3691405331)) (node (lf 15101206673) (lf 16846028880) (lf 15101206673) (lf 15101206673)) (node (lf 9445818464107210014928) (lf 747678905762365460) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 100615985504407) (lf 95668451655726) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543129) (lf 963864888861179948) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 17181925432) (lf 5973286937) (lf 5973286937)) (node (lf 1720439936224313406) (lf 114360215797796) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1089541) (lf 3440961) (lf 7969741127546529169444) (lf 1089541)) (node (lf 99517413499013) (lf 1080973874818842696) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571875973) (lf 8855256909476329340980) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 792724803009429512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3408241) (lf 9076897053841562697766) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 8265006115321614434320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262138234951729288) (lf 1130485979371716622) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177963) (lf 129751768203276) (lf 16175177963) (lf 16175177963))) (node (node (lf 114910844559503) (lf 819738699561877528) (lf 8560226106682844512324) (lf 114910844559503)) (node (lf 93091568025198314593337364) (lf 810734804814692380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 2097403) (lf 16309182611) (lf 16309182611)) (node (lf 958565) (lf 1098959680723943444) (lf 958565) (lf 958565))) (node (node (lf 7896026205551489900678) (lf 123158389833824) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564827) (lf 864791194616987702) (lf 1564827) (lf 1564827)) (node (lf 1558297153620230170) (lf 1130534361642156102) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3178761) (lf 134151559610406) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 8781532974780047196196) (lf 11074183301)) (node (lf 100617059360903) (lf 7895891089861657165840) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023044231) (lf 8265042165009354391606) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676933) (lf 882780298319167496) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 3473789) (lf 972886382975057990) (lf 86321394720901)) (node (lf 105015240155303) (lf 8855139800492854706200) (lf 105015240155303) (lf 105015240155303)) (node (lf 129757137731724) (lf 1130534358286712852) (lf 129757137731724) (lf 129757137731724)) (node (lf 16175194287) (lf 135249460641806) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 89620802142236) (lf 8707908146763358076998) (lf 14161207443)) (node (lf 65424767508531) (lf 6715398554930970476572) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215151174) (lf 1130511269750145062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 11812388886) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988168) (lf 900827139535339566) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499741) (lf 6715398563727063498796) (lf 499741) (lf 499741)) (node (lf 794719) (lf 140754334580840) (lf 794719) (lf 794719)) (node (lf 3277079) (lf 13959299128) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 9076897052742051069988) (lf 13355786375)) (node (lf 7046897673) (lf 819742003264143376) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745221) (lf 138004279394331) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 7969885227341442498568) (lf 16040927463) (lf 16040927463))) (node (node (lf 1215997189164187654) (lf 878287698908119056) (lf 1071986465498316908) (lf 1215997189164187654)) (node (lf 132503030849709) (lf 8264916047727113371672) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843385361) (lf 11140382747) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363561) (lf 11812372500) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99516339626117) (lf 900809546141335580) (lf 1153055659521900632) (lf 99516339626117)) (node (lf 135801968320663) (lf 8855256896282189807644) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 138002669371472) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999036632) (lf 96767090032662) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1269907) (lf 1008913530995081268) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 7896071249239915102252) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490649) (lf 7969660047360073564168) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457321) (lf 114362497499206) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 135255500439656) (lf 1335429)) (node (lf 1335331) (lf 1008911876090232867) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 7379562416274619760686) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163))) (node (node (lf 110511187435657) (lf 3211625) (lf 7969876236634862157862) (lf 110511187435657)) (node (lf 11068532865973856059404) (lf 6715425569931664982032) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035269) (lf 1130522262853320712) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 9076897037348888281096) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898509) (lf 734172511369134104) (lf 1062977062656868408) (lf 44531361898509)) (node (lf 16308936883) (lf 7379562404179991855128) (lf 16308936883) (lf 16308936883)) (node (lf 14027399313) (lf 15570108443) (lf 14027399313) (lf 14027399313)) (node (lf 9445818463007429755056) (lf 9002758786880050085908) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118209782161559) (lf 100066498166838) (lf 118209782161559) (lf 118209782161559)) (node (lf 516147) (lf 819750800296689710) (lf 516147) (lf 516147)) (node (lf 15101272279) (lf 972885277557686299) (lf 15101272279) (lf 15101272279)) (node (lf 141303419248833) (lf 130852890460196) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 96768029556772) (lf 1409392645)) (node (lf 810742502000967812) (lf 1080981571400237142) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736550504451858498) (lf 8855301945472603127860) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258181) (lf 8707610875103090622472) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740152582155) (lf 3211639) (lf 114361021104184) (lf 24740152582155)) (node (lf 8707709974640019669132) (lf 8855337954478412857360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832771269) (lf 1130533258372415502) (lf 14832771269) (lf 14832771269)) (node (lf 132507057823917) (lf 8560027917512914272268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 792713258540826760) (lf 900803493189935128) (lf 1153051260133146692) (lf 792713258540826760)) (node (lf 134702322573477) (lf 963857192145567772) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852466197) (lf 90170355810340) (lf 7852466197) (lf 7852466197)) (node (lf 16443547829) (lf 7674728321559367811092) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759301653) (lf 131954482856048) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056371) (lf 1080963976731164726) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 1130522267685158992) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 13154779204) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3211601) (lf 8560181053094384680996) (lf 1105927)) (node (lf 1035923583015338118) (lf 6346382602065745772560) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 8855446061760190873654) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 1044909887320424456) (lf 15369543845) (lf 15369543845))) (node (node (lf 10537279629) (lf 3383707) (lf 972891880533196880) (lf 10537279629)) (node (lf 131403519221903) (lf 819742003801014296) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845521) (lf 16845553686) (lf 16040845521) (lf 16040845521)) (node (lf 1974385) (lf 7305649321597894688782) (lf 1974385) (lf 1974385))) (node (node (lf 1946329107) (lf 878296495806578716) (lf 1153055658313941062) (lf 1946329107)) (node (lf 65424767508503) (lf 8264925057125391384604) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 1044926383417786406) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896681) (lf 114359276273686) (lf 16577896681) (lf 16577896681))) (node (node (lf 119307280507017) (lf 819754099167117364) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058221) (lf 8264925065921484406828) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 140754334629998) (lf 15101321375) (lf 15101321375)) (node (lf 3375389) (lf 15972810808) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 891809494383247398) (lf 11208417415)) (node (lf 1400875) (lf 1008893187614048272) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 1130485978969063432) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 9076689871766028861448) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365063) (lf 774708755769425936) (lf 140753461706862) (lf 87420906365063)) (node (lf 106114751766673) (lf 7084333434206809341976) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513271052884049936) (lf 2056368) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 141303419363505) (lf 118757188632596) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 810731505810817156) (lf 963859940924637212) (lf 1153055660998295662) (lf 810731505810817156)) (node (lf 1107986125593821334) (lf 8855301932278463594524) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076770979996205891734) (lf 17181925552) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852630077) (lf 1071953478404653078) (lf 7852630077) (lf 7852630077))) (node (node (lf 1279038238836817932) (lf 864791188510081078) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864796144030826654) (lf 8265042159511796252716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345474257) (lf 1153002877594271752) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391789) (lf 134153707094086) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 134156391448686) (lf 1335431)) (node (lf 417827) (lf 1080969474624847936) (lf 417827) (lf 417827)) (node (lf 680003) (lf 7896107279136445759534) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 17180983304) (lf 1892547) (lf 1892547))) (node (node (lf 900803497552822404) (lf 3195245) (lf 1153030367398641702) (lf 900803497552822404)) (node (lf 130303739125925) (lf 8855247882485865283600) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 1130534357481406472) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126030764565946538) (lf 666609714423037964) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 1225023080250851340) (lf 107212988153880) (lf 1108019656671526968) (lf 1225023080250851340)) (node (lf 8929043885775664726162) (lf 7896107267041817853976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353737) (lf 16846258284) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577896691) (lf 1044931880506163220) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 107215269904448) (lf 100615985488007) (lf 100615985488007)) (node (lf 11584834534455200006170) (lf 1008901984646594606) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14564384921) (lf 1130534361507938372) (lf 14564384921) (lf 14564384921)) (node (lf 3219847) (lf 11812519974) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 140749300858916) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 5756068777307456864272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 8265105214304626065460) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 882802293115224072) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887580933094851559428) (lf 3342711) (lf 134152230699064) (lf 9887580933094851559428)) (node (lf 61026049810447) (lf 711654513232281624) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906513037) (lf 1130494775867523092) (lf 15906513037) (lf 15906513037)) (node (lf 1957999) (lf 1153029266142167052) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256136) (lf 963859940656201752) (lf 7969930297422576746566) (lf 936845489248256136)) (node (lf 1098981675319574692) (lf 6641602571436743295004) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1531287650886631444) (lf 1130533259848810532) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 7986896951) (lf 7969930269934786052116) (lf 7986896951) (lf 7986896951))) (node (node (lf 48932092846103) (lf 878307491996762156) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575917) (lf 1080969474289303616) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1044953871208480856) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 15570698344) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543626759) (lf 3391829) (lf 9076770951952484466724) (lf 1543626759)) (node (lf 2617548809) (lf 7084252365015470014480) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874311) (lf 8265105220901695832128) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 140746615619592) (lf 7047274567) (lf 7047274567))) (node (node (lf 11610988677) (lf 3506559) (lf 140751448440912) (lf 11610988677)) (node (lf 7010555477762724118670) (lf 1008893188150919192) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130856783577286) (lf 1130531059885998102) (lf 130856783577286) (lf 130856783577286)) (node (lf 62129722695761) (lf 96766553161742) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3556974613) (lf 810733699330375708) (lf 8707908152260916215888) (lf 3556974613)) (node (lf 93694038668630720082395158) (lf 7379508363183486566428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881943) (lf 1130534359494672422) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248985321) (lf 135249997512726) (lf 17248985321) (lf 17248985321))) (node (node (lf 118757524684948) (lf 900818892459933748) (lf 118757524684948) (lf 118757524684948)) (node (lf 4362592311) (lf 8264952087519248678956) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 78074452492296) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 108864805060676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1062946280223637542) (lf 1122313)) (node (lf 11745468587) (lf 7084324422609508073488) (lf 11745468587) (lf 11745468587)) (node (lf 99135754527527676485877768) (lf 738675560167014408) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 8707800026287440527368) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671497359) (lf 819744752043212816) (lf 936856480001851448) (lf 10671497359)) (node (lf 864788446912544912) (lf 8855220865286147522584) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712329) (lf 13153894427) (lf 1712329) (lf 1712329)) (node (lf 132507057856689) (lf 17181081620) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 30238247673875) (lf 1008892084880957468) (lf 30238247673875) (lf 30238247673875)) (node (lf 3825655861) (lf 8265105201110486532124) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 138003205521464) (lf 6510288983) (lf 6510288983)) (node (lf 25502253116) (lf 140747555143702) (lf 25502253116) (lf 25502253116))) (node (node (lf 121506572181645) (lf 900827140072210486) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187619047702584) (lf 8855446056262632734764) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942040) (lf 7674521149379438624776) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408175) (lf 127557308317776) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p40608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22fe21180790ade1142445c5cf24391f463a891e8801b198c34b8747116e22fc462882911161f44307800d03054b663798694913f231444f52d7854e138a962c1d92589126e324849a903b235c40e839ea5ab0f5c1a252d381c205ca968d2af256d1ed63da8088a59f1c6445e46078c0e10ea3dac7b51052212c21cc41b08714b360ec8043013547a611191e8a5971d441bb52c983a6027a963c04301314b16021809ea5871d442bb4433884210ca960c43b255f03b43df8844907720ec4628067255d1f3646187cc917b212445e8746a57f1a5c35652bd85a2483295dc61f0c4200b295cc4c30b8515962b285c2a56f199421d52b580ba4a92959c4870d294ac6462888b0c1d22f643c88bc84b3088c12c52af90864962953d2a70111126e210849aa55b0a1c1dd52ab89ba04fa954c1fd02f1126e028849b08654a9e3da882910964962952c41b0cd2151421e42a785a6483214ec2a7053a0eea91ed1eb1085157e31186d48ab7157c2ad85c28af3108c244923c8aef15dc2dc8578a547194c91f51a38842468a950c6690a9a10f23d9c8790f654a7e0eb929d80d6027a1bcc67d00de11421bbc37707560de23dfc8b90f7d4a6e314861d0ac6114294cc01103511f3e45587ce868f143c9134343868e0e8c1a152978bb211042b852958ba617f28f4c07b23d14a4e0c885db0ae94a46286928f8baa1802946c3c3079a2f6a0d7c1af1de2070c7e841af8382071c77b41ab835e00740d5528ba5164a347c982691fa54a36136826f1f114a2e70b8e0d04d6381a944d0271f3a0ca477f52878442012c11b4b0d871a0dfc1c48b0ca50b4a1477b8fd1036e3d62942d2851de206fc7735285838a06e47a85283829205c2937c5a124dd147e28f85a10f22180a940c023019646a293fc8cf0ff322cc3fc527d8156038a93dc105005949e62108657047e059c065802ca4ef1aa48ca527587e20dc2939c149035149c630886130da949be3ca8602a33f467c164526d829205da935c0ab022143762ec85c2a1b7436c86e86d921b1470e0f691c30b85096e111867f04b549a62d884de8c0b175426f46038c0a16c4301526791c2209e1cf8837104d0d8e1b1926591b62066460881884270fd4109420783d6081a931c3ed0da949862eb85fca4bf0894140802ca4bb0fb4205525b803e18ba92cc66d0877106c21d525785aa1b5292ac41b00ce10f2929c31307751e7e0eb879ea4a301440b9524f844619ec317524d829e156c298524b8baa1382924c67b00da095a923d23310a9210642088c30f5d491613f82de99a3362c1918cd0a48714ec920c8cd10c32304430523f8842127491ec047086548ee31787730e46170a3f3c2190fce08b2464c3e107f91e9646487a5247321f42f3523787861dea214c419085110de20d8436a46b1f8c919c8c3108148c67c38fbf04c23e7a917c06b013548b603784e0a4570f243bd5229883218dc2358428a44f17542fe40af84fe02bc0885225829205ca911c1910bb608528d2c3f32349104e20985e6a4431a4c28a8716a4130f84904521f8786173420ac5e908271004108c883110a20ca0fcc1ed042105ee0f385e70a6e07e20bac175002a05ea051c4150742104a050c0a3002202823cfc06b01411e76007879f0f3948762f4921b8f1a48668c7887aa42f0bac8e847d591821f5290ac64b0d29484e1118256a423088c3408256a41f0dd41898178a41b088c33a825685b302bc16c8110a4170c4c1b9520987861002129c22304a5480e2109202a40f108411080530059481630f8611240713fc21948a79186229a3f2c8c50fc9480601680b183e202c28ffc2cf059a0eea436c8ab10d947f62e28501099547ee33f8258a3f3088c12d51f78292069a8fac10f05c947ce087827f05c947c643585e8842717740f6810f042547960f591e4a3df088c340825aa3db0f5420847b991721ee241fc1eb107d228645c88a09027171426547ad8f5a204a8f5c8c5107547a6340825890cb235c43251e78fb221f23fbc8cb0fed21ae8c8887c90d3221443547a78f4e21a28f2c5c9107f0f5410347e7907e21e43f351e387a6472a8c0c5c92301478640788c10fb5477e41d88c5112d461e30791871139477634d86bc915b22b437151db901e230446651d984fe0b828ebc40511a1235605986a1239522c637288ad91aa235c45647a98f5222c28eac3cb2371474e8c788c6a3a30f4c20551cf81ba081a8e6c225044e0eea8e5c27f0569472641687d991961f628e3d1b107f947160848212a387053c108480d919620328e0c4250b8546fe2938552a37b037c11782b6915f22bc37351bb8d520a5a8dcc6a90efd46de18991b584fe0f5c1dd51b383ce07e28d8d191105946be1ec91ad82d608128d5c307056946a6103820307b205da8d3c2431f3d46960f6818f0421468e3298432a3432384444c3fd106b1eb441a479b8f362224307519fa3361e328cec19303c5466e46e88039166200a3fec8d70ff946660a4802ca32f07b410951958dc6464e3bf88af915e464646588c8a31f235c46a518d81660ad28c5c3a306e546261e8840aa30f230c44451858802460e46a88d7105546060f580e107b6081a8bfc3e10f570f040f38401017a20cc0fd84058f561f7a201c7d911961f0a102c1eb04090e462028391080545f60f383c103f145ee1c283df0805) (ReplayFast.packedGroup 6 0x171426440ed81da01b455980a1013e0104455933486f300ec91440ed9d8a3e1c7c288b915660de499693291f1a018c0508131022619b492c8843108a212c8f587bf0fd603b475184e31ed219bc43c86f30c263ad41a4824d05761b5275acbc103022ec2751cb1f0a9a151c7cd875d1f2103b675180a701da0b047b388790c6219247b187e9807610a21bcc3791f1e2acc3f493291daa19249898ed28fd33b6c82b931e86f32acc1bc806d11561fa4036809f0082028496b813c8fd30de403688ab15663e3c9788eb686f31fa41bc8f871f1e4c8c99b47e9a5420de655988b91f1e01bc1bc88932642114432d8f6500be027c05080470082044c98e8eb5014e413c160905101da0d743df87e8a0a341942359050a09f418c235904e9ecb4bc47b25057808e01bc04f4ab3a65e07649a09057156622e49a18f8d0ec60d0c7a58eeb1f324d341938f88a69b30e42a6875d1f354d0e020932d26864cfa9a5c3d504094d261f7820ca65f22e482b93411ed24cba9a3c3f304194cbe9978bc0a68b0c540a8534195664d049a1c1311f0d4d0603793318082027282bcf8f20ae4cc299fc06d0139415e82b8ab300824c92950d2a11f1d4cf618c8150a67317241014ab395664ce499dd2f509954ce6037889311564cb2998d331266f3e3422a8f8aa66301bc4498f8b08d63e4a7b2cf6508d63d8a924c2d324914c9e42c883c95674c9c998864926522acc0ec92a31f1e4c442718879027a4cda559d3310c924c9c7c79311265222e42718879027a2aca998d327209a4cc40ec92a309c63e3c9889337011604f4465932ca66f0d0c54d8f891dd60c9c7cc53319f1e4c448269327265a01b4998933591ae04f2999c8950d114cc645c8ab395664cbe7c68f910a8e3d2a996cf851f1209947c9532b8c9e133a826c04700de4132994c06f11254c9e0239057264b192421953238c924c4e43c84e2a0af3e3c82b806f2541415e7c792a1008e4136228861108653da62ee820e91870d4c1aa8f688c0f181c21448b9918622e276bc6e90d29230e461806b209a224c989804120ae3e3a461c06b209a224c9898047002a3e3c46181d7035206b41f991970bae16a276aced708aa3b5245cc06b2626005445c505783ae024482b93119d8a045c75250579566492c55a857f1f21413603593111f111fa63f4824c9d6f413482b846b20913ad675b846b1d694c8633c84509db73b6c22f8ed6a63f3b6c2358ed4a63b40c4235902c89f7491c27d5313a6263e2298dd1fb1f094c663b8871f0edd413622f845520994c4e035809f253e074c988889309c619bc98986950dde3e72989ceeb1f22192429a8f8aa6233e4c98984e326224c5e4658f86a62b3144591838118794c4e4558f93262309947c253058b721382981c3f106e54a867c9845f1f1923064608b22a4f3030c01651cf8f2a028a8e2c8d9232247528ddc5d7232d46a62e38202a0ab175427248d789c6232e16988c58cf6484a461c8c320aa115482548c388d2117482448c1962e22ee3c980a2917306a40d683f3116717748cb48ab8d021142449c67308a122461109278911f07ac8d4488d879a46ea442c0732609220e020930290f319bc96c487788364a8243ac6f724ad21ce2e491ce845b086411641fb83ce07ea0fac1e703e907de0f381f6849b086c126443d883610f241bc3f5238910fe20d843e8fc320dc3f047c9906e1f2240fc885103d20a644288828fe320a43f847a190521e823d1c8290f4512d643c84b4801f21e4007484990f221223e0c8790f811eee43c87ba909f22cc42747ef91661fba3e3c8b30f8d2136460884c901f23044074809919620223f9c8cb0fe5051e46581469043235c410481591ae20523e5c8ab0f9521c645588ba90b322e442c47b7918a1eda188c8c30621183e449860e90df22443074853911e183a412c88d0c1d16be43b85ae904721cc2d7482190de16ba40fc8750b5d202643885ae896b214c25a439f904a0e7a403c821073d2016411839e8fe7207c1cf4311900a0c423f8c80906211f2e403831084fb1fc413e47a18fe609f20a3c7cb028d003e3d0800e8f471e8c00752b780c64ada987c5c724c14a6e03c929a86f3108c1bc52b588ca4ad2924c22324914936212924ca4b3019c92c522383da488a90bc3ed242d4c3633a921485b301cc16c415183de0542393c7730e4d09561118254840307ac100420383d6080a104c1eb041108fe110823e847b088411e4239844208e211dc22104751a7e3ba869e88a3108c228431f844e0c7a298c4250a6108de1108236841f07b4107421583da0852106c1ed04194c2e1e7877ca3f701dc8fd48bf8cfa22fa95ec073257947be03d91eea6130ecc1d6837284af00b430f8256a60f061c016530582560272981c13101314c06078802c857301b411182d104ad0ace15983a505714bfe3678710a5fb1b6434452fb8ea215d297cc02301c54bde080813ca5eb16c427052f3860e46d418451b787e246da978c047013d1f7e3ef839f110a20923f5c8290fd54bae0ec804325d54bbe2ec84e0a5db011c24e929ea5d701b404f52e991361a228fdc22306de47ea973c79d10854b961ab854d18994b8e2ee84dea503172494052e190fa217e465885ea5bf47241fd521d8836487296ec65f08754b6e083802ca43b151c21e45658ad6159226dc4db0b85)) (q (ReplayFast.packedGroup 6 0x7eaa5bd12f1cfa116c8a054b588aa11b472854b380a2504aa58c7330f024904a5654af8ba6165c2fe54ad8a4e160c29f54ab8b3e0792a54c16b0685476e1df94468667476c19954a78a0a132aa52c64d0d7a188c39c54a38caa08fa198c39d06610b9e2ec844b09cd0b8e17383ad05c552862ec818b0b3e15d2a39c3d928e5527e03a8450a93b02cc09c549b8e760dcaa4cc19503c5525e2e391aea92b236c3c55493a3061e2aa48c0d70405523e3fe82c2a91b0cf439b9390a917195411d54898cfe0952a43c733065d52162968150a907112c27053df8f2a4f7aa40c043013951fe1e8840ea8fb01cc129547b84f2090c1625479a3d2138aa3bc8bf11560dcaa1bd43711990cb6407832ca8eb0fb4178840aa8e705ac10054718ca208eaa37c6a928a61dfaa36c15327dd51261f694488abf18742af546b8b8e0d1a933d2670f151c8e3918530a8d349943c754678b8e4fa2a32c07704a5518e81f90f128c3194411c545f9032201aa2ec2430585516e1ea93a0a8b31e4c9d054578a0a04f2a2ac3d5081d514e13c88c7119e1ff43fc87a9058a0a4c13086e0a8a31fec20281f4a89f035c8f2544d87da0bcc208544b8d7e10d4273544985e24622a23c279052d51162e3942ca887144409f5441861a50fe39993cea87b1444367810109c950ee2d28346a8731afc3c6543790c214faa1ac24f24e950ce007886ea8631adc358862ea85f0f8c3c5542d8f224a42a15c5a528531e442868602a84f0fac205542587921ccc3be486990d2154a9fcc3db01aa08040b18169011600b492f93f9025602c2a11c50f0c01507e28d85c50bf90346068941ea8431b0c3c6541f818a00b2a0ec0f50161506e1898340a83346c43be5417899e505626594138c9e10caa08d1c70ef91eb63d68862a81f0ff4a06d1b10efd502e18693cf87924f3c3be54098cf60952a03c5c7040950162ea850d0bf94ff61ed93fca807463c3c65401849e03e416f53ff8fc2218a9fec5c727594fe606a820127f20ad29fdd3f7055d4fe6157816927ef194411e53f5879e4fce350877ea7e305ac1a053bf87a60bac9df53ef8e520d029f6c24306c14fae17c88baa7d3143c94753e78afa0d1a9f2c10115454f8e0a98342a7c3166491348ad8d8622b29efc5d50bfd206e401881aa7bb234441485e2a7b71ae406c82b4915b22b43c653d98bae46929ebc6a923aa49fc1494805861a090c40293d590060b129e0c745061a4f029e9c3e917354ed61fa93b4a7a3056c8d953cfa3b60cba9e6c3b305614f2e1d682b0a79321a43c753c7903e237a9e2c8610a754f0e2e985970bfd4f06933878ea77f0fb420853bd87da0b929ddc7450f154ee6186881ca76f05840fa53b581fa46ea9d9c0fd05c94ec633a8254a7574eac0e4486990d2237a9d7c73b0f154eb606a8206a7571f643e953a9809e08da9d3c64b04714e9611c82370c22004490953a38b8e081a9d0c3eb081d4e7e0e99272a73b192c9cdc04504754ca62499328a73301240bc81eb03fe170a8ccc07123313e5e0398f96a72f176c0fc48c580e623129cac049255205e48e69278a7271bc434a5391809608ea9c7c65504714e3620383baa5671924959537b8cae4dea9c5c5db232d4e26008823c8e431c8418f52a980924aa29c3c04f067208dc1ed9282a70b013c32a833b04794e0e433854ea7031214219537f87d646229bec563090a22aa9bdc053086515762ae85570b854de6029934ea6ef01448d153758c8610a29b9c70b092e1a529b8c6730d294dbe1898374a6db01dc9a7536b85360eea018c031022a210602c92b710820222917c1d7245d48f691e8428a6d3129c022929e81db03b404e536786260fc41ba53658b6215d29b1c61104754d861eb91caa6bf0364266535d831605429adc18924bd4d66022806d269d4d5e325823aa6ab074c04c535380d602729a8d1d30f194d3e33a864b269b0964909823d236e08ea9a1c65704794d061e9840b266f0eb415a5335894a4cbe3858694a65b011c24c809ca647195c11d531f854608ea973c143014e00dc20d92e71d894c760228236a62f1e8c425843ea6231764272530180da0262978c5d90ae14b5e037849301394a862ee81f8a453011c24f809ca43b05ac8efc3d920cb17241025063912e415e8f58428a0a31ae4388504fa4d2132a7cbc2dd0cf647e27c6c149260249ca462c2dd11893e2e1f983749d8b019490e400380063b1242bc3eb081913de01d84f68c0f179c404887c89ef13dc42b885523d648cc3034f6786260cf27b1c67f24253d2e2dc84e49d6f1d54375865891af225c34447cd8b7a1382076c5a70131000e0018eb700da4c5c21a84e28007000c75b806d01da235c81c40ed81da12447c840039d6e01b407684531f1e3d8c7c393111f1a232c4418493091247a47cb81b31f263e2c1a4865d0dba18dc344889910b214d477581d31e96017c2798897112a47ac3e69229000615fc0c14f639f0e3adc03688cb1ec6138c07684931f253d968ef86889ec73e3c0768eb700da232c7b184531f1a12247cb8f8b0cba18dc344889910b213da7b1cf8f0dba3e5a76dc3ef08213b4e2e4934a9d6f4cb40768eb7094e3b4c7c84ed585760c0a769cf9d0a661d7c7cc4eb7893e3e2a751c3a5040d2c4631986df0d112ace8c1878c9173177c3cc4845837e0d5c2a48b108f7f) (q (ReplayFast.packedGroup 6 0x374a4555f5905a0e42af9c3e1173d57c6a6d81f8abdf2f5caf38be8abab57545b655678b36559aaf6c2412415562639b869104625622af5c5310b854b4e02492d2abd301dc90955898d765622af3c243070641caaf2d02320321b6480e55e387660e9419f4103820600b2af0c1650059577e18b8726abbb2b341c78fb4abb70cfc1a095d9809e08eaaebc9c5138e18baaeac3831f69574e51d8a3d0c5d57462d3876cab9f1ca43be55cd862a00b2ae5c383140d57261c190c2ab8f1cdc3b45533879a54cca5c55c5a3221dfa41bc5c907b221cc10288372502570e0b3802c85c30b84adc82e4ab833ffc7c782611f4956fe1ef8bb4ab7b012c9ab55bb809649f2adac3e12b6956e60398258ab6f47241c855b587be304aad9c11b1d5156c618b83baab5f108421184a8ab5b55fc1a255ab87764734141862eab53225491992b6ab4f046c70f55a59c163e7cad1c06d04a5568695990ecab3f0c147e4559d86123f22acdc0b3099d566627f84ccab2f0f7c8e3559589fe133aac9c3db01c20ad2ac8c3071f91563e1f983baab1b0a0c34f531f80964c7aac5c6bf058956262158658ab0f47548eb94b8ab0b0e3c1c855838c5e55d41288372ab031aa480e557f87660adaabec335056d55ee8db8306aaf31cac958557785660adc13f8306aaeb1d2c3a7862eaadf55bc38755738d961b343174f8b86263e2aab8c7490e9a5382ab7c6770d9618baab6c3d9040955ae2848714aad30f5c177823104fe0ac2143c2870d3d559e2208576915b0fa445653d7879e4f5a9fcd54b27f13ade3ac8eb689ef115427b5521894a5482a9cc3c3281d4b4603192d0a503004c940489180a22242a10c3e9284154562e69538a5fb197497e54b180ba5452a50c3c929614fc629694a0a7b70f649f853d1878e4f429bac2fb27b54dce3249372862300e49ba41e9843e0c420a3c1e9028d1fc610f87f08f97087c3e5427d843a09f23d0c21d0f4112d620e84b4a7770f9c9dd55538baa554aab2c5d50bf554d62e29534aa4f01bca935563807e4dd2a78c07929e14ace33992b2a73f01ac9cf53ad87b64eb29bec07926f921de0328876aac30fbc8dd487383d621ca41bc1ed106d553e2ee954ea647014c99148ab80f622aaaafc3ef299d5576469955b906a4822a36c3cf0fb246448d9946d261555660ae9557879e46ca9ddc5d1277555563a5874f29c1554e28084e4aa631714a985551877e0feaa5fc5c9297d553e1fa810f042955362e785e6a6574cac265554b81aa51caaa4c5cd0bcd4d1e0d193468bf7171428085faaa8f463c3c687890b5a0d6c40e554587ce2ec2aa1c5d70f2e1802aa0c5dd2a7f03fc8cb553d8bce54ee90c878aaa7315fc8df5537831e0fcc1b853cd87ae4f3419f55358a02133aa99c7e111a61dfaa98c50d0bf554a6a9484e4aa5f1724103552d879e07eaa95c503099d54a6935807509bd0d9e26085c286cb0d9c1cb8364aa4f123499855258ca20aac11d52fd8c664bf2a91c6490af1548633a933f0a3a1a52a76c079117e53b2a80c07929db158ca764d139a02344c22b8d06a4b7008492d54f3a9e6291c0ae8a5aa9e705840af8a3ea46b48d421d54718c6e10a28f8d1f10efd3606435877e9a9713fc27042ad80960ab2698c05328e1322603995009907352c64c8c8304ca322263fcd3118fe320c12e8c889aaf0144a794d1999f609bc68c4d4b9aae3602698cd4b04d2098c6984d4b9a96097c69b4d819b02099c6a54d5784de098c6ab551d832e077aa8cc6ff0cea542aa80c1f103da0b4408842ad8ca20ab411d4cb999ea548ca8c806b03da1bfca90822323f619d4a80950b1a02129ca8e8d13273e14d465c5519aa4633d4a8c95252a4354846785525aa3e010c0f783a703d60ebc1da806d0cea09641ba8757067e05e2a8cc3af076a548ca908cf1044601b433a950104b20dd43ae9518aa4333ec12e9520aa4733ec68c826b2a4333ac67a951f808a51c2a8ec5bd0b82124c25385708bfb16842fe5519aa32344aa84c1ef03e25422a8dc61b0d79546665c85351a0151c61529470a65f192c997551790f2139aa8ac45b08754cc60999330aa2716f40f881ed02220b5c26f5327a64e10a2a88c3cf0efd484603d9210aa1f1fe44184ed78c8a19bc76b550d903a21eaa85c6450d29542630b8619005953aea758d00aa0f108c27055058846137aa7fc19729fd52c60af94b0aa07010c0ef550183de07c4210804700591e76080813a8dd3191434d86e90d79055e0ab879ca9ff1d441ba54a3809e528aa7ec54329f5243e2bf890ea583018c96054fb80ba10f2a7cc69b249d53de2858140a9eb108421184aea9e707bc0f58172a9e307bc0f6856303514aee0f781f1257553be37e8694a9db07bc1d783b503da0dcc0d847e78fce10a2a75cd0708b23462a74c56106e9095e1118256a9cf108c27354e583e207b42828110a9c7136426754e18d5e1ad431754df8eea170aa6ec515085a12caa6dc19b034200b2a6cc5cf03ce2022a51c33b2945535e21084c8a9ab0fcc2ed81a303f1534e1f9818f041953462ed8191041d533e2ed819103f153361f9819f0419532ea5f84c8a99352e48f385e6a98f52e48f385e8a98b17ac08f94c38f92221aa60c085024552fe329937708660a6606e8208852b0a641c98294a97b176427354bb8a061392a5cc3cb017a) (ReplayFast.packedGroup 6 0x522e3cc8fc884fb2f2cac38b38842b09f41f1821506264f6c39482e1878650642004215ac7a085413e80a902261b3c2e485032916588c1d583b30c3e572ca6b82e10e0605ac1ec82090d9e140cb1180dd221e10840108423144e441c04e94b4ac7b142410a86cf04fa02a434985a72b5e1724b11d48b044e588ab1ac44109c558ae9ed833d0caa17249c88208ac4705ac1ec85c904120374a4583ab07660c5496d84e323d20ba213ec0a9042a0f0c1f1827d080220b43ec95f72c5109ee2ee86cf04f558269bd8ee18b6613423e0c5a703c109f61f180a9042a0f0c200882d0fb258a41f183c3080220b43ec882b231e58249dd95d504f91a66114834284fb58ac5bf427b821e52ea05ac2272b9902a69f780a90f3234b410a963501521e6410a80b51fba03be1c18bb4816b0f0c1f18401105a4644ae7961707ae0fd405a834128da05944be827a816b0f0c1fa83e3080220b48c895cf2c2e20c43f787d904fe0f5c14482bb044e0c5413d96232a5a1dfc34c80b3016a1a8415b827d04521f0477095cb021e03ba770c0b30206553c0c6920081df3b8408a80ef00c209c2aeac1912a9d02a610a86d707c60aec05493ef05de5754ae4ccf72b91575617795d4ac7334b4b1acd2f236d4fce8c893f2ac67475ca9655d18b62133a054c3c30151572667a91b6842b044c10a87992b3e08541e1811307ae0f8c200882d2b925744b1c8b56aba346443ec83d728da54b43bf83b32c65572610a83c307c6100441691910f325724a398fc90546573ca5455c987c608541e18401105a1e6408995d12b9258f4b1a55c987ae51b45b683072b9158f61e183e3080220b48c895cf2c2e1f641eb822707560ecc18a827b2a5a58cc3bf427b87c61004415918f16da26049dd8b7f24f6488a10ac27b2c7a48741f183c3080220b43ec962907860f8c200882b231e0852b1fc073242558f69f786d7078658f45ab83e3015158f6ae8827aac5f167c1bb9625a4224b0ab03c77505060eeaaf7c3d704621cdc19f55d187c20f5c18983c3080220ac416918f28da2ce410ac31307e654dc0c783750e7619fc3c585cb042a042c90947a18d7e139213dc27b2b6a0f0c200882d0fb21e845eb94b9243a2d5aa55c5d929751e8690e95b504f60f0c200882d0fb21e84b144edfaa8e0b123d0c27b2b6a0f0c200882d0fb258248c8882b0ffa044c17f95cf0f4203942ee8edf02a646cc5a482792976090cac54edf81ca0d0c114962f24460eac1d083408f4356d41e18401105a1f64b0487a1048657f23d0c3832bde51f476f427b84f61e849f7c16b07ae58da13dc3d72c7209ea8d6c6932ba109ee904882d232220ac8c791ad07ae0a24ada86d707864fbc59c89a9135a2ed4b11930b0efe09ec15f863b0f121ab439f8743230d4fbe904882d0fb20f0c9f7815323662ce29f7d209105a46441e1882b0efa1ca4b0b88310fde0d0c1148bb5231e044c9f7963f0b3e58929f7c6930b4e1db439d9606a35b0f5ca5580e527de27444e987a128e646b406480db0b62083c983c18d260d1e86ada86d707861e829f7d4ab01ca0f5c1e19209105a4644b1e816b235a16c48cb877d07564fbab1ed209105a1f64415918f295603941e1963d02a646cc5b693bb29a22dfab1ed209105a4644a5580e507ae0f0cae78341075622cab17d20910621fbc41687d91056463c9dd8b7f2a5a0e0c121811504e152aeada962f02d651cc059963d18260f0c200882b1062463c3e393bb023a308c03f94aaac7b51cc06d80c9016605ac1e19209105a20c48c887c70efa0474394807f27b652a40ed8227062a0a8c0c68fb52b9600b2b17d5b50dae0f0cb1787a196ae02a620083d7051220b4b1187d9232254b4985877f015218ec3d0562fab6a0f0c904882b105a463c3ec91912c5e054c8d98b6d2776573c5bf81910b3e581c1c182430e761dac3b685770e1247bc839562fa41220c43f787c7105a4644415918f07ae56d41e181132c5e573cb0b83410686089c1d5831504525914b1f8c53189e281c2e880850f1a048435f84e90bba58f2b1fd3bb048658fab22d2230322167cb21c1e12c8301a404e563f98ca0e0c0428270ac5f482441887c7105a4644415918f07ae56d41e186930b4e573c3b8961706821db411383b3062a1cec3c4878b0d7e172c3bf86a12c5e13a4386918d023d58beb17963da4f61392b1dcbd72b0e2d5ab1ac3d72c6a58e60b5963781c20802b1ad5b50786100441691910fb20f5c0898b392c4654b43bf82772c6702cc35091aaabf357e48d9563187ae0eec19e822f24bd58beb038a06ac5b0bfc389562ba9722feab14cb9129722ce2b13cbd729722d5ab04d60917d149ee085927aac0f20543fe82430706581ab12c1e526a6077a452c27705611e8634c87a1114a1ab2b11c82d1056079cb10d46d06c30c2c40e42bd873a0af41b052db821a4b6ab0fc1ef062a46d2b0ec3cf2c1a46cab0dc59d03c55866161839d06d1042639b876c820704240815617845e05b41a1429982de0a62b0ac3870486584e76f947d20e558461c3960f84863e82b06d1d72615582e3fc87dcac1352e45b65607a7da0e7416156058a2a4142b01c42b0999580615b8703055d57fe1eb86b704620adaafec3e1241209e4a47d48f105557ee0b3816f005957e68e48400abef063caa7548b87b24f6c0b58209067a)))) (q (q (ReplayFast.packedGroup 6 0x88c1eb811300ee4834465921319764804b59928b045e0a6c15292bb0776347c68d8d210db22f2a900c61f06260624b69920125155b4e1eb81d3067a480611782a30536480265dc077119648349088c8905b204441dd80130b7633f468d84df04de31f498081d7013a12640e98d151a0614d465d56b5848a1d3c08983132da65ad2b1fc67f2c7d5b4e0f6831307ae063c0cf9677241a4a2c14d83bb18fa33f41378d1aac7b2e7c5da8bcb297a1b0c5e3874522f11d3e9b582f9048a1d3c12a86752b460f5c94582a32b46095433a928b04a601dca04963d2da62bf46098081070e3832b69cbb517962b7c36183871fad58f6a3981e303b6167c19a8bb516722f1ca368c8391b24eea3a7d69b048b4dac122963d07ae103c18983730ea20dc417c83d70eb21d543a78341273e320ab64c0692d920262b66c069013a5b260098110ac7b0914b648bb5173e58f47d0838715bd5b2612296c926d55b2ea96840302395b26a3f96cd0b3e5b240ef8b9f07ae2ed4b1e8fa119e633c47a683571f621d64b698fa8ad935b342cf96c92c7a2e7ab64c3d71f4233c47d396c92d965b62b64ccf11f42074cb6b8eed2daa5b241a156d5866e14dc7d756cd973e2ed4b66824319e15b361eb96cd176a090c7d08cf31e9a0d5c7d887590eb63ea40ef96d384d65b4c7c256cd87ae5b54b6b939f2d9a5b66704829b077631f41318cf2adaf0f5c1a0833d0ebe0a6c1dd8cf319fa099468d56d5862a06c403596cb2d9b58f47d056cba46a1d940f283351c13382413482631f093826704825d1c0d48d691a826504c6385a91acfa904de3822122d36b03da09141eb82f9081e1d3e1eb83132c0e0dccaf7874f0e961d54ae986d5067e088414d95750776274c3618d20848b4dac17c82452abe48d46298c571826280c50385d12842236490e919116da4c2c39496cca46b5b2caaf8c2313a62744a3f8745246a3f6c3aa96cdac2e594a91ac9d313a2594cb0b92350ebe1d541329016ad970f5c0f6824319e64734a3f955f246a594c314861f14661d4c3a28fb0a46b3e844a2c22f2d92585a123c1df00d203b2122c2890642044c4a28afd182602041c38e0d1f4202849508247048a114cb3b806b062a0264b55802f045e011c7c48fcb0882190c11692351f994eae1e793ab236525160f6936b07ae5b2c2078945162602047048c7d1c1a099412e8e171c0e1d9414d8e150776071419a8de0928b0be412196cd1c123e844a289471652021413782691f523e143ac8765054a3ec47d38fab0e861cfc3a285930d461a9c4368852ada70a6cb68c33507755b3e2778120ad9b0204b5856cba6d60f5c089840f254201ac04c8883045e010c10083430e525b2c5898b6d2d8a4c2ab65c2431f425b267c2826b0ebe3ea2b63c3cf2b9e5b1646884052ab14daeabd936b17795b0e2cf967ead833824042826f18b65ade3498fa8acef0f5c035967701314dae9b596b72d7f0c4cb5ec18f2d6a54dab5bd69b2d6d5aee384928aad73424c71d826920695adeabd8c1b26d6044c183957b1892090c50c8a1d1f661c24b5b822f2ca717740fc9653232d5ade7d08fa92c2309ac7c2536baaf6044c58d80812c225a6c189936b2d6b0dd433f921300e608329b5c3132d6607b41eb819f241a31f49b5928aad670f5c9809677845e59dab08d57b03da286450e83d72c220c4c1b996072bde55d2b08d57b18362c6cb088c48ad63090c1c38e30ad5f167c0f156ad89de22c2b55c06b03595aa640c8364ad4f010415748b582421b943e488b4ad4b01dc465563187ae0eecb18816d24bd5a8e03880aead4308c49e647d390be1f4ab4fc06d1ec55a760368258ad37094ca3e80770419595eb2b8e5eaaf70fe4abd56998a66441ab4bc4270a795a560408e4cad271744a1056918b1e0742ab4c2ef04fe46fa8fac6b72ad146fe1fa91f482ff05f40aac583237d051e0bf8155028d5a3e3a8968d83460dd2b45c17d03f15a2618983c315fa02041c7877d0e520cfc1a0822902a609c40e481d1048205f42c192cb184559f6a04967ca6671e6c9995687a81247bca3e94bcad0b0384b41c5c9099d5a069828572acff52248f7825300ee15daabdd1812af559f68f7947d09c559ee71682611d25597e35f94baabbb0c4caf791b70ee6597aabdc1132bba1e646968d2f1f9255ec05495dd0f3259eab3cc1810e8a0d92aeed67906260f8c05483d707861004416919128da573c566833f2bba0a6c59c838f03da0fcc67e83baacf302a4b3c967bacea3f72b3cc0a90dae0a24b3a8fb50e061c3438486f71faa3f3c7e98fd70c66197434b9671112e227c356567182262c4422980852ce159de021833caceb0e3c1c18b12ace702040428b20ace30284706566f862a052419e566d959a0e145b6566b87861df2b34c0a11c3d599e2cf8770a3eb1b3c8fa566587820efc5a4566387560c54b30d27b232d566e281959a857b0af43c4565f862646dc1f887752b0559762cf819103bd596e2ec88aaacb34c8c1a1557f87ae55fc19e5657ab46424ab2ac6930961594e0c3927aaca31ae4159564f89a256549bd439387260b0a8edd50f23b5593622084aaac9708a419f564982a646cab23d073276242eab22c0e5297558f61218bb4ac4701a403881dca96b012c100421583620782054c0a9042a044c18494b484fb09f45c854b5842a) (q (ReplayFast.packedGroup 6 0x44ca19824b16ea02a45ab83e1048a2d241e68279116620ac8c787fd16721774b1d831329aa0fcc5bf91970ba203943c59713058558ee5ba966d05fe3ed2b13c2ff1f913b7e1f487fd1dbd50cea1983d1048a044cb8683ef2e4d50ce1e8970304965c045ab424b849650cc8bf824b07f202a41228aef2b8f0f04459882d0fb25b02a19c2450782589c71ac7d9105a22ce1f184008497079c71a82452b8e306c5f883cf017a09e4a5c96552e7a58ec1d0973501ca22cc5de424984960924a19565780e2069ab2ac3cb0fae1fd434cc1f50d320a42b1dc3cb067e0d0411481532e890af61f2918f102a0af440e55c7ab8e58ec1e88e35048a5954b2b8313067e0d04114815307d60f3c13e91b30fae1f748c787f92d1a02f4b4dc27905215a365ff83e90d865a4c3c4968d17f5595eae3963b2caa0f4471a969b2cad5d1e185964bac960a42b4dc279017a0f2c0f394b90fae1f743fc8291111a08a462b833f06c30f941b05657848a571cb1d965504fa0fbc5f48aef02260c0cb4d92baacab58ec1e88e35048a1e4cb8083ef2cae0c4c19f83412bb608a40a9868f0ee215f4b2a83cb017a09e4ba2d70903e959561228aef079e46cc04087db0faa072c0be96550419595e3c983d12c7638d40f383cf2cae02f413c94b90fae1f743fc829104520cfc18583e91039595e1228aef17d202041c382432cad1a660a98698ae031e4c1e88e35048a103c1d5833f04525c02b46c73b2d195d0e264804d24f958ee122963b0f260f44ba0c40f07de2e7ab9fc0810391571e0f38e35048a571c60d8bf1079a52e405e82790fae1f743fc829104520d0c0b6973d067e0e8450c8a1d2ca62ef2b9ec30b062620741f28c48ab8f044c12295c72e1a5cee1f783d12e4f0c0c205563bac76309ab33c5a72ccb1a4c3b855c787a238d412287932742103c1d5833f2bb61854308864b2b8e599c3a94e35ae4e38d41228b752cca2d5c1f08b75080220b48c895ceae7349ac008927cae6f0c14a45573587d209e43eb87dd0ffa1f1c3fc97338586047412f8290ae4f38d439482452c1a5ccaa83c5dd0a06541cb93573397e22f5c1e083e108025cc68d8930aae5f49ecb93572d87de465ab95c4ef02455ca6394960cae4f1774a5d97258e6e1cd4ab95723a422138ab90c5dd29755c161f79704ae3f5384b8ec44909bd5c6e1228b90ae331f64aac57178bba4692b8ac0e511655c4e120949aae23101446f570fa31e5a4ab86c24504f95836b0694b8ae13582c1484e35848a044c71a83032e125c2e1f79188ae13091413e8e3587a238d4b81c3ef2e055b2e05e96caacab0c4cb6d963f06e938d6122872916725834b144e318a125952710ce311c4209ac71a56b7ad6e0272b83c79306055c161e897038f26103ab80cb392c522e441e787dd017a09e43fc8290adff48d47068fa104ce3f4ab7ec1e503b6167c0d856fb90be14fab7cc67f0ed15bde0c68f68adeb14b42bd56f391422262b78c3c12d8305748d956a784c23e82abdc6d304b20b7aab7c19328694f2e9e5840ca9130f5c11796a6a34f00640158172a1eb0fbc207454b8cf61b52123cb830d862d5a122c245048e0fb4abd83f51779091e123957b0a9609145de83f328fa094c03b8f6887270e4c3be42478a9655ec122948907e6312487a8c1b02260c1c1218fa12d8255ec12283f31892090c7d083871636091c50c8a1d008605940e98ec7a4f63da2123d57b048a0fcc62482431f420e1c58d83ab2bde0eb41eb8113067a0d0411782a3054a469c763820b048d469e07291a6a91355ec2a58bbca34f1cd41eb82b7045e469c2d39488a34f286450e91a729121424ab786f72dd258f622184e2aadf55bc3b754898866140c26651a78de61a2cb7450f5aaf6152c1228c1b234e31241f98bbc8a9709141f5963d29120fbc12995a300ee028c87a854b02d6076ab77c6b90a061c4ab76c52b0e925bae39a95deadd350c4b73c69f0c5d58f612283ef07d62ed4a4480a31f6a3e7c1aa82651f8e1d647df5489848a0fbc1f582f9080e5b9c8f79409291251f4b1e56e7848a0fac1f78bb5048a0fbc2038fb304862e7ab6ec2431f650916b6e957b048a2ef2b72cfb306aa3f72b71c2ef0f3109161098244adc3167c2bb56df88b239b2b6ed21704895b6e1898370adb31774b6bc1f900e2465ab6ac3d702de036c10056d3813259dc0218200ad6b231cb59d18f277559ee0a885b903f159de0208098ac6349ec10655a58b62139a87acbb52b4a2b7a7bbcc871ad209bc6b9454ba4225024a44825328fa01dc5cf8793176a0f9459c8bcb297a58c43618bc7231e3ddc87a854b0f1935266b48d4904c6321ab18c3cf07ae1f5c46391b32a5a573c3bf815301660d0435083b3056902be057926b0569569604083871c794d6e220874ea577090c1c39072848b55ec12292bb07ae102c50e811319ee3ed467a95a506260eec9ad83750cfe484c03994cd17794d6e7da95a5062601dc90986751f7e09ac1378f871c1608bc9ad9676ab4b090412a95a50cea09bc7df52bb87ae102c95d8c1aa6d7010404d52bb87ae102c50e8113234e33dc7da8cf51f3e3124131831306e2382c0359677031258c265dd67b1c751d3e2ec84de848b5ad49b582450e9e0be41eb840f06260f5caf78cbb06ea19fc3a58759242601b492d96072403346463d4cbb8626) (ReplayFast.packedGroup 6 0x5d960548b6317be561c62157638c960acabb0c6a109995d7e3ec919123660c9c985548782c2521aadcc6752b715d76194930aaeb70f1c0b091b2a87f0584a1f48d5879e1f648c888d4aeb3010c0b848d5aa5a23543bf575780a64d0abaac0b309995d4eba98c2d07123122ba9c37f070630d2ba8d1e1065d5d1600a801d01315c6e1bf9092ad4f5a9c7e957118232382ab86c28f1f815b4e0ae8de0ace7177405891c1005959c61df8292ac9717748e0562b802205cab14d2252e2147fe1a0804f067d38d6013801901c5092e020933e8153092c10980a88c9b011c26644af8b4e12ca122d711008a0cf2054c0a9095e092cb3883f10626091432681eb07b22e445de8adf079a22cc1c7882d19fa1fdc8c883bb04ee592a326cb91177a58a41e68e34895f58ac1e8967104960fc4207937f05e60c4c122970d03d64ab4326971b15be47fcb6d83730ea21d6c3ac875506820cfc9cf9273264601e42578bcb178659cc354858f1d0d47fe0f58113049e47fcb698d1f18fa1aa4ba2562b87a259c418982452e1a05acb155671848a02a4ba88bb5135a26a45c88bbd15be0f344598385105a3ed47ee91910f321bdc38687030e123f5c7e78fd51fa61aac352865d2ce2225cabc877caceb59d4624838716355d46054824b048a044c1e883ed08160bccb868bb517222f2c56f83cd0d520e1c040877f1c1a3f5446396d300de01a48c791e5277612fc9778bc6ae1b0f4412583ed08160bccb86427d89fe4d6a054d21d01525d44125824523120bcc13e5649879e5922ba8c24b07da02a60548bbcae9f1b3ca5d574d84ca38ea326c64d13555d2e08784e0ae930a1406580b0ae8f0f7c1fd574581022ca2b9ec68709de1b9ab40c5d92d015cd60c08bc6a8f351e4171464d8c9a1af2b97c16f046a0d0ab7cc68b2df15c9e8d0878cae3f0a140585711867a5c0c11d568f8ca21af2b44c7450f1d5986b88878cacb30c4c39b87352b054ab63ba92acacab17443c6563b8da21b4c3175627ab8649f2afec19f033200b2af6c10f2a9e573eabd807705bd56c63b995b0ab8701240258342aaf755ec17254bfacee010400d80e2a3b7476c4e942998b920f6414c544b8a5a170aa0cc357039533e62ee91c12cc1274e1df840090631574a5e478187b207ac2e4921d10e64a04ae1956c8497092c3c094bf10621e641f783d90816044c1228302938b01e427048318f0252fc41889c52e4e0f3412589d307e60c4c1ec85dd03f2465c0cc9419296a0cfc11085c90a0649eca6b86eb2a09280e1f9968e93a71e04a5f8831138a5c9c12583d9048a274c2ee81f92dae465c0728a03243a06b40a4906494070fa41e6827907b2066ca0c944b241257f4415882d231e172410380b32c4e16b467c8a0306aa1e2aa0cc72928320f6450e8a1910e65cba501ca0714065962a25ca1d143259624e9d4bf138a5c9c1e6824b07b20eac1d885dd13a6528ca25921d2b9e0d0419f94b502ce088493d820f2d1a557628184e0aa0f02cca97544b91a6512c41a88b31891274e1258781076252fc2ed94a307560f6412289d3067e0884b2c54a383d617248e049d3a97e176c3c08831138a5c9c1e6824b048a044c3aa87610ebe57b44e9810b041615dc2ba84410b6655b40b794a301364a2a4e9c9d32aba573aa25c8c711a6463c41a93bb1166317a4e9ca1d1432541cb2c49c5906252fc3c0824b07b209144e389c507d2274c18983f30f262fc4b2a80a924120d04577882b02de059c8c788650bba58c493d817d03462fec2e885830a4e1544a25878ca7235c0c9c8833c93a720c412289c5138e52fc3c0824b17d21e4c5f89655241220ac8c793bb2cb22fea418c78104960f641228bd7079a274c3c98c1b01520f8c200882d106220bc8c887ef0faa5a224e9c24b048a2f5c3c094bf079a1e4c60d89d113a658ec60983e7080220ac8c793bb18465966b7685db0a065964375971eacb3140c2ed85c92a56132406e80cb29b659640b3927b041d52fe3c082452e6a1e645c88b9f2e8a0fac1e6827917961aa436194bf2e795d165da83cd04f22f2c35486c31dbe5cf2ba0c35b05855cf6463877eae6b092c1ec82452e6a57cc5c8973d173e09e418983bf080220b48c887f72c970f642e4877d040e1ca4059964aae7b57cc1df84011056463c0898b9f04f22ed42e493bb1dbe081c5e386bf0a061764a945735ae4e2ef2422c8451f795c9e3c98780ae271bdca945703867a19541a056638bba598aa5ac3d902de52d41a1568d80f206b2b2ac72917e20f0ca0cd4192411563e189958eac770914394963aac4f1fdcba387f28f0309143c081132c4d58ee60d8bd7077e506445955eda43a092aa5fc3e9231e1ff476f8789058a2ed439d95ec8f03028c08982450f020c0a4d5c33f0ca2576a3c0c24b0f0226ac1ec90f515be092c1ec90f5048a103c5cf83ab07d6576c5da861104860e1c12a8fa0a91b4c8c26649aba7b60eaca3f4781ac761a84122824b291a595439483d921ea5a3413c8adf135626bc1e685c90f02233446788610ff20a5c05985030412132c0a994bf295a2f1cb92935a8f031ca43c057018ff2233c3c0568d84960f6487a971aac77092c1ec90f50b9226ac4d7963aa91b0f640b5947328fe0eaca46566d81664792b2ac24b07b25d02b1dc3d92e4a140c3878693299550ceb0582968497))) (q (ReplayFast.packedGroup 6 0x1ac4a92980c9357089cc0d46b193560cfc1a095ef0d6208840b994690c5d607628486930e22193cb02d60504766032a6ec4430846142400b94dd090a1d6c3b095c3099653842d995deb0370c5ca7054dd8d265372af5c3b7062e57aac0ac07508460a64c0a848f0ec2605c0839819a42241f2c0bc3d9016a0d0419f82212bf560561ec85090d261c4425984c1098a081ac09c5c909916046069802cb01f19449cd535d862a4d72b53d6a71f1160367c38fbf04da382ac05c01300220442c04c3d7068156ae1eb95aaae2306240ed55e183ca078c0b281b0a11b0124af04ecba27e45642338e7a868b0eac1d083449d5b010caf0809e80ab05b402a4ddf9d963f3c08b8eaa9bb7377c6ed8ead022a384a6edc1170232376a766c06f1d37011404e4ddf9d9a3a6c08d8dde9d933b24b888fbaa0870114b2050319dee403429c8fe2a0574c8cbf184b29c4f074c0fc4e219c4e40c4815826104da3882818ce2704de0994710502b9c46099c8154e279c4e40c412e82691c4140c6846825f1cad389e821903104c6389ac03c16d02ca49eaad6c3d7009a0144ad648459f8e3d3c4228fb4b00b10cc26655b39f7656cc705507db00a41cc83e826f1c5d6016c028e4704ca38f2c02c26704c642eac01c16502da4b6ac00c07100e65b6abffc25d1f0d57368e695cd07755ff635c85032d0954be06b952eaff70e0c5cb53ed87ca4fb2bfcd7f11c8a070478e57f7905217aabf8d0b91c7a070c78d57c18b22020c276847caf7f0bfc38857738b9a153abb8c3cd17a1567607f94d0a88f00740088178a3db03fca69481baee6511a402c3f32a81091ea3182472fee2a72123c24707aa518c40d91ed2ee220149df8aa706fe5672bb8c247289e5dc2bb9d7730fe95dc612394632ee23b6c53b5771af7e0c0aa2dc30d279d47b6a2d82469037091ca31944f1579201606a82f7040247b41d682cb855e0ad402793f6848f206ca9f8bab0146206ca9f97f105ee0bc4bb897d905962db45a48b57048e0f1440242cb903654fcbf882f705e25fe41658c1317ae0dfc11597c117ad0b2e40d953f2fe20bdc17897f92ee251bc5f4837f05955fe6bb897d917062ffc6138c57078e09e4186881d0fae5d6abf8c81b2fe25fdea9f8baaa8df1b0c1e5946eafe3206ca9f93a101460f4c1788bcb2fe22ce2bfad7c711b15fce9919461250e1332bf8cb91173e4f5e115827927ad206ea31881b14ed567654982cb154d206ea318a9d0bba206c1bf838d154e4694528481b81461774ace821328c62a74553830d07ce0fbc55e8a930d86090c40d559d84265672be0c6a92f815676ace8302aa7f17741f7953eafdf0c34bd157ed8326093c1bb57eba50e4ea41005735ae6a2ed2bf4c07723f1595ebf09656ae6b5cd456f57e781b605a410057e58e6605846f957e3808a0262bf0c023003a0442befc4dd09b212a2beec6530e715a2665c82b6a4cb0f9c3a2968924ca4fb29dbc3c7276d5f6e12995a300ee076abecc1e716715f5e0a4820cafab08ac71657af8b9205a4bd757d3a3424eea40dc1f9232e05f4072835f10360b1abe8c5dd2d155f3e8cd82c68597090c165940921254f0613c93c0af9b5ad48ea57c3832a01a40f155f18bb657c2bddc16b28e651fcbd0c3ab27215d9602081daac6f0f6cb1b5463af765e84a3181132eca5f0abddd46323025eecbe297cb87c65f261de8401105a5f1e8c89424af8b5e245ba57c39f92084c18357bba8c60f4c9d090f51fba0dfc5da57b98486568c7d9576587a643d2acec3d3274156061bf960ea8c7518c08983f92b39518e0549463186a5d94bdf97b8a8c702a408995812f760c246318bf10456518abddd45b2f762fa41bf8fdcaf7702a4115966d2f755f0688d9461208d5efe1f69454af7b0c341c093ceab035604bc48b48ab035ef41159580a8c71aa4a31558181523e74a309580af7b02a45c18bff017a08acbddceb3250e3e72bdcc11306063b6cbd057b78ea206a2bdac22b1f0d5ecea9b82d129a5201613c8804865f0ef419757b19056274abd7c0dd04055eb60d1954e8cd7199c3358788af570f0c3bf57a98a56170abd3c7490a5615c2bd2c7490e9a50c2b7bd27b2dee00b291dc67d24755e8e13c83c50fe53b6e1ea8edaab271ae4ac957a181522eaabcfc6a9079a5712bc1d1dd0d365e0abcec5dd03d647342e48873238633e2bcdc38b2b6e4f42bccc38b1de15d767c4975d23655e5e21884ccaea30f1cba8975aa7730f949dc47258e4a14b418f579586360dcabc9c5b109c95c9e1f19726a8d314bc393436987ce51a41b457918eb61d84393578f91121e329e7c73302be4f3abc6c38106555a262e89688af1754a4a955789aeb6475ca124889879e2222bc3c38b25be4f42444c8d911c25d7c444576f873a0c2cbb7578587de102aba8c1612ea15e0e30886d4af0306041b1577f86320dd215ec2bd118d201e36190f6865b0cb4403577d804a005c07141e180820782bbdc1611d3947868f081f4aef319cc317562d89d21a84b16577787460dd2bbac5270a795dce8c79420a5f30e848cb52a980924be4954577187d20f9c609575f879e5d7a9e0c3e50d8617449e0576f86e60904162436387ce1d141b193baaedb1afc39d8786aed70abc3289766aed3192c11e5767808a08f2165c6c322390b1e1658399058d58be3a881972c5d) (q (ReplayFast.packedGroup 6 0x162c2bf8a24ab8b0f0cae2558f8626563c9054215802a05b410a55eba5be07ea9aec16526b941e6721825f20f11ac671f907504c642ca056c5df0d6202b444886f70e061c3427197932bd6132498896eb890a16a2af5c6b111221bdc386979309c61c2438180ad0b4e167c45584c92bc34dec710489191221bbcc184891815a1ac42ef87612bd622440f594b50a064a0498884e30b52108c2229816912302b43ad876111221ac428184e32f263d2c38895df2622578435c842308861214a70977d099558f603b9272abd702b444886b10b4e167c28184e32bc322ac83e518da8da54b41d9918cab5b22ac27148918eca02b6056889105de1bdc358870d249f57ac271489191221bbc36786cd249e078caf4907ca49f224437786f50d623b247de95ad249e2932ad6c6cf3031224628180ad0d6241441eb87070df622447a59627084619cc34787590ebe61aa97cc5bb09c922463838890a49f142425888918dde138a18bc5d90ae502b628180ad0dee1bacad6889103c61ac4764831725f260ec92792f509924dec945524f884622fcb92876c862f22440f28317015a1bdc36595ad03c612c4a7a84b308821114af0842b2c7a1db439a833b249e3882b1ec36f20f902b635884e32b5a22440f281e3062e61040f184e300f2108c7a5979303ca05ac0b6963d09661104af097d70e0610ac26780e3004a02b434f862f2aea5baabebc71130665384aaa96eaab5b1ac437784e30ce622440f180790d2648ea815c5b909cd38c603c84509183006c00880e28d031a0431748918d62224437786f50dee3b244608a4d1f792306718844520564a2a448c5030d62138c44895ad11221b5c38487590ebe1bec460489191221ac427184232f260c5cb1e86930966111497c842d08565f5c381952b01c6008c01280ad02e61a7c317873520560d0abebcec92a794be670a8fd104de401a448c6b109c6108c7a583d911224be4ad6d31111565bfa97cc7590ebe577cb734891af260f64103956d09c61a4c259844511224a2a91dd31108a129362c58a4c862f5f5c18b985125f21bd42ee86b10bbe138437b83d70dd6589c2119725279a56b4118923b2ae65bb42d457d7862e614437b86f50dd64be42ee86b10ec21d6c2d384e1279a08bc11883d72c4e108c22295ad2ae60cd4a348173005a497c06482b4ab5b0f5cb1393cd068208c4c2b523b83aa3da218bc6b130a21bd42ee84e130a21bbc37b86b125f20c5c1eb86eb2c4e1774211972530c90c5e37b83d70dd6589c36586f50dde17740f68e3109661114a7a97252b5a1db49e682312ae648ec18b834109860ad41d697d724bd56a6ad492fcb0d31cdcc34586babbe5ba2c34c2310cb15ba631782832dd1619e2e78414b0c30f0420a55b39cca56cc74252f98bba1ac497c87010dd6139297cc6b10bba618497c58658eda22fc1075863879646cac30d72d30bf084c17f585daa7617a297cc5030d6261742ee92f90d1e1d7c37795db29ce0c5cb73585d8e224bfc366985920f9616e1d583a1067d6166a0494cd2425615e18b9572b0ab05ac0f25853a3de4d1c45558518d625c82559c5cf1565613e0a58172b09b16cc26456278442589ab86d70d1f0d1ac6358984b8dee1bbcc24c8c520f9611e2d384b0b08b108cc21c5bb09bd60d61119834ab1f0e84aed525d87a24972a4fc473225924de0f6958e8d631ac4a4f89370e061c24386928b300b4dec15184cc949b163452649378a06527c49b980520a20f5c383875f0df61d94b0b93cd03c60794110807102ca02bc96d8423307b49a4a6b5805926e527c281810520a21774383875f0df61d94a829805279960e6afd8204b02b173c2f45805844208bc98381e2a997532c899845b2291589e11282b0ac0b532c73295b388b239baa65c46708e6449aa4fc6b12c0a56cc38187090e1a60e4a6598050b3e1d841a1962702da1334a95843324d21844a4f580583ca078c0b6927d099a54ac9bb9269117e1db2a65c3d90b92532ca5455b38a0658143c986b1300a1a8437d983d243a610c2be87612c4e56ccc0a5843a43a07940f1816d282649f48279841917e1db419d928ab07f0f0c459583d8bba043c26f91a523de41f2c02c71130721a3c3af94a90686589c0b69804b077162c48356058f26581449b5839a6f6604cadd84ccb06f4dec266583588461a0445596ed0c5d24de49b9830b067088494558319c163efc1378fb4926f1ac428186d70eb21d7c37d876511833eec7058fc31f8e3f147de8fb51f8211dc331863b0e32071c34b88c1127624dc42983830afe21c43a3582f9f6a382c1318f9eadcf1a2c347875f0df6576c11383b32dcd4d76296935cb05b0efc459582ba6f60d0a7b1d47d1ec64dbac14c6470c960cfac13c6fb264a1322c12c5cf07c6104ac11c58d0afe2c62c10c3e305c160562e785e710fa46445348a71077e1dfa358c5090d6249a471886930b4e1d84c0a90510e060bbc26784df054617741a197e125a5607e2e7981d87c6606e1e18412ab5b014cad658158d62142434984ad301b4c8c94546b18d62603417795eba42257aac06c6b10f26581617f82d12bd71c24b7f553d8b1a2902a92c5cf2a7953769918e208d63142435885a70d2612cc388864f29ba58124d5d2111c410c5618a95ea8d63605422184230a121a4c38894dd303a12cc3ad87611356) (ReplayFast.packedGroup 6 0x5a663ec9556a5e75a643a88313067e380c19f83a9074e616c8a6987508aa43948ae813525e55a66830987504ba5a7485255658eb21d5c324875d22434454b4c9120a21f4684a174e998d1e3a645408c370eb21d74348864b0c8a192488795652d324452ab2cc3d070630bc3a88c410b0244d483098710a7209747468f4321ca42940219873267d443e34786911d3230f45408c370eb21d743ab910f070630bc3a8956518813a663ac87570d221a3c5408e9918ba0e243999120a163441c19290529d331d643ae87570d1e2a0474c873321620dfc625875118c255962c0916ea16344542c5956518c53a663ac875d0eae1a3c3248a810d22192c74c8389222a11a422b84712162443e3ac8757224142c672f910f208e442c194806f1e66010c282809c9d331ccc89a91050b020e241bf8c610ea2312a701c3a1074622fc455837095031924322868f0c961a443ab875d0eb22a0470190b11d314aa6830825d21493a6674c87590eba1a3c54097d530ed3a663ac875d0eae1a44325868f0c8a19245408e0321623a64c32873318793a663ac875d0eae1a44325868f1502619461e9565255261dc2bf8c6722421d441bf8c509c0761d474c98830a665f54701907104d24482701ce2d1cba097471c91fb1c0606fc0f18b22afab162cc364e99b0fe61d4a278e99310a31a45ff858f22c6078cc3288bf18866204bea58858b162df4c3297891879620ec428e6ab10311c423290fd04d24122c3cd8791c5a097472f5879ad7239ac45584571cf161be0428e82b0db559495450b1b0f642c2c35d0f501460f4c18155a5b0d645ca9e5d44729014aa6a318abca2c72ca42c58b22a163133409880a295031d6405187590c96191454098791d2a56948344e0584ba14cc8584bd3ac82139a540c7590d221d7433887570c2a192c34786450c9261dc3428e050d522f4c54093cb22c614cc81351638c92192c3ac9053220e097413490992b4a39aa540c6a92552458cc408a8109e261bc39d875130da2f92c40c6a90b16458ac36c3e730bb173cc2e5163a8c62a125e9d86d1d32619412380a305e22f4c275988130f6458a5e9cbd330df15fc5fa4bd397a61d44b3f96dd17c938163548e0530da3a64c378bf70b1a2baac37c58f0b162bba74cc51b0f7d381635480a130de620c74c8e0514853a660428e98b10702843548aeb31062a02c37c0a107a64f2c17598872aca6224526988315f261bc15b84d12bc617245829789159161be27880b301c22b241e7986f03f56226a318ab4b10f0bac0509881b10211c4c42d05304d2441ac41c0811d3339ac2998e98b10339ac7168e5f08ae097473c92111c7561fe17b93caa2c744c42999162b0fb01b49095069a23641a412e90aab0f704d40515879a0d209a488d47d18fa222aac3ad11530ea4182c3bc64b0eba1d6488a906104d2097474690a521ca5696338806d04b21d4499486490c8a1a4495e924904965694268587584d23a32c39c24b026a1332c38d06104d24452b15c01d2c554aa63df851b0b8a473c181986527860fb4c38945509a22304954933103c94f2e1e993ca9c0b38140e38471220d38167358e5f08ae06fc73c88bf1c0961c69d08752b0df1f743d486c30dc961b606c82f7056561ae8b48533226d6196c2d947eabe30fbcaf8486b8bc621ac98556678f26599ac2bc87d30a31f648c8952d2a2202ccbb05781861a5e02c25c507244d61262e783c30bd221ec43e918f232250bc3be873b0e521db2c20c3c30d5250344e9583ba43217aaa1bd4250e6650dac1ac073241948ee91d84e2b0630fa4a92580d846e08e4008861104b14a060f59280849704c4125571f87aa43d2b73c1072e3d51a618e94688da31b4414341578832055aaa3c3e72a8d4b9e03192e69f1b01c47c6547780f251dab50c58b0b1a2c5aaf5c3e7181908561e095ea815b02b4288821505f603640a054dd81fe04fa927c6472d41085610a86f70dde02b42889849027d486e2e7921b0bcd21162b18e30842b08540568845024e1c243818511301a1332422c0ad0a22085417a924e8d5f4844b7f4215815a14440a080d7015a144409f80fb02822114a6e82152dce1bec35786b5098a12ccc1a907cadcf108c388868f0ebe1a2c34995c308a208ecb7695e306861a7c317802902e5211605685110282211437d96e6908b537405685110282138c07d810101fe0854388868f0eb21d7c90695c30476616c1a1920b23ee1d3c42258279cca11ac7425819867e4ddc19e577d879a1df2a6ed4dd0df602b428881412dcf0ab494554dd815a14443b28710a8870f2c0fd4f63832e4b0a4d5c3a106e908564d5984b042926ae10a86f72885085605682151ec6049c17d82f50e121c0c288952b099a49a499189aa9ec702b42889793042a0bd4271921105f61c2438194dd099108560568f630429563e9dd8baea0a336042f34f638a22036482886b9099a0acc349937a842b02b42888f630df61a4c345868f0eb21d7cbbe80ff020203ec90996e72b1e0852b73c68b015a040407d92130d1e1bec28885d92dda5414b7383a50d3e18bc11097d79c123ed210ac6930eca224c10a9269304d5df6bc9813b0992034c2194f63815a14443889443020203ec07a8f6302820794069816504ae41f27b1c0fb02021d840a082ad0686616c83e81d51ec5510ea2180acae4b))))) (q (q (q (ReplayFast.packedGroup 6 0x11346818453192615848f6806f07520edcbab8c9f1ade11d46b84c9fa5461982649c44d0cfa114c649937b1b352bae2da8d3115d6133a649c44d08a609bc9bd8d7898e71a5c36c86ac8d0336748a68d6a8ac31134229937b1919113621187750ee608842b0862f089a08842b0868123da11ac237847308a631cc6428265191531de3868ca498e7088421183b9076e16fc0228ecd047631cc94f92c502a200b4068941c98e736dc09a8d708cc34b141a04561a3da11ac2378473084e114c1d883b70096324c89d8045253e45bc6be82651aa5012e32a86510c6e10641d883b709aa012c02b807900f601bc63b8c85192e32746508c730cc2134c64f869705824a4465183710ac14a4610d871906ba183c92ac7eb0499012e32884270b6a495402584d0a4ab184426a865108a231f421183b9075208847669527013e04d405882b5005a4d7411b51ed9a3619f6110864b22ad15863b9867d0ac145be8f494e9115545ae6e68d9b0a72332a340c7750ee6108c34044378a8a10da8b4c4b90569455e3ba877308465de28a6c7050eea0a94b4745618ac21d4a89ec46708e6364a89dd13b1b3211ac6db513b88de11d46ca51378e9a15c289ad13508be11ac6c951359b4e11646ca512ba25611642318d98a25736ac2378d92a243166c2b84da19b5a366c22d8c9a8c6b18dc31a8da089fb18f499384fc9d3701b474d50b1a8fe05e2852c793289942661ea8200a11b15143348746a0e301942a6843e8003115431e843b000210a2834c66f0dde1a52829c6db0d2e0a3c356503faa9a0844ba34f838b8a4a427c0c3d305f210427a1c6c311153a361e686a923e1184e30986710d2939e641688330fb246444148e6b82f64c2a716c15d2aae38ae8f38e749c0b175c1f781f88fa3128c99846fd80960a8c11d86112bd11bc6035804325910a1e7c090531cf1086622980390ce21d743ac86951c0a006400880170432011c71687d12426096471595750dfa1bc41434e2d8eb208b47028219008e014c2b54e2b9c5638b48a6846122b938b62328477228d38ae7468e8308ba39e22b5d6b904c6097471642199c0a005c00c80390ce2114c34a87570eba1d647158e6b0086086499487490ad655ccb7484e50c5e3d0c09586ff01421b44c05955f05fd3d0e86f90cd08d245bc29c8f42843308648a3912b08d24532715c0390ce2114c34a875d0eb21c2c71587d1207d38ae7028e2b08a601147c1503fa1ca435422b90cc9f0700e433886950e1608b43ac908504ba40fa715c0390ce2114c34a870b0eba1d647c14e05807219c422986950eb21d747158e051cd61c2c7c1cf83219a11c48725053a25611c48a64f83807219c434a870b1f0539ae8298e6b1d1a11a47415053a0a611dc2389130a0a744d4236915c9f071d647264f819f023a3422d91349f03115c2328e6a9c571d743ac8e051c564044771c4571fd9086610c913508aa457210cc43508ba086275fc0d7099938ae70280390ce21d743ac8e2b225645342348219266a4352715d2d7007219c422986950a2238143ae875920223fb423490049c0b00e422984329c0701a404d4aeb85464c8a3f3c2a32b791f8e3369254845b1d647ee4219a262115c8a340398c26192432586910ce21d743ac95650072620cc3a847108ae61e4716875104ba5ae473c807b04b100e63ac875d0eae19143248039226a1064ab28e2b0c9618c4338906122de45a410c825d007e0c9435186a921ca429411692492d3a1f8c8b587512652453439586650f3500e6ab28e2b0c92192c34886310eae19c43ac8aeb0d521f9c89e9053216209748669099257a092c92491fb2d3a3b8c75f913b1f021d4402f8039265208b489587e30a8e1994919843e8fcf559430986490c961d5c338875d0eb2380c3a8969d1c0a1f9a701c457265214cc8ab4aeb8c261924322864b0ce21d6489b906908ae01b412c91530ea24ca2540cf891f42097c7064807807e08b23f3d05320e214cc83046139c562a0432486450d1e192c34886310eae19c43ae875915d6184c70188070fce0e0c6154e038ea238ac3ac875d0ce21d5c348864b0d1e19143248a8115d6184c39d88071c7230e2403c6910eb21d7433887570c961a3c3228649150238ac57597cb0c2730c47018bb90c2644841c68b17031e553c8f68c170daa0c1c4034e03986231141bf912095d7186430b86150c622bac7018c450686578c19087e7070e2c5cad286a917da4f341eb82b7019a036484683070ea60654aa78bb89c071d441898c592bde0cfc5f68e030d5245a48a990690a8e47ec7c14aeb864218c439d96990fce0e0c1c78b0f0ea20c4c58f95ef067e0f8c2e88aeb07b21e2c3548ac9220f23648c895108fcf441c88d90470d5200fc3f356998686054ca54986d2d3157e61e195f8b0db0e0c8905699ab4a1aa4a498b4516d20c4caf75493a2fa4bce3ec8e99905a60fa73ac57f2a9138e61f185d1292660fa715ca810d1e192c34887570e763a641a181532aca38ac62e838f07062c8c62894a90ea22df463383e30ba21e2cb4c88d89c571d643248fed2aca192c3ab8e992bc60d0c3ac86910c92186430b92f308ae11c4299986d1cea38acc3c825d0ea247a471c586db0da01b4037909b04ba4162c36c043013a3ab4beac0c728394bceab28e990eb21d743ab86910c961a3c540867125e5) (q (ReplayFast.packedGroup 6 0x19fc8fd82351d8a336c92482b919c64adc6574235800e197c122884911361a2411a85330d0108d636c85331b3e49246b54007848a001c33082351afe371c1378265192e35546b8867f229a492415c8dc31b8a56a465942358cc2001c697875b1b1a09bc1328ca3046a358a21ec6f9087908d62518e9b026a33da017d74502ed001e68a8661005e001c22686370dae19a4122854b04de1a2444a923310ee08d463b8f768a97363c3868d68846b08d466b402f9b4a001c3868d6a800f152c27f802f000e0ea41d887771a421bf42fc8799081610f43c18d4d04ce322a3c1c26519e51dde690873b07620edc37e823506ea33f4122823504ca1ddc1ab8cd68eef1cec2dd85bf086a15ec626854d19b2492466d454b89fe001c39d844d086a09142dd83b1076e16fc6e08dcb1b06152c11a8cdf0af60dd4972454b9b06326c2a582631ab11bf66bf82651ae210f46aa454b9ae610f63ba82d30a9508d602284a3253d00be003844d1b9e375c6d28d770eea00bc30886d505a608d46b2402f848a00bca388839246621dc67382352d4a359211ac2651b1d00be017803b04760a8c65640078cc2001c11a86d91aee45346e94235889a001c39d87690cc2001c3348245270a36946698637007a31d2003c0071a92001c39d844d0eda001c12286611b864bf444b91eb1b3218dc9c28cc9007a10a2003c6610e761afc2268435046a1a0c12285bb076216d42fc87610f3210f43bb8783000e2f14b9681f905a21bf426840078cd218d434488950836128c3c2869711c609bc0038d8a91c71a5c33486350d12225420d8ca1000f1c64003879a8f0b36141378c9c8f070ea41d8840a8eef1b6468f4661889a346a21ec3a90762198211ac44d0eea1dcc1108d53046a18bc92d843d0eee1d846e747778cd2106c12287770c661e0a3bbc44d0eee3ddc3c2914d04de36123bbc019094602743b081351aed10f611087730eea18bc00c823d24b619a4226841b048a0ea41db8d1b0c6a1e0c3bb8341087a1e1664e914d1eed1dde122841b0cd218d43bb87838db2238c2cd8a2e8eef113403f8f770c63453468f443d8946076404f42359aa6113412282210c62185c3288655046a347c36c8d9b1ae645ac027843d193600d491e866929fa32d221ec4a303b204d40504235889a354c32a86510c2e18c43348245075216d411082351b9236746e88689112a48cc29c8877256e33346708cb7009e07540a48071005a02ac1039224846b1a5c2268d530caa185c31886690e7613a421a841b048a0ea42dd83b70b7e08843bb85430af61e142fc859b0b3e28a463487830bc621f48c89425187a08d411897032c522fe4bbe95792502210cafd805708791e1639d87688eef1a5c32a86170c62354c334844d09d2106c12282211b2a31bc6e687190f061e146e785f922d6013c65a88432562087410f8a390eee54342f14cb58e760ec41db8877256e337c65a807103aa052493981ad0206484c1b94d958d2e19a420d8689112a48cc003879b0e321cf463394fb09463282003c6690d122254919800725b9354e334873b089a10d420d85bb0b7e37046cc85711aa619543b64d538c6e09143ba8773044218bc4718dc31a9345346b84c759eca10a2471c6d90d2e238c51b873d2665113622684a11aa635ac6b885350a6633049c28d74889b11346a9807f18ea4c346a44c758e0e35da226c44d229a33da226c44d0c9610d42dd84a5273a35bc099904309cd04ce1dc83a9026511362268ca1191a32943b28533192d113664693850ec631d429a8c96848b0914229937a848b09142268c7d9a1231f422d8d029adf19bc9c94d53993e16d48a687e709a1327e2da84cb055a1322649d13d191e11646464661a29a102a2b0c701082109162268045048a1584bb48661193e36b2099c133026a0ad2330c5612eae0114bb4824500da198422c8d1a8cc3366c6a782651af1158612280690b761134270844d08a60ee41d48661014204cc09a8d090ac2116468191692645198612280690b76008422687750ee608846498d531b5a192c330862e9aa709142268c9f80da35441328d7a99270914036856108c61164649826507520edc6aa8d4f03b2327a649c3a9076e324c0ec8d79193f4a8c1a04c93889a114c9bd912a8ac3158468d824500d2113422985bb0c96545a2b0c24500d216ec22685611a36198633784e68ac3091401087750ee60884317864b1ae50916022844d08a60ee41d4809d048a108430b861f047608f42b09331026a0ad4330912b29de37046d684571b35198622983a9076e19843b18d1b192611646844c938842340a2b0c45307520edc2b091350cc21d8c6d68d9b08aa36ea122c453008a02741dc83a9076e09146498d531b2a327cbab4d538772114c022809d048a324c011844d07520edc1108561258a354c0689391046d354e0228453077202741228c930b6a132a649d331025a02c2122c04508a6027422683b907520edc2df8221005a354c6498d95266235bc7568245056a12e46b88da71b2614d46634da788ae35aa6cac453089a4dec2b04c938b6a44ea2b0c561192636ac22a8db6992711a422b8da68ac3364c6ca845d1b31113622985b519261584766844d2277547c6bec1350262133a226c453192615847668505089935be1dc83a9046e08f432882b49aa74a7c9628150889b) (ReplayFast.packedGroup 6 0x185c20b80210032116c22b8ca7200a404470f82190ec640a48138fdd0c7e1c646b794ef013a027c94f9023203a04b40d98f611da2017c1ab854d0019329e651845708a6187c30b876511c63ff2651c4530c3e185c2108c9f9fda238c7f04c9b807e108c2108c7518ee1d946478fdf08ba3f8a647c46908aa3fc263bc423084231dc7ef845f1fc931de22a846b1fe531d621184211fda11547fd4a3990e2423237ec6fd0846108451c4c7188e65b7a51cca391cc211747314a3988d2115c73646fd88e21bf2471c7070d2920e64719556843f1a1c04286e502421afc07294e6843b087410f87f28eef0bbc9b045f387a2429201fc5f3007e20e451c87772f121e1443b8c7518e207cc211802b003210842558097129205cc0ae8f3e98eb28e43bb803f0be607cc6388c751dea169c8d34c7582ba169c4a44c7194721ddcbc488770a1617ca2f6c5ed1a1a343c57590048eef1ddc2f94c6f8d261be25e9c2f126fd28e601f98150be6108443e87d9232254b4a8880b30d425662487c50b128520e62f984ff121d1e0e41c8783084217c42fb8d031a024702487c03f107310847f047778a2620e201fc5f3079e1ddc01f890f0afa166c2d085a7146625242938a3895d717d42f791c09287108c2ee894294735b040ae8a378fb6218429e494381fe1382487c7770afa28e443e954c89fb0f44208403f8be61ddc2be84e9079e07cc312861f0c2e00ac00c862908425e24514887d121e169caa6817310ee252408996c102ba1f8446995110d424d7caeb86a909fa00fc11d8eea921f16843bbc4e90846108425486930eed24261f183fe8eef1ddc2748421084612ac01080191212026448788398b8a20e2487c4e90c4a187c30b86292ba62524312861f0c2e18a421095590fc2234ca8891d50d424d7caeb490989d2108421187770956025c41c85c511af5e2443bc913015227ba3bbc4e90842173cc2b84e90842108c25484ab0bce1ddc349883b8afe28dc2c684f11286025c48747778eee0f3c3ec91911cd51dde27488d9084a4a5cbb6935a8be7108c46b8a2710ee24242f984e909e228e451788d9107249a435f86cf139e173c1f4878c8be7235c51398150be621f43bb8a29107528e6274842130a1238e8eb951090ef235c51385f30842238c7f18a2910fa21da514c7d92322555c29c930a90ef17ac2f384e910ed238e46b8a270b1a5c9449e959d1345235e2e28501107121ae39481532c3917ce2be85f28bdb17e469685ec8be717cc43b89a303da17b4435487790721714435c5cf144d17ce46b84e910ee238c2f6886b144d17b62fc85ed0be634bc8e048e389d221ac51385f91a5921ae2f3886b10fa1f6429c955690ef21dc46bc4211072171451398570bcd21de43b8a270bf21e0a43bc9a3079e13a42f5887d0fb210848c895110d4254b405996c1127a167c51284d10b6221ec8c791a5277627fa41dc4211fc520e621094d709961a8405987e9ac6654423c2c5330a6a58723c1c4211fd91dde8c887d9261614dcaab46fd8846108423b846522491be628a95ae8d3b438c2a68f7286f30de42358f6485cb1a6c34e82e48d030f54a26467f879a46e231ec63d0fd118d631a90071ffa117c7f8467d8cfa3d542a48ff88cfb151c2a28f5e8cc3198477985331df5198629b85351fd118d631a8fff08c63fba31ac47508ba3fca318cfbf04d63ed22a5d0d904d642da27bc4551076558a099c49f0c9221e2003c1331a1e001c02986572405122eb7992fc846b0f3c8e395108267001c2748aeb19ed012e36d92be800f001c2748c9e800f001c68784f70d42012c11a81331b5a122c64d41338c9619f464784a5273a35bc09986311b5d08d60258d0f000e08d46d6800709fe152c9978d6c8a9735ec33a82631aa108d633e8d1b0097012c11a8d0e848b01ac9aa4235800e34242698d208097343c34286351eee343c27b854b0db2197431a804b04de33f2025c4f70c66091446b8c8d09ee18cc12291eb0fd231c498f8655046a012a31ac0070916364c6b681350c62128c6d58535198e4e142998db08c63011435f85bb17a5122e2268cf68097325c245804a8a97001c68444f78c6233da226c48d026a3b3221ec063022e13da21bc6d505ae138211bc06325b9001e0038c9e8003225c44a91eb2466000201dc6932b5d001e003844d0076366c11b93850a6a332a11bc44d0076366c00385331b9900ee32f803b000e091411b8c8d04ce353c6b5843d229a367c6ce92fd112a48cc95a8ec51b4647ec66e4237846e1134003803b1eee453421b85331b1510de2da8436846f1134003803b0b6a09bc7bb914d046e10de32a931f09a108de64682358a66328201dc44d048a011411a8655270a08ec68d84370c6e08dc6628265197e33048a69249054633346678ca725fa00ec8314437848a11340038d1b0cbe35e434082651a9e35ac9248d9f25fa22549198ec519ba47ec21b8da2846f14d40034235889a346c11a8007048a197c2a58ec519ca01146c582651ac235d48fd914d026a49246e89301046e37522a5c2451092226c6c582651ac235d48a692491ba24bf46ea4235846a0ae6679826519f908d6003857d0c6a08d4226876c846f18d4022824507520edc97e86d9256e1a5c44b889f0572074c1a0823705121ab215cc3b1076e0dd465782d12b4508d632f8007048a))) (q (ReplayFast.packedGroup 6 0x506a4d7c5c92921105e4d785fd0b3e169c5198a27140e075c63e8c77082e14e466587611a01105e21084171fc131f621184210ec61d7466585391ea63f7c2a68fea940f17f42d38a270846108463e861f0c2e008400c8c9f0a72281c3b196ff29d64d349454c9f8c3e185c21184211fbe383c2338461193e3f92692c45b1c2d281e21184211c36281c7fb49af8bfa008400c85a7013a26ba665c42308423d747f48ff708b2153480a875d2049281e22d8fe8935f054c0ed85fd0b4e289c6658a1d135e063c5038423084221dc1be8e0d1f96116c7e64ccb9a42332a2a9c8db0f4e5f442a94d2182a63b4a68ac5a70bf9344e1e194109a1f0f248e394249a1b025c0f24d09a39246ca683c3eb06e1340e17e84109a03108c7fd800d08b24062673d1e70bd533760ae894899a70fa490d47839a5e34b48e045fd8c2e18a43c183210bfa1ce439990268bfb258446b85fd143a0a1c507878308461084a1288d110521e6434984a909d260522fec7830642235c30f861700420064314823d0bfa1ce43998fd91f3209741158fc51f5e271c17592128bfb334c3c185fd0b9e00fc66e8cdf99ca17a266ec423084213a425584a9012e1a4c41dc8ef09e226222fec7830b9e1ccc6698783064218a430b87392cce07ac1e48d250efa17f446891c11052176441d4cd38f060c8446b82870c2e18a451387390e664034b92955f13451e0e1438783199e0a1c3c1921d13c531be8088fed133314d477f478398de00fc6698cdd007e2624211842109fe12ac254809711de13c43c189991f75337663789f38c4a185c21084ff13e5334e46b89ef19be26024f9ccd3302526f67048a809333189430b8421099225ee26582a90d7925864bd83c311ae108466e89ef007e26644b089e90b9a20ec43e91910efe1a8467389f30d5226f42e480e109a1339e66e828713c6235c4f7842308421a4c25484e930913396be3887c99bb3374671c389072133764bd88d7105a464466e942513dd33764198829105a46444bd899910761734a1289e890770a1c66e84230842179c2f484e9107612aa4bdc999007e235c671898112f62bae2e6983f106620a42bf85e690775c94211842109d22bac41d4ce3b0421ca400c94a90c2e4fbc11d4cdf8642235c1438cdf144d338641a983e99bb2894b92954893330f0c01f8cdd07c610042118f63105a26648c8942513b133762118f6319ba0f0c01f88d7050e289c4c095cb2e8e20b48c8942513de337e43b809730a933761c185cf078633724ccc4231ec6259c0b5965d13313376ba3882b231e50bc39d8cb299b7173ca174cd9a432178a660c5c91981235e2e288d699af0bac8f14cd3a3021af2667c03f12e5333639c87708d3b1a748674ccb807e2602664c3ef2715331e0c88572998300fc4b64cbf875a102a65bc3ed248932b600c80210139238e17e88ba850f0a1c660845d197e238c0068cac91c70a1c6608463197e32dc229861f0c2e10844718fe49983108465f84231fbd32fe143845708de11a4211800d1fe532de143842308423b8c7fd45ff8b8e17fa656c423084232b48948475224932b6231845d225d329e2d88204850f108c7f880190042114c143809d0842329c656813521c211648644ca7803200842298287013a187c30b84210d2a32dc22986170c3e329c34a4cb7996e04ac379923a996f435c22a90c8995f401c22c8fe2994f00640108ca7050d32b6656912d08b24562656c45f08aa44ca653c51101391bf6970853c8cd319a483842878842108c6538cad08a6187c30b86950846108437e8ca7195a1c1c1434cada996119423d84712251329e37e8cad194e1c1c65b8423084232bc22b84631ccd329e2118421050d1bf637e8ca6996f108c21095b2996b616c9054cad995a108421196051d0a114c30b861f0d2932b630b861f08a6108c65a8457195932d6210842308a6187c30b8e611cca118c34a8e669967108c21292f0995f39842378e70995b11bc34a8e70994f108c2108ca71cca39bc22a8e7a994f108c2108ca708c211b48934ca788461084896845b227d328e1f5840d07a250944b04c8f884a173c1f385e910f6463c9dd878b12f61cec2cf929295d71a4c25445fd8b9213fc01f8513130226242fe8423084212ac3c184a8916b0fd48cb47838d0a01fc211926925ea1afc0728783116a23ba3c1c12b1f7517f627888ef121e254a289c5c5007e017c28985010bfa1e0c514c5a111af1404913478380be25cc2e386250c3e108c21285d50b86610c27086d505ae33da2fec05f007e50b42e3851f12e517de2e294d68beb1754a8245f18e021c3415845bd8baa170a289c1eb12e6144c2de85b70bf9017e21184210be100fe2118421007e017c2f8c7830bea17c46898d0708aa17b22fac4231a12116422a800d1a3517c646b8783084a17c42fb85ef0bea170a2fbc423191e003431a45f1884a17c42fb85c291af1e0c2118ffb18ea115c2f690108f071e0c21184211a063fb47ef8d0108ba2bac7f1405f807e114c21180210032108464d800d00be3f7c7f08fe508ce383c04e8417826a3eda02fc03f00be326c22b8417145221f42f588d6882f00fc02f8459193600342828ffe80bf00fc229842319363fbc0068ff308e6384421180210032027409a8fb8801b114c30f8617084600347f788e31ff5003665184530c3e) (q (ReplayFast.packedGroup 6 0x144c0ea84259312173c31240ed8032185c11d84250c3e18a40768d150d2903b60108019251603b42fe4629801a006430b823b0c52487439c84e90f26599c3718f9d198e3f7419289e28dc7409c3868fc48c4b00fc6654425884a00840158019004e0bc412b82fd001a04d430b823b0c3e388428b86948ad7173c45645618ad63f72263c10105c51096006850b084a0034274851303aa131c1438560898f109400684e90a2607542be84c71382173c51785f7a7ba19fa263c6170c3e109434a944f13121a1c7df44258a2200362118421001a131c21280970b4e12aa212c4250076108421185f71c6a413a2fbc00d098e185c31485c9235e256a263c6250c2e108437c85f70df2131c0068421007e255c2e486e309951be6263944f007e255a263c03b08461084263904e8dc7108c01084210d2659dc25644c78dc6003437d803b084649a421084c90d42138c971800d0a2607540108019004e038c08883d507da131c37c857d079a254e6c0954c91f31a4c38a46fb884600ec27192e3084204942568693136d1b8e36b84c6801b0034263c6250c2e1084371803b084649a2212c6250c2e10842fb400d8076108cc1e8953001a1a8428981d511f2234441484250df60bf467a82870afa04bc26391c10b96179a4b9d777284d254e01d84230842413a47cc77f2a220f344ab46fb801a00ec21180190842009c071904e801b04bca5185cb0842604c3508cb7084a0a1c2be851303aa1bec276800d18ed1bee47c83cd20a115b6211842113021bec4a944258a26075409784211382173c1e6803f12e6604ca5186a10efe23444148423084a179c2be9725196615b418b4c8787aa509a3e8c5cf299104be01d8423025e610a37cc6f90df61bfc208412f8a26140c097828703aa1c1627484ff0ac3270451785cf1d1912fe0038d3d1a7614cc6a2412f8b7616d409787650f0504be6ba83a90762189430b812f097e158435e44bf825e35d42da842109a235cc00380211a6609b43e88c86825f35ec6ba85b5084204bc6c1870509a212fc71a47058c4a185c38286bc897f16d441f84bf1a3d360e6ba84ff1af635d409784210b6a1a842688e35075200846c192cd0409360e2108d750846324c4e086a90a0628ba6bdc5bb0076539a6bac03b308935ae1dc8d6a9ae3117c23c8e609adb03642654d53a0f23e3a6a8c7910c0100ee01d8ccf8a260752651c52702be50da64dc3f303f126362d288d692cf15fc2f1495b8e72599a49ec58d1279254e898914708b63a0a375c3d110ad087e1f3888a807700ec10f842112b6254cc0986eb0dda437a4adc03f043e173c01d86bf111617a41f183e907ce21f44b6895b12ce464417987931945254e281821e80771084274898d302600ec01f84e91286254a45ac0fd116900ee274821f0d7e23bc276803f12e600ec367857d19a6256a4c8c3d32f09263664d821f0d721a844c888d923221dfc1e6898c9323173c10f86bf0f1a0fa436789909937087c35086b91936333c37586ed1db635446a4cd490efd354610f86a10d72326c66786eb0dda3b6c463918f043e1afc2e7878d07c60fa436789ca9a930f0c1e689be999f087c35f89570b9e0f34367877f12b6231c1f49402996f10846a4483b87c21002371c6bd099117de6678d50843f187c31286d5043e32dc4db861f0c4a1b5410f8cb70c2e1b8c2fb86bd1aa6289a371cd6d03aa13c430f86250daa087c65b883b0afa1afc2f588810f52289c21098130d421b8a6b6c61f0c4a1b5410f8617084610846b6810125ea132c26480d90d7935b6312861f0daa087c65b88f49ad7001c1584d63a4aa212a10fc501043d324e6498da0843f187c31286d50a0a135c41d84e909fe084c0ea857d0bd622043e387a911ea268c109821f136d323e64789669ab3001c1dc83a905d60ac26a9c4210b9203842654cb788461774ba549f387aa51d248fc2eb196d20ee312861f0daa20ec4f9891e999f1af4c09491f84260a1c4d1483b8c4a187c36a8287199e084c46b8423084213fc255883b0202025c6a585d9234e00ac01081a9250a247a41dcd5103aa354c802803f1075354e90b87989aa3189430b84211c6a1af42664d498b9235226a6c3d508153406a1289e298ef31dc21184211fc23fbc22c8ffe99973a344ab4cc7884234047f64989807e262251ec03f12b523be01f88ee944f00fc4a94981884610844c094b708b228762338e629303108c210912518e245024a4c3851ea1244e10883fe90ef0fcc0c7936e882f108c212859f0bb6331a1fdc22b206d08febad93ff0a7d07564c0887703aa260448989490102008400c8099047e287443b8389078628f420b83e307f620bc3ea81d10afa0a1c513869329e928ce2c7808703a125863998efa83ab0c8411f8a1d082e185c31489611a2a167c513873914661ccc77d81d51995352606b84ca93df1ce44e3c7331f3108fe6a489ef147a105c30b802b004200640138d4d05e60be412b89c7047e08ac7c48eeb071a38244a481d90bf9353645d8a3c9a9328f419088e310ed28f651e8981807e260466ec4210b92035ca534a3d947a33744e388770642006430b823f0c4a1af4354822b1f29337601f9181130131f62828140882f105c63e8cdd130131f663e85b50b62528a63ec4171292054c0af8c7c993f172406b820898fb55b44f74a0787a2) (ReplayFast.packedGroup 6 0x358600b80290eae05e43304d55802e007c04e84a70cde189c92b8619266a4b5c0148221249204cc181830905ae0f541e882131aaa1d5c85886611a9f353c7c84d55802e007c04e8029044e08846a28373000606c46aa867d1a9d35564e1822b13c9353e7f18fa71fe213dc7fe469b826619bc3228ed7266a124c34d4d49aa261f3234dc69b0daa25ec16b92f4811f0254047802c9a8b4c1494b4d3d8ea2065cb704d3b8cbe18dc22c86889a37099498d4d15815601240064d01a32e33b61d0820699bb01a409292cc939f186c189861d0c22273a66cd323301e1332668d5b72971331e34d86790c5d15561f185d127921552201d0031d9e046470e411d823a100c0fd42358fae231c6654215842a331c11a4ccf885a037426544238a024c3c0f585d50b8a16842cb85a5097e108c2e191bb09c23da40a783f32d19332ea969511198f02cc350953491eb149c2e68550876f0edc1d4800711e933062e29422832706240c981d4801b00348cc4cbd801a57c265bc00d307132ce0069816995b0034ad54ca5801a5ba205ac00d016932860069806992f0034c014c93801a5732647c00d1d59323600695fa99170034afe4c85801a5bda640c00d260d31de006957098eb0034bd24a3d801a3b1a517c00d2cb1289e006963a8f0300343c04a25801a55ca510c00d2c6128560069652941f0034b314837801a20da4ffc00d25b527e6006927a8207003408149e9801a57724f1c00d2aa927660069430939f0034ac149cb801a55d24e0c00d29b526fe00694e0934700349ca40d1801a03424cfc00d27f126260068f8c92db003492f462f801a18ba016c00d005913ee22f84fb046d04b609696409287013c9a7493580ee082c1b691f6920b149ca1b48f5867a1ce225fc4bf0ada09ac67e48efa3d6558a448c5cf118e23448c788290f1a1b742f4478386fa5d1a328c2ed013912fe68d8651097e192438fc04708651b06b208002897f346c6978cf70e1219443b2875f0d8212fc38f87830a66362c12e8d608f0735fc12e8d548e3f35e412e8d4e8d8316d433a824b2a321a5432484d08ca3346c6978cf70e1219443b28c970ebe328436086750d2a19242998c8c8d83001c6408c8b04ba3212328c00719da09a467e462d800e18b469c8d45064e32f2316ccd1064a0ca466245fd966a5e245d345f58cea5a722f8c12b2c8117b636092b08b4701b430892128adb001c676451380ee0dd2211c00d0b8e1754082842307620ea40fc887323320812211c00d0a02171c0f585d50b86108c06e927b084b052c8e183a10409108e2e384cf099652cc8d44421899e52cc265441589e2105220bc3b3074a0cf21dcc05326464d849a14295814e4b42143c22b0529075600680c7302104be00680cf24f10086c1180208253003432894f88077005494c402b8e3e5e52010cc5f0b062c6a00ccb071cea2c22006c00d0032008468a89a2801b00640068cdd144d00360158513001a23ba015c51303aa006401584ed11e900ae229803b084610842819269195a15b42644019999e00ec21185dd09be13a401091a50032173c01583e3004261846474019804217f42be80210a26075420b800d2a9a21ec43e918f2322169c09784250f321d843b28c77003217748d2942513d24eec4ec40198e1a144c0ea8021003246bca3993db0b620eac8cb81f9025248bc448412f8042105c6808a25235e4eec2d891a513fd017e13f890e807f03f4a69402b801a267c0068021082e285401f81d50afe553443d918f005500fe010800d11ae168c02f8a0e80574eecb8b89f8804300840ea88d70bda00840ea803b0be9008601f802b07c6173c097857d050e108c010801908420f0c04c84ab09d2105201fc02b001a163449a402b801a607c01f8cc1005500fe01d842309d2270426f402b801a607c01f896d03d6250cb25800d303e00ac510898910fa464401f896d0b7617c41dc87828be316ec01f800d12da0a1c2118021003210846a486a1302614543c187070136324c50743b983d647041dc80070076108c1ed85f109bd00ae006898911021f1c43d918f0b9e00fc4b681eb0bbe1b5c74694210f3226fc4e5827f001a0a1c48289350c5a00ac01080191286026404081210246329407280b32ce527062ee8942936f1ceca8a49898076108c4c44211aa9a084401349898bce17ac2e584e909bd26061de838b07fd243e1fa93b291df1e6421248b58bb622d2143c90f11de0a1c00684250eca31dc2888798921f017c477cccf001a23bc507890f128700344cf48ef9286268c4778a269287177445a890f139e0f8c4a1812f2435250e3618a2f0a22250a4add1e72d8123be28b8cb68beb13a42fa442598ea331a013c3c112110036006895b144d0036a9f8027001a4604477402792b6009c2128988804f00ec006802711f2144c0ea84f104ae28f24b9c4f104ad256e8c0800c92af0fac9b7493d8b9e508212bc3e91e85009e00692170056008400c802704ad23e61f682eb23b11c167d8902105823b3a37dc3ef1f0118a629188f8884b4fac00640ed85f2028a006c0ed001a13a428981d50c52109237cc3cb2d8104be2be8287127903b6314800d0a2603b409794a303aa13fc38285d90b520a1a371ccbb04be09b485446298a060032312c57f19b1187e3b290288c2f0b444b940ed801a140c076800d09d2)))) (q (q (ReplayFast.packedGroup 6 0x1a543b749c38052263400b8171120e1e549d08619003e18ac11085970b421ce449c81ad0866026c70289df1bae23c24dcc3d305f21ae4b134961920e0f4c112822105ee03641574907931a241c49889db0c32005c014862b0e7205dc6ea4907931a005c014896102ee26bc4c689611ac2241c4734961931a186400b80290c5605c439c8cc31baa571c4ae490b91fa23ac0ad8960920f171c00b8029131a235c0bb820507b616842cb857d1216241c47e89b913e1241e00f862108a2186400b8433135e245404d890702be146463f49b98f22519a485c90b1372328c4e1490b8d5226bc47e94a1121535866b0851f0c32005c4c68433005205dc31587390226007c04d8791044224e44ef8dd781064a2449449df9c1e378429c8e1a9273005c01481770c3218ac39c893913be37560af89609ba7171cc254d619ac2044c4c68223002e007c11088d70b421d9404d8e209ba30c1c1594dcf8baa171c9e181eb131a005c014862b02ee14c410283a90b85330e4c68cc29ac3188430c8dcf1ac21a526e7c113131a373600b801f013260ca6e5c5c5099d371e3108619044608847ce8fb304c2097c80c8fc9266a387a662cf9d1fba0c8c6624dc58fb24644baf975c9b6f088c11393029b631aa44c549558d5225526d6cf151e2e14cc7884d398706275a683c5a50b8a0d1a496c223003e00a411383eb1b5a0dea15ec2bd1259332e3ec919119950dee11182271a0d068e111822707e6068c3a8837a9a6f0f8c194c32928493316192961c998724a4bc48916997305740af895c98ff31fc65c8f3b08da3cd265cc45b08c23cda63fcdeb1bd211546f6494b81065a42292c5250a7924961bf838913e9246e0cb92ca857b0af46e1895d125232e4014801702e2057477842bd857a32e4a2d462d87de069a194c8d3106a260215eccb90052005c6e1817118fe088415e893107be18b48e68cc51a720ca4689462d922e32e401480171b8605c448d83f5124a090c11181611e1d0af648b8cb90052005c6e18171003e18b41f783ed034e24944a583c703ce0c3411182211e66424c8238f7f06520d7415e930a92970fb449286270c421e4c931894b0d863f5a316c029002e370c0b88c7f0c3218ac8e683b70c5932e61bf8dc3070e24a263fc1eb1b8636c4014801703d605c463f892d12c6275c1c6815b198531fe0f689930446088463f8cb90052005c0f58171044a007c1bf8d37198608ac6db8d6711060ada6d8c3af03da36c26e1c0170052089c1108173067936c6111801f0052089c6d84dc1802e009483280e29b6f26e4490815b12a9346e97994b895032a040898223002e089c11080251b6e038c0f585c91b5e346c1f583d526960dc48e682451c1233f26d7cdaf1f69346e00b802501c61724111801f044e088417f830907e249d41b98dc11f12382468d809d1f26145491486ff0991370618480170446007c1108dc11c12097413596b69b83088c11096a70e123f726dbc22304423a94753825d1d5536c61b88dadaf6e0dca6d3c28f1f0d2a066d68a80938f08ac4e34a819b4e044c1118017003e089c1108a812a6e02626d6cdaf1b57044c00b801f0442088c704809d016636b40898017003e08841118e09013a02cc12e826b1b563ea26d7c22304425ffc7cf4dad9f0a09947c98daba5ae48a425284cd0dfe1a6c8274da78166044c1118017003e088401296a715024b5c914809d1f6a12946ef811105ae413a6d2c917017a24826d1cda31bfe3df40e08ee89b47368c6f681bb1e51368e0db81b51ca5368609094c30bd1367e0548ab49a9717642208d4a9b370c4ca1a4d7b8bae33026a4c505099d337666e8c571af6312c1e18d490b920f8c2008d7510661a8441484cf2b2a13a46288d998b1617aa6cac0ff1ed135fe1fa80fd041935265db8d49057633746bd80d723025cda66ec8d70b4a2c5466e8c2f02be365266ecd7b189616842d28b151b322aa462880831afe17e46cd85ef0b8e0f64ab693a3259a33749164d9b871e38326bfcd7b189636646cd85a5162a2aa42d08c510106165c2e38e1f204e35fc3998c2f07b255b45db93a30bae33741074d9b8b4a2c5455485a118a2020c2cb8c550e521d8470f8fdd2cd635fc4668f6110c206dca564d99a8d626bca97815307b230bc6cac57d0b2e241462a4d7b9af62eda6c9d4c30241363e22084e09b1b166c94b4d8b8baa14043004d7b941235ec62b8d8b10fa46441f79425185e1774b6b87809af70f542e393a31af608126c5cd8b162a0f54504858d10e64a0465e954918a9362eaaf8c551b1615fc2e692389b174644a12921d185d360e296819b0ae9008e011801d196536062c395489aff5aac00a922e9af7381468a95609af302f4a1994b89aeb0f0ca0684008f4b173c3d294248bcb110418b42df8afe149c2f292e10a7d04a613f82df239604a41574d73878234240134d618b42141a6aac4870ed9353e1de97869a93084c60a45078a0e180a155c3e32a4908fe0b0823e853f0a7c15583ba94030d5c1a99082886f3de41aa8f6a853b19bc31392570c324cd400b92d7044a007c1138d49053a0eec2dd8436853b19bc30c9335002e4b5c6aa83d3060e0b5c113862b0752189c92b801f1a9232b41ed829d013a129c11092490266084c6a7801f0052089c6b08d4506e606c433e890b14222794500837d1bbd) (q (ReplayFast.packedGroup 6 0x1f47cd807b04be3ec203dcecf00b201fc33a807b26e63fe433e840308ca1ed203ec07f201e3b3c3f38eb1022a410c03e85770cfa19d452793730271197632e806900e638748278fb08cbb349c32e8f9b1e6e3ec480a8e1d209f098c7ed5043890e4dea80acfc51f8d197632e8fb1201b4af47e3465d9f8e3f1432e4ff783823f6a7f4c04d08653f16034812b245134ee1348fda8cbb097c70e44a38ec640921bcc26f1c39000692490210cba3f6c1358f9b2a3e406c36c8379093a12442518feb1ff2400c0008d3a86f309ac7cd951f2036114c924902106f24c8c97e8289112e227c6394379a01e1a142298feb06f23fe4254865f026a229c7d8924920423f6c1358f9b2a3e406c7e292fc891b14d477e437988a6123480183791fb33ec4453c2651fb518de299902486f318dc924921120420aec36e865d06f21a247588895114e1b2434b901b1fb60ab47e5c26b1f353f1629a88951dfa48cc1228ec51ebd3ee63a5831b06e914fe0b0853e9f1b0e1c51942198ed608643b84ced841e08342d88cec835b005400881ac8307050c1ab81b703053e06337864b25b13dfe1f185cf2f1d3df63ec975a9eef146c09e4f7385663daebab84cc8a97152c7c74f658782104a7b1c6bf1cc13afe28e8ebe9ebb0fa4a3743b78ee60eda47ac57f11e90a7e003829e8d371bb434d4ccf8b92333a4a1c00712853d4e1e890f498e718cc6394c7188d631c279fc3812f013b1e4628ec69e6f001c9bc4f35800e4db270bc2fb1c2d091602182449b07176c6c14023802a008a799c3eb24153ca625392ea846f117c11b48078c86201a788c00726b12dbe66e8b6e9df7192cbb34d6b875235aa77ac6b32b1934fe0038d3e9a87001c6a14d33800e34ca6a3c0071a8d092610d8248872f0e5cbb74cf983da33e241bd21d106d3bce1f2961882af00f40ab4ee9878a4f02517c3f1145d3b8e1f091da996f0f6465b4ec78cf66162652ca2519490c561da83149d5b0a94c024ea9879e521a74ec3f52bd93a0e322924e941f089c5074e618a0a4c4271ac5d92e9d386e13f95929227244c2f34e1781b25942704c0d905650d8e0be830d06c537fe1118fb304423e741608fc91da204ac12f8e1e9bbf189c31092629baf189c31082231f6621d47d64dd5a64213826e7c6c3048642b2197c37d061a0cba6e6c3bd0829372e05680a89b872614a5c89c89a730f8cc334925924a34e44ed4d45888235126c5c595309525ee1d08225044225ec06c82b692f7370c1548d8b0c4e188443a861909c65e4c09c857912f5370e09a89d69b4b3da4310801f005204e42718da5035a025c2284da5802e007c0c88441013d362e09589d7844608844de4993844608941138cf11f6633cc9c6492982b60af61c693aa84230f3c49f41a3922e362cbc48211057a24a48be8e2d0fb22794416917b13ae068c4c942118782264c6d289d707be08448be87d9105a24fe1c183fe8423264c6d289d707be0f046e1893f0a6e08426e1c9931b4a34e26d3ce790801369611182272a6d362e30c862b0e7200a400b8179120e245c4f5873302c20e247974d0f87c624e24bec2fb027921ae1eb886a88ff020c23f496f844e088496a4907920e245a4b1c0ff0a1e41524aac51b1b95241e1fc89070442253ec1087290686054ca49486b844e088419f886b0679245e4b1891712de25544c2894f12fa28062c6981e929f1e446bd894e92bb1a84bd5495592c6245c4aa8d3712b925564b1896f044a08845008391105a4644bd586a112aa03641eb82b694030e3c48b496f91d625bc4c28d0f12fa28046b0cce1110d343e4b1896f07f2189c30c8017004a241c6e183d70d7a038ca9a4a0189e260524b7c9630446005c00f82211b9a1a4c04d89bc92c725bc5008963044608841c1822d2d4d330e3c89530997322a43644c7f8786565c3be496f9402258c1ef896f0e5231fa4b7c96f0ed615f42d2981f12f9271e1ef897786fa343a4b7ca0112c60fe44e3890712ba25f43cc837d0e6646b488f896f0e8a162c4bb859f2225271e500822130b6271ca67894e98ff0e0c6894a018446089ca9b894e93bf15fc20949c792ee0f0c4b189c387be0e0cbe949b9ae1a3abc6d38ea892c30ca41cb93ce927f5cc41ff493987824b7cb78492d999620b2490c5cf0f19242e13c86c31dbd239e2c6893e8f2f16342f342bd99720af221bc79711ce10dc7b748e786ba28048394797a18228047bc45fb8f1a1b6c2f445218f2e3e0a15ec2bd1251141e2e28d8a857b058448b41a7920e1e540d39467120e069c2908507131a186431582210e720af449489c712410af6014801702e218643158739057a24e2290c52124dd0af630c8017003e114c043809f0866277a0d3c507120e263430c8017003e00a431582bd07aa05c40d385a10e72026c49c843313be17ec041890a8bf7005c01280e3005205c449488e7122e3694bbd41a7920e1e540d385d70bf5069e483898d125a141c00b8025120e0af41ea80e3005226340b8801f0442069c942892911ce36947528e9d06463aaa15ec9070f2a263400b8225003e00a411393a112c226e40b889c30b6a16dc1dd83ef034e4a1415e49c392c24f7c48349b9920e1e546e74961931a005c01489c302ee501a283c9070f2a373c483879507a64e84310862b12c226e44e185c50a0e4f0c3a986210c32) (ReplayFast.packedGroup 6 0x446472f88f7053a0bac88e86c311f504b6110837f11fe4e841ea8cc511d501f6110807d05f223dc09688fd04561e4c7ce412d80fa1e4c03e83d105e623ec20783eb11fe090c4c940bf810e5ac203ec07d11f60bbc05f88f7002e007c4eb8099022e23f411588fd0c3218ac11089ee822f0f640b58dc128e502fe4808221122e253c0d140a58bae14646a8407d92020f8415d83c3080220b43ec919105fe460448b95572616054c394896f034501ee175827f1d3901ce2ca929480c71a1c042848080b30db41b583ba806b0884016828512da4d8c9094033994e07e2000cfc70066405c7ec80310066405c7ed800106f100c60188e1d006608da018c033202e00c403d8f9a806301647fc80351f623f1c74d80450066405c0188feb2492092c442813520423ac476790030dba10f202ccfc7006a3ec4455965b00da088c0188feb04964844b738059201e123402dc0430de200b40a5857480b3092c90896e7059e47a4455806d044600cc80b85631fb645bc18c802d008a3f2a01ac033114e405a019c0331f6200d47cd825d1fb500d6031900f00b200d477e405980b23874031900f26d23d7c253939d00b600cc7d881d91fb60ddc0508353161e0e3c62282f71f8d018e03980631df901ce01885351fd5018e0188feb270a18da02ecefb273a192c11093290ce6124c34a96ed1949016e02c8e1d00623fac30f900f08ae3fe423490030ce63f1c09a933525ae191c021866080b33f6c153803380ba00cc7e3403d8b4e0792019c0331dfa00c47f5805b1c3a400c23680731fb609a47cd8063007a4af43f38ecf1d62016405380890f6247ac3db8429017e182c0ab4073a01a100a031c05b1c3a00cc7fb8efc80b700c47f580331dfa00f433a8d271e2201b47cd920d0576016c758900d1d9e029c0319003022e3f1c924902100e60304147901b2a32114c24982951ff101ce32187bb0f72228c41e90530622406c229951880c73f1c0188feb266a191c29c902480b7010402d80311fd601b40198efd0a6a403c253809f00663bf40ef8035806a128a02dc0311fd601b40198efd00b6075c29a900e80b7220c7e34035806214e47f540338cea088c6938d290066150c01a8e1d1e5201b4b4e80432652403c90683f10cfa05240e9824506d600b44c48285077602c40fe9224806b017480180311fd6349c03f803508da018c7af805b1a763e6c4a193851fb601cc81281bb080618fc04490570f61018e33a95e900c63f6a02ec0311fd60294250807d201d00ce33a8fdb006638748068ecf00ba400c201806300623fac2368059006a4844af48ff91ebe06ec3da405d80ba029633a8fc700623fac38586950c8e409481485330eca403a02ec05d1ff2123c80780311fd601f629990250ebe40a202ec45300623fac0198e1d006a3f6c33a843500ba01f4c1a920d2bd209547af94cd0376029420187b4814b12840f1857715b901f67ed80331c3a018e6938d2904d23e6c7e3804f26ae5da41678335236900ce111806d0086483415d80330de205241228453092600b408980f31ff202947678063255e10e2019c06d241a19d4b4e83f11a4e3c447cd8f5f26ce0dd4019845309263fe403280311fd610e447788428067010c111806d0cea5a7418c802d076648341f88d271a524cfc4d1941c8063349c018805100fa38740968ff90066405c324849b093e403c9bb902504763ec433a8f112a4201b4909969d1f36400c7ed809f0de24d9c69e832508ba19f461c423b806200cc80b849b201e01f470e849f025a3fe412080670cda1bc47af867d1f8e3f140998705087e3f6c425835324a900ce11d8f9b00fa38740198fc704c200047d8423b8066114c0968ff90cbe01f470e849d201e08ec7af8ec51092226c24c90031622406c6988fc68477195c03e8e1d0066114c0968ff90cbe00c40288d271a52052403581d3240e02944538fb1013208ec11e9387022625b419a83bb06da24d4ad18ecf05764b02096c07d1c3a548c2448033202d01f6018812d202e34ec7cd8fdb1a4e014403e8f5f1e6a0a9e1318fb080fb00c409690170936403c69d8f9b1fb6071c03f8d2702fa078c1318fb1128601cc03e8fc680670a9c7ed40318062405c7ed8033054f09ac15340339fb600cc0189017093a0de2153d37b1f3500ce0198e1d006208de80b812d84de3f6a019c0331f3600c480b807b84d63f6a019d00f1f8e00c480b803308c611d47fc844d200500ce80780331ff212249bd40339f8e547c80d8657008e08ec1448031202e00cc8018fdb0dbe197c3198689112e225444f9233257e08dc8108ecf118a09947d840338062405c32f86571f8e4c7c75880471dfa126409a812d1d3602747678fb100d6086c9738f5e80633f1c30f865d1d9e192477e900f00623874a918047093e21e47fc90210836018c33280330976548409a8eb11f62027401b80a7043601ac7af867d02864c5a019d5230c92127c9894031a01e197477e8033038601ec7678649054e1c2c25d84971ade4acc75890211ff2119401842a79d9e01fc801840308ee0a9c7fc92b30e1240a2153c05901121ebc919925910823ec4153902080f73bf480781c300661974767805900fe01ec7af807900ee3fe47d884651e6e100c9534f378c9212ec24b8d6f1d6200c4810407b9dfa403c0e180330cba01fc0be81dd201e))) (q (ReplayFast.packedGroup 6 0x165600b91568adb005c65b44f7802e3292251c0171941128600b8c968937005c6474499802e323224bc0171915123e00b8c84891b005c6404481802e31da21ec01718e910a600b8a3c8807005c51743f7802e289a1bdc0170f010de600b8a2486db005c510436b802e28521a8c01719f10cd600b88368623005c4ff42ff802e27e2081c01702050b3e00b89e88573005c4f142a9802e2762153c01713950a7600b89c0851f005c4df40d1802e0342145c017133d098600b862e805b00b400bc0171b5d092e1008203074208de2d881f8844f0fa48cf422589d63a32111d85b1c4e0d0a110c6a91d79085e1fb8c92834f0f64a97415784565c2208bc0d70b92177407f8d008053141406b9682802f045c00b86270c32055c4eb8131034e0bdc20484070d7a00a46a441a7802e275c09881a7042e08820d3c11702ae275c0d38221802e275c08b81570262189c30c86bd2a6a1e620d3c017025604d431386210c3218ac113897b05da1b543cc92f9195a069a10bc22504420e9cb444157802e088c110823702ae085a11bc117002e188430c8223044204d4285869502e5085e11182210ac2005c08b86210c3204ac10b8695093e124c99d4217844608840ddcf9d034740641308fb282af04c42b04117822e005c17a898f02ae005c11182211f663e746ff826120461bcc80c415782ae005c28886f70e065e4c6be87093065045e00b88052a82055c2888221022e04c46d286bf0dee1bcc6eb8f9d04c240620b9c6e3197640d4133906682af005c0958117844608842b080e38e12388203ec5cf0049012e2ee84e4805316d42db91cc804b13c47464017804a00a43c98016803f4f74a124017804a088c00b801f04423ecc7ce85611b8e098480c86f30dfe4b5c9149269099100a601482211f3a088c7d98017003e15846e38261200a406496b92291ff613dc7f640298052009403e804b1432038c17789d107c202a4be489ea81c700a4025807d004a1c24111822101522a0449296a68097009403e804b0b9e1c3437b80e309da282c9ad8a110afe179c3d2887b13b6463c9dd89f51502460412540e38e1a1c2411182212b81012e1e18d3900fa009438687030dee1c2436b821709da038c1f1983f3042607c6ba882b00961eac48b8619002e604c219935b0afe239c08b873313c9038e03e84ed0786009438486d7042e0a241f18d7508020b84415804ba31e18ec2e7878d19b6198c34b804b0e32227444f879b112e107420f86891a2e2082014c029120e51140124029933600a42e380250bae055c6a8402981c6009403e89691262005c00f80290a3e026c505808302e65b4a0abc50d0049038ea15802582ae00941e783cd130a46044e4402582ae009451d80e3143e241c8c0830901c7055c0128a3b01c60f440d340e382ae009451d81bb02ae08da012c15700fa189c30c81a3143e00940f583d523021af454089c91412173c4c980e3239a08de1f789b281c70f9c2b68c6d1a3e0a2c67e83550696499a012c1570346287c03e8223044a089c1108985046e009417589d501c602cc15b86a10b9e0fa44c9877f0486231c504918f07d6526c3c540e3844626cc0f683ef0bba47348cb856d19e6039412f811c804b055c4c2807d002e009407189c9017a32a465591cd080e3aca11bc157130a079c0d18a1f00fa189c30c8223002e088401283d107a627c435e80e3150227246e18a09017a1f5c1868eaf1d4a3aac753828b06a220720d1c15700fa0f8c0d18a09080220ac8c793bb1a72173c51a84e909da1e3451581fd8d7e4d6a0d1c15700fa0f8c200882b231e35d4170863b07f2177c4728223042e2a0414487990b9e336c7d9878d0e3219ac95f8697230d055e0ab81a3046e07f43cc81a7120e092e4358968847749342e1423780fa141ca3184f11b8e40120fed18103470c240abc15707a6005c01283d501c6102403e8fdd1b563aca0abc23b060608ec0ab8237239a16ec25f85b50c4e188436a8223057207f412581a30db616ec2da84ff09be13249598dba8497088c11082a909fe132c26f92b30912388211bc23b02ae07b411b898e8477189c30c82eb0d7a08ec0f68db11a3908ee30c862705d61af40ab8223239a068c3548213131506ee0dd91cd0f2a34b20ddc7951a5d055e1f783ed07d6377c2038223132e373c4c7412d8d525eaa03ec07d025a24041e182210612055c1ed83d7122e23f41c48dc52be9055e096815700fa0c1c0dd823b0ada47320ddc07d025a0c1c0ab8901061206ec11d8cfd239908ee1fa88f08377088c113822107120e0c12e88fd11fe0cfc6db91b70eaa35920abc223044233ac678825d19f504b603e8915025a1024203815711fa06ec17588fb046f189c310822304421b5436181fd239a361c6ae825d1a8107f66a18d8904ba357a0ddc9150c4e186435e88f70d5208ac68e8d3f2399055e2038409122a189c30c8223002e089400f802502ae1af447b86a91a3a324c0d1cd3f1b0a09746ad4157880e102448a86270c42005c112801f004a0bac47d86d50d86055c6c38d891925055e47d822704420cf448a86270c421b0c36a81570486097413188ff1c5209141bd41578446005c112801f004a35746af8c92825b01f448a8223025a0f442078ddf07d60fb447f8dcf11f504b647e807d122a088c110812d2126411c130825f0456) (q (ReplayFast.packedGroup 6 0x168446b4705812e04e2371c44112f11a9e20f841d19c216ba351d3c5104519f6040838d03a119c61e892528ccb0c4cb8182a726dd198688c8e9304c642a232dd425165d195e1f2945c8c83107420f88088c7f1404925462f879e47c230dc58d284a50dc46885ab0c0720a43cb407580ea224a2f8d85b2db517b60978ea301611096023849f26490d762eb849703f10d562ee85c905fe0d541d883a903f20034102435583d610942e14353aab2163467342c1877e34e214ac50109c1097e7268263210909366cf8c3a80631a3433a86110eca1d7c1a980310bda093412f829521163cac29c910126f61c7c37342958eca1d7c12f868d0cea184414a8f150a72425c9bd902f04d21c7c71942958eca1d7c12f86710cde196c12e82950dce417c784867d0a720d548258fc51db20b04317429584c61d943af825f0ce20a547458def0a720d54732861b0c050a563af87650d1a19d43378efb273a011414d82a10be2506c1a086030756090c1c1866505d2305c03582f70139097e33886752146444c8b6825d04c60d5482e863f1d1109362f6803106a6106c3af868d0ce219d433786110cb6097c320824d2122447c03392a510860a54822853506ba1c7c88242958a6a4dec882424d84be17b401883530ebe1d9434686710cea19bc12690af22ea0974131906f1d2e1f9c77d939d008a3b0c14d82a10be20d0477283ab05820a54332811326a509363af80310bda097c32083530d1a19d4337865b049a3eba30dd7570c364c8a126c54500ce09741aa87e30a6a212c3f5824d0d8641ac9bd91388c8319c433a8f2f1e2e3d2412e826306aa3c2c6f9863f8c063bec9ce861b8542506a12fc03106a61a3433886750c22196c29b861b0e3e18fc7878de704be4dec781463f8c7e3c641318df48c7f18fc6f1826926f63c0231fc0670a8a1c641aa86608c3714dc2f6803106a6106c3af87650ce219d4337865b0c363bb410d80670c823cc47968f250e324a9431f86e28c8319c412e85331e0a3ce477d939d06aa0a84a0d86028c3736b42998de904c63c922f6c0310ebe1d9433a85ed210241ec29b8f0c8bdb00c43af87650ce217b479190e30a6e43e22f6c0310ebe1d942f68f1b217214dc85f45ed80620d4c3af87650cde196c12e826306aa180c2f6861b20763bec9ce83133011186e03392a5108e212c43887eb211a093438c86c321e517b67248e450a6e3792018c3530ebe1d9434686710cea196c01885ed00ce190432b826306aa180c1bb86f11c92186c7224661917a4a9232bc0311f6919062f680310ce2430434686710cea098c3208e4a8bdb00c43af87650d1a19c433a861120e617b4320c6f106ee10dc30145ed9c5e17b4840907b0a664dec35845ed84d21a8c817435d8436097c72d8e5d0e3219042f640318d1a19c433a86110cae576433086a70de20ddc301870500620d747a8470584ba230a373c6e71caa097c82046e784ba098c71246618c22195caec86610d4d1b96817826921151b8e2f688428d4f19d44de46a384d240cc299902d00a210ca330c68d0ce219d437883770c0600c47d083571e99195e1a9875f0eca19c433a866f0cae198233ed11104ba416a330c0011f5a402c80f8fd700ce4a9438c83551472211a32bc6730cde1a2c34686570cea198431987988cc323e43618b9a8caf177432b81f9232e052417f868d0de219d402789bc8cbb0dfca2046578cde1a2c20383f5060e258c3cc43538cea19cc7d183530ce63f341318e1086a719c433a86730cae197433083770c063f341a98f548ccb0ba40ef928515f119863af868d0de201ac3308343273a1f9c14d822f07ae02741a0812b016202d2330c06b0d1a1bc43af866f0ce63bec330866504ba41647838539209119968848f270a7243f232ec6730cde19d43af86570d1a426c32e86f100d63c4c29c90950cc33f14914813509c5197633986710cea42748448f6d06ee0d5c30146578ebe1a3433886750ce642d483b90d304ba0d5481c86031df64e741bb831307ae1bc41a045fb906620a4415918f07c6173c2fd8d748c870f0c69c46378e8a0aaa301c68d0cde19cc3018c4f0c67175428084de8c071a343018c450cde19cc1e1863309d234e2319d2e31761186e2a292cf2549180e345868d18a219bc33a861b11f2303c33986850c6e1b0c87b90ad0c060a94836825d2239180e346868b18a2196c339866f0cea19c4342861b11f2303c31b86330d461a9c36190f705ee45e48aa90ad07a627ec4fe925910864ac438c873d22ee31343b185d90aee180c27384df0ae2065487a926b3016481477046378f2a313c49e86c311ba1ea437086e50d4213a42788aa301b249a46a4461b8d161a3462886750cde19cc30d86110cb61a145f286bd0d5218cc3ca8c4f0b9e19fc46388cf231e1ea4a1086e7181e13a427893e509c518ce8b890ab22a61b0c317c0671ac64962301c68d0ce219d4317876b0c064e149bd8c6e8c072c3c1c78c450ac20284c3d8603189e1634954462f8ce21a2c3468c510cea19bc339865b2216447484991152246019c3618d63254918ae315815f02c22b22315cb5f02ba2c12313c5b3099d016e0929676802f005c02d4621802e3452047c017011d064e00b81928c3f005c6634619802e273a211c017084504be00b812e83ab005c0ea400d802e0032305c0171979) (ReplayFast.packedGroup 6 0x4642c68941121a0fe42e784190b16288c04b86a719fe11f400480050c1a182420d8d051a5631e424387990112345c36b87b325d1046620c841b0736341467f858d1282162c51184830912342c63c811919625ebc1aa444388860a3a1cdc5cf0d4d0d5e1ab81cd0afa162c1cd955f0322533ca6a83dd0aa214ec22089e1141a271c4fe453b8b9e107c20d841d0aee1cec3c588d91a0a202224ac0ab03ba588c020802c8737162c90e89a10b9e0e6c463942513290e6e20f841b083a0e6a097c16b26ba51cc0978195011607721abc1cd0b1a0d5a0fec1fd0f190e6e41084411a090e56215837886af07341ab88e92a5e513c1ec893312560f8c48e94d512ee24ba1abc57d123a173c20f841d2302248c012894d06ae17a443d88211a56342c3838793309224ca1abc4e909da24ec6a58ccf06ab04141aa41cd8a7612540e6870b072a0e6c48e839b0bb65354497835712660fbcb6b887906f624aa1abc3e70b9e107c20d841d0c0e549442e8d111a0a0d5c2b18cd48737173c20f841d0c0e167c68843958e16173c20f841d10ce181c1cd95250e76513c1ca85e710fa46443be87291102213c20c841b0dfa182c47997c11342166c44246fd82a61bf2433c8790e16173c20c841f0836107430385e71102213cc0f89dd07b254bc48197c1141a166c2208da88e17173c20f841d0e16487443c89e68dfb106420f86fd0bcd073624a853b08fa28c40e6889b128d073623e8867039a11f4054891110d60e3c50d486b88fa54fc4d647d388fa0e2c1be8947234a28120e6c47d135a11f42ed886b02a6229c50d955f07de251c0fc817d113e1f4c0e648a787c621ac0a983c307fe20b442f889f8832107c29e486b88fa21e48ef89ec8c17176c20c841b19920fbc84c80ab03f2182c0268fe30ac63f7a371c62103f1194e3c982f91db515460c8859f02d6077a2a7c52d0336059c9a244958a9e1f142a7896b08fa25fc2e7853b12f2106420f841b083a181c2f3839b10f6220490d952512a2463c42786bf0e76557c48c97c112e212544ac9421130e1b8c28492e2892b25e44a885db0832106c371810f205615c46c8849509c5153e23e897f0b9e254429d8979083e1074155860710ba153c48c886b070a257c3d889648a9f176c0c891a519aa0d5c4b2453b8aa2254429d854f2e2e25922a7c5d1083e106c2a745ed81e233b207bc207074203c4106818d0bda1232078c0f701e200b22a8c53b113e17348c0921d2f5e229c20c841b117a15443998cff1a2234146918653270122f64ee88a31329229e20f841d0bce21e4303888713760e6c41a89d291470fbc1b5489f88fa226e90e886790f227b2426d62304191a8e1fa81030419154620c841f083a1ccc351453b8aa2246423e89470b9a107c20d853b0e765dcc3d3887f08fa179c4a3453b88fa251c426847d128e106420f841b0e8a24bc43c892b07b2226c0be88f510ce217c29e853b02a61ca4a0d489b86260dd41f9891c909b173420f841b2ee621343d3839b292922166d48d551b2d21761e1885c8e171c2c303486b877a0e2c42ec41f083a244c1cd860690a31e64a3147af84f2195a2a8c47d0aa225fc23e87af122254bc1ec8ca313d91ebe2a1847d0832107c38580a9108227b442e815f0a7915462a885430e1711f420c841b1a223414b758cfe8aa3210443d954886cb090c1b2447d8a0e1e543e4847d0e16107c20d8a0d142616042a889330ba226749ec89f70a9f0f9c3a2854f0f4e52522a8c47d0f92284c2a8896b0e1628342c087ae9083107c20e85d1104115463e4847d14261c2c50685810832107c428855110ce217c29e45518f9211f450985d10e1628342c0841f083615444ce817d0302175c42048518b8e11f40a9815f2ada2772426c41f08362132425c5c7251d210664d89f69047146c93047c98b2e235a2ffc7950bfd1f16476896b2a7e254223ec47d1a0e11f43e488410f8a254428785c5295e208a420c50f0b8a52bc3e28d7b24c21d6c2be80010f7220f64bc87451095208e4d385d10fd7079c35347c988fa171428d87c90afa498448e47c988fa1f244a687c51232146c2e294af1282079c20c841f083610742e88823103e1fac43087a711be24bc29e85510a9e5a4c0b0817d0e76249c9b3892a8f9311f42e2879127d11f162e393e7022e54bc1ec8879132911f623e86d38f223e0a23ec8d70da6263448e86d30e162684442857d108217544c6870b09de020c23e87c510a202cc3e4812101ca14048fe8295107a384a369c841110a263446b870b0ace108c2be870b10d613bc3698919124e225e1e083e1112b24b420046d38afa14042e280830f8a02cc8fe932b247e384a2b3c5c503da1754aa7810f2aa60a543698e310ace12fc2e14885931a23a447984232b8e23b2441d55326420a52420c98d0e1628b44da84231082163c4a648798832107ca128733248521ae4b887b912752136320938288fb106420d808308f921064208986909720144b248418f7225323e2c0830832106c091847d109a1f1241ec04700de026a41bc163091d1fae20f841d0ba24f1c9dd47bb870a24e23dcc419083e057451b96f08f6b1a8438747b18626280a217c441062e1d3cb40852b0a5a1bbcbef8379085e0bfa3d7c419083e057451b95588c03175c2e386008f0312a4258804705391c7e2a48e388e17)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f5460f85cf2c1a1a4ca6487290afa1dc2453c8a70b9e0fa43da94b92c1a53243eb87290afa463c9d7876a8f6b173c1e78bf50d261ed2453cb79168e173c3f7c3e90d260f343dac7970db321ec43e918f23221e343bf86bf0f6909d61f78275057f5b641bd427587a20fbc45382bf113e605443d887d1102463c3ec919128da1fbca9695572a220c4c05981530d4255fc11488bd127a3044040821f070e1b6413a48bd984a31541c38243010209c244fc793113d0afe1e882be873f2f5412b8bfc857f0f3c0f385cf298e17a45ea887d110220a41f4808128da1f1c445812106160afc1cf48a796aa0fa42e78f430bd2222c5c088810d7e17743e380812c8a048244fc2f909f920fe5e3883f0b9e2eec56e83c307c61634209483f907e2f1a44dd7eb071a08ac7c4488587da3532435c02510ce2e0241fc0c1110a173c4358bc9107e13c41e9918105d617a459b889391aa21f2435c793277e1a044354885818222144264891862651b2442c0c1110a0f5456e8b9d01021e4c9d08e1f2f722eca442c8bb05f221aa43ccb5527a2301a435c5cf15ba2cdc5c788678b1a532242ec6b92441215e2e78796909b2e744b98bc89083173c41fcb8f004a2f2241ec17d2691207ea3e825300ee4d22404d74900591fae115837f208d1f164ab963d1e650d768ea91b12aa102ae2e393a3040a01241f9835d015646ea11bd6d5235e51cc0b585b30192123411b83ab02a2123a37ec1ab1e9d085600a853081831bf453180c10b9e2ae43e28aad07c629d42e282150a021fac52785a524c11fae3e2838f15591bf637e80c10b9e2ae43e28aad07c66104a228aba8f8b1f143e9c7950a0d1f1606085cf15711c2ebfb88d0846b0f8c8c294208183030453182350dfb46045414235846a2aec37e8a74846b08d455c80c1288a298a060c70b0f8a2ab201bc03701811f1611a8ab90f73332c74c47b387ea47ca385c2351572171453a85010426332caa18a9111b2508455d46e38196123211ac23523021b8a2fdc5fb24111b8e53a8a830e162ab437183e330822aec1e68a750bba08d469c92091aea13a441586a1231e1e342e484c90d7e54ac272804d06a91c2e54183cd14ea08d41098a9107d21c2c55d86a90cfe1b0c8c988910dc11c2e3c9971f14e919061ea8d2f2f3908d653a870b046a1e4c320423594ea08d4385cabb0e161b8a3d6c3cf1a711c2e5318707927a182e8c7860a846b190411a86fb14e908d65418a75046a2aec37ec67f118e463ca1086e384262a4211aca750bba298c1e581e7046a140c13d918f0ffa2a441f482790f1a207435f84e501ca1b8c320c641155901d603a870e8dc70fa43c58a7507de0c2c39d827907d20b0c120835b06e62a92353c693112519061f18a630c1b6084afc8537303d182e1e787d710f6231c7354609905a4822303d79f11b116be1f585558f26515211ac7d710f6231c11a930b02f62ae22a8c16303bd150617988ba890f17ecc1f441f879639e44e9441d85d649721abc2f901bb1e4c42b4005800a079c20e841f01ba173c40f88d106ae1f84a6c887d079e39aa23ec3e703f90d5e00280dd03ce107c20e85cf0b5d04663a6874904c1037623e8119128e037450d80050f72160c518835707c624e46a7838513da1ec450244198bba03fc28284e486af11f44d64119823211f42e889ad14625674488847d01ba286c00280a913da0cbe1e083e30802082e7be882c8233001423e80dd0fd6286a06ec47d000a106420f80dd128e05744358911015227b4bad87db10c2046206ec00508fa03743eb975b13da02a4435891081bb11f400281e7135a2104aaf8a30800b11f400280dd135907fe2e4851703d617646a58ccf0b8603d407d852d005907362ed81eb09fe352c2e18ccf0a5a0bfa06ec47d000a25fc06e933908fa00144bf80dd039a054c0ff83ad06ae27b40b5816702de251c2148583041628c4058829c83ff054c23e800503fe286c4bf80dd06ae27b41ec816b02ce05bc10389470b62465c24380f1122107fe002847d12fe03741f79099107e16c48cb96d702a611f4002897f06ae27b4082849881bb11f4002897f039a03740a981ff065e286c20d8a310b06251c8d7835713d9106e1f785db0dc63322197c47d000a0cbc4a3800508fa07342c18a310bb625fc24380d712210cbe23e800512fe03740ff81530832107c8d789ed0bba469450287330a821eb419740dd88fa00144bf81cd0afa172406e80cb040a55b41d183a113da0d5c0af8947091a59ec20d448788fa001405489ed0fa6258220dd7af01960e6c246884c800b00142aa89790b9a25442a88987083613c424385e910f6463c49e93bb12b257dc4b24555800a25442a88987083613c424395d52abe25644b583e11e85106e00288ed0aa2261c20f841b0c0e25e44a887c5042620f44ac8d950d8605f42aa4607800a121cace89508aa300140e685510b1625c22a8c005039a15442bf89788aa300142848487039a15f420d84411a7a25942e783e703fa23644a88641032210bc6d9453b9c4241f417d932289031a4c3b784812441121e00289190b1a0732241c44b0737032c06e802c86af106420f8733284a49042a04005839a0d5c2bf800481ef26bc06b85c901ed0466399854081ef5ebc0b180f6800b269c0028a1301130f541f7800990e617741aa9196800b) (q (ReplayFast.packedGroup 6 0x317c60c85cf07d20e7c5f7848b16e65324a5c94c72c1a15f43eb84ed0e52463c62c878b0d261cec3b6448b8bba5ebc2e483551ed21b8c680439f9832317c28182890d725ff45b9978918660c54623967d04863e7c7d28fab1f661c2437b84ed1f523eb42458c72862b0f5c0f68313031e0fcca69960709461992090c84d02420c5406042c984de5d32090c075024203040548c3f07de0dacbd7978916fd048603a83ef01821774b8b836b232e5ebc164839f024261aa1cfc3ef2f0a46241e9839f2b0e5e246204121818201d4072830328fa04846128c5504863e841bf894518810486bd782c909e2095c2e785e910fa22043ec87c72aae04840a9807f010a07942d38c1e85930b245c0484d98be21e406042a185360a841dd451987de047c1b54315909a2f1a164cb7f12e62d5208fc16901b6426203ac0750012047c1648afb04262b72164d20915ba20b46658423159501d6004811f0592146418a8b8f07c6274c41691910da62f244ae85010baa5d3c36787910a3e01d431946d387c6610228cc0c10012047c164851907c646041e18401105a332c59b4519aa9e05f41f18081071e0e4441787d505c2072429b81ce862b084c164c11f00120c5436982c9173a60fc4168ccb11410b264609209112e20ac3fe8b8f04f217541f085190b8a147c44184bf166e23940f580b32a52170c77186bf0d420b2426480e50866138430a9321003a14c2460c5d707c214642e29405084616846ba86a10992133c460804d24fa23c66ea95528da70c5408f86d3114e2f24c208b8e8da70c5406080090da630945ea95871143108c5aa46d3862a047c004889708460f845a3984117010c5600486d306291ab635683299142209210ac21508650c56004811f062a46043dc8b54862b047c0048897062a002408f850106521a84b428b3686534824ae2882c862b047c00488970012047c1f085d50b8a0fe42119209105a4644b3597ab0e521a84a9a80df06520c545b04005800a55e2124c00504911e8e00287a2904b0014412486f800a21ba477c0052561183e002860e90a70014429479b800a1e6a476c281092d229e1f08b9c823f047c00487d31631047e453811e90bb0be442e48e981065b3a472d535282647f2441c5d50022602c441435787a60d5a292c73324550a5625f84da823f047c004852505291fa639a873706f114965dd85190b8a2dcc2eb81ed285216842be84bf2ab205743ed87e110c2234ca8884458d4213242e184270a490a565dd80090182047c5b98c6111d2175c0f685c50a02159c087954f2aa60a54222958717de239405980df019a1fa401686a1029e132495c842b11d71dcc1fb48e981822dcc630958717de175c2e288e50166037ca9687e90fc21a84469930b0e525e246198315862a0f5c2eb81ed11d2170cc27834091d30c1c6b548e781065caa472d5350d425b14a88411f823e229e3e98008907f1e54b34411f823e2eea15ec3d90155047e2118009823e00240608c5f164a02a469b8c3e823f002441f80c1057a047c58c8487164e229c13d8afa914f121c59383c307c248246ba882b105a1a848c791910b9e34e43c684e909da1afc9718b1f0b921324349942509121c3c6e58b06823f280408f487185de386a294c8331052215a0a3c58d12a5047e06082bd001220fc08f827b18c2460403e8bee823f0024060811f18c213c40a3867f11a220a4c1185ea828f002415e918117dd047e0048c19107e0af42ee80c10b9e0fa40a383cd0b92140c08f84ed18b2333c2948c33284a231c8c7878d0d7e0d54a5d45298b9214a4350982312a514a628184c90856608c3cb921b0d7e1a4c97186d90af202b208fc5e9111621f444086bf23221f1ca5d877f01ca1a84acd811e828f5ff45f7400f800a1c64397885310de21c400787470a52051a44fc1032e9121e660c897318c10af6004883f057a2c64565887904262bea43cc5cf10cf0f0c73c9208857b002415e8a010b9e55643ec887d3046179a3dad4b90fb221f442b46418b9e39e215eca0116e509d618693ec8013190413a883f07de308c0048b2507de03045bf80a9187e4f440ad87d7231e1ed463594210b9607e40be808105791ed60608b2516fe02a461f93d10fba1fe43c987b501da2fea3dac3cf0ca702f413c822b052109d613a8641842620fa13ac83f018209d457d864112e62c9a320c3ef0f26190456583d50ca65c145768b070456351cbce46418b9e1904bc48b068c831e4c44f8aed298e5834a6484ed0e5215f4b328b1e84eb030413a86410f6a460443384f118825e245c048678b9e17a443e87d910ce095c43c486798824f445c047b58c82030413a879305f2194c2e787b509d213b443388a710ba307a453c3e9114e1a4c38b87150d421afc9a89510914f0304435c0a12d29219e42e8b788f6b173c2f4887d0fb221e41f4888b0d7e5bba320c0c107de19041cf87b500130f54004439f873e13c45fe47b58b9e21aa320c3ef0f2619043da47ef87d25fba3dac793018209d42e788a709d213b43f7886717aa0fa43da47ef8b9e2d545a387ef16f1229e2e780c10bd221f43ec88a729724f445ee48a78b9e17a443e9191284a2d8213ac3ef04ea13c4453889f0b9e46045c088c3ae3222f643e8796914f09d427883ef114e2ff42e782bf10d5229e13a84ed09d21e4cb8f88a716aa) (ReplayFast.packedGroup 6 0x2a6a0a1ca8f04ae2ada01cc0650b3e00e2083c1070286116469241439fe611cc70841079fbe3f942338e0e8073041c03285d92302245c01c97a70ae624c4296814302f2077a0a1c0df02863b820c2c5d90ae614b4bd3891700ca10a42d9893101be116c77094e3096d00e60838917117201942ec91810882112c25f81850072096c9f8842b0e9224c418384bd200a13b42788c3d2f122df2183ceb3060e3b4426a97e1099a40149bd811b0566194470f4307822a3f2470f8651060d096e0bc9643121900e603288b9020e061422084bf0896245c2ec95d50ab2360c21587510e92096c2ad84c329a224c426e8ef504c200e42b486552c8205ca2b4c65905464394866853321f5156e48b844b0ab2360c3a489312baa11042ad84cd09aa53422add37b1ba1156617f890c830b245c06f81850e9214d480881431d663b447f681151c3e010c4cc445babaa116c91145359262037c26a84dd099a12de77a843104c1116e1d083ad2355061606f85d9128615d40c2852b086224c413084cf09a63bd2083c8b900ca06540c5845b01b62434083959088b7019445c84b708b613fc21680950955116e8c08065032222e406f8eb3096e3fec6978d2d2022065c2ec85350e7615a42e1845b1fda115c2e795450f162cd45d38889177114d645c84b70bb25e9c3908911024112de2b7844108921c8222dc4b7008e569c802442b83de512a0c2c9430aea134429589308287011c02881dc80cb01942cd814283071634570414380ca11042ec85df23025e9c0ba879920223bfc29a8fed08561ce429b902680cb46040ba85df0ab2060c1a4918102ea177c2a189770ea200043cc8eff0c5613b4802845b1ec2050c2ad8ffb00ca19a442387cf0309060e8c081750bbe060c2acd4f30f323bfa0c1c4bf230205d42ef85d90a8625dc3cc8961200a3bfc696862b08b63d842ad8ffb030640a43ae85592032170c22c84b71fd9060e0328669108e1f3c0c18fdc8ab734b425f855d09aa12f47688eb3022a59a222dcd2d097e158c2ad8ffb096e3fb422d966892ef46040ba85df0f32404477f858b0c5525be0ba896e92eb49aca71497194aa5e24536496f949a53cc77b490d921a0334016496ba6f6504c15b496189da13c461e931518ba2584591496985060ad24afc95f2c6d253e4a78a70839b17240e64965856a0acc027896c92c74c142bd495f8b920384210495d834a0674016495987165c9a4a8c58b14e5251e526954d110e20d41f183c3128d253e53789c714d925362208d3c928f0ffc1c783831491251667088e08557549415583e71541250e2d9936492831a7c130493b8d7e486a49ac3b32af924ce11895e32bfd24c635d86b304c12436486802c925f0f8c4c042c985921982496cd930bd524ae3b08340924f001cb684925a96e31c450e912492470fa4af5491d8f32105cb0044db85fe14b426d831692331a343488260922f11243a685768c37057c30d49158bd6530c09149118c221ce2486c96d01611c863b5876f0c8e1a5218fc90707760c7c39086150c3a5e9c3b4859b0d29241e2df9121097d240e29597910ae9240618c83708e4f14ac39348fb832e4d9a3c1c3bd0f05036e0ca88fa8193032406d42a9855213dc347986891ff090cb8d48fd889615da47dc18b005915460c5855091f31674016808f293123de2cf81de91e7533c1d594d10322041424788372909229e2cf88790d264c643b7874d0a12110427b842b095110be284842e90f3078c0ef80432c81184e12186c32f9e24f2017c043005d183600e845081b7036c01643298c760ca2019c18702c600ca2ffd6a911b508662d285fe82431dac10c86130ee101d6090898d00e9048630683f902411836060812110f204841e1860d0576030445385cf07c610546ba82e1080220ac8c7863b19b61e3438c86630d2e1b2445489a511dd229e109860c91071a8c2dc8163267918363068121018221e605497cb187d183609083c300ea228430688a705c210042e78879243a217243cce79166d1836060860d07c6122c441460d851260fc41691912cd65eac8c083e30c1a21e2460c3db2fcd22863cc959091070f0c20088830c830f0c320488387861004415918f05c21ca45a382c10b9e1e2c276873b235a2de243cc82b231e18ec36b8b5512ea173c3c5878d0e321b1c362832986524afa42ec733175121068ea927f11191b8e3618226873f0e6c8f24157819216cc247848d02a1048609081570a820e7a332c3d321490e7e060839f015231ac61f866517f6561c3548b7f07aa1cccbf5822b1f3252947ca466587a60bacbc28bc6873f03041cf821310810e7e1f683d305d65e146a685cf166e235443e85e909e22f220abc12104262eea090c12102ae0e7a206c7d92319055e0608793081a308c5e380a9187e0f2437d971f17f62dfc13c94b9017a055a206c07501821994371840d0b9e21e4276885c90f32f045c797292ccd2176a638b8e881b1e4c1e986b905f2217420685cf075a0ad4059952d0fb221f42f484ed17811b8e3718b370f260f548f293a1243a4a1c7ce887904aa187430887392df121e67ee884d84ba3eca371d181166d199606083ef0f2643d41d196bd2e0a5c7c37d8fdd0cca177428191972cfa03947d982630dc65b2c5ea46e38486098cb658be68ccb2dac1bf8b60873f2eec09080750182))) (q (ReplayFast.packedGroup 6 0x4b2a336c5bf0e4a0eea32cd35b097d156eb7f928b2422001c14d80590af515662bd875b0ae513de30d8ad289bf14ac392960704c1111e00383d305364e3221fd2110eca19d4af492c286db47bc3b287590cea5fa42bb435384863bca16ac59d0bc90aa622384b0846311ec2378e62834710d4255403986da229c1b6823105520b54558918114be00e4b7681a3155613ac2c583532022167c525423185520db401c96ed05aa0f5c8c082131a5e137c2be859f0b3610fc2f5900510fa1f6405084a11c3e08c43b18fdd04c63ecc986867530b60cfc1a189312c3e201a118d6ed04620fdc77a95e504c212e42248107177108c61eb82310d7661a425d957689bf00e41b682a9042634bc69691b705aa5bb40d181210e6e0fdc77a811904c200043b786752dca2eba0d1c27d03460fda1b6c36d00725bb415484f7030a08c434784df0b3e0284136cf9d203209b470f44df85521c0401c44a196ee556458e436dab220aa645c88a7007222e425080ad26ba5bb42cf82a9008e222427b81910c220db2250c8b9030a22e432c8038887f13c42768c5c834709fc1eb82310d760ac447b82b7019a068a16ac559116600e4b768d2f1a5a46dc2ad85d9094222cc6978d2d087e156401c96ed236e09fc2ad83d705620ad411880cd07ee19b20d1cf9d08a634bc696854305aa0b4c6498fb3088e3fec3f1884323d6558c7f681a30266158221fc559116600e4b768d2f1a5a46dc2ad85d9087e128635d893107ee112413e84e709be251c25084b90b3e31ba21fc8b31a5e34b42ac80392dda46dc2ad843f04620a8c1fb96e70cd910fe01c855904fe23dc4598d2f1a5a46dc2ad83d705123e7415b80cd087e19b6336827d128d19b613f88f726ba00b418882e6887f17646978d2d0642150c16b82d505a6324c7d9805708963fec270866d087e12ec42187cf1fd923de1eb91bc9167156445c88a7807247d4b7684f6914310ac1884807a5a624d23f2c1a5033a24323e7c7e5100d15662ac857d303d13de2ec84f70e1b0de422480648ab300e42ef88a10ab21c0639096ed0e1a1c02390c7370d1e1dc22acc5df00721f3c45085590e42222635c85d9030a140c154937b0866468c49997132799156635c935d2dda0f5c0c894cf29a2156447b83ab2f86229c3a6816d2bde00b413080cd1dea1bdc4b248478322534425188f68f9f00e42ad8847111202b43e74889830a0282423c55b0bbe1e643e7d011149a173c1f184ff128a07f23a4c3df07c22a2a386c74d09ed1c063b5876f0e6e1a2c27b42a9adda0f5c2ec82a9122e1b3422491370322065426f902b0e021c340574659814202b21b6d6ed0cb20aa411887370862616c1b64559832215642bb472187ae08bc06f816d1239156622585588cb3245c27b41438b16050a2adc55b0c830f0432088b28ca3162c5e2456b89e215aa2adcd610ab515d6aad88868ab7156c8c08575302a13c4315c185167515d62ad9181302a13a427881851a96043c5ac83e30b9e07f48c192088ab746042ad856909da2cd22b4c43d0bd5156e1e185db007246042e783e30bd21054276855b04f62d4c3cb920915926084415935d0e52463cb0b878d05fe597a2adcb7d09da366229ac6bf2cc112de5d2975b166510f62c58b348557037c26640e3ac120aca032c50309bd00e60718039230201942818185200a10f4155825b0b3e162c808443d89da12dc29a43958ed61ca4b35406581c600e48c0818500ca096c15583950d7e156c1f1858b2435019601c80e3030a140c8c080650b3e0e5435f843d0a6a13b42c5915c887b46042e783e311161e3490d84ed11b2463c8c8843d0a6e59aa1cac5030d7217642728ef50e1e042c34781190ab101960ba900500ca3bfa0c2c59b03090aae0ba94f31dfd038e01c918101c60aac1ca89708ab72a64bc48a5e872b167c0c28503072a14d4276858b1ff9061628185d9088206121cac39509da12de1e183e30b9e369c59a43958a06167cc2487091f750aae071859f007246040c8842f096e112c2ac873b0ea20e5412d858b05550e5601c80e30b3e064425b844b0ab21d4439d842f2ad246042e783950a6a13b42f489232a75156635c81910b3e4fc44a1855901be54aa29acb712f1230c21cac03901c6173c1f185030d720e541e185350e764614a1745358322167c94989430eda14acbee84c8896f140c35c85d909c24b8c18b810b020a1bdc29684b700590e562cf8191122e1d6434792930a5613da071c0e30afa0e54c0f8ba50c362b621cac0e30eb646040ba80390bb21ae4281839509c24b8c08581050dee12dc14e96f5005912de06f8f72872b1d6c2ec85630892112c0fc820f0756041448194850a6a00b2071c0390bb2038c2208509030b1a4cbd384a9072a09f2071d181007225bc0718503030a116e2c58232887b1f5c463917d284a2d7a119c58d15b5038e0ba85d901c610f43a4874d09ee140c11981f9041e0eac08594850ab2037cbcb42338a061d243a684f70bb2066c0d0856f0ab2137c11984311d6d038e6c180e3085206842ac40e38a061ae4a6a95690bb2037ca9584cd0b664dec0238571056647bc071418582ea3bdc7fe806589da18aa01cc45b088206140328d3d0072253a0c2c06508b611042cf81910309116e45c80650b3e00e48c090110b16096a183ca9f2f12299a12dca612f12) (q (ReplayFast.packedGroup 6 0x166c05080af088e1d743b1831f30ca176415282a326f63e0477084e70af63d4cb2b431f807200ac018843d01460c7c05744478b36112445c431f85f2166c2ec859f01421d741e98561054a0a6c151932f2ed25d5c2688ee10892005400885b70af618b418f40af8056167c2cd80390062028c05080ae887b00e401883d3274200ac2cf859b00620284b438106805700e4015803101450c5e85c90e104ca41ea0e3c84323d618f2071c7390dce1b92015c0e3038e176401c8031062e110434697a7005613fc6a58931087a127c034926b099910f627f8031015f02bc2b0435184c6428408d8eba815f0a8c057402bad0e57a43a883eb12ae00aa19bc60b03f90c5e07181c700720be401881210c8e1d5c34a844f089219bc33a85b32056201cb668561054a593a158c6910d1a4a5c2e084de85075a9c14182652c210a0e7c9825d1f51071e018876f0ea259fc7ee901904ca3eca088c29b05463b349bd80451dc202c406d8316820f19841648e5f04ce424a071c03907de00c41e9840e815f387c759811b200900c601c9217006101eebd6807a806300e401887650b36167c1e980af284e0284b4396fe815f00e43c980310b361d94057859f014204443ad857d07a61764071810701ca24b4a62928b2dfe346405982a526f65a1c770855a822313a4756928a820f17642cd857d0d5e139c35f92710866041c08896ff2d0e255c45341118fca551444540e38bb200c42cd8765015e167c050801130165bfc465921109cd02be0e380310b361d942cf80a129aa51f4b7f40318072485c018409985d609fc1e993fb19ad00c601880390f2646041e980e302220a0cc0585d908825e9c1588069015e0264b17967f09fe1acc48c840b07ba10f47de84f10bc212e40fe42b18062038c1418441022200e43c983d304fa13fc25887590d1a201c3804283807200c4aaf85db0222038c1e9844102165e9c158805b2fc6026415780470506246427f84a885630fbc0fb411181c60ac4034803900620d44aaf926b04fa13fc088849f0d361332088c03923021e4c07182b106a2557c034811103e200c4b17967f04fa1afc93884ff012a10f4278844d088e08f419b876d0e76173c3c384b98c162cea226c03906a258bcb3f803123021e4caaf84ff04fa1afc21e84f12d4e24442f08ba1176e2cec1f2860b0f1910f67ff8fcf04ca3e921a8c0e3056201a401c840700620f4cbf180993016011c02181ed29aa0b64bef827c85b31d7c3ac86910d1a0d0c26f9296856300e420380e3006207de22085d92f4e09f427f964d096210b43ac868d252e559c48389310b6614b4038835112e906be0d78de11c1a071470a41c7999200e20dfd7f92fe2071c0e28de4834b3f4470a82631f4d038e6a5803080a7170433640318072485c01c879323020694029955f2c5e5b34b3f85d903ee06fc26a82b120fa1d64403857101c6542c25c86b105b200c40428e44806300c45e242d98f0a10f2158d55f2d9a602cbf083d3080e21e4be181e5137a5a8ca72892702f107de27884ed178906feb17967f1f9e384c1318fa480a7069401c83d30142014c0df84d5056215dc3ac963f20f906fe02980a1034a00e43c983d3056207dc27884ed1646020471e8e45037e37ea158c40b284e0fbcb2b41f783ee5894b3f41f7a0fa354c3ac864b26e215da029c0a1034a12fc01c879307a6101c15881f709aa014c2268c892cfe0b6402c92c2889b602cb7f89bd0eb25da42bb8f332cad014e2ec96d729aa07e4082967f033600b4b7f89bd01be1d6415280531dc215c2158c0a109e213b459180810b1a38520fbc0a11f9e384c75682691f1d069601c8793034a07dc2ec82b10eb222cc9f884e705ce19cc48686952a16037cbb142b1807246043c981a52abe58bc0fb82b109d21764b3f83d320fa48c403f80451d9a027427397a7032a49c448b823d0e0224c40598915024610f420687c283ef0694b17967f0072557c3c981f70ebe1d64459931109d217649f884e705ce24349598673265e26f4021844d1736162c818444d897a40c20fbc03923021e4c0d2955f2c5e59fc15884e92dfe01fc226890309a6077c059815302461f0c3e387d9110207dc2b4444dacfe13a4b7f85d909ce1134b538911097a162c5cd44bd8b1612f2488d00704ca3e9a269c0390f26557cb17967f2dfe49c42af84d31206077c48b8317008624c42d9843309a1240e26986bf09d20654996890327a6222a481c58b195e3fc225ec25717890ac601c8793034a0ac4155c5d926221384938855f00de15e430f82ab01390ac60f181e51bb606540c580491219069625f80390f260f4c05081a51d92176448188b309ce0b9c33986952a16192c15982b101be12f4215896c920700e405081a507a6509cb3f96fe834b028401c8793034a22cc98885d909ce484433988b9a65e26f2459d27120d1069605085d92dfe59fc90892c309ce069446548a78f4a2e9a444d31919991f8e2c58af88e731b9c71946d58882166c2ec8d450fc6138c982874d0d07537c36a444f8ed61dbc323873880db113c035806d0aee1d943414807a4d601c447e47e38b6611042f2929725ea1d44b2b47cf923212c239cc5d90ede15c494b84490d2900ae3a8802a8e4b5f84c05817680571dac3b786470e72187401595e91f711c062af86d5126225a235dc24f034a) (ReplayFast.packedGroup 6 0x399a4bdd1171cb2099c84741bd9dee3b9c0de8de092f339f476584631cd925dec138e7a92eb08ac5c8496f972208ac5d5409381260234016496d829249424b4d47d2b4604e24b1c1ad250505c6008817085c704041fb82e292c3166c0fbc0ff03ed15ee2ec80db0af5253e03b81e2928f025ca7b40f1a9a24d7407847cb8ba21f2a263c2f50d9e131a336d19b0cd924fe21581d4926f03fc1064923a50e4c7409b48ad82021764491481b84f2089c07288ad103613a4a4e4935a1764e9c81b493383fe327a493d3d511b9248e73085c30a560fda48fc0ff0bba1414272811109c107fe06b850503fe1082481c38511d922e648180911171247604b961a92331444a6e491187e65af2486c3c306fa503a36ac2ed04fe1b52483c0fb0059240eaa08d95075a061c0c6848d01a25072476c3e32fa523260cb96ae9173365407f8187031a22ce0688136914f00340f146d5807e1b5243cc08b005900f604b803c90d305940b6802c8e0b142c382428185025072429d1d3284121261e783cd158118063c886008df71e4c37d425b8336096a421c38307122c0235bc68f0d6e1c5a41bc3e1127d195e0728656847f1ccc11f4827a25e45642388e7c86cb200440c8364900f1aa433f927f050d1f962c383e70dc91c069dd81810e011d062c385271b0221f442f853d10fe1f5443d886530621cec3a0936f10de05f442488f52962072a3f1c3e93062209c39e87410ecd1f7e1e893a08f9706043a281548f87090c7c2473987ae07b41f98313283647fc19f96072bde0ce415387388f47020c70f429b8536105a3c3c2850ce51e162c389128dab0fd436a47678f96214a39cc8ed1f150cae1de822b2ce20e7419543b7a4da5dfc0bb403587e60c4caf783d703da581c153936f0332067c0be920b0102072c0a9941b067a0edc1178035126d1c2e1eb8890839f06040e747018e8a21a2373c105092d1b963a295248dab03f4ae78d7e8d671dbc1ba83730d631a2caf4419d8ea20fc40f583d90ad20c4cb7693670d764ab4130819d08065c0cb97802d067e0a1419c46afaf3e20b234dc22b0d5240f2348c4f1298d073e0408387039d1a3611582928adf15bc2b187668d0756145c5467387e2494a337c6cf05ea04043374671877e2caa18fc101063d19be28894788cdb0f94a3d466181664262325c58b003d191e0f387df29710d961c38364861f13c4385867e801f003c18787a28c7b11343eb462d87a60bdca1346198e420de2309c61b175917b61e783c9165d17862c687e28a13177c2c69162880f1424203443f8dde22ca1b6c43f06d910f6276843c80db1d34036455f82d220da031c4ef00c50b7e2e682de8223157c08843398672249a2e0c3eb0ce102962e280a48b6f160c6514571807201d2244c4892099016e034805a8ad30fc430c402b822600aa002c63b0009156e1e78e7884230f7c10844df879635e219ac1eb066913561e0823488ff1b34224874e889b463c0fe443987160ef4489440d8bb2258a203c5db1b1d0c7e2859634860f020c49642b187ae03b2155c3bf1191096e068897c83ef142c18f874d1a89033e1298e208187176c2a781f7019e030c078829d041d07de2ed854f03ee17b414e80f1038d07de1ec816f0401071e8cb83ad01610696b76873704c10446938861e815f0f0c4894039815e485c01c40eda3220ac2057c039022203b4057414387ce101a088c0390f2602be01c83d3015e04449d096870146167c2a18fb31fba4044132826304ba406470f8f9d084a017415282a31fda3fec80e8eb300ce115c0e38438822300ac01c80af2abe58bc0888d4b01ca29bc53c861314d504460158039015e0aac2cf918103ee044412d8fbd09d2050a088c02b007202bc2cf918103ee0aac2ec81110ebe22ccb0b81a5089a4b5c27341a5834a26f40a184e91d59044614196ff054a1134088425f84be430a155d62f2d85096e2ec825b20fa3a0c459971d0d29096e22682aa83ef0c1c12d84eb04ae162c3d28a88815f07dc01c83d3015e07dc01c83d31f6610342078fdd07de098cb648e1e881b07dc01c8fb31a5a33247ee826304ca387c80c80a1094a1b52158d3f5081907de0fb803900560f4c158859b08163ef41f7953c880f0fa454542d98d86334a158c02b007207dc1e980a1149a509cb43907d0eca3ef2122c4eb04ad07de01c840708fe13542cd82452d9207da122c4d508fe00e420385d907a607b4a6a810b006207e4a3e859b05625f8c12282d905050ac62cd96ff137a1d6411782b089ab11fc01591810072101c52685cf0bce21ec8c784d514f2508453544d58072113401594d5006251f4b7f89bd0eca08bc4b7447f8056176401c972d08fe110497784e909a911fe01580392302101c1e980a1149a12fc26f87510ab61d94b7f928b24220a6c23f920100b1156e3a8802b149a02844b78fd11c2a482c137843f200d137eb4381a50eca5bfa26aca7904ae29aa18fc4410f9a0c7a269ca6d2eb6295218fc4410bb258d418f93050d0512f670f8fdd04c63eca16ac0db05a912e6127891e8953023c4de447fad0e52f49b788cb24e24e22227d64f2bc51136b66955f0141111e9249722887b164423f431f88824bd2018c5d903f2066c17f402b807200c49df803900620f4c01580afa7425a1a015c03100720f4c9d08039005610f42cf80310146)))) (q (q (ReplayFast.packedGroup 6 0x79c1a8921b3062179c4a986c50d8e1cfc43e86ada32208743be863b0d590d46b7687b1007215f4b508a4d0f261c84050967d06f24c4412185611c76424cadd83508c8f06143d883e90b9e00e413c89a70c8e53244618a488c8f0f2c2be96a1149a0f443c986472c1a1c8418587292bb5269e28185dd0b9e061413c83cb07d2079c4d3921b3062179c35f887b29761ff440e80e52e81269e3d896a10f2659f44d349ad89da531a4d3c0a12dda00e40f9857d149a1c841218561017a0de498895bb1d75269635f8418809703fc02549a39c5a31024d0c0d90d7260dc70b499f8b9e230a4cec2b110f91eae9dd8af4805700ac0c687ab005626744cf80ff0bba141427286bf07c6486a4cfc58d133d24de07f97210d961fa42ee851d09c20fcc189893728ee06640cf869303aa26843b68769092202b24d0c2b92c060a9a4cfc57f15f526763d5802b0bb603fc28284e51a961afc1f185e12435265e1f996be932b0efcb4d48a9927a2dbc9dd8b8083bb167c078c0f102da0772382c51d291907760788191012207720c6c0ff0bba56746ca8187031a141427081d509ca1c1499047ab80560f0c2ee80ff07c2141427286bf1566100226dc6bf2e4108de2e7855a8057121c0158995046e136c5e68aeb0ae11d26b8b8c0089b72654015823715120f8c3d5848b169908de26d8315046e2a543a48996846f136c18a82370ae217344548b5913373054477c60b2775136e26d8a9517b2487468d8b5889b722a453d84db00ea23bc66d93bb0e7621dc54548ef87c6463cbd844db8b9e0f8c53d81910b3e136cbd848a987c61b262e782e11aea60fc32187290c7620ac276918f0f1a336c34b873b0cc61c6436491ad115227344774997878615c42e6841305c238e42c287290e761d1439c91ad154526564ca89930ae126560158997132a48242e7848b0ab6296a4ccc18500e9265e0158995132e2f848bf848b16c9265e4cb848b0055265e1fc928d107620cc414882d0fb220ac8c783e107f24a344cb82e102f7173c0bd499787f235d432185cf0f1a1a8427484ed0d7e2d7c34997be932b00ac1fc85df2e6e265403a89938786264c41d49958b9e0f840c8859f078620ec41584dba31e1e3466d86bf0e764a4c4a185bf03c35bb42cf819103da245cb90828f0946136c0f0952a8057121c01546af8d5e4822358c0e52e41187e35f827c8a53140c17f84832976138435a861e805700ac2ef85290d622c2c57f87b1241200244c9c833131f20a473a46b18bbe1ac457987b115d60022358c6b1148e15d42ef87b1131d1ac61f083c30bbe48244158833231e20a43588d3909da2c140c2898f9cea0022358cd750d420b8439483f307f2177c3d887390012173490f84e90f1a336c35f873b2f7e4dbc358920a8a5300ac2ef8529131e0f8c54485cf0f6200242c380af871e02ba4c7c5290056263c42b83e30b9e0f0c2ef80090ae22f34160840109d213b4415844d1809263e2ef87b10012215e2c383e30b9a606a294c02b0bbe482441988291b025354004402b805614a458a8aff07ca4824415918f14a60f0c2ef85cf27761e3469c80090d7e13b413e8b228a5300ac2948aa916de3054904917f10662fac4148d810ae100ae01583c30bbe28045248d39303e13b458781850afe00223c2c5cd07be0f0c1c28784805700ac1c1885693171d1471c485787be0f0c1fc85df2a725d1c63f86a1105620cc394918f1052173c3c693bb0bd21afc004857109d25bb4bdf868f0d16098434f83b3074a576a294c52922f5120e2e485db05fe54ac24184e08057177c0158c01185e2c04904883310523604004818518561644c0f402b87f2177c01587991616262c3f28571060a35da015c5df10ae0e145798a47241220ac8c793bb131e00ac004485787865d1c4158833231e20a49dd857110ae263e2ef8a4715ca4eec160800909da0614582498b87be0f0c2ef8a9f16160e141fe882d10661f644148d81001215c45f094b90b1a2d942f581cd09da30f24c4c51d01b21ae47b58e168a474a0c0248043026d12be29184ae9303148cc2349358a3a5fca3bdc935206e1a1498e93a520f91bb637682f7289e0bc417e877b18862f7c5b18f5d18111dee376953f0dda0bdc5c8877b0dda513c59c93d70dda0bc45cf477b8dda0bf45e54333a84a1ccc0b083328ddb26043768c3523025f12376c77b020226043768c63186a2fc44c485051315262635480b301ae2624143498b930230d45f8822b0dda1e6409c931d1f3926265ba87f9119e47524c3c1892efd260637697cb126626043cc82ed1812310c36183e101b20f0c11a8d752046172c35092710a0a03fc4c2c4e126be15e409c49819266084c37697cb17be30241f09841188524cebe58baa904b1414a0e890702711dee37683008e6317249d6472d8b9224ca376c72d100a1bb45d5472d85f61bb45ef82f5181209e49468c352ea630b44c0890911da03944158c3f1ec63b7a376d7cb05f62fc4115851d0226285c17a8c1b0dda00a4be246ed84f20f1436b86a10dda1c0ca30829320da1fe436286c7119e1a84a30877b1f1e1cb439884f910b220924c0c279186a0f84ba98c2d0556090ca47497fae020a4a4bed3a5208d25de118897692f70e8c0a8426392f6098c132826f1c6d098e85382631d1d08c64be8231104d25f6234847508ee) (q (ReplayFast.packedGroup 6 0x30da111ca9917b62c0c11187b516b9088e5818bdb0a06177413c83e903da172494682231866161c6c0921b12a621ec43e88810d7e1a843fe87f70f8e5c8426780e501665cca111c5031606173c0c28c312d4212fc04184ed2436170c6d086bf01ca3d2a0f0c6a111ed02ee4ad879680af179c43d962110f9012e025818d00ad02de163839d01ca20f41b440578096015c1f7947f017e0c5440f88a32c2e08bc3af828280af012c01581e100ae00e403a83150176088c5588aa1127a1d1446d87a711b2464401c807507ae4c2c39495152c2e05f450780b6844725cc62587450afe60c202bc0bb00ae29fc55891c51279015e1f485cf12e62fcc13c94b9298e015c3eb84e909da312c8c78c5d277607f403a41e18056012c05d85dd03c200e41eb831500ea088c55087452776236446d91910f4e4c2ca8a872902fa585c1078a0f09460d02111c6d703ef15fc28441e187d2079c01581e114fe0f2c13c81f7015a211c03a85dd234a2a849dd88d923221fccbbe830b0e52088c022836b07420d040b281d3085107de53f884700ea15fc423807504f20f2c2ee83e903ce469455087452776236446d87f30f4e149ca8a977302fa0d341ac8435041e424c7cb806483c30fa40f0807503ee02b41e782bf00fe0d520fbc1e100ea0fa40fb82bf8b9e15fc305952527761cec43b8be283ef0fa42e794b90a6a07da0f0c3e90322167c1e782bf085e02b425f807f06aa2fb4276985d11161cec35f894303c10d561f494b9017a1f5c08e918f01ca136c49042bf8b3e064448b96ed26ba1c841bc8261087a0a3c34f816d03ca011420b41f784f2531cb1684de833316142f140bb8176487405f97052abe0c5445488d92322228c0b69617045e037c394957f0d421de205fd7052e7502ee90e8a5f017e00e418a8b7316ce4eec46f882903320c545b393bb11b61e9c3a280ba83332dcc2e78b7709e2259a05dc5dd0a4e15fca8a977302fa10d40fc80650fd202ea05fc5cf168609e407483cd16ee140c02b8b67108e2dcc9dd874511b2236c8c887a72efa1dfc39486a101760dac0b695c3291a0d0a05dc84716e60eac1d0951502fa47fc05bc34102ca10a202bc3e90626534c43b953701ca1cec120878b23360b0a025c02b03ee015ca9f804b034e2b1a025c1a70b9e012c5bb893d11b2237c8c888290cfe2d0c06c80b716e6161c2f184e909d62dc407f85dd123e56244c240b7834e173c05b858d0bc502de5bb84eb12c22dc2025c04b034e2dcc2c385cf0a4e1c0449b8b668097176c28e80b701fe012c27086f70896365409e819b03a902deb7685db0a3a03fc02584e10fd20de46ca868f0add015e0fb802b017e015c5638a4b017602dc58e40bb81d2460457440b785320dec00e85dd0a0610a41aa89c480af02fc15f829907260664221400f816602ec05b80b1005a015c00745298ed24d5cc2d444380ea161c1f4921b0d7e110a273c3e90b0e486c36298310e7a1ca4397941b02a61d02221c29906aa5c821c9c0bf057e172414c85df0f320e4c00480390a9e0c146bb858d21ca0fa40f6921b0d7e0bfc41843938726161c14c87e507d225ccc18921b16de1cec35f83f324163e2c37384e6887b0bfcb904393956224f446c9191230219fc53f42bf87d2297c4b98b77057e06145b896a1010613b490d892d06a31afc35842bf94be25cc5bb85dd07d22dcc2c387e53062486c5b3873b0d7e0fcc905921100c90666b76854f01cf176c29440bf817e18f451f80e700722b040748acf0f2606142818ac9014213b4c3740e98d5215aa073c07501ce5c1456740e7947e173c49e84f10c4902fe1f782bf03321ec401c80e706a229740c2850314c20284b3e80be81cf5bb43d8803901ce1e4c2c685db07d2173c0c285032436179c35f887b11025c8403287fd109e039421a8449051e1c3c342843d16d21ebc5a240e78b1a00e42a183e90b9e179c43d887d231e464449e878b12422dbc4c18b4b0e861cfc35f86c5079a5df413e89530c762df4307808309da24b448a80e701d202ec007419980ea161c1f481990f26177c2ee921b2a4a1afc39d972100ca042c353876f0ed2110c2d4419980ea161c1f485cf07a20fbc2f3887b10fa463c3fe91910f162484454873b0d7e0c4c90589570332090427380e505fe47fc394839289cf177427284e709fe614a31ec3ef057d181e1f7841bb00253321a8ca6714ae181c49e42078b924d2c20d820683ef0d4401583e903ee5c1428e85df00961afc90d8021030a5a820fbc3e92a7e177c282804b0d7e486c2be802103ee5a82221c6930a061cd43f492e308861c3a284c3e9243660c436286c70e7a12862e794c90653173c2f3887d2322486c0f383cf12a61df410e832886a300ac1a8833707d2173c0f980750afe486cc1885e70d861d1443e87d909420f44b8c889116290cde01c85cf066e182c49e88c315e10cde1f485cf066e179ca64921b10fa1b0c3ec86f914a50cde1f485cf0a12293427f83368a13173ca6384e907d2173c4b994b90c7a14221a8c3510fc60fa436b81e700ea0f3c2bf9549243660c44a9887d0d8a1b1c39e86ac8fc701d42bf864787d209e41e581e72a92486cc18895310f621f444386c50e8a1aac40e87d9043a1f8c0a291b286a300ac2e780390a061ec40c2864706a2230c5734351879e0fa42e786d703e6) (ReplayFast.packedGroup 6 0x4be004802b172902fe06c8946805702fc004812f066e4fac2e7833707a22e84015954b05ee2cb4076887d0bd203642758947173500ae2e783d10ae200ac2f4887b10fa463c9dd8b97044622445964337866e0c1c4718b850b9e29ac59694c72c1a13b4394966717350cde5c28ba10b9e0094112867f14d62e6c468921d0b4e3434202964916590c56281859f2dda1864988430787a205ac2aa97a1213104be00480bf025e2e641f185cf07860c1caa58b2d3036156c2bf8909173a58bcbfd43078b9e0f0c53584150d922e82097c009017e2e645c283e3060e173c1e18009017e04bc4ef8b9c825f173c2cf812f083e2cb2183cb99170a61045d086c914d50b7e216802c8543167c097429f8cfe13ac9ee4257812e038c6a5859d02da03d44534223a35e16d40b581eb07a20fac1898c8705423d9a071c59d1a1902fe05f8009172902fe0048ad3001202fc07185cf04461e4c1e8944f0532095c5ce87e527422e5a12bc1eb0b9e1e4c1e88039170a16343cb887d23225df4394825707d60c4c3a8920b26de0cfc79a876884af00e43c983d1172e0f9ca92873b0a52103a071cad30b9e038c111c8c31659038e2e78ba107a207aca278a6b005600945c285712c6e03843f2815302ce2e5c16f83eb06261ca4af7833f2c0e001c14f82a106720a9c4b28513261102fe05f800915a502fe0048b9907c616342e780af1731012e27882c0806b1a84014402b94d613c45d0400980120634004804b005600d46018a892abe301c2e680bf27d6302c27885e910f6463c9dd8748817f00ac0258009006a300caaf8c0707de2a245e680bf169a52e43eb87e1231e234c33f8c0b0f2643d41d196bd2776300205fc04b0056002401a8c0307de15541aa4035806a0fbcaaf80750b9a02fc18a80e31516149c2bf93bb0e8a154a071c0e3017e0c54b82955f00ea17344cd80e32abe01d42e684f10bd221f405f83d10c5e51b435083b311ee228a071d7052abe01d42e6921d14b22d6427880bf062a2d3c31293ba806b48745468b510b9e00d45e883150ae223bc6064035804a531ca648c1d09da305c2bf818518310026015804b001200d4a9f8c02806b54fc18340098096002454480e3181613c457985cf1d1a2f348c085711c5a2d32004c22301c6012c1e88009148a2bfc2e784f101122b0cac385e915c621ec43e8571231e22443d5400987a2177c01a8a9504ae29ec01c9181001229646c087e510fa224454542578cfe231c8c78257133e296212bc3d1040e095c03a93bb151500d60448337007215c42e6858706a621fc3ea88c30b0e1f9401a8b4e866f163419b436996b201f459e4337933e0cda1a9c5eb09e23604612433796b20c3c59e422381c6012c0158c0315ee2a3460e84f1066e01d42c385eb10fe1f5443e919110be1f941118c0c866f30742e78a8d09e200e47468bd081c7038ca9f80e3009600ac601830795ee069c4cf8b5081c7012c071970515e6173c04488c31699095e303837a81c7012c0158c03151a2bdc2ef80e30012161c3f28d81181a21f443f885f23221f54111c03507e6173c5e8977129925df44a98b510e521a841ec85c90046506c0a985270a7a109c268841b0735038e2e78a8d00722f44bb88503030a5a84a64895316a21a8414c854f0905012e025818d01c5012e071953f01c6012c01585cf1606045c4618b5c81c7012c11180e304ae00ac54c803901820c1c22188db11ba206440183ef0bba5c5c0fc9197152e05f4072874506a50c1e02580e3060e088e12b803900960cdc03a836912e615fc111436981c6095c015804b066e14644b98c36866f095c01c804b00564fac61986d7230207dc5ae425780960cdc12b8a9f01c600ac54c955f018217341f78a7d04f21b0cb8a8226866f095c071804b060f00ac54c83ef0f2643d41d196bd152e207cb6e425781c60c1caaf804b00ea173419b835511465c5c00a8013037e095c27484ed086a59f4bf984a884af531c12b8be086ab0c0c1b4433781c60c1c1f7879321ea0e8cb5e881f00963f747d985032fe609747ce430781c6012c0158bdb066e0c1c61b43378b9e13c4a63848b16b90c1e025802b17b6173c071848b16ba52e4a6387d909da21f461881851cea30ca0dfcb3f004a2d92071c04b06aa038c8c081bf148e25cc58541bf8ae200e42c381bf05b22a7a0dfc587044613c40df42238a122d920dfc25713462d92071c04b0056088c1aa80e3011210bc2ee83ef0bbe5cb40fc80e5020a0c1c21a84ff037e0cdc1c98587001211043c04393a00e3ff436e8cd2866f2d945f083370fc50c1e2c8843d0bd621ec8c78307088506fe21785df0afa166c0048d8110f6463c22183e919a660c449e86c50e7a1b1c2508b6481c712043b2804b06aa00ac1118089085e0c0c9d3839301c613fc0df8493093e52fc9719783099906fe0ba81be81c7028421a859101c512061aa83031f91110e49e8a9e887b13ac2768a9e886b2a6c4b98c3c885f291c5858ae52b0e2b12214d231263a41f21c9c7590eca0db4908920d00ea01dc2c3869c86d30fbc6a643558056012c11186fb0056012c111879306aa0d662ee92111d8e01921aac107263a028434981ba820f15849d38106857f166c240422395322c0c11185710b0e0afc61b893d09e260ea15fc5870dae1424bfe8b5c84472a645ed822301d2))) (q (ReplayFast.packedGroup 6 0xf3421689b106420a9c15d819d03062edc2e785e712a60f9c43e86a5243654948c886632efa001465c41478a26513c216814715a201f452041478a26513c14c842d06420a9c0a383610b0e360443d887d10fe21948c887d50cfe29a40bf81cf090505fe2e683ed07b207ac18992ad02fd051ea2782990b9210b419082a7033a051c5348b8909e20b9a0bfc403140e136c01187c5050a00b439d817f28690b9e10f86bf0bb209f425f84df08565d24173802c8a2710b42898ae1085a144c4cf8b3a8a2710b429a851315a22b7442486a90afe254a289c321054e10b429a8abf15a2561c2e78a41044a144c56d4535885a173c0a388c31655051e1e686a9028d14a62898ac88a3305ac5dd40f3879650cca2140b1850a03cc06380b08127145c049813f028203e40ea45138202352a284d0b51c8209bc86844e78b924a042b642d79a960b5c13e42d185a2093c40444df8bb2228226dc3130ce6001c19f44d588c2452202dc05b0c9912869568402889f1d8c1a141298262336207ed8292bb5017e07e83f503da0bb413f83d700be0364ad88128885b0c8410982a7854e10b40078009089e1e4c1e893a10941133e30a86110ea512a63c987de894339d443d918f27762b5a227c009025e003c153844e890315fc16c444f9cea21ec8c7969315c105562e6887b10ca0552153c42d001204bc00783d1089e516418983eb07a2150c6c0887b10fa51b48c78481054e5a4c59d42a7862657bc1f583d103d658dcb0382a70f8912066c0887d232221ec8c7969313622e4c273977c889f10b4004812f001e12043c993eb1b0221f48c885430b0e177c3f28b892efa60c4394873b089d1206240858705b1120e5db867f171112063f28bb6885b10b421ecaeb001d10b6216800915b110b6216800f025e002421e444f8ed2110e3b586930b5110f66c08887106a48242218b8b1b0221f48c883cd0efe1a84bbe872910be161c2e688c30a4e2ccc1ec85c902d6506c0a985032d2e1322216c00f025e002421e844f13262c742a185df0859113e22185751b01110e8c08e2d166510f6007812f001210f456c8ad10d5e2b8221ecd8110fa221c8c8883524122efc33f8b8a82d71f945d740ed97161be4599400f82d603b400788e300e903b6097800902d6003c0764361a89e01d2076cbc900ea513c1b08b8f07a22f2403a8b3705ee03b446c893c86c30f4403a944f166e0f3c0f3827923aa1aa446388cf11a21fe420282932aae08a40a98f67067a0d845d94435827e04f404581d4885f1414217435386f20d4a18ac5030bb20194a94844900af0a3ca95400f82d604bc0048057001d0a861f4866d1241095e34586f30dfe250202bc3150542238c9ae83d104ae141402b842f85ee03640a082810837024443c405787d2173c20d8b9316762f1413c83cd03ce162c02b441b927a0b6446c979f05810c5601c859f243a106c3c987212dda17642818185062a0de4c05973900ca10cc224828f0999106e90e80390b3e048c20d8d4b04fa5ce4bc1927129c616cc94b830307a2028c205875508430eacaed441b92a225cc328437b83aa5072071c59d01c6145c04b8947027e18840f142bf96760c3c52a40e986f62cea007c16b025e0024007879301d20bf415f845b2dda14741a986bf19a50d4e38987150d160a3a074c79307a2173c074840f075608cc2f3901110fa166ca368b3501422afc3d18a5481d303a4119c18508b503a62e483d119a61afc2ec8503030a54a42108208801f003ca2785cf01d20b6449e88d9232219fc1e8842f05ee03b42c68abe81d32b844618b3a801f00e400780e90247173c16c8a791726532459d400f8072172414c800f01d3060c21780e92a79003e2e7803905b260c466985e713622b8453c8b930cc61afc362887d11020f348c887c712a6176413e877d0d421aac25f8bc50e521c64002860f085613b404188b7024636843a380b301ca113c00741ff8b1a2b2a0bdc5c90052035ca0a416b825e00240b5807517760f0c1f092091aea0b8441688330d421f64414802902f62cda0fdc51d01b20bec4a389a082d707fc004812f03f606140b58233241208de2c5823716690b062c58b8c8467482441988292a9905ae0c284bf0a0617640f583d90b925ff41a9842b241220cc414954d0afa2544119816b083608242b2839b2c461382119c233085e13b4160442f8b1a2b420fdd6ed0bb2140c0c285cf097e2ee41f4858b0bce486c43e86bf0fb246440328449051e10bc59983cf03f6555c98580b302a61ca4c1584cc885f140c2ec85c906a65e2a16fc59d05bd0e4e2098f650ce107fe00481ff179207fc0048392885b008416c4393890e2eea19cc0351ae907fe004812f06722efc1f081ff16760e4c20f8ae126ba167c16f8bc50b16173cc0d441f87c20e3c49c4393807229e48bf8b9283ff07fc01c830519ee0e4a19cc12f0bf60ce21c9c5df06a61e641c9441ba6ba0f642e4829902d60824065839b01b623f21c9c0392b3d0dee33f8b2a86ab60a43b6433980120ce409742df8a0a0b7a0ffd6ed07b2327c014835303fe24c42df84bf0e9a36321a9c3d90e590ce619c8b330b9e1c1a19cc1a7007229c45c584f1061e1aa41e6858b232a187c5dc42df8882025c6a584ab01f603d416f43378b9e1352111c5d90a0a520a0ffc5050b9207fc01497830cb1) (q (ReplayFast.packedGroup 6 0x47441687d92972134a08ec19d028e0fd410f80e50056338c1e08a6d017a52e44e98cd1023a1f741cc87f904d20a420a3c3f5028e06740159789170d051e10f80e507ea100cbc483e30782079c09785cf04f24824afc8227105620b4363918f0ffa207466d82c306b61c740a28146885b2eb449e812e8807040410f43f5833a2cac01583e313a620b48c8865a8307173c0c142d985b22e6210fc21f033a00ac1fa43fb87120fea1fbc4e311561a4c04b84af0e22131409d421f843e0674201832f0afe162c1fb4403805615fc2c58ba91a962e9a1fbcb351a962cda1facb3307275e245d2421f833a087a1b0d7ed07e2261c016432984f6002218fc81f11fd0c4627887ac85cf0dfc932424b802a05a424a824a830f46940c782e70b6205a4bb2820280675ebc0198187113e1232019c3f50d4607e40b180330b7225ea0cec48b03390b9e8d2818f110506760ce82132f1200220cec2e7042600240c683112abe2d4452f897316ee06743d24311842600240c680af815e1e92183cce51ce90b9e10997cb00110b3e30b8376857f4eec8c18782846f2a7c8ea8a7c846713c42fb421d8afe2412108c7ef190507de2e68224824717fc9dd40e9879a49da031c213001100ae07481f70642018c0078009005615fc2e68321000a179c44388352412191c90e8b3281d307dc1908063001e002401580050246238c2bf921d0b9a179c43e91910c8e03a2091c32100c6003c2bf8005243a0c84031800f0b9a179c43d918f07a207dc004802b02464eec3c9864727422cc20fbc32100c6003c004802b03ee264c5c541f783ee0c84031800f001200ac4718481172507de1908063001207dc21e8b8a83ef0c84031800914d20c840028063001e0024015897317260c1c0fb8b2a83e34824a87899483072cec0128a5480c7018c90e8004815b15fc5e440638426018c0f88b2b14d251245c582110dae173c1f1860b0f1a50bc33181830afe02b416041838b9e2cac305878d079e179c4a9887d0d2e46440c1872b065108461098a6928922e2c2438b9283e3018c1098211043a2954a2481f0843b08441198237043a0afc2f3421d8796084c43e87d92322510cc3181830efe02cc0a987290d42087215fc5cb287908de11983cb0422018c10985f3304a29c2119c3cb0422018c10982372892607c1198bbe846f0f2c53c82338d52254a10fc5cf07c60e4a10ec705068508460318213000a084452a857f0b16512459b8b351666025c1f19841043e2cea108c21d00c6084c2bf858b042251240568bb9046e60fa056c00505ea512404b82330b9e2eec1f1860b0f1a1afc056862884670aa400242118afe001406085f3046629c42e78a6f0ab6084210ec21300c615f42bf858b057e5124167821d177208dcc1642cf8b9e2eec2ad982c843b001404b96ed063e142c220821d2c990afe2bf800514f2254406085cf0466182c7468a6f09d211f210fc693043d0aa63498097043f11044c0421d896219241fb419d8b1606145b840638226084c0028063033a0b0410e85f30afe2e4c5c784f104662e2430f821e833b084c15485f3033a01f459d419d82260aa42f980630afa084c00295872a661a842bf858b0da201d45e296ed26ba067427f84410f9d0aa6089806304260aa42e7857f0b16009459b862b16690aa608994b90fb215fc2c5882d00ea60b42e78025050b2efc0c28bb884671d4447d421d84262cac3208b8a80c7084c0318b2b057e17cc0f8d81f1665018e0f887d10be600141098b9309e217ac43e88810fb2464442795570306054c29c872906864c8c0318b8d0b4e3f8a0f8c7d10426607c5c5419d812a0c446a54183a6165df4595416b83e21e1a056c5df015a1e620a8c0b502a1001607c800507ae0c84153827f26ea001419082a701f20bb42ef948b000a0c8420e82a681f3001419082a70bbe107407c82cf2b925b8c69640f9885a0c841538005083a15c4076857f15b218dc56b40ed800a0c84153827f07ae03b49ba85710b0e0bbcae4841d085a607c0b540ed800a0c84153841d0bbe1e64b1c800506420a9c20e842d01da17342c3981d02d503b6002857106420a9c00282ed0bbe1074a4540af8afe01d2002c0ed000a10b4057857f15b900160768005085a08ca076c0af000a0c8415385f3085a607c56c40af8b1a060c002842d0b9e03b407c8b8b07c602ba07cc5cf0bce21f48c8977d0e52607c21691df07b207ac2e785e710f6219419082a701f22ebc1f88313033a136c5dd82850932093ca1a920b02fa26da07cc42d23be054c2e785e710fe1f5419082a706920f9c28c952502fe01fc10e80b101ae0bd428e80f90275087603f8a7109ce020c5dc86930a2a166c15440ed8306173c2f3887d0fb210b4c0f80ec81f303e424c4183800a0c842f982a682ff50640e841558cc646449858719028f46441e795112616087440e863b0d2e1d9a002c51307b207ac2168321054e00148ef815302fe2b845df81830786051c2e78bc90bce1e1443e8cdd10be0fc418994ad0e52136c1428499049e50d4905817d0e7605520a3c42d15c20c84153819d028e2eda0bfc42d000a05fc2438ad882ff10b400285cf0f2e21f44439191106a19fc3414147870a40fa002c513053210b419082a7289e051c5708b9314f200145e485871b0221ec43f88650faa05fc0e78bb6800b) (ReplayFast.packedGroup 6 0x173ca1088d9232250945d2800f0afe0a2a049c11f0782007c14082ed05f60f8c200883310520cbc0498e75001d048e12181228503007c140801f1172047c16c801f0726003c4ce8e7485b3173c08f88672f1204ba049c093025d0b5617b80be854f0054160409381262eb419b8ba485170b645df411f803e07ec08f42458d72385c11180d90eed047e00f82a705ee0f4c08f801f054e09141e982f72f0a2cea122c2a7003e0f4c17b8245023f0a2c06a8201023e04dc0b182c3818a241a14fc0db2d5d091600f82a7048a0c841e982f72f0a0a7c17b85ed01b224f49a093f311b10a7e00f82a705ee091416185cf01b2251c14f8b52848b0a9c161812f003e024c17b80d9128e091459a42c3803e0a9c1e99474858314b416a42a7803e4604153818d16650a9e2438b3b090e0a9c402959d16de0afc5c0428181b2141414042a7803e024c2438b3a85430c34173429f89d6192a140c2ed25ed048e3a2812284af1a3c12b426d878e0cca11bc5d10e0108ce28e89a0846309ec1ac42258afa08c2111c9891269087628794dc840f0f5410341f781f6088a0dfc03f132d03b60978c0881d306cc07640e386420a9a007c321001d03160628280802f4b1400b40938daa0022047d32909c501f6047919d0059012e071947480930e949de401f8092007c0ce802b170e012c3c9807d07aa1a049d08b8517125fac121837f2126568c12a868b04d901f60ce802b170e5e24595401f809206745c9809314d213c4025807d00562e1c2e7801f0afa0b042bf81f7171d024e024819d172601f4a27804a80fb0674024802b170e2cac03e8a6909e25d6c3ec887d302901f6024804b033a00ac5c38b2b02c20f1c0f39425043a231c5c7918f03122e2418683e70b9e508440e892101262e12024c07d01d2012cb3385a70f2600ac34988890caa01244cc857f222a459c135906082f3169c0fb40e9809605e403e8049037e03a20fbc551036106fea1288cf0ff223344078733078a0f5411585c923ca0814059815306620a420d8d7af23ca032c47c41838e66509435488cd101e06c40a98661100d03a60ce802b175a29b427885cf01d208cc35f857f04fa2ea20bcc049033a00ac4b881792f12060a0d8c3cd04560cc44bf4179965e06c45d6407d8092012c01581790afa15fc0df83d500ea01f42aa87930d020fac7ee97eb2cfe21347ce407d809206740bc858b12a201f45e241bf833a05e4015858b0bf906c62e7869082f3012c024819d005605e41ea81b10aaa1e4c1f597eb037e149c0fb8e751fba3e7443e832506465bea0fbce7510f65acc5d141b1809601240bc802b0f4a06c40fb84ed0bd622048f287c7016653020d8c5cf036107de1878c3c83632a7c1128a9a82f3012c0bc8793009206c40dfc0750b3e40420d8c049033a00ac2e68e7510fa1f640d894c92eb629b20d8ce7510fa46440ce802b0cb505e63d2804902f200ac024859f03163f447c8826904ba09ac70a8fa7200e4f2ca8e85f483174ea498e81e482f300ac03a85cd1cea21f48c88147299208da0a3c1bf14b5012602588e30096513c02440e3874a06c2049c2f103ed01260ce804b028e01240c480e30b16110404b803d00565abc0c5817900260a7c1788092828f067402483c501c6051c4688405118e463c02585cf0346162c2bf93b7088202cc19541a38afe2cda024c0e3009606740158bad165e0f2c2c5857f174e2ea404b803d123a062c0bc85cf00921aa40d1812f05e2251a071c04b11c6012ca2780e28313167c46481970ea20faca8e8091130e483a071c42d0312012c0ce80e32c5e0a7e1e2822b053e11f41508f5d172d0a8611583c508790a7e59d8b2d05422cc2071c3ed05e251d407183a3088253fc2e782c3078a08ac14f847d976e10f61bf8332885b0624025819d00562eb42f681470b9e231c14f918f174e10b417880e283ef1afc13b81b182024ef20c4c04b289e06220d1c6c31035062602588e303460f140d8804b033a00ac2e781f7088200f42d3809702a6078c0c481790092051c463918f043a0cae5e4894728420bc45ce41f7833a10f40d1c19d00562cbc5d481f70796149c0a3803d0a2e169c04b88c7119a054c0f1886510c214f40be8427034623d20d8c19d005606c40fb83c50882051c4668861065616ac2e68b3710ba14fa220d789166910f62e7832b85860cac5e4840382c20872195c5cf053d0b0e1128b3a83ef2ea45d681f7174d06c601e85a7012e511c0f1814903610a8636182a0850b025c34984ae844f173c113421f860e2eb208ec3890655012e025819d171600ac0ce811d0096173c1428a710586087a1adc2c31ce9087e36b8ba50bd213b4183821e858721f48c8942517490a16142819d009601f45df4285833a012c08e8a708097067408e804b050a0b0c1ad43f58d264bfa1adc02b170e0ef473a85cf07c6553420a8075058206145c942c38096067443e9191005650945c3404baf960a1408e819d0056012c321981f09da15fc4cc8ba6850b04740ce802b2f9629b2025cbad009629b2113c3e31225087e1428074823b04740bdd52f074a26bc0b197af01ae1414a0e8825011e05ea0a3c02b0cfe1df43998bac823b067408e814700560e4a105d75b025d051e0ce8b33023b0fd40ce802b023a2e1c105811d033a00ac6718b86823b051c1fa819d0056))))) (q (q (q (ReplayFast.packedGroup 6 0xcba086c21315a9038e109800880bf0024071800f00be172406b81eb04261414080932b15ba398447588ac80bf038c007800500be0cba071c1c701c604340608207148104360e3830701f1038e0e38a4b07c604342b88a433082038c529410d838e292c07c83bd0afe0e2411340e380121b3c0f580c100af1764a55810d00ad006e00f800f0ae1002615a801b03fa038c004819d065902be0c7873b04620dda00dc0e3015e022408f801b022e07f40048331077a0e2c113858713321782057c0e3022e00240ab8207015d055e0fe80e300360024be58af6823f038c2e7811f039a055ca9f820b03fa038c00481a30ae21e5c43e87d927a20da2105c0e302ae54fc0e6811f0b9e07f400482a714b1055e0e6811f0b9e07f40718009060a082c0ab8c1c860b07340fe811f0366173c0718009060a106435f83c912b20cc2182ca8d2f3629620e6c33301c6047c04481170bbe0ce403a8571060a0d6c0e687991aed0d6e2e7879703fa038c004888110fe221c3e387d5106a24bc60e8c1702be252c474838101ca4d1c606433981c6047c04481b30b9e07f4004858706620f8c21c433381c6047c04481170b9e07f40048a8d02af24bc3018832823f173c07181fd0672047ca9f815706b60ccc2b8435b833a2b8c57f869115850cce19c81fd023e055c2e780e300120e4c27885e910f6463c9dd83332e2e5e245a7433383fa038c00484031585055e071953f07de17740fe8009148a0d6cb8b81f915160dfc1b1411f8672047c08981fd04162bfc1c98156841707f42e780e3001213c42f4887d0fb2082c2e78332872707f4071800908062d6208fc33903fa038c08f8a95090e2a3208fc009001e106457b86bf023d0d6e0fe815714890ce60fe80e300362bfc04481fd01c6006c08b8a4509e2190c57b43378a0617740f692e30896015e03285030b92196421584490b860e6c2958056856b0ad407141fd81c607f415ac61b00110a9e9e887d9117907f607180092f120cdc15382b501c607f42e78009060e2b2c0c28ac909da192a19bc2a7056a07f407180092f1225cc56742a7856a044c15342b587d2038c00482b508321afcbfa8920856b038c00481fd056a5e2451f42b5801e0a9e00f81a30ae1087e007821e83fb038c04481fd02260fa40718009003625cc0d180752f96173c58e94250f4a140c463844d2d4107f60fe808901c507f607180090792173c08b801b149608d452981a300ea0614526981e8347038c1838008825f207cac040e3825e003c19b81a30b9e04bc00780e303fa186c15341fda89e186c5d2858d078600d601a8952834704bc00780e3001e2b541f485cf065e50943d28add118e116c8c7851703f904be0d1812f09ee068c097821f803e0c1c2b841a38672068c071821f0b9e230cbc48ad4843f2afc30d8b2e83470ce410f83e9003e15c401c86b906b60f4c17c83570f2610441d682b50166068c715952c8347068c3728b3086b70fa42e6839315d639d4305887d27760d6a1c9c1a330362cca1adc35b16661c2c5d743598ae2173452a8e75060e182c43e8a6d27760f5c4488a6e867307ac1f481c70b920d6403a821f030a0ce422d893a86d72b540c2845b0f490d661f48543038e087cbfe80e30b9e177c19785871b02549443e88870e76464441a920906b61e4c1838b87079a5df4281872908861b6219cc50306290cbe1838ad4865b5e2456143158bb21964bd48314843f0cb42e7832f003e071c2b88b3b1cea087c305887d07ae22449dd8bb6865f038c3098ae0865b0cb41978571003e25cc19bc4f7025d0cbe1968973065d0cce1f18dcc865b173c53c8a6b2842237c414832d0ae2007c3cb8a40865b173c53c8a6b065a5082198c12f0c362bda197c307025d0cb64c788de840b2cec59883df0829006e00d801e838f460400f414b829605da0b4c01f00562b520abc571003d03e607c8a468193062c7c4401b82ae058c2af8169003603220abc8c106d60eac1ed820102ae08120b4c5dd02d2058c2af82ff038d0cae34986cf2ad5092ea6888f30322092a104d28727520822191c7db0faa19f213ac37f04e9080e94393a904050c3e1f7939685cf040471a42df861a09e4115837f06590b661d189aa85ab1b3c26381012b590a4e114937b2ec20a4a11fc527047d082e1058b50848b0bd428884c702021b3c1fb405f801e0c1c004805f048a54fc5814245801e0c1c004805f002a06662438b0a80bf017c0154015802a066412280e905aa513c42b8ba485ab00540cc82450b9a03a4153c8c3165d091619481998b6e00520aac9a52e4d0056471800f000a0c1c5818199001e00141838ad5001e0c1c0028b0307c62b1400a82f50782079c2e6824515ca5ec48c7942f0f1a4eec35f890f04ee2074c1f95f9028a05544164015801e0c1c00a419987c60ce208fcf7f15850126024942681271a3c38b401581c6002456a400f803e024c17b83d308160eb406c82b50d420b5447194752f0a047c0078bc51736173c8839420801f007c04982f707a6102c1d680d9056a1a8415788e328ea5e14316811f2a22231c8c7801509d213ac0a08bb701224eec00793f6802b047c00f809305ee0f4c20583ad01b20ad435094752a22234441482af085e00549fb800f0b9a0662145c2a705bd0a0604b87c08127063400f828105f6024c5df82ed1732) (q (ReplayFast.packedGroup 6 0x145eb44b7800a2e7a257c00515f9125600284f4891b001455e448b800a2aba243c0050b25120e0028c12890300145b6447d800a30b222dc005189d11360028c48888700145fd4441800a319221ec005178d10e60028b7e885f001462f442d800a31aa20ac0051351104e0028bb4882300145e54403800a2c6a1fbc00518b50f760028c6287b700145ef43c5800a2a721dfc00516110ef60028c3e8777001461a4395800a310a1c9c00516490e2e0028b1286f30014594436b800a2b321b4c00516410d8e0028a8486c300145f4435b800a2e421acc00517e10ce60028bfe866700145a44331800a2dd2197c00516f50cb60028b62865300145324315800a13e2188c00509e50c1e0028a50860b00145ab42ef800a308a174c005184d0b7e0028c1a85af00145c142d1800a315a15ac00518d10a9e0028ab484fb001461d4267800a3082123c00517ed08e600287c91885089e00288d7188508963b9877504c1087e116839484330e8499b4211800a2d5cbc480ec8417036463e4207800a068c5de8205800a068c62f8213000a1bb460d88b9000a20146248c3516ea079c1088bf083ff00145f4874517f507f60029789167107360028bc72d262e7a0e3c0051671068e002898d031a24ca0cec0052f122dea0c3d07323d242d20b4c5c51045051e06c9534823f17146b6410d800a015c01980750b3e092c53b405780ae00cc03a859f11ad015e01980750b3e092c00285c910a2140c0198075030a17642cf81eb00ae0c5425f807d21ba10ac29583790d1e4cac1cd844b0c6903e64bb822501f2209c236913281f311e4a4f40e9800a2fc41158c3481c700144b740bb8ba6086203ec005178500e60029425153900ce90e898d000a00cc00f8213175500ce00f803307da155403e8033017600e42e491e5269602cc0a9865d019b201c66e4039800a0f245f48733007102ee00f9217006501f600f803307aa0fb42a19217190e4e84bf58187015a08ac2e491e52f5e032c9a5836102c61d6c3ac8723073e0b4403e956f1c4212fcb2086c107660ba426b9398815b001490b8b9080675f2c002801f00662ef2054c239263a4e9c943980d099e377475c82671d81007e4c6801e80c70014054405f800a29da01cd6b50ef9007e245801f243a00d60028baa803f122c00f402b8ba250ba00fd7cb0056511400f402b800a007c1e48321004a0f549f587930aaa4e841ee97eb173e2e445da89750e660dfc69a82de802b001400a4025800a2ef200fc98d000a2e7c5e5801ba84a17444294019800a214200ac22b17d1003e00282468013141408085d903ee24fc09e40058012084c00a8005003600ac004841d07ae003c177801f0032235446c882d307e563a00cc01500560014004841d006a006c5758b32801f00540158005006a003c00d85cd0072009400c83e330360d6418880ac803300540158005001210740078019003629c45d780e9177d009600a802b000a002420e8035001e006400d85cd166629541e18204803f005401595c9001100660048015005609fc20e83d70bbe1e646968d2f0ce5005600f85cf11860064004806300be005400780250199017e00c80632a7e007c2e783cf0176017a066c8b5160d018e03185cf1186007a031c019001e009456a405f804a0064007811e803f009401a800900be007c00c405f806a009400c8b65090e2d74a9f8b2e803f00541738b60803303342e788c3019a018c2e7805f003e038c01280090bbe2b94a5c89ad0fb22c1443e86cf04fa0062066c025006a038c004827b165d017e07c8571019a15fc02f40cd806a009407c80e3001215c400f8ac50fca1ae45978b5b1ab2033207cc0e3004a03e40868063028e0094004827b1749043607c801f0ae238b4012810d0011051e68d8329170d03e600f8025006a2b145008b5c803f038c004801f0cca038c004801f2ad2006c57580251749018e012806314d9038e2e7814701f2051c2e78025006a179c43e87d92aae038c02f801f29e653244618ae481c7051c2e780251186038c08fc1691605038e0a385cf0bce21f43ec802510f6463c004801b2776038cafb811e828f173c01280350012051c2b8857f303e485c5ae40f9804a16342bf801b0ae22c2c07c869115c9047e012803514da2eb418884b681c730a454b8311185d0096bc487a50b1a1e94012800f006a0024071811e804b5e242e7821f0f4a06742bf857100ea00940c2858d006a162c56440258b1a00d45608025159d067610f80350c3628fa08fc57f03fd03a61f3874509e26172071c58b0a51037e06c8cd680bf002402f8570819b07b41f8827f07a6335c1dd80df019a0c6408184b90059017e17583d31126552201ac0e3289e047c02f80e90b1a1cc4946803481c7038c004805f034621c408f80e9033a2e1c2e783e30b1a0efc209419d833a002402f81a310e2047c07481b3174a2e1c179858d079a254c3508793244221aa0d1c05f01d2047c0ce85cf175a00948c08b86833b047c02f80e914d9015e0f586cf00ad06660408e2282af0e347c4411f8c36017e0ab81c700be044c004811f00ea09ec002836a823f055c004827b038e047a0b4c0050331055e004918102ae017c0e391810b92044c004816909d213c42768af11646333c115830700ea0b5c6a58d3309bd05a62e78cde82af084c0b4411f800a) (ReplayFast.packedGroup 6 0x16845fc85a515e215f40ae818f044e555c3eb87db231e1f541058a870106072c0be81811c0a2fac5f98f8b0e7600aa105c3390b8a1694578815d2aae1f6c43085d703da16842be851b107212fc222418f84220ce20bcc18f02f2082c5c942118afa165c11f8bfc8417055ca14857d0b2e08fc5c7418f86b605e60bc818f0672160c2c78443030a091a0c7c1790afa05a42eb817902ae160c03a94d50416147c0c7420b8416163c5fc420b8afa330a0c7cbeb0e660c341c0975082f3055c0bc818f0b2e5e6c105953f047e01d2105c0a517e5063e0ab818f041654fc1b1420b82b60c8caab418f86b25e6c0ab417982ae056c19081b302ea3bda0abc18f0666055c1998597020616dc5a341578b4a2b02081c15716860ccc59585d702061e440bc88d911b646443d3818f0b4a165c5608b470f962d04bd583f30d42465c402823c831f235c199417996962cac1998213167a5a4c3e48b4682af2cfc5958333020f1e547a941038a0e0cca066c107263a06ea054d69d129e096202cc0a905d60bc4108815700b2136c066810307b61ccc019807502f20d841bf8d21281505e648d88c9129a07ec99f410385d60164199978907b50336031821080b3055c17982f100c6016411383bf0d52561c196803304da01d446787a92e7a05e4126405980c6055c179805904563e241bf80cd02065e2416b410385e6055c031805909ea08ac7c4837f019a060c17886a92b0e082c08181c683070de4ac3836a819b0bcc066818306f1033617982af2cda03320c1c183077d040e1f694d3031e5ecc16783190eb6040ca8181e2855f0bc401985c900ea4d2c0b186bb073d0a5e1e6877e82af0bac02c8063042600d4071815684db19fc1134211842202a2131c08900bd06761e59451052d016617982eb055e4a1c9d393a9263a016427a84092fd60674136833905ae089c05e816104c509b69c7931d27524e9c11486a906660f6c13687332fca05841378f4484c73a8474f826f1bb1067617582af263a4e9ca308e191faa09bc809405985d60bcc178805906c61aa42464059855e0bc41e282eb271e4c749d493a728c2001c131980d059a016488d8f47064e45ca02ccd1d0812067402c81db060d0abe031821185e2084c02f40a9815254fc25b40c9834e13ea054c4d3042213d417c80a907aa0324bdd80a907aa08449d0848309a613d417c84b901da08ac1bf83d52fd63e22064c0a909a6084427a82f909720f542578063113603b2054c4d3042213d417c8063015212e4076822b09a60c1405e83cb055e120c1bf8395095e167c064439582b647840b942afac5e0aba054c4d30422018c05493a107460abc48884b68153120c07682ef0e8a134c27a82f909720c1405e80a90fd50846269806304210c7645795108597013c13fc9bd241a4a2a108c27f04210abe18284d3095e020403180ed02b60e3414dcef11c1a5d14bac427f84fe460425c427f85125c1a05dc033017601d2088c5010baa18fc08884e4847b14042e297432a6908ce308951a842f0e341e2420b890254cc26b41fb8086010484c419d9faa38640e08ef882e70c340ad978c81bf0bac1f68173289e037c0e386a12a22231c8c7862d04fe104c9dd843d03ee0404abd417380be018c01a81fd00be018c13f82eb07a60384165963682db0d0c059948c817f40647ee826f1c3d02d60ce827c80ab12fc2154017818a036405f81730116024420d816d0c2a188c18e81fb00aa036ca428119002d01560628173083605b4297877301b2015467a80bf046602d40fd85c30116188c30e817b0a0a1144934820707a6498c20541fb8c2a02442d8820a82db02fc02a816d02e6024405f80d90c2207ec105c433294d07ee062850502e602442d981fb01b2015405a8611047a05ec10383d3197e0aba0fdc4490af619dc3a7417380aa082a0b6c5051262036428c84cc817f015405f40b580aa03642828141018a036402a945701f6106c9ae81010a0a05b429486a1012202d40fd83d7031a0d043948173118e1de20b9d18f039a10420b6c0c502da059420d82c30275015606c8505018a13ec02a816d02ca106c161813880ab13ec02a818d02e60f5c17b82ed01b21414062829b072a04e43e684e1011602442dd8216872b13ec02a818d02e60f5c07d812b03b60e54152966f2df90e561ca84fa82e70f5c06c850506260cf4152822f1a924bd409597110585015602a82a50a2d015627d83d701b21414062849b027205cc07d805510d214d224dc0970116024424d8535816a0cf20b9c2fb25660bb417b92110f3205ca28bc5170a0a036406284cd2ba2138409c813d083612249ae84fa8a2f145c294c50501b213344a38519a6f6382228bc0fb018a13ec43483958a0a0364abf803d1d5908e60459212844f089c1ca84231759089e1138b0b047231042c18395175a175c5b2817502ba145c54f95591dee1f5c3ed85a110ca1f5461e87cb010630bc0e583f32d15145e5d68517100a30ba28bc2391882149c1138b0b0b0608da113c3950b4a089a10cc3ad2ed60862002c0052be5144e002897489f7001437640ef800a03ba126c005049913e600284fa89ef0014b9a44f5800a518a279c0052ea513c600297d889db0014b3a44eb800a56fa273c0052b69138e0028c5289bf001456f44db800a2bba26bc005154d134e0028a928973))) (q (ReplayFast.packedGroup 6 0xb1c3ff880123222064985835f0e520c2c8ff41a58d5206f20b7c21300c605bc0d2832882df477c24584d3034a0ca42a7816f05fe0f640a987b109ae04e4183917b078620ac41691910efe1a840e1823d0d86242c2e48d4b1dbe0d8c13b92d312d613420e1c139060e1ec426b917b070a20bc3ea818514660a9a0d2c139060e1ec40d0c4d7091606461c28d0e82cf10c4c26414787765e24198409d813a5904a4141198782046209cd4d10322167c0f181df0086041424782c10946092cace93ca8233342441d4087848603b2009c48b01fe4d1c226959d0806004c06181388027122c07f9347089a02ac1ee85112b3a100c2ed8331079e101c10983f705be106435f86cb0d9a04641ac827903ee47e41079197002613ec43a86f31dbe069427687ed0ade090c0438273213e3b7427c90a0802703fc05583dd028e004c0fb84072b3a027c48c41478bb603fc107813501a60a7208cc0ab07ba1064365851101fe176c00281470896068420693050ab21adc08c414781560f7407f85110bb6096c1074139af7a0eea081d3bb0d8622c2055d53f0156051c08181a70661040e055953f02720d641e6821305be4754463880512161132055c16707c26104081814702721b5c05541bd9216231c14b41af834e0daa0cdc1a70609059e10981390da612e2081c1470426040cc2087b109cd040e0c6813909b6051c19081390186040c109841f0971051e27d953f042604e436b8799031a045c48f90f10d52082c0ab40c5818a03fc00295411b2a0eb40cd81a1053a52244594139aa7e1b5c3cc80051f9104d607f9456826700148e84121823e117c742411f81aa03ac23a845d1ce103ae23c847709a903564bc8ecb08f611948a040bf82d20ad2039c0730865029e94f8376811f210c5868b0280c30af44928c711ae10016047850f023e029c047800500c20b3417680bf0c9e051a05fc5a10b2e10cc283801100761d6c1bb9211119618ca047c2f705f6023c0de808f09f60f5c05382cd05da02fc06a82a304fd02fe17b82fb05da023c2828139306a1e6405f408f800a0bec17682f7026a04ac04784470f323f747d9838f04ca09741ee82df20323e7436184a71f02408a01bd6d507ae03541008167058600da068c7651c41029e00282cd05da141406c967d014e175428391fd2a6a1d9406882a51c41029e0538061059a137a068c50502561274023922d013d029e17685052cfa036400280a701a20e1c17685052cfa460403082f701d6583c18240eb843e1eec01240d185da1414b3e918101b2018400282cd05ee029c276821f089a24e424040a78a0e54d41528765050501860028061014e165c00240a7aa820eb41d082ed1b2a031417d84fb014e06840cd829d01a208bc48f82b6814f0014030c0ff0bba141406c84e109ca04e40378491264100de0998138800b235c090812b026201fc16682fb05da0bdc1448113011e00144028d9509da568c3cc817d035e3acc7d98ed107220184053882f01d61f543de81c90f6e00da0d7d5a305be5b74226400585ee00940908005011d04ce1eb80c5275a080424c806f25e900161768005071e460449c81c6811f13ec1eb812b059a0bec17682f7080612bc8c081332492023c6a5839309be0f0c40289c30715023e1b5837909f604ac098813506d21a1c047840307c20f0c2008fa9105a090c448838a8267106426f408f82664c44047413382663b5c2664121859a0bb417b81c30242235c28280d9080612bc09c83e101f635d4350935f1a924dec0d789bc8243235c09041afa422232c9344121866606bc16781c3059a0bec17682f70f32048419d962b017e48341934333834e0b3a193c7990ac10b3e16684fb27fa05d40d741c391ae0bec17682f701b2070a13fcf672c5609fa0e1c50b02720b3c0dec799097906e60de81b9036a070c7ac41b99c2a06e46fc432384860e2a167d211306a12c2166c01711ae169400b42bd924a0af423684551ce10af673384612251087e2758024804f0f8c0138d13105a1ca48c8821f0ee10abe0af822685330f8c887423d847a20b424682991996299a14cc48d084629e211ec23d15620f0c1f183ff05320e0c5544299847a2ac41e183e307fe29e424693d9071e294a11ec7d3091905de296817684231e5458e420b87b60d64bcd84da83971d7cc2d416982d2072c10982668397201422d83e503960cbc04483f70416091c354890d034e09f2105c1cb23020cba0e5d53f100a116c1f283f70396610412341cb900a116c1fb83e5002e1eec1b441698bae143c07f8d950b8a05a420c84e1145219e4422418f8a4e08da055c02b031e055c0e581a707b20f0c1fc80750ba208d410885d701560cd4105421180320d8a0e5c18f02ae0f0c1fc802b06b62e3ca4b85d115a208d45c281a714d238e439d874505322e241f8920b06124c04040838f1c79063e0c787b906b5063e015818f039601d4c1f8e39105a332c0ff420b93162f3a0e5c1cb0416110c44b8bd484170f0c2e88235179e12e49dd88d90fb24644a96951101661a844aa41cba76a110c0ff8e38831f2014015894500ea5a4c0c787b90971063e1f183f9061260fc1708d75105a1ca435087d92aae54b40a980b30a720d0c1dc8fb680570ce446b8b9306721694578857d17fa00ac0ab808917e6149c69b8237044e0af466e402b8672) (q (ReplayFast.packedGroup 6 0x194194836300be079c08583c509ae047c00980c11dd202e2085c4d700ca047c19483630796017c08583ef2312069402c410b891660b44158013231e4eec06040cd846a02e2032c32905060c1c032848b019a5e6c11783c4819b0d8c032848b07c6017c10583f3019a5ec48c7878b0e7608c490540cd85060194245830706525e6c1e2406585060c1c02f83ef00ca1cec06684a9078a0d8c10b822b0f264e8405183a305e625f41b940cd80be5c141b1828309ae0f9c19483070796079c1e2815b061a08ac0b9880b1022203c40e8405119a07d4146877e80cb019402c88ba80cb0d8c14183e904f21e4c02f83ef04160c1c19483cb03ce060426b80650f1e09fc46c88dd04821fcc40183970fbe085c11680cc80cb017c1b18283060e060426b879307de1afc3ef805f00620a0c183836306520f1410b815b04561774b9082310a06019408581052fe61a9c0908f03008638820c0c2790416090c13f86bf006203040c086b103850a0e141827b00bd0a0e19483630796017c0f384d305060fbc3c9840f2e0a0e8c1e296bd063e135a141c4d307d20d8c13c820b09165c5c26b813911b2236c46e88e10fe62064401883507fa0d3c1a6834b04fe0d447794139a77604e213fc3e9124e1e3a139c059014509b6bad91d70a49024e04982618a060d4a12dc05924b9092e2408243060909261e183cd06b108be031805f00c6135c2458307070a0f0c4768200827304e403a421f802a11f210dd3b90fe9082e2e881c8840300c403a41df87de340a0e4c031018106f61ad808902ad06be01a8089065905e60bc83da823f10440de8379035e047c1688f3f002610b20d7c227035e06f41bc811f05a20e1c031823d03920f447a8947505d2047c16894652c1d07260de8379023e0b440be818108220c3c21641af839206bc21641c987ba0f0c08f82d1037a0de448183dc837b047c16881af085a06f411e93bb11c220d40e4820100b2077a100c11f05a20f740318783044d077e0d7842d037a00cc0e482e9023e0b4411e93bb11b21f6416b925d242e089c19c80bd276d07260de823d035e10b408f82d12776236c40c874504ea018c11341bd831a10420d7c0310821047e08f841082870fac02c840a823f047cb8b8378823f050c402811f0479050e40281430479048624b89010059047e16b8063044e056c08981b3071a020414d40eba776113206ac0d5023e03ac0908e6e830b04047bb403f85e2473c001d217007e000c5e982f1045a10a41b78d7f05e22f4c01f8003045a430c3ad81af030a137a0d7c18b0c623e220c2c2f117a6000c01f822d08520dbc05186310eb63e249d49284826f04dc1ed403f830a00fc17880a3242e000c5e9875b0316064601a97b506b506165e9953f006a05fe1c684de82b3439c36d90e8809700ec04f400385e2012c17880030145055639394690351053e1df84db0d360de209bc6a9044d000e178815502b20fc46a68bd328ea0e8c1d383a907a60dcc1ba82dd124602c40a781370a46000c0bf818507b6089c3548fc11f0e1ba43184185871a3e24778822b02b6055a0bfc3bf2f6a136a001c9230dea1bbc09f813d008225743188002826f064c4c3841b026d053e28d813d03aa053c0b7c5c50b79059e85e903d04d6439a0acc3f12801055616d9308828f03b41c482de81cf0f8c1f482de8063004c28180310b9206142ed81ed097e0cdc21585c30d961b34295828f04c2059c07340138062022400c80128287022400c40ff84fa34dc1fb4031a9aa00c2062c24707ce0312018c031027201eebc4816f06d5014e35a870d051d00c6018805301da00c419680ff002609ec03d82272b0e0f6a029c03101fe11f41f2832d002604e41df83cf07de044c0ae95590fae1f6c3f0918f0faa234c0a1826d044e0f6c36183d31dbe1e2413b873b00a6051c6c6824c828f020c2c7817e828700c409c83bf0026044c0c28f8d049903fe01881390426535407f832d077e03b423e83bb07c21eea07fc13929aa03fc1b581af080503fea6a8213006203fc0a384e71a9d03fea6a8213060a1204b4395808027050c08b8159028654fc00980ff268e00c409c815503220dac0d7c38b06fa0c34a1f41919a9e05bebde848082b3050ca9f83e300250556196847d03220efa0a1c139060e00c41e294d52f7a135a062c81d07a60be445240b98426134a018c031018a00c405581390172050c25782e706f1050e01880ff268e54fc09c84ed017200c4a9f811300260f8c06180ab028609ec49c8304828724e416b40b98062030ca9f811300260f0c07f934707c60c8409c8155028605bc05c84db07161064bd886bf2a8d02e61e180ab241220ac416918f103a1f648c8866b017212044d295468173086caab952d2a224c2c0a281590c761c6c05c83610fe21a9430740b98436551c362879b0492227405c92be828700c407f934704f2050c1b0416f806254fc089801307c654fc0898013241220ac3fe958b083105561e181e70b5a06bc240838502a9050e018953f0226004c1e180ff268e0f8c41b882b102a1ff415d968704860e0c2ed8d9502fa3e7c180851106be0e743d082c48063018c0b783ef0272176c1838cc9042653540fc80e50062134c0a1817d09ae022419483ef079e46240de8363034a5c1411e41c386ca1eba0dec3d105f208f41c382430d86) (ReplayFast.packedGroup 6 0x13a42ee820d2e4213840cf932081ab1ad414782252f5102de991981880c3133c084405f896203540014039895a01840014007820600e408380ff09160c4c1ec81eb000e1ca4b3588d3106a017c26983f10941017e07f92090915001e05b8103020e0c4c01c83d9296a0cfc114800709a6541c07f848b03e20d8a003c103020e00e41ec8313067e001c0b58cb31b36067c02f41078072098c01c8103243a08bc081c0ff0072122c08683071a6e0f1207fc263007103163fb87d90d31030e1ad83cd04f20f5419080b5023e16bc20980e32fd659b4b4d87f519d24ee205ac35b079a09e4b3680b5111a104c48587f4817f02fc25b8059110902fe1ad80bf08260f340d240bfa6fe0aec36b944f060502d61ea80b504f2050a05ac6a9079a59b444687f9119e1dfa052c32d04564c7415d95a3049640d203ec36104ea0f6a032cfbb0dba3f0a001c0c300060fdc46b800301862ee41fb8065014a3172032c00301860fdc2d2857d0006030c03e8c59162e01940c7810280cb030c0018b1701fe041c00180c302ba01f462c8bb900ca2aac2db961d2b0e30c4394873917d901f6061800307ee165c00180c311ae0fda032c0650006030c08740658006030c5dc400380061e542838003816a019407f800307a2042c0ef807c800702d4032800306d203fc083827d078e056c9e888390fae1f743ed86a10ff2203c05f80a300b213ec32982a6817f03fc08383c700060da40f3824706ae040c18681730452031205ac79300cb01940c082a680cb03fc0d040038006141c03e80ff000602fc0328003017e0fbca3f827d01fe041c05a83cb03ce02f42a090f504e60e8c13c822b12225a6c10d8102817f03fc27a80bf0071000e3c98002823b4d7421a4003823a1e5407f81072abe000c081811f016a5f34220411d8f2a01f205ac095048d000e3ca800307d603fca7f83130169000e3ca8095048e03fc08384410f26047c8ea86a9118e233c8c787f92d26099c02c800324ba00e413e80bd050d03fe08e80ff011201f208ec7d301fd043e1fb8113014a04e207fc0c307ee108c5dc40c382d20fe407f80c3029a041c02b811d021e2f1456d80a101020e3c0b04169818629cc06180ff02d2041c2b38ccb0c122a3a0b4c0ff023a030c11e850d0c0105863c88e5e819b0334415411d823a043e1f180ff021e058208ec3e301fe05340838501023905361f183c1080205344164161820e0f0444a414d999603fa08ec95f0239043e21180fe8187053408780c302d203fc5c6800501b2332c4169209030a2e6a0a6c6d30185043e07f81070b8e50ec08780c302d22b6a087c1b301fe041c2e380c302d20d1c2cb810f0366040c0d58eb51291030e07f80c30f22141c07f40c38186263407f40c396462f141f18d37044e053463394d50186040c3dd8106829b149c2c18237029903fe0b083f9054e018c0d1805701fe0da20d1c161054e068603180b4830302fc03e416180fa06040b081bf020607744c584408303068c0b0c07d006201f41e184410ba2058414c87450299058603e8369070a05364028102827331740b48aaa825b0e1c6144079a4220ddc1b98079029a06a2091c38f071a0eea090c12106d605841df412182be0574196411db0822e32083c11d16e20cbc59a8107065e2cd40908b7902462b249ec81032fea4eea091c1210b6e2de2083c10716bd047608e81218f920cba08ecb790ba20f0c1978e390e8a040c0908b7d046a04742b38b5282430cbc0528b34823b2634087cbc115b656144169191021e04b45c6410f95b65614416882f0faa1f64415918f021e0474b498b9a823b29cc56d84bf01420e3c0408c7b236e2e9c9e88b352c6e054cb9f871f03a1043e087882d2b09043e0878b350da62e3400287d927a20ac45d3410fa7fa2e34354982d105a1fdc40689af034e054c08e8ba68207040c62287d308b5040e22d983f105a332c5d8842316d102568c08095021e03060fe8034812b5c5c4c882eb0182207c45180952dfe1d940f280110595025600b810f13220be408f80592abe01d48c0803911460254090824d020611f2090c3ef0bba07e40be97170182005caaf8075230200e41e987932f0a047c02c812306fe116c343812082470484343812308b5048636182a12d265ab422d410fa302005c085c0630071040e2778687020503068c080c1002e00e2060d3eb09e902de8c0803880cb238c01c404987a23d9a01cc05f009200e426b806502160f4caaf978501821bec02c87452776047c121820b0d86237413f8803016d042e01c848b09ae0e0c194805f0072019426b848b07be0f048d08138819b463c09c406580be0ca4032810b09160f04245811f04160332085c065023e0c1c01c84d70092017c08583c5083a134c1059421070e090c46d88192cf2004c060410b80be00e426b83071e7e0722032c04900be1bec1948307034200e602f97170072122c024805f06520c1cbcd83c52d8e1ce201cc04900be0ca41e9942706ae047c1e7820b00b2508446c91910efa1ca439c80388093019408f836300be0ca402484d304164714a10404986c6019408f8049078a02e4369848a81730aec12d4049857602e402f810f02161afc090805900910486194848b2f3657dc183410b80be0d8c032811f06521aa41e5820b23aa231c467918f0ff21e341cc868c8173)))) (q (q (ReplayFast.packedGroup 6 0x16417c80c906c207fc1f2830d28be09d2064c089002a007c1e4805905e60324125848107ca0c341bf93b92f461fb43fa87ff04e25a6c08a87ae8193007c1e48015017a0a443fd8405276d0056059801f00b20be417980c92e2e207cac0801481930be4289801e816702cc2e4934b0166022426f82fd0166022400f8321005e0be41ea85c904120324059808902fe007a064c0e3033102ce3c980b3003e0c8411582f909b61b5c0bc40b3803e0f24190805905f20bf405997f31f1e032470397452eb2048477540c5817a0312064c11b0102136c1b580c5ad36582ca5c40b3803e0c8417c82fd0a2a02840428e07275204846fb401f85fa040c00f80b1077d007e17e80b300b2007c03a97af23ca032c06d8ed302c600b428185d90896138403496ae8167016417c82fd02160cb41ed94b904f21f5c3fe803507de1774b8b91970cae11f2058c013035d00f633c8e30801702c408f82fd00160314201803d0fc20324aac8330807b13ec0d380050162047c17e824911a61dfc35080c510c6002c201851d0662057401e84cd084e009401880212eea10ba01ec0b1023e0bf400580c508060cc40ae80050492234c3be872909f60bd401e835904f202cc06981f50fba1fe41488229004a13ecaa08d95244a0d12062c0c9000a13ec058811f05fa0bd428e800b007a0f841248d7508020b84350882d0e521f6406e80cf099a574499180c527c6555a062c11f07c20b84394836b071e001499184fb018a04ac8cb820f12da0d12067c005016654b40ab836b03e20e3c11480ce81bb0014058811f05fa092427d82f5001600f41f08401105a1f6406481c72de2137a067c131018b5aec7ee403d85be12bc1c78d0f0335002e00280b1023e0bf412482f509f6002c16f84b7037e120c273838307fa20ac0ee918f27760bba005c4fb0162047c17e80050016054c0c6803d243a09241f08401105a1f64aab81c6807b02c408f82fd031a0092005c4fb000a02c408f82fd0486033c06e81bf004a02c408f82fd05ea090c073800b0d5635d2005c00509f602c408f82f50a3a0bf41248243019e03740df80e72c5e48742788279064210540e3843d0ba2149c01e80c511b21e343c586c70d8a1cf4307886f0252207441087f1001612d2094c4fb000a02c408f82fd049214743fa88c72a224c2c350872904e60d0c0ed81930525037613c921d04921474240844d07c205b2067c24304f20014058811f05fa13ec13d80b1023e0bf427d921d06620d2400282490a3a0bd413e80c511b2033c99181bb025203720ddc6ff0fce133206ec0dd0b3e4eec21740cf800a0bd427d827d0a3a105c1a1873504ae033c8d181bb2422568c01c41bb8a3a38840dd870304e5033e0088091019d09f604b828505021a4c99194651c4109ee1f282490a3a0e0ca9c8d1305561a84394882d06861fdc11493232eaa5a6a062c7f723224c2c3948343018a02cc149416d9aea100417086a1105a1ca40b680c4848713ec002827b04860d8213dc1bf06b5090e00280b1023e0bf41ac83e10a3a0bd41a4838304865f6ca9c8d131e1e424c35085390e1209cc29d90868163001405880ab01dd09ce27d80050262336404b8091099a468c1a140ef8d520d6a058c00501560d6c05883e90162032400282730efe1b0ca2940b1800a032402c80ab096e00940e3835b23aa234420296f109be233c3d480b10d5213ec13d835d01de0c4c2b4956f10d200f4117831d0dc213a435f8101247509ee05583e3004909ce1e783cd02ad099e4de93b1251508c642c823084c743640e190d084b7432c86881a321c1074686481d12189093683d9077034641d2123c2bf040109062298688847b114c24a423788a6121a11ac453087508c62298310800711c4001422f8d0e000a112c4730005086e2378002810b0214001421789de000a108c46d000508362358002841711dc00141fd8b02000a0f2c4670005077e232800283a3118c00141cf88c2000a0e4c45f0005070e22e8002834b116400141a388ae000a0d0c4550005067e23d8002831f11e4001418588ea000a0c0c313303102fe04480be82e7084408f40538bb2014a0b8c51105a905aea898cf4803f0aec00f40578226015a0b4c0051c11058600e817082b311a4001414d844e5e245bb4143806a137c6a781c682730efc1fd84da82131cdc1aa410789ea001a081c063000d03fe34e85470a8a3de207ccf710d3a152486940f3a1b603cc0ac40738b8a01ca079d0db0dba1b7c877404b80d6012a032c0651f7d037607c84b30005020e36f8fba80270374041801301fe0fa41e9814281bb004c03183e708f9020e03183db002603fc0419587023d020e1f383e9006a11f40768059237e0e9406e401380c600d40f981b3020e03b4041811f00260ef4b49810311b1020e07f806301064fac1ed408380c6041c076803501fe02f4a5c82792b0e1f5c079811f231e1a840188503077a17443c9808300061a4ca1c870e820f018c01a80ff0576016408383d30212235446c80130f660ef4087c6bf2ca9042608380632ad200d2083c06307b6561c08f827b0069040e3ec81212aad03fe03195c70775020e031803500c652e43ec882d010660fc1dd40838226020c2c482008107044c10083ef017a52e43ee87c711ce047c3ed87d50106114c0318543039e11f4b6594c101ca) (q (ReplayFast.packedGroup 6 0x2f207cc5d90066006a016d1e51da621cc065814924da00b40ca8032818b031411a40558b8a17540fb8d8b00aa075207bd0df02b24332076c0f901ee166469e80ed119103e607b81970a1e05149f040f7919203dc07c962f07e253fa07cc02107660c64bea841a81ef03dc1f5840b074653fa07bc8c9000a34f42cf80ed88965204a8e401f800a016400f8ed481a303440768db9033e3242076c20b030a3262068c0d119290336026814080af015c0ac821b21b1015e8638185219501260248057023e02ac3cc810680935c5c01880570036022408f80ab0092040c00397890161015e08c8113002a008607f80070206008402b83bf005e054a010d7cb00ae033407f802f0186535403a8021047d033607f8057019a091c69b838a819b015c07f844d020a100a02bc057020603fc07b83bb08fa0334c1f4057821a040c0038057018603dc1dd80ed22fe03e207bc00700ae03da086d5f701ff040c01297cb006903e605783da81ef5e24061402f884600bc0d38102805f045c01740c9877e08ac26d40a181fe03e2017c02f09fe00bc8c080890846001c07b80a1010a382c2818308805f17248c082030112108c07b810d06121b5c09c812302e61a4c9459745005e4ce41cd806f019105ce00380a1010a383209cd181084605ca086cfb51f0e048c09c80e881933e247e78fcd1fa618e432f81c90192090207bc08901ee0432071c38f01c505ce044800700ae172426d8203077e08acc2f8f8682db131401c410f821e030a0adc4c3127d051e002814082631c44079811e8257433486a81a321c9049e85990b5034642e2088c0d7000a04aa068cdb5031e36fa052cdf1039237aa03ec0a500fa08441068e56814b43fc7298225221901f6727818f2205002e74381cf22950016005850702b6002c0a3851b0b8a001403e91fd265654d42cb85a1014a4774119801108a218ca03ec15b0016051c28d8005024e04c4aa9816d02220b4c03e80d082db002c2ea851b024e138409881470b8a132424285970eca22acaf0415b8016175428d85070e061bdca9a812709c9051e46b800a80c34c749ce8061273500aea57802a828b16c42d9859725f5033e06790c921ae084472241218ea2482a07ec0fd02423f940d08ff2824308340e48fde818302bc09081030a221b5c005806307c60c841a4835b01860f040f397b108020b846ba882d0fb2555ca96828d103a051438d81e910aa0c547dd40af818202bc090c805020504664028006815f00c4402800700ea0064ab48119015e38e208cc0c3024204640a38d72818303041eb80c30206005c26f9585112220b2087c15b0025030e0b6832d0206030c19883e3038e084c18292091056463c0188419021e10e20b6c0c32f960cc2097d53f000d030e061800700163f2406180070f26047c05581c68127014c04940c3838e084c0e3830500c60cb4061812f0901041679f8200818701240e3405b87a6001c0059426809301249bf832d2e2e0dac01885b708710126061801f00b20aec181809506d6535421c811f07d61b0cb4985d111b223748c888030f5217748cb81f92dae039408284970dc60b1c13b8049071a099419681e10dc10126061801f00b20aec1818007012a0dac0408fd709b23834061801f00b20aec1818095258e011402d80490d4214941964163803e22ea08dc17721b902d600f835b00b2047c05a801f00b2047c08d81c6817b0d6c0b18221017a59b40e3416386b60c8494397b482bb0f24089809509be037c25b86c3232a085c6a594a100e9055e05581c7036613dc36b800b082601ec0ae88390d421aa41ad80d926c212dcb4392ba82a7004c196407b80f60dacbc483be80f7047c03d832d0026001c055803481fb3fbc7f081a51ffd006e3e984df01fa0fbc2ee86fb003607e207ec7d301fa54fc26f412d89ee1bf207ec7d309b603f404484de802b005445d40fd8fa6001c07e8793030503f63e9836b000e02f427a801501fa0cac91084af0d4209e40ce84df1ea6048207ec7d3072616a40fe800709ea005426f83ef01fa13f40908f1c803704a43e9801b0156030ca27815303564dfc1b584db007e0efc9eb84ae80371f4c26f87d307260fbc10985dd095e465c072801b0252001c044836b0236136cb4986c311b223748c8880326160b1c394812c803712bc1df801b0251046e05e811a82a70f4c05580c3284e06aa096c739064504ae28d85c5022a489a094cae102522c7408f84230f722b3a094c12907f205ca094c507023d046e13c8840822b529c995923f0281042e12d81d1034a086c86740fd87de022427e817481c7023c586812c81bb028c0e59188806700cc03a40cf819e082c0ac8e3e819f390c00190c6819308c444c40c5a48e08f2061c7d3001502ce3b180fc814b1684a09401f85fa007c290800680fb4c8c3df82ad1025007e290801585f2016400f8321016600541ce8279014a557cb8b81bd03fe0d8403e837f102e203475440a580b2005413c82f906b50056059801f05f20294b8b80c305f202cc052971706b6007c05980a52e2e00541e48059018a071a052c01f06420be406480c3014a140cbf940a585f2016400f80b3002a0f2419082f30f26034c0678267018a0292069c253288e5f6a067c7c306c1030e061805881930bcc044881f0192079c1258cee819302ccaaf801f0792) (ReplayFast.packedGroup 6 0x4c01a4025801a001c002982e803f007c00680071312058c00a800d000e058c00f8511002600dc0578024803f058c00f800d000e14440028063002a009cb76802f0062484402b854b00be61f433d80530261017e284805f0b3607240e78e4680af1444002868b306a61f409f403186264b2c91881210d260e847b380b3016e1bc4067402f8ea258bc189808125960214090907d07424e6c022929d0b360422013c06302c6007c00a800d000e1444002802726460204042907d301e011438b8057012e00bc75f803080af41f402b83170eb6029a042d32306261a4c9ce80cf01661d741d0920a81034c8c908808100724d5c008920c8103168c9cd402780c6007c00680070a221b5c00980051f0e009c1358269010a48440408e470a964344c3e969f0cf643ac38a831510aa216c919886d0cd23dd49cf83431e3e1d8487081c504c6151411b4081803e02140068007000a14440409835027d02160068007000a3e1c013825d04d248c4717808182c6007c03180150626004c349868b265261f404080850ec61d5c359808707420602043c00d000e0014095408586864e7c2f840818eb21d7c65a4027801a009c003406380260034003800503220034111800680b30014051404f88865ed41de401f803e00341738006803f0034003801f0a2200141fa8170803f0034003866f009e007c0068007048a013e02c83c307c6013c127825107e21a840098063246e1ca415c828f063605547dc40638026234c41a83ff071e137a02cc00d000e00fc017404f801a131c00340498e965e52019c0c304da0eea018c3e30f26005400980c1028500be009802480431e640194015802a00340108006804f00147da4015801a001c00b8005004e00bc08f87990062025c1178505218643b4279939d0bea0052018c00d005e1e6408f8007002e001401891e90a0a393486f90d52cfa010c0e7879d0d52169c25584c521e1010e009835a806300340178799000e001412f402f805e00340038511000a19bcb3e97d7001a001c33785112cfa005c017800526460a14067907d001a001c11193230a22001434787650eba1d8cade82612bbe16cc265402f801a001c045809701221444013801702f6081c01787e90062018466c9323301e07640eb80c703aa61340a840318686578c0b2837b10d100be00680070cde1444b3e8005005e1844345939b246100be228923b24d20494a0b4027801a001c002802f004e52ac07a803108364d742798fb48063003400385110b3e11fc15485d9000a033c016800d000e144400280d10262130406a4027805e003400382e7002e14442cf81f702f6030c15485d9000a00c426e8027019e04ec25f815a804f13742cf800d000e0014024931d09e63e1c02180e9087e009a024c0050239010e85b90b9030a42ea018c5110b3e1764002955d2f4e03d404980530dde017c048812501b6189c2b9402f8b3e1e640068007000a141487290df006200bc0e190d48063352c07a828a805f001487290df030a568407b4015812e00147c39231005a4ca400a81d9089d0056093825d0499004e00a8013001a001c0248021800a13b47da4015801a001c055811f00420052016c01926490086002891903ae365200cc005008e033200ac02d001a001c10980150042039c055811f0a220124002802f01860f3c021804f246241f4018801900c20ac446c882d07fe03aa027d1ef2b46017a021c02d001a001c055811f0a2201241098005008625a4a0491ef2b4605b43884043801a001c00a8021009200b400284ed01e248d4918801700c100b600680070426005401080490156047c00293b10d2600b427680f1003207f47de4033801a001c0028fc8805b00cc0168fd08067003400380ab023e14447e7402d801a001c055811f0d26082c0ac8e0d001a001c002842521650086002970a8033012400680070426001421784e32bce0bba00ac015001a001c0558989023d0056017800d000e004c00a80310409005600680070426004c02484f30156047c2888005216e1dec0648015030e591c27c9612802b084c024802f018603a410f84e71a9e021a009c12f001b004c00a800c8027044c010400d80320034009801b0062137a009c0430026006427a800d0226030c040803301f2167cb57855103f647940d8839f089615dc04e87590976042a009c11300260c8400c802d0186010ebc48012805b0f54016401f929a03b2009c06300260eec00683bf012a0f6c08f9587035d004e27a83f90f31003600c800d00c6004c00f81530186047c9e895870fae463c02180ad0399010e03181b3021e3bbc02483ef12c64a8200fc05900c6004c0a980c30226003403a811f27a25c3c3eb4013801a06cc044801f010a04b2006c031001a030cbc48012801b07cc0d9811f0226041c3cc801f001a013c05f80b1016a5ef420983eb0ea252940af87331e42392402183b6809f044c0838799003e07ac0d9811f00c602c42e4963701c2037c392815d0d4235ac159804f02350216643801f810a007c0408113001a20fa042c01f0b42374c00f4081803e044c05d401fa302007a006c113001a00cc040801a801b00342cd8084801b00346a58084801b02f48f280cb1da60f54439800d0bca021205ec0bd07aa21cc76987d30226040c0bb40bda3ca032c1ea887300fe0a7a05ac1af016a))) (q (ReplayFast.packedGroup 6 0xec4032404b808200e42b1803f000a018c0174041807e00140eb929d008204d40eb804b0ac603f201fc79f0072158c45f929b1156540492684bf00c900be01381aa802f394c72881c91cad002e00b80190865002607d8008800700bc01f8003039e4002001c003007e01ac7398e7f0386002c3b28e9480d700fc001806b1ce639fc0e48e8e80d701ac0c781cf229d01ae8af81e5228500fe035803f203901ae8048e1903be00be7fa80039c324074017800300d600fc804406b9c3200bc1089000805f3474039807f0102011400f806b009a020c992802e8107011403580290aba01ea040cdc91b3a19242ca402f805e457a03fc0731cd23a3c3248fe9003d01ce0398e6900fe3a1c0c280451cfd01fe03f8557193a3474032407f993a347403d40739fce067c0c78073008a456a039c18f1a3a01cc6de807f0aae019203fcd1d00e636f403dc01f00ca013421986150c2218342984073807e0172036c0a51bd900860108e77031e4512015c1e5039237b2003c02b000d01ae3df800680cf1814003406582de001a031c21d000d0186472800680bf18fc003405d8a0e001a02dd553000d01662f7800680af165c00340558baa001a029c791000d013e2eb8006808b140400340438f2a001a01fc5f9000d00de2e380068053171400340278b4a001a012c129000e009428d800500ca001c01380250a360014014402f84164592014cfc101063efa013c0070a36171400280292656529c0a080070baa146c02385790c7e03eca0f8073093a009a014c007098a00bc01b802900de01540134037800e009426280050a3600da017c007004a131401a80050a3600bc01bd2ab007100d646b80068067009c0378028804f001c46b802723fa00a409280328013001c28d84bf0baa17140028101001223c2019d3212aa500c60888006805f1244014c0070b8a529c092863e804f001c28d85c5000a122431f81250229009600385d5283e1d94660402183920794740401faa6a001a00dc5a1000d005e2878006802b052c2e14013a51e001a007c84b000d0036071808e800f00540178013001e06cc00f800d000e513c316807a8027007c010800d000e141400a80d9002e001409e937f01ca003c009800d000e001425b96150825005e05c8037002b007c08f8027001a001c282801b0202001409e800d000e001400d80170062497400a4017801a001c06b801b002e003c0d9801f001a001c019803f00f5006e00984b7003e047c021800d000e001435486c31f825e0c7e1401787f200ba007c025001e00340bd8006801f005c012801b0052003c00f811f001a001c00290c321da08bc13780971c99006e061800d000e062404a800d000e00fc00f811f0026013c0e64017808a005c00d8014802f030c0068007002e005404a9449006a014c007800d000e00141b0847d08526034bda4053803e047c00993bb009f23648c891d506b500d6007800d000e001401a980d0851005e0068007002e0054007800d000e0014051804f085248c483e83d12312025c045806107564b14495404f84aa568ca3280d30c22078c1e891890ec21082022c00f003e047c0068007000a0054012859f012a0114027967f246241f404b980f045e439a027c045001a001c00f8015012a167c00780052892062c2148167046602a2022c01f002a025408f8027802603ba012c01309bd003e01380250cea007c0068007000a00bc02283eb007e484caf48d4d00a6058400786752bd261f41b6804f0035014e375875912ad01160178025001a001c00293b12b720fb402289f300ae46240294057803e003400380050c8a0b9435e4053804a19d412c8011008a4d5c03b85f5004e007c08f800d000e00140b0814f009e055c7b0404f8eca06e2022c0250cea096400893b1005e0034003841d01b2026201bc00d000e0014ae48014804f003400380270202009cc1a8024804f009433a800d000e001401382390a0a04fa013c02700630034003803f003e013a013c0250cea009c3b280a8804f003400380590029009601280371df600bc0068007000a46241d5802707ae028c3af83410eb21d949bf809500ba004c022808d23ee15dc0184045805e00340038005004a00dc77d80a30eb21d9400f918907da4dfc013809500ba011404f9215253a10fc0368030809f0014a454037805e00dc013800d00b500de01b8027002a0f4c012800d000e001409980d9043100de00a800d000e001406e4035801a001c002804e806300340038005086e02842714029803e1e62013c025273a00340038005005e00a4018822d1f0e00d43b2875f217242fc01380dd006e087c21b81d30a6e3c6a01bc3eb2316509a013c00d000e00146b48d67004a4e747c380c300fe00dc98483770b8205f40648929004d00de012801f023e00340038005006e3dbc21b8157071500de00f801300d647dc1a1807a806b00340038005218600c6012939d003e003400380051f0e00c432282330dd21a542528493006a421487b90df21aa199c03380c4806b0094253849f001a001c002875f04ba41d483d8533210100c6012939d001a001c0028f87005e007c018825d210a1d7c8408325026e0f44c2d840a806300949ce800d000e00147c3825d20fd00be00f802080530094006800700521724006800701ae007c32282330d2a129424f84ca804f) (q (ReplayFast.packedGroup 4 0x3fbc7f9818f1c22011c701805e80133d547ad81c91ead001e0148013000a006c01480192826468c9bd8169001600b425f800d002200ac013805300b2009400480f3000e26e495c984f068600ba004d2710012017a017c227055e5e640a6400d801a07bc1d783b503da015c013803b035201dc017837280770ebc1da8375005f1d6c69640118036015c01388ab00220ed41d794f106e20032008c057003600bc0089413097e01ea017c057003600a422893210c3a184402d82150529003600d937b004e355c1d383b5067a00ac0068cfa8057010c02e40178056005c6d181b50382073c7bd40178056005c6d181b71c0207246fe401f80ae007a015c06d00563cf40e78f40803f12fc025803d007e007c014805500be01c4027401f807e0104017804b004e12fc01e805d00b2017c00f806100e205ac462803b06ce0fcc024924c809f013421995090c2a08ea025c03f0096019a015c06d0056063c79d404ba6fa4a6ca76805b249a00a414a40218042458474881cf22a100be02b802f007e009c0d69413003d00be01f804d0866185492684bf00ae012c95c804f005d012e0f6802e808300fc9768147009a10cc30a924d000a04fc25f80712a12019201fc03f000a010401c8563117e38c494d88ab2a02184492682e30096009c002806300f2) (ReplayFast.packedGroup 3 0x1a804500021d9402e4001800a006c02b8001000600e4455807d00560b2483e8e2100a63ab418440058036015c0008003007222ac002907c8007000c037806900bd000e01380010036015c001803326d5000e01484cb0003011400080310036000400384330c2a504c25f800d00ae009c03a800900a61d6c02c800b003a026c00180610022006c00393250042468c0138057001a12fc21986150016008c00e9181006e013c00a9065002e0b6409487450d522b9a005c007006e223c29892b88013003c0004007809a014499c4001804e001c02b80750036004402e87650eb6007c00080090a9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40608 : (runProg 6 (evenMask 217) (s40608,get4 s40608 0) p40608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h24 h42 h62 h63 h64 h80 h84 h92 h102 h103 h106 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s40608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3539,(R (R Z7463 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z718 u80 80),Z4490,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5509,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2485 u80 80),Z6773,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u20 Z158 20),Z3761,(R Z7575 u24 24),(R u20 Z158 20)⟩,⟨(R u93 Z1076 93),Z4803,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1844,Z5976,Z1844,Z1844⟩,⟨(R u113 Z2617 113),Z6861,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4006,(R Z7690 u92 92),(R u103 Z336 103)⟩,⟨(R Z1249 u84 84),Z4979,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z6310 u16 16) u80 80),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2880,Z7202,Z2880,Z2880⟩⟩,⟨⟨Z522,Z4172,Z522,Z522⟩,⟨Z1416,Z5179,Z1416,Z1416⟩,⟨(R u42 Z2244 42),(R Z6510 u92 92),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7361 u64 64),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,(R (R Z7484 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4540,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5546,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z6793,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3813,(R Z7611 u64 64),(R Z192 u84 84)⟩,⟨Z1132,Z4838,Z1132,Z1132⟩,⟨Z1861,Z6020,Z1861,Z1861⟩,⟨Z2734,Z6911,Z2734,Z2734⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4062,(R (R Z7731 u64 64) u92 92),(R (R Z378 u16 16) u24 24)⟩,⟨Z1307,Z5016,Z1307,Z1307⟩,⟨Z2074,(R (R Z6336 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u113 Z2928 113),(R Z7235 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z556,(R Z4215 u15 15),Z556,Z556⟩,⟨(R u93 Z1484 93),(R Z5231 u15 15),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2285 124),Z6560,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3325,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R Z7515 u92 92),(R u65 Z62 65)⟩,⟨Z936,(R Z4734 u15 15),Z936,Z936⟩,⟨(R u103 Z1796 103),Z5639,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),(R Z6820 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3861,(R (R Z7641 u24 24) u92 92),(R Z270 u38 38)⟩,⟨Z1167,Z4906,Z1167,Z1167⟩,⟨(R u102 Z1967 102),(R Z6188 u24 24),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2789 63),Z7025,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z405 u80 80),Z4099,Z7770,(R Z405 u80 80)⟩,⟨(R Z1356 u92 92),Z5090,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R u42 Z2161 42) u46 46),Z6386,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u63 Z3016 63),Z7266,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z579,Z4332,Z579,Z579⟩,⟨(R u29 Z1503 29),(R Z5271 u15 15),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),Z6632,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3388,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R Z7551 u64 64),(R u1 Z100 1)⟩,⟨(R u20 Z993 20),Z4758,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1825,Z5739,Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z6839,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3886,(R Z7667 u24 24),(R u102 Z293 102)⟩,⟨Z1196,(R Z4933 u15 15),Z1196,Z1196⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6276,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7127 u64 64) u92 92),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u42 Z478 42),Z4140,Z7806,(R u42 Z478 42)⟩,⟨Z1382,Z5121,Z1382,Z1382⟩,⟨Z2223,Z6440,Z2223,Z2223⟩,⟨(R u124 Z3090 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z615 u92 92),Z4431,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u29 Z1555 29),Z5439,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2440,(R (R Z6749 u16 16) u80 80),Z2440,Z2440⟩,⟨Z3458,(R (R Z7445 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3561,(R (R Z7469 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z722,Z4498,Z722,Z722⟩,⟨Z1647,Z5516,Z1647,Z1647⟩,⟨(R u49 Z2493 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z163,Z3765,(R Z7579 u92 92),Z163⟩,⟨Z1095,Z4813,Z1095,Z1095⟩,⟨Z1848,(R Z5986 u92 92),Z1848,Z1848⟩,⟨(R Z2649 u60 60),Z6866,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z343,Z4012,(R Z7702 u92 92),Z343⟩,⟨(R Z1253 u84 84),Z4986,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u103 Z2062 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2884,Z7208,Z2884,Z2884⟩⟩,⟨⟨Z541,Z4176,Z541,Z541⟩,⟨(R u20 Z1424 20),(R Z5210 u15 15),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2251,(R Z6520 u92 92),Z2251,Z2251⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7400 u16 16) u80 80) u92 92),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z883,Z4573,Z883,Z883⟩,⟨(R Z1735 u38 38),Z5587,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2518 113),Z6802,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3820,(R Z7622 u64 64),(R u1 Z200 1)⟩,⟨Z1137,Z4845,Z1137,Z1137⟩,⟨Z1865,(R (R Z6042 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u62 Z2749 62),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z383,Z4070,Z7735,Z383⟩,⟨Z1327,Z5047,Z1327,Z1327⟩,⟨(R u45 (R u42 Z2090 42) 45),(R (R Z6344 u16 16) u80 80),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2946,(R Z7240 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z560,(R Z4233 u15 15),Z560,Z560⟩,⟨(R u93 Z1488 93),(R Z5241 u15 15),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2290 u106 106),Z6573,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3335,(R (R Z7417 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7522,(R u65 Z66 65)⟩,⟨Z953,Z4739,Z953,Z953⟩,⟨(R u103 Z1808 103),Z5658,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2551 113),(R Z6826 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,Z3874,(R Z7645 u24 24),Z281⟩,⟨(R Z1172 u24 24),Z4911,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6208,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R Z2810 u39 39),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z434 65),Z4104,Z7776,(R u65 Z434 65)⟩,⟨Z1360,Z5097,Z1360,Z1360⟩,⟨Z2199,(R Z6404 u24 24),Z2199,Z2199⟩,⟨(R u124 Z3028 124),Z7290,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4354,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5299 u15 15),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6656,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3399,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R Z7560 u64 64),(R u65 Z115 65)⟩,⟨(R u20 Z1003 20),(R Z4769 u15 15),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1829,Z5779,Z1829,Z1829⟩,⟨(R u49 Z2589 49),Z6843,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z306,Z3975,(R Z7674 u24 24),Z306⟩,⟨Z1200,Z4955,Z1200,Z1200⟩,⟨Z2030,(R (R Z6293 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2867,Z7180,Z2867,Z2867⟩⟩,⟨⟨Z496,Z4146,(R Z7826 u64 64),Z496⟩,⟨Z1386,Z5128,Z1386,Z1386⟩,⟨Z2231,(R (R Z6452 u24 24) u92 92),Z2231,Z2231⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7318,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4448,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5449,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6754,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3501,(R (R Z7450 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),Z4530,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1656 u80 80),Z5526,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2506 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z178,Z3773,(R Z7585 u92 92),Z178⟩,⟨(R Z1116 u24 24),Z4820,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1853,Z5998,Z1853,Z1853⟩,⟨(R u124 Z2668 124),Z6872,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z347,Z4031,(R Z7714 u92 92),Z347⟩,⟨Z1278,Z4996,Z1278,Z1278⟩,⟨(R u103 Z2066 103),(R (R Z6321 u16 16) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2889,Z7217,Z2889,Z2889⟩⟩,⟨⟨Z545,(R Z4200 u15 15),Z545,Z545⟩,⟨(R u29 Z1468 29),(R Z5217 u15 15),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2260,Z6533,Z2260,Z2260⟩,⟨(R u124 Z3307 124),(R (R Z7404 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,Z7495,(R u1 Z36 1)⟩,⟨Z927,Z4675,Z927,Z927⟩,⟨(R u102 Z1757 102),Z5598,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2522,(R Z6807 u92 92),Z2522,Z2522⟩⟩,⟨⟨(R Z244 u101 101),Z3829,(R Z7631 u64 64),(R Z244 u101 101)⟩,⟨Z1143,Z4855,Z1143,Z1143⟩,⟨Z1869,(R (R Z6109 u16 16) u80 80),Z1869,Z1869⟩,⟨Z2764,(R (R Z6944 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z391,Z4078,(R Z7747 u64 64),Z391⟩,⟨Z1332,(R Z5061 u15 15),Z1332,Z1332⟩,⟨(R Z2133 u106 106),Z6350,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u62 Z2964 62),(R Z7246 u92 92),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z564,(R Z4237 u15 15),Z564,Z564⟩,⟨(R u93 Z1492 93),(R Z5248 u15 15),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z6592,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R Z7421 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3660,Z7529,(R u65 Z70 65)⟩,⟨Z980,Z4746,Z980,Z980⟩,⟨Z1815,Z5668,Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R Z6830 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z3878,(R Z7654 u24 24),Z285⟩,⟨Z1180,(R Z4922 u15 15),Z1180,Z1180⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6224,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u103 Z2829 103),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z455,(R Z4123 u15 15),Z7785,Z455⟩,⟨Z1365,Z5104,Z1365,Z1365⟩,⟨Z2211,Z6416,Z2211,Z2211⟩,⟨(R u124 Z3035 124),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4402,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1527 93),Z5420,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6680,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3430,(R (R (R Z7437 u16 16) u80 80) u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R Z7565 u64 64),(R u65 Z125 65)⟩,⟨(R (R u20 Z1010 20) u24 24),(R Z4773 u15 15),(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1833,Z5956,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6850,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,(R Z3982 u15 15),(R (R Z7681 u24 24) u64 64),Z328⟩,⟨Z1235,Z4962,Z1235,Z1235⟩,⟨Z2050,(R (R Z6298 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2872,(R (R (R Z7191 u16 16) u80 80) u92 92),Z2872,Z2872⟩⟩,⟨⟨Z506,Z4151,(R Z7845 u64 64),Z506⟩,⟨(R Z1407 u92 92),Z5138,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2236,(R Z6468 u24 24),Z2236,Z2236⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7334 u24 24),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4454,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5459,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2469,Z6758,Z2469,Z2469⟩,⟨Z3524,(R (R Z7454 u16 16) u80 80),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4534,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3795,(R Z7596 u64 64),(R Z188 u84 84)⟩,⟨(R Z1121 u24 24),Z4827,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1857,Z6006,Z1857,Z1857⟩,⟨(R u49 Z2688 49),(R Z6882 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z360,Z4051,(R (R Z7722 u64 64) u92 92),Z360⟩,⟨(R u93 Z1292 93),Z5006,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z2070 102),(R (R Z6326 u16 16) u80 80),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u49 Z2895 49),Z7225,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,(R Z4208 u15 15),Z550,Z550⟩,⟨(R u29 Z1474 29),(R Z5224 u15 15),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2275,Z6544,Z2275,Z2275⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7408 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z7503 u24 24),(R u1 Z41 1)⟩,⟨(R Z931 u84 84),Z4693,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1787 u39 39),Z5611,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2526 49),Z6815,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z255,Z3854,(R (R Z7636 u24 24) u92 92),Z255⟩,⟨Z1147,Z4889,Z1147,Z1147⟩,⟨(R u102 Z1962 102),(R (R Z6174 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2776 102),Z6969,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z401 u80 80),Z4082,Z7763,(R Z401 u80 80)⟩,⟨Z1350,(R Z5068 u15 15),Z1350,Z1350⟩,⟨(R u42 Z2156 42),(R Z6360 u92 92),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R Z2997 u106 106) u126 126),Z7255,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z569,Z4318,Z569,Z569⟩,⟨(R u93 Z1497 93),(R Z5258 u15 15),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6606,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,(R (R (R Z7425 u16 16) u24 24) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,Z7536,(R u1 Z89 1)⟩,⟨(R Z986 u84 84),Z4754,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨Z2574,(R Z6834 u92 92),Z2574,Z2574⟩⟩,⟨⟨(R u102 Z289 102),Z3882,(R Z7661 u24 24),(R u102 Z289 102)⟩,⟨Z1186,(R Z4926 u15 15),Z1186,Z1186⟩,⟨(R u103 Z2013 103),Z6244,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2841,Z7088,Z2841,Z2841⟩⟩,⟨⟨Z470,Z4135,Z7797,Z470⟩,⟨Z1374,Z5111,Z1374,Z1374⟩,⟨Z2218,Z6428,Z2218,Z2218⟩,⟨(R u124 Z3083 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z606,Z4424,Z606,Z606⟩,⟨(R u93 Z1532 93),Z5427,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6714,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3452,(R (R (R Z7441 u16 16) u80 80) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R Z7570 u24 24),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),(R Z4780 u15 15),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R (R Z5969 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z6855 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z332,Z3992,(R Z7685 u24 24),Z332⟩,⟨Z1242,Z4969,Z1242,Z1242⟩,⟨(R (R Z2054 u38 38) u39 39),(R (R (R Z6305 u16 16) u80 80) u92 92),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨Z2876,(R (R Z7197 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R Z510 u106 106),Z4167,(R Z7851 u64 64),(R Z510 u106 106)⟩,⟨(R Z1411 u92 92),Z5151,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2240,(R Z6496 u92 92),Z2240,Z2240⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z7341 u24 24),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4472,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1606,Z5469,Z1606,Z1606⟩,⟨Z2478,(R (R Z6764 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3531,(R (R Z7459 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R (R Z7466 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z719 u80 80),Z4494,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5510,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2486 u80 80),Z6776,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z159,Z3762,(R Z7576 u24 24),Z159⟩,⟨(R u93 Z1077 93),Z4807,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z5978,Z1845,Z1845⟩,⟨Z2626,(R Z6862 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z340,Z4007,(R Z7691 u92 92),Z340⟩,⟨(R Z1250 u84 84),Z4980,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R Z6312 u16 16) u80 80),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2881,(R Z7204 u92 92),Z2881,Z2881⟩⟩,⟨⟨Z536,Z4173,Z536,Z536⟩,⟨(R u20 Z1418 20),Z5183,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u42 Z2246 42),(R Z6512 u92 92),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3228 63),(R Z7391 u64 64),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3594,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4567,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6795 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3816,Z7615,(R Z193 u84 84)⟩,⟨Z1133,Z4839,Z1133,Z1133⟩,⟨Z1862,Z6024,Z1862,Z1862⟩,⟨(R u62 Z2736 62),Z6918,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4063,(R (R Z7732 u64 64) u92 92),(R (R Z379 u16 16) u24 24)⟩,⟨Z1321,Z5017,Z1321,Z1321⟩,⟨Z2075,(R (R Z6337 u16 16) u80 80),Z2075,Z2075⟩,⟨(R u113 Z2933 113),(R Z7236 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,(R Z4216 u15 15),Z557,Z557⟩,⟨(R u93 Z1485 93),(R Z5235 u15 15),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2286,Z6564,Z2286,Z2286⟩,⟨Z3327,(R (R Z7414 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R Z7516 u92 92),(R u65 Z63 65)⟩,⟨(R u20 Z941 20),Z4736,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u103 Z1797 103),Z5643,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),(R Z6821 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z275,Z3866,(R (R (R Z7642 u24 24) u64 64) u92 92),Z275⟩,⟨(R Z1169 u24 24),Z4907,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z1968 102),(R Z6190 u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2796 63),Z7034,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4100,Z7771,(R u1 Z408 1)⟩,⟨(R Z1357 u92 92),Z5091,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2189,Z6388,Z2189,Z2189⟩,⟨(R u63 Z3017 63),(R Z7277 u64 64),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z580,Z4346,Z580,Z580⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5272 u15 15),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6636,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3393,(R (R (R Z7430 u16 16) u24 24) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,Z7553,(R u1 Z101 1)⟩,⟨(R u20 Z997 20),Z4762,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1826,Z5743,Z1826,Z1826⟩,⟨(R u49 Z2586 49),Z6840,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z294,Z3958,(R Z7671 u24 24),Z294⟩,⟨Z1197,Z4952,Z1197,Z1197⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6280,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7136 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z486,Z4142,(R Z7816 u64 64),Z486⟩,⟨Z1383,Z5122,Z1383,Z1383⟩,⟨Z2224,Z6444,Z2224,Z2224⟩,⟨(R u124 Z3092 124),Z7310,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4432,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5443,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6751,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3488,(R (R Z7446 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R (R Z7470 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z767,Z4514,Z767,Z767⟩,⟨(R (R Z1653 u80 80) u92 92),Z5517,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2494 49),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z172,Z3767,(R Z7581 u92 92),Z172⟩,⟨Z1102,Z4814,Z1102,Z1102⟩,⟨Z1849,(R Z5988 u92 92),Z1849,Z1849⟩,⟨(R u124 Z2659 124),Z6867,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4026,(R (R Z7704 u64 64) u92 92),(R u103 Z344 103)⟩,⟨Z1254,Z4987,Z1254,Z1254⟩,⟨(R u103 Z2063 103),(R (R Z6317 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2885,Z7212,Z2885,Z2885⟩⟩,⟨⟨Z542,(R Z4194 u15 15),Z542,Z542⟩,⟨Z1425,(R Z5211 u15 15),Z1425,Z1425⟩,⟨(R u42 Z2253 42),(R Z6524 u92 92),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7401 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R Z7490 u92 92),(R u65 Z32 65)⟩,⟨(R u20 Z894 20),Z4574,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u102 Z1750 102),Z5588,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2519 113),Z6803,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R Z7626 u64 64),(R u65 Z221 65)⟩,⟨Z1139,Z4849,Z1139,Z1139⟩,⟨Z1866,(R (R Z6044 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u62 Z2752 62),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z385,Z4071,(R Z7740 u64 64),Z385⟩,⟨Z1328,(R Z5058 u15 15),Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 (R u42 Z2952 42) 62),(R Z7241 u92 92),(R u62 (R u42 Z2952 42) 62),(R u62 (R u42 Z2952 42) 62)⟩⟩,⟨⟨Z561,(R Z4234 u15 15),Z561,Z561⟩,⟨(R u93 Z1489 93),(R Z5242 u15 15),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z6576,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3337,(R (R Z7418 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7524,(R u65 Z67 65)⟩,⟨Z954,Z4740,Z954,Z954⟩,⟨(R u103 Z1809 103),Z5659,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2552 113),(R Z6827 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3875,(R Z7646 u24 24),(R u102 Z282 102)⟩,⟨(R Z1173 u24 24),Z4915,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6212,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u103 Z2816 103),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4106,Z7777,(R u65 Z441 65)⟩,⟨Z1362,Z5098,Z1362,Z1362⟩,⟨Z2208,(R Z6406 u92 92),Z2208,Z2208⟩,⟨(R u124 Z3029 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4380,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5303 u15 15),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z6660,Z2382,Z2382⟩,⟨Z3403,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,Z7561,(R u65 Z116 65)⟩,⟨(R u20 Z1004 20),(R Z4770 u15 15),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1830,Z5853,Z1830,Z1830⟩,⟨(R u49 Z2590 49),(R Z6847 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3978,(R Z7676 u24 24),(R (R Z322 u15 15) u39 39)⟩,⟨Z1229,Z4956,Z1229,Z1229⟩,⟨Z2047,(R (R Z6294 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2868,(R (R Z7188 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z497,Z4147,(R Z7829 u64 64),Z497⟩,⟨Z1400,Z5132,Z1400,Z1400⟩,⟨Z2232,(R Z6456 u24 24),Z2232,Z2232⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7320 u24 24),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4450,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1580 93),Z5450,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6755,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3506,(R (R Z7451 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R (R Z7474 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),Z4531,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5527,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2507 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z180,Z3774,(R (R Z7587 u64 64) u92 92),Z180⟩,⟨(R Z1117 u24 24),Z4821,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1854,Z6000,Z1854,Z1854⟩,⟨(R u124 Z2671 124),(R Z6873 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z353,Z4032,(R Z7715 u92 92),Z353⟩,⟨(R u93 Z1281 93),Z4997,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u102 Z2067 102),(R (R Z6322 u16 16) u80 80),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2890,Z7218,Z2890,Z2890⟩⟩,⟨⟨Z546,(R Z4202 u15 15),Z546,Z546⟩,⟨(R u29 Z1470 29),(R Z5218 u15 15),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2267 u60 60),Z6536,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3308 124),(R (R Z7405 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,Z7498,(R u1 Z37 1)⟩,⟨Z928,Z4676,Z928,Z928⟩,⟨(R Z1762 u106 106),Z5602,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2523 49),Z6811,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z3830,(R (R Z7633 u24 24) u92 92),Z247⟩,⟨Z1144,Z4862,Z1144,Z1144⟩,⟨Z1870,Z6144,Z1870,Z1870⟩,⟨(R u102 Z2770 102),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z392,Z4079,Z7748,Z392⟩,⟨Z1333,(R Z5062 u15 15),Z1333,Z1333⟩,⟨(R u42 Z2150 42),(R Z6356 u24 24),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u62 (R u42 Z2965 42) 62),(R (R Z7247 u64 64) u92 92),(R u62 (R u42 Z2965 42) 62),(R u62 (R u42 Z2965 42) 62)⟩⟩,⟨⟨Z565,(R Z4238 u15 15),Z565,Z565⟩,⟨(R u93 Z1493 93),(R Z5252 u15 15),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),(R Z6597 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R Z7530 u64 64),(R u65 Z71 65)⟩,⟨(R Z983 u84 84),Z4747,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,Z5693,Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R Z6831 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3879,(R Z7658 u24 24),(R u102 Z286 102)⟩,⟨Z1181,(R Z4923 u15 15),Z1181,Z1181⟩,⟨(R u103 Z2009 103),(R Z6232 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2832 103),(R Z7083 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z459,(R Z4124 u15 15),(R Z7790 u64 64),Z459⟩,⟨Z1368,Z5105,Z1368,Z1368⟩,⟨Z2212,Z6420,Z2212,Z2212⟩,⟨(R Z3051 u127 127),(R (R Z7297 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z593,Z4404,Z593,Z593⟩,⟨(R u93 Z1528 93),Z5421,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),(R Z6688 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3433,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R (R Z7567 u24 24) u92 92),(R u65 Z126 65)⟩,⟨(R (R u20 Z1014 20) u24 24),(R Z4774 u15 15),(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1834,Z5960,Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6851,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z329,(R Z3983 u15 15),(R Z7682 u24 24),Z329⟩,⟨Z1236,Z4966,Z1236,Z1236⟩,⟨(R (R Z2051 u38 38) u39 39),(R (R Z6300 u16 16) u80 80),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2873,(R (R Z7192 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R Z507 u106 106),Z4152,(R Z7847 u64 64),(R Z507 u106 106)⟩,⟨(R Z1408 u92 92),Z5142,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2237,(R Z6472 u24 24),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7336 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z671,Z4456,Z671,Z671⟩,⟨(R u93 Z1591 93),Z5460,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2472,Z6761,Z2472,Z2472⟩,⟨Z3525,(R (R Z7455 u16 16) u80 80),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R (R Z7481 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z189,Z3799,Z7602,Z189⟩,⟨Z1122,Z4828,Z1122,Z1122⟩,⟨Z1858,Z6008,Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,(R Z4054 u15 15),(R (R Z7726 u64 64) u92 92),Z366⟩,⟨(R u93 Z1293 93),Z5007,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u102 Z2071 102),(R (R Z6328 u16 16) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u49 Z2902 49),(R (R Z7227 u24 24) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z551,(R Z4210 u15 15),Z551,Z551⟩,⟨(R u29 Z1475 29),(R Z5225 u15 15),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2276 124),Z6548,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3318,(R (R Z7409 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R Z7505 u24 24),(R u1 Z42 1)⟩,⟨(R Z932 u84 84),Z4694,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1788 u39 39),Z5612,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2527 49),(R Z6817 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z259,Z3855,(R (R Z7637 u24 24) u92 92),Z259⟩,⟨Z1148,Z4890,Z1148,Z1148⟩,⟨(R u102 Z1963 102),(R (R Z6176 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2779 102),(R Z6970 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z402,Z4083,(R Z7765 u64 64),Z402⟩,⟨Z1353,(R Z5069 u15 15),Z1353,Z1353⟩,⟨(R (R u42 Z2157 42) u46 46),Z6364,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨Z2999,Z7257,Z2999,Z2999⟩⟩,⟨⟨Z573,Z4319,Z573,Z573⟩,⟨(R u93 Z1499 93),(R Z5262 u15 15),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6608,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3378,(R (R (R Z7426 u16 16) u24 24) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3692,Z7548,(R u1 Z90 1)⟩,⟨Z988,Z4755,Z988,Z988⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨Z2575,(R Z6835 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z290,Z3883,(R Z7662 u24 24),Z290⟩,⟨Z1187,(R Z4927 u15 15),Z1187,Z1187⟩,⟨(R u103 Z2021 103),(R Z6248 u24 24),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2843,Z7089,Z2843,Z2843⟩⟩,⟨⟨Z471,Z4136,Z7798,Z471⟩,⟨Z1375,Z5115,Z1375,Z1375⟩,⟨Z2219,Z6432,Z2219,Z2219⟩,⟨(R u124 Z3084 124),(R (R Z7301 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4426,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1534 93),Z5432,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3454,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7571 u24 24),(R u65 Z130 65)⟩,⟨(R u29 Z1057 29),Z4799,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1838,(R (R Z5970 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z6856,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3994,(R (R Z7686 u24 24) u64 64),(R u103 Z333 103)⟩,⟨Z1243,Z4973,Z1243,Z1243⟩,⟨(R Z2055 u39 39),(R (R (R Z6306 u16 16) u80 80) u92 92),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2877,(R (R Z7199 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z511 u106 106),Z4168,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1412,Z5152,Z1412,Z1412⟩,⟨Z2241,(R Z6500 u92 92),Z2241,Z2241⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7344 u92 92),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4473,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5494,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2482,(R Z6767 u24 24),Z2482,Z2482⟩,⟨Z3533,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3553,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z7 1)⟩,⟨(R Z720 u80 80),Z4495,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5511,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2487 u80 80),(R Z6778 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u20 Z160 20),Z3763,(R (R Z7577 u24 24) u64 64),(R u20 Z160 20)⟩,⟨(R u93 Z1082 93),Z4808,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1846,Z5980,Z1846,Z1846⟩,⟨Z2628,Z6863,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z341 103),Z4008,(R Z7694 u92 92),(R u103 Z341 103)⟩,⟨Z1251,Z4981,Z1251,Z1251⟩,⟨(R u103 (R u102 Z2060 102) 103),(R (R Z6313 u16 16) u80 80),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2882,Z7205,Z2882,Z2882⟩⟩,⟨⟨(R Z538 u15 15),Z4174,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1419,(R Z5208 u15 15),Z1419,Z1419⟩,⟨Z2247,(R Z6516 u92 92),Z2247,Z2247⟩,⟨(R u63 Z3229 63),(R (R Z7398 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,(R (R Z7486 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4568,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5573,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6799,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3817,(R Z7617 u64 64),Z194⟩,⟨Z1134,Z4843,Z1134,Z1134⟩,⟨Z1863,(R Z6028 u64 64),Z1863,Z1863⟩,⟨(R u62 Z2743 62),(R (R Z6932 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z380,Z4066,Z7733,Z380⟩,⟨Z1322,Z5042,Z1322,Z1322⟩,⟨Z2083,(R (R Z6340 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u113 Z2939 113),(R Z7238 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z558,(R Z4229 u15 15),Z558,Z558⟩,⟨(R u93 Z1486 93),(R Z5236 u15 15),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2287 124),(R Z6568 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3331,(R (R Z7415 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R Z7519 u92 92),(R u65 Z64 65)⟩,⟨(R u20 Z944 20),Z4737,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u103 Z1798 103),Z5653,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2549 113),(R Z6822 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3868,(R Z7643 u24 24),Z276⟩,⟨(R Z1170 u24 24),Z4908,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u102 Z1969 102),(R Z6192 u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2802 63),(R (R Z7068 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4101,Z7774,(R u1 Z414 1)⟩,⟨Z1358,Z5092,Z1358,Z1358⟩,⟨Z2197,Z6392,Z2197,Z2197⟩,⟨(R u63 Z3018 63),Z7280,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z581,Z4350,Z581,Z581⟩,⟨(R u29 Z1505 29),(R Z5273 u15 15),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6640,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3394,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,Z7555,(R u1 Z103 1)⟩,⟨(R u20 Z998 20),Z4763,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1827,Z5774,Z1827,Z1827⟩,⟨(R u49 Z2587 49),Z6841,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z3959,(R (R Z7672 u24 24) u64 64),Z300⟩,⟨Z1198,Z4953,Z1198,Z1198⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6284,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7170,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z488,Z4143,Z7818,Z488⟩,⟨Z1384,Z5123,Z1384,Z1384⟩,⟨Z2229,(R Z6448 u64 64),Z2229,Z2229⟩,⟨(R u124 Z3095 124),Z7314,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4446,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u29 Z1564 29),Z5444,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6752 u24 24),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3489,(R (R Z7447 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R (R Z7471 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z771 u80 80),Z4515,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1654 u92 92),Z5521,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2497 49),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z174,Z3769,(R Z7582 u92 92),Z174⟩,⟨Z1105,Z4815,Z1105,Z1105⟩,⟨Z1851,Z5992,Z1851,Z1851⟩,⟨(R u124 Z2662 124),(R Z6868 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4027,(R Z7706 u92 92),(R u103 Z345 103)⟩,⟨(R u29 Z1255 29),Z4991,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2064 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2886,(R Z7215 u24 24),Z2886,Z2886⟩⟩,⟨⟨Z543,(R Z4196 u15 15),Z543,Z543⟩,⟨(R u20 Z1427 20),(R Z5212 u15 15),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u42 Z2255 42),(R Z6528 u92 92),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7402 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z7491,(R u65 Z34 65)⟩,⟨Z908,Z4575,Z908,Z908⟩,⟨(R u102 Z1751 102),Z5593,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2520 113),(R Z6805 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R Z7629 u64 64),(R u65 Z226 65)⟩,⟨Z1140,Z4853,Z1140,Z1140⟩,⟨Z1867,(R Z6100 u64 64),Z1867,Z1867⟩,⟨(R Z2757 u38 38),(R (R Z6938 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z386,Z4074,Z7741,Z386⟩,⟨Z1329,(R Z5059 u15 15),Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2953 62),(R Z7244 u92 92),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z562,(R Z4235 u15 15),Z562,Z562⟩,⟨(R u93 Z1490 93),(R Z5243 u15 15),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2305 45),Z6580,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3339,(R (R Z7419 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,Z7525,(R u65 Z68 65)⟩,⟨Z962,Z4741,Z962,Z962⟩,⟨(R u103 Z1810 103),Z5666,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2553 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3876,(R (R Z7651 u24 24) u64 64),(R u102 Z283 102)⟩,⟨Z1175,Z4916,Z1175,Z1175⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6216,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u103 Z2819 103),(R (R Z7074 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4107,(R Z7781 u64 64),(R u65 Z446 65)⟩,⟨Z1363,Z5102,Z1363,Z1363⟩,⟨Z2209,(R Z6408 u92 92),Z2209,Z2209⟩,⟨(R u124 Z3033 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4381,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5418,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2383 45),Z6664,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3422,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R Z7563 u64 64),(R u65 Z117 65)⟩,⟨(R u20 Z1005 20),(R Z4771 u15 15),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1831,(R (R Z5894 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u49 Z2591 49),Z6848,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3979,(R (R Z7677 u24 24) u64 64),(R Z323 u39 39)⟩,⟨Z1230,Z4960,Z1230,Z1230⟩,⟨Z2048,(R (R Z6296 u16 16) u80 80),Z2048,Z2048⟩,⟨Z2870,(R (R Z7189 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z499,Z4148,Z7830,Z499⟩,⟨Z1403,Z5133,Z1403,Z1403⟩,⟨Z2234,(R Z6460 u24 24),Z2234,Z2234⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7323,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4451,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),Z5454,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2466,Z6756,Z2466,Z2466⟩,⟨Z3508,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R (R Z7476 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z776,Z4532,Z776,Z776⟩,⟨(R (R Z1658 u80 80) u92 92),Z5528,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2508 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3793,Z7588,Z182⟩,⟨(R Z1118 u24 24),Z4822,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1855,Z6002,Z1855,Z1855⟩,⟨(R Z2677 u84 84),(R Z6877 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z354,Z4034,(R (R Z7717 u64 64) u92 92),Z354⟩,⟨(R u93 Z1286 93),Z4998,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2068 102),(R (R Z6324 u16 16) u80 80),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2891,Z7220,Z2891,Z2891⟩⟩,⟨⟨Z547,(R Z4203 u15 15),Z547,Z547⟩,⟨(R u29 Z1471 29),(R Z5222 u15 15),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2273,Z6540,Z2273,Z2273⟩,⟨(R u124 Z3309 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R Z7500 u64 64),(R u1 Z39 1)⟩,⟨Z929,Z4678,Z929,Z929⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6812,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z249,Z3832,(R (R Z7634 u24 24) u92 92),Z249⟩,⟨Z1145,Z4863,Z1145,Z1145⟩,⟨(R (R Z1894 u38 38) u39 39),Z6148,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2772 102),Z6949,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z398,Z4080,(R Z7753 u64 64),Z398⟩,⟨Z1341,(R Z5063 u15 15),Z1341,Z1341⟩,⟨(R u42 Z2151 42),(R Z6357 u92 92),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 Z2976 124),Z7248,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z567,(R Z4239 u15 15),Z567,Z567⟩,⟨(R u93 Z1494 93),(R Z5253 u15 15),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z6602,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3689,Z7532,Z87⟩,⟨(R Z984 u84 84),(R Z4751 u15 15),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1819,Z5694,Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R Z6832 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z287,Z3880,(R (R Z7659 u24 24) u64 64),Z287⟩,⟨Z1183,(R Z4924 u15 15),Z1183,Z1183⟩,⟨(R u103 Z2010 103),(R (R Z6233 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2835 u127 127),Z7085,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u42 Z463 42),Z4130,(R Z7793 u64 64),(R u42 Z463 42)⟩,⟨Z1369,Z5109,Z1369,Z1369⟩,⟨Z2215,Z6424,Z2215,Z2215⟩,⟨(R u124 Z3079 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z595,Z4406,Z595,Z595⟩,⟨(R u93 Z1529 93),Z5425,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6692,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3434,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R Z7568 u24 24),(R u65 Z127 65)⟩,⟨(R (R u20 Z1015 20) u24 24),(R Z4778 u15 15),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1835,Z5964,Z1835,Z1835⟩,⟨(R u113 Z2605 113),Z6853,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z330 103),(R Z3984 u15 15),(R Z7683 u24 24),(R u103 Z330 103)⟩,⟨Z1237,Z4967,Z1237,Z1237⟩,⟨(R (R Z2052 u38 38) u39 39),(R (R (R Z6302 u16 16) u24 24) u80 80),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2874,(R (R Z7194 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R Z508 u106 106),Z4165,Z7849,(R Z508 u106 106)⟩,⟨(R Z1409 u92 92),Z5143,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2238,(R Z6484 u24 24),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7337 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),Z4470,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1593 93),Z5467,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2473,Z6762,Z2473,Z2473⟩,⟨Z3527,(R (R Z7456 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4536,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5538,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3810,Z7603,(R Z190 u84 84)⟩,⟨Z1124,Z4833,Z1124,Z1124⟩,⟨Z1859,Z6012,Z1859,Z1859⟩,⟨(R u113 Z2714 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4055 u15 15),(R (R Z7729 u64 64) u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1299 93),Z5008,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u102 Z2072 102),(R (R Z6330 u16 16) u80 80),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2908 49),(R Z7231 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z554,(R Z4211 u15 15),Z554,Z554⟩,⟨(R u29 Z1477 29),(R Z5229 u15 15),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2277,Z6552,Z2277,Z2277⟩,⟨Z3319,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R Z7507 u24 24),(R u1 Z44 1)⟩,⟨(R Z933 u84 84),Z4696,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1789,Z5613,Z1789,Z1789⟩,⟨(R u49 Z2528 49),(R (R Z6818 u24 24) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z261,Z3856,(R (R Z7638 u24 24) u92 92),Z261⟩,⟨Z1161,Z4894,Z1161,Z1161⟩,⟨(R u102 Z1965 102),Z6180,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2782 u126 126),(R Z6977 u24 24),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z403 u80 80),Z4084,(R Z7767 u64 64),(R Z403 u80 80)⟩,⟨(R Z1354 u92 92),Z5088,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R u42 Z2158 42) u46 46),Z6376,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u63 Z3011 63),Z7259,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z574,Z4320,Z574,Z574⟩,⟨(R u29 Z1501 29),(R Z5263 u15 15),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6612,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3384,(R (R (R Z7427 u16 16) u24 24) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,Z7549,(R u1 Z92 1)⟩,⟨(R u20 Z991 20),Z4756,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1823,Z5713,Z1823,Z1823⟩,⟨(R u49 Z2576 49),(R Z6836 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3884,(R Z7663 u24 24),(R u102 Z291 102)⟩,⟨Z1193,(R Z4931 u15 15),Z1193,Z1193⟩,⟨(R u103 Z2022 103),Z6256,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2846,(R Z7106 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u42 Z472 42),Z4138,(R Z7802 u64 64),(R u42 Z472 42)⟩,⟨Z1380,Z5116,Z1380,Z1380⟩,⟨Z2220,Z6434,Z2220,Z2220⟩,⟨(R u124 Z3086 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4427,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1553,Z5437,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6729,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3455,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R Z7572 u24 24),Z139⟩,⟨Z1065,Z4800,Z1065,Z1065⟩,⟨Z1840,(R (R Z5972 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u113 Z2615 113),Z6857,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z334,Z3998,(R Z7688 u92 92),Z334⟩,⟨Z1247,Z4974,Z1247,Z1247⟩,⟨(R Z2056 u38 38),(R (R (R Z6308 u16 16) u80 80) u92 92),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2878,(R (R Z7200 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z512,Z4170,Z512,Z512⟩,⟨Z1414,Z5153,Z1414,Z1414⟩,⟨Z2242,(R Z6504 u92 92),Z2242,Z2242⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7345 u92 92),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z714,Z4475,Z714,Z714⟩,⟨(R (R Z1628 u24 24) u64 64),Z5495,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2483 u80 80),Z6770,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3536,(R (R Z7461 u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3559,(R (R Z7468 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R Z721 u80 80),Z4496,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1641,Z5515,Z1641,Z1641⟩,⟨(R u49 Z2490 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3764,(R Z7578 u92 92),(R u20 Z161 20)⟩,⟨(R u93 Z1083 93),Z4809,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,(R Z5984 u24 24),Z1847,Z1847⟩,⟨(R u20 Z2647 20),Z6864,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u103 Z342 103),Z4010,(R (R Z7696 u64 64) u92 92),(R u103 Z342 103)⟩,⟨(R Z1252 u84 84),Z4985,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 Z2061 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2883,Z7206,Z2883,Z2883⟩⟩,⟨⟨Z539,Z4175,Z539,Z539⟩,⟨(R u20 Z1421 20),(R Z5209 u15 15),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2249,(R Z6518 u92 92),Z2249,Z2249⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7399 u16 16) u24 24) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z5577,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6800,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3818,Z7618,(R u1 Z195 1)⟩,⟨Z1135,Z4844,Z1135,Z1135⟩,⟨Z1864,Z6036,Z1864,Z1864⟩,⟨(R u62 Z2745 62),(R (R Z6933 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z382,Z4067,Z7734,Z382⟩,⟨Z1323,Z5043,Z1323,Z1323⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6342 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2942,(R Z7239 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z559,(R Z4231 u15 15),Z559,Z559⟩,⟨(R u93 Z1487 93),(R Z5237 u15 15),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2288 124),Z6572,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3333,(R (R Z7416 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R (R Z7521 u64 64) u92 92),(R u65 Z65 65)⟩,⟨(R u20 Z945 20),Z4738,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1800,Z5657,Z1800,Z1800⟩,⟨(R u113 Z2550 113),(R Z6823 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3873,(R Z7644 u24 24),(R u102 Z277 102)⟩,⟨(R Z1171 u24 24),Z4910,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u102 Z1970 102),Z6200,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2805 63),(R (R Z7069 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z429,Z4103,(R Z7775 u64 64),Z429⟩,⟨(R Z1359 u92 92),Z5096,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2198,(R Z6400 u64 64),Z2198,Z2198⟩,⟨(R Z3023 u60 60),(R Z7286 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z585,Z4352,Z585,Z585⟩,⟨(R u29 Z1506 29),(R Z5298 u15 15),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),Z6648,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3395,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R Z7556 u64 64),(R u1 Z104 1)⟩,⟨(R u20 Z999 20),Z4764,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1828,Z5775,Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6842,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z303,Z3974,(R Z7673 u24 24),Z303⟩,⟨Z1199,Z4954,Z1199,Z1199⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z6292 u64 64),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7173 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z491,Z4144,(R Z7822 u64 64),Z491⟩,⟨Z1385,Z5127,Z1385,Z1385⟩,⟨Z2230,(R (R Z6450 u24 24) u92 92),Z2230,Z2230⟩,⟨(R u124 Z3099 124),Z7316,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4447,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5448,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6753 u92 92),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3495,(R (R Z7448 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R Z7472 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z772 u80 80),Z4516,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5522,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2505 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,Z3771,(R Z7583 u92 92),Z176⟩,⟨Z1114,Z4816,Z1114,Z1114⟩,⟨Z1852,Z5996,Z1852,Z1852⟩,⟨(R u124 Z2665 124),Z6869,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4028,(R (R Z7711 u64 64) u92 92),(R u103 Z346 103)⟩,⟨(R u29 Z1266 29),Z4992,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2065 103),(R (R Z6320 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2887,(R Z7216 u92 92),Z2887,Z2887⟩⟩,⟨⟨Z544,(R Z4198 u15 15),Z544,Z544⟩,⟨(R u20 Z1430 20),(R Z5216 u15 15),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u42 Z2257 42),(R (R Z6532 u64 64) u92 92),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7403 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7494,Z35⟩,⟨Z926,Z4576,Z926,Z926⟩,⟨Z1754,Z5594,Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R Z6806 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3827,Z7630,(R u65 Z232 65)⟩,⟨Z1142,Z4854,Z1142,Z1142⟩,⟨Z1868,Z6108,Z1868,Z1868⟩,⟨(R u102 Z2763 102),(R (R Z6941 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z389,Z4075,Z7742,Z389⟩,⟨Z1330,(R Z5060 u15 15),Z1330,Z1330⟩,⟨(R u109 Z2128 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 (R u42 Z2963 42) 62),(R Z7245 u92 92),(R u62 (R u42 Z2963 42) 62),(R u62 (R u42 Z2963 42) 62)⟩⟩,⟨⟨Z563,(R Z4236 u15 15),Z563,Z563⟩,⟨(R u93 Z1491 93),(R Z5247 u15 15),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6588,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3351,(R (R Z7420 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,Z7527,(R u65 Z69 65)⟩,⟨Z979,Z4745,Z979,Z979⟩,⟨Z1811,Z5667,Z1811,Z1811⟩,⟨(R u113 Z2554 113),(R Z6829 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z284,Z3877,(R Z7653 u24 24),Z284⟩,⟨Z1179,Z4917,Z1179,Z1179⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6220,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u103 Z2823 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4122 u15 15),Z7782,(R u65 Z447 65)⟩,⟨Z1364,Z5103,Z1364,Z1364⟩,⟨Z2210,Z6412,Z2210,Z2210⟩,⟨(R u124 Z3034 124),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4384,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5419,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6672 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3427,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,Z7564,(R u65 Z118 65)⟩,⟨(R u20 Z1009 20),(R Z4772 u15 15),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1832,Z5930,Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6849,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z3980,(R Z7678 u24 24),(R (R Z326 u15 15) u39 39)⟩,⟨Z1231,Z4961,Z1231,Z1231⟩,⟨Z2049,(R (R Z6297 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2871,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z502,Z4150,(R Z7831 u64 64),Z502⟩,⟨Z1406,Z5134,Z1406,Z1406⟩,⟨Z2235,(R Z6464 u24 24),Z2235,Z2235⟩,⟨(R u124 (R Z3103 u92 92) 124),(R (R Z7332 u24 24) u92 92),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4452,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5458,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2467,Z6757,Z2467,Z2467⟩,⟨Z3512,(R (R Z7453 u16 16) u80 80),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R (R Z7477 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z830,Z4533,Z830,Z830⟩,⟨Z1659,Z5532,Z1659,Z1659⟩,⟨(R u113 Z2509 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z185,Z3794,Z7590,Z185⟩,⟨(R Z1119 u24 24),Z4826,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1856,Z6004,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z6881,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z357,Z4050,(R Z7718 u92 92),Z357⟩,⟨(R u93 Z1287 93),Z5002,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z2069 102),(R (R Z6325 u16 16) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2892,Z7224,Z2892,Z2892⟩⟩,⟨⟨Z548,(R Z4206 u15 15),Z548,Z548⟩,⟨(R u29 Z1473 29),(R Z5223 u15 15),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2274 124),Z6541,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3310,(R (R Z7407 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R (R Z7501 u24 24) u92 92),(R u1 Z40 1)⟩,⟨(R Z930 u84 84),Z4680,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1786 u39 39),Z5604,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2525 49),Z6813,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z250,Z3852,(R (R Z7635 u24 24) u92 92),Z250⟩,⟨Z1146,Z4864,Z1146,Z1146⟩,⟨(R u102 Z1961 102),Z6152,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2773,Z6953,Z2773,Z2773⟩⟩,⟨⟨(R Z400 u80 80),Z4081,(R Z7762 u64 64),(R Z400 u80 80)⟩,⟨Z1342,(R Z5067 u15 15),Z1342,Z1342⟩,⟨(R u42 Z2152 42),(R Z6358 u92 92),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u124 Z2987 124),Z7249,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z568,(R Z4240 u15 15),Z568,Z568⟩,⟨(R u93 Z1495 93),(R Z5254 u15 15),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z6604,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,(R (R (R Z7424 u16 16) u24 24) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z7533,Z88⟩,⟨(R Z985 u84 84),Z4753,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1820,Z5698,Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R Z6833 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3881,(R Z7660 u24 24),(R u102 Z288 102)⟩,⟨Z1184,(R Z4925 u15 15),Z1184,Z1184⟩,⟨(R u103 Z2011 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2840,Z7086,Z2840,Z2840⟩⟩,⟨⟨(R u42 Z466 42),Z4132,(R Z7795 u64 64),(R u42 Z466 42)⟩,⟨Z1370,Z5110,Z1370,Z1370⟩,⟨Z2217,Z6426,Z2217,Z2217⟩,⟨(R u124 Z3080 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z600,Z4422,Z600,Z600⟩,⟨(R u93 Z1531 93),Z5426,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R Z6700 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3451,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R Z7569 u24 24),(R u65 Z128 65)⟩,⟨Z1042,(R Z4779 u15 15),Z1042,Z1042⟩,⟨Z1836,Z5968,Z1836,Z1836⟩,⟨(R u113 Z2612 113),Z6854,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z331,Z3990,(R (R Z7684 u24 24) u64 64),Z331⟩,⟨Z1241,Z4968,Z1241,Z1241⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R (R Z6304 u16 16) u24 24) u80 80),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2875,(R (R Z7195 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R Z509 u106 106),Z4166,(R Z7850 u64 64),(R Z509 u106 106)⟩,⟨(R Z1410 u92 92),Z5144,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2239,(R (R Z6492 u24 24) u64 64),Z2239,Z2239⟩,⟨(R u62 Z3176 62),(R Z7339 u24 24),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4471,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1604 u127 127),Z5468,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2475,(R Z6763 u64 64),Z2475,Z2475⟩,⟨Z3528,(R (R Z7458 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R (R Z7483 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4538,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5545,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3811,(R Z7604 u64 64),(R Z191 u84 84)⟩,⟨Z1128,Z4834,Z1128,Z1128⟩,⟨Z1860,Z6016,Z1860,Z1860⟩,⟨(R Z2731 u101 101),(R Z6906 u92 92),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4056 u15 15),(R Z7730 u92 92),(R (R Z377 u16 16) u24 24)⟩,⟨Z1304,Z5015,Z1304,Z1304⟩,⟨Z2073,(R (R Z6332 u16 16) u80 80),Z2073,Z2073⟩,⟨(R u113 Z2921 113),(R Z7232 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,(R Z4212 u15 15),Z555,Z555⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5230 u15 15),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u124 Z2278 124),Z6556,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3320,(R (R (R Z7411 u16 16) u24 24) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R (R Z7511 u24 24) u64 64),(R u1 Z45 1)⟩,⟨Z934,Z4733,Z934,Z934⟩,⟨(R Z1791 u39 39),Z5638,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2530 49),(R Z6819 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3857,(R (R Z7640 u24 24) u92 92),(R Z269 u38 38)⟩,⟨Z1164,(R Z4904 u15 15),Z1164,Z1164⟩,⟨(R u102 Z1966 102),Z6184,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2787,(R Z7000 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z404 u80 80),Z4098,Z7769,(R Z404 u80 80)⟩,⟨(R Z1355 u92 92),Z5089,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6384,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u63 Z3012 63),Z7265,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z575,Z4328,Z575,Z575⟩,⟨(R u29 Z1502 29),(R Z5264 u15 15),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z6630,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,(R (R (R Z7428 u16 16) u24 24) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,Z7550,(R u1 Z99 1)⟩,⟨(R u20 Z992 20),Z4757,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1824,Z5738,Z1824,Z1824⟩,⟨(R u49 Z2578 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3885,(R (R Z7666 u24 24) u64 64),(R u102 Z292 102)⟩,⟨Z1195,(R Z4932 u15 15),Z1195,Z1195⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6272,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2852,(R (R Z7107 u24 24) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u42 Z475 42),Z4139,Z7803,(R u42 Z475 42)⟩,⟨Z1381,Z5117,Z1381,Z1381⟩,⟨Z2222,Z6436,Z2222,Z2222⟩,⟨(R u124 Z3089 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4430,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u29 Z1554 29),Z5438,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R (R Z6733 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3456,(R (R Z7444 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R Z7573 u24 24),Z141⟩,⟨(R u93 Z1070 93),Z4802,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1843,Z5974,Z1843,Z1843⟩,⟨(R u113 Z2616 113),Z6858,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4002,(R Z7689 u92 92),(R u103 Z335 103)⟩,⟨(R Z1248 u84 84),Z4975,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z6309 u16 16) u80 80),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2879,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z515,Z4171,Z515,Z515⟩,⟨(R u20 Z1415 20),Z5178,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u42 Z2243 42),(R Z6508 u92 92),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7352 u64 64) u92 92),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z715,Z4476,Z715,Z715⟩,⟨(R (R Z1629 u16 16) u64 64),Z5499,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2484 u80 80),Z6771,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3538,(R (R Z7462 u16 16) u80 80),Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40608 ok40608)
