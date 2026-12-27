import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s32552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 303139) (lf 711652306021711888) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 8264925065921484406828) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040927463) (lf 1130534363923857512) (lf 16040927463) (lf 16040927463))) (node (node (lf 13355901063) (lf 3211639) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 6346382606463792283672) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135164195684672269221896) (lf 8265105220901695832128) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 141303419363561) (lf 140749300662284) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 44531361882121) (lf 963853888912908312) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 6715326497336932417564) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 1130517865612050452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248985273) (lf 16510222454) (lf 17248985273) (lf 17248985273))) (node (node (lf 7896026202252887867526) (lf 783720904101576748) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516157) (lf 8855211861385427648542) (lf 516157) (lf 516157)) (node (lf 1585320401323098192) (lf 138000521805862) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277077) (lf 972885283463430212) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 864776894657298448) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 581699) (lf 1080958476085690412) (lf 581699) (lf 581699)) (node (lf 1621357445551800392) (lf 81372987424776) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 83572078723204) (lf 3408255) (lf 83572078723204) (lf 83572078723204)) (node (lf 11142328850567594819598) (lf 7895918115857467949080) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966988943) (lf 16845438984) (lf 14966988943) (lf 14966988943)) (node (lf 9445818464107210014928) (lf 135249863294996) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182836929063844724740) (lf 85766739091484) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1499191) (lf 6641602571436743295004) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1130522263792844822) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852630109) (lf 17181474884) (lf 7852630109) (lf 7852630109))) (node (node (lf 10330573028832560988180) (lf 95662343831587) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056383) (lf 8264961087021922041886) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 138004279984232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 1153035866164822072) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652258) (lf 12885426192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 56630687899719) (lf 7896071250339426730030) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693613) (lf 17180983304) (lf 7315693613) (lf 7315693613))) (node (node (lf 24740957921293) (lf 95660598910992) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 774702703623634968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843409) (lf 10403020812) (lf 1843409) (lf 1843409)) (node (lf 2007283) (lf 140749300744214) (lf 2007283) (lf 2007283))) (node (node (lf 12147925125) (lf 783715955963707422) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091735) (lf 810733699665920028) (lf 105015777091735) (lf 105015777091735)) (node (lf 761939) (lf 16845946950) (lf 761939) (lf 761939)) (node (lf 17248821441) (lf 130856380121176) (lf 17248821441) (lf 17248821441))) (node (node (lf 237595) (lf 1008913530995081268) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 123156845821996) (lf 4094009373) (lf 4094009373)) (node (lf 7315726437) (lf 1130512371275055172) (lf 7315726437) (lf 7315726437)) (node (lf 3391789) (lf 8560262136579375169606) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 1080959575597105168) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874311) (lf 963869282075738164) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192090799) (lf 8560262102494514708488) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 25839664226311) (lf 13087473688) (lf 25839664226311) (lf 25839664226311)) (node (lf 16308936883) (lf 7084369463003828371480) (lf 16308936883) (lf 16308936883)) (node (lf 16443449541) (lf 1130504671069667342) (lf 16443449541) (lf 16443449541)) (node (lf 16577781975) (lf 101166210285606) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421443301511) (lf 13087637548) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 94568603549726) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338079) (lf 2097307) (lf 6510338079) (lf 6510338079)) (node (lf 3482023) (lf 7969822192339821985828) (lf 3482023) (lf 3482023))) (node (node (lf 103364630364300) (lf 1080969474624847936) (lf 103364630364300) (lf 103364630364300)) (node (lf 4228309023) (lf 131953610063926) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 140754334302278) (lf 15906676901) (lf 15906676901)) (lf 3473723)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 1351843) (lf 810731499300257808) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 7896017206044386557996) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 1071986461069115419) (lf 16577847527) (lf 16577847527))) (node (node (lf 13745036271623) (lf 3449251) (lf 13745036271623) (lf 13745036271623)) (node (lf 8707655931444491223180) (lf 7084252369413516525592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027366541) (lf 8855446079352376918102) (lf 14027366541) (lf 14027366541)) (node (lf 141303419363505) (lf 11812323342) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1225023080250834952) (lf 711654507528044572) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 99517816152213) (lf 8264852999531353325596) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1130534358286712852) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248887001) (lf 118759604551736) (lf 17248887001) (lf 17248887001))) (node (node (lf 13745439023113) (lf 107213927022636) (lf 13745439023113) (lf 13745439023113)) (node (lf 516139) (lf 783713201413275678) (lf 516139) (lf 516139)) (node (lf 141302345441489) (lf 1130517866820010022) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277079) (lf 1044943977013116998) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 774706000279355408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 6715425586424339398702) (lf 1630403) (lf 1630403)) (node (lf 131957033582820) (lf 91268592222216) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 95667712540696) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845455) (lf 1130504670667014152) (lf 16040845455) (lf 16040845455)) (node (lf 9445818463007429755056) (lf 1153035863748902932) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 99516339626131) (lf 963856087936163868) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 7895981168451274506268) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 11006148635) (lf 53332287348761) (lf 53332287348761)) (node (lf 208914994659388) (lf 129755660517446) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 101715094462601) (lf 963877534318641198) (lf 101715094462601) (lf 101715094462601)) (node (lf 1400987) (lf 8265006123018195828766) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 138005219508342) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 7674737355146901635140) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3424615) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 16107044880) (lf 1400875) (lf 1400875)) (node (lf 12027736542807803314182) (lf 1008901980485648430) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726061) (lf 1153022668803866632) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652997286160605188) (lf 4832124944) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 132504104607917) (lf 6641611576436974796824) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 1130511268005314572) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 1153040261929697302) (lf 16443547829) (lf 16443547829))) (node (node (lf 47830433718291) (lf 864777994370547742) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015642742935) (lf 819740898920677404) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 14496784472) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 129757942218856) (lf 3187075) (lf 3187075))) (node (node (lf 1286299) (lf 100066497462326) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 11677532206) (lf 12953559213) (lf 12953559213)) (node (lf 7852630117) (lf 1130533261996294212) (lf 7852630117) (lf 7852630117)) (node (lf 3277107) (lf 1153040265822011472) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764852231) (lf 3260783) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059428) (lf 1008905279020367888) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259986953) (lf 864791188845625398) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 1153052355618258952) (lf 16040943791) (lf 16040943791))) (node (node (lf 9961448974183116652550) (lf 783715955561054232) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8929043885775664726162) (lf 8855256894083166552088) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118761350267028) (lf 1130531059349127182) (lf 118761350267028) (lf 118761350267028)) (node (lf 17249001717) (lf 129753513033766) (lf 17249001717) (lf 17249001717))) (node (node (lf 118207768879239) (lf 12886237248) (lf 118207768879239) (lf 118207768879239)) (node (lf 1405158271937314840) (lf 105563719991326) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15101321431) (lf 1130504672546062372) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 1153040262869221412) (lf 3211529) (lf 3211529))) (node (node (lf 10551960965571011592206) (lf 123158389325896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516127) (lf 131954281152576) (lf 516127) (lf 516127)) (node (lf 1892455) (lf 1130534362313244752) (lf 1892455) (lf 1892455)) (lf 3375425)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 963853888912556048) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 7896026213243641315372) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577781927) (lf 1130537662861443182) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 8855139800492854706200) (lf 1433647) (lf 1433647)) (node (lf 13960249484) (lf 138004279394331) (lf 13960249484) (lf 13960249484)) (node (lf 132507057856689) (lf 118756785979406) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161191059) (lf 774708756574732316) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 98966515908636) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 10066550806) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153056760913527000) (lf 134152767569976) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 48929945346057) (lf 1008900880973979692) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564861) (lf 6715425577628246376478) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 1130534359494672422) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 1098997068146311256) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 864777994168942608) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1459205866317692932) (lf 8264952088618760306734) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7449960523) (lf 108860778528776) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 85766403489808) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 10201137176) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783577230) (lf 1130522262853320712) (lf 130856783577230) (lf 130856783577230)) (node (lf 16577896691) (lf 114359276273686) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339658901) (lf 1080949679992627228) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258007) (lf 6715398554930970476572) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777879) (lf 1441947) (lf 1777879) (lf 1777879)) (node (lf 7986864191) (lf 127557308317776) (lf 7986864191) (lf 7986864191))) (node (node (lf 119309428007061) (lf 1080959579020197934) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548349) (lf 1080950779504295966) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1130512370469748792) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 7969930296323065118788) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3260777) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 864785690750451728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430036103) (lf 7084369478396991160372) (lf 14430036103) (lf 14430036103)) (node (lf 1080994218402152620) (lf 8560172030501967134728) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95118293049477) (lf 123156241842192) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281685166) (lf 7895990173451506008088) (lf 131954281685166) (lf 131954281685166)) (node (lf 1728659) (lf 1130531059214909452) (lf 1728659) (lf 1728659)) (node (lf 7986896983) (lf 108862657576996) (lf 7986896983) (lf 7986896983))) (node (node (lf 30238650327059) (lf 963857187447529502) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 7896071240443822080028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 15838961772) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 135255768875116) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 1008906378532118582) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 105565196386356) (lf 12684992669) (lf 12684992669)) (node (lf 7852564517) (lf 140754334285892) (lf 7852564517) (lf 7852564517)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 1080963973643681808) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745221) (lf 963870381587365942) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856946281) (lf 90169349013516) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911367) (lf 819744752580083736) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864371) (lf 8855301930079440338968) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 9932333076) (lf 1761367) (lf 1761367)) (node (lf 17249001705) (lf 13154779204) (lf 17249001705) (lf 17249001705))) (node (node (lf 118209782145171) (lf 1597512) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 131951999451166) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967038111) (lf 1130522264732368932) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 140749300875302) (lf 3244301) (lf 3244301))) (node (node (lf 105014031999119) (lf 1080981565829988387) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 123159664394326) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 140754334384208) (lf 7047274535) (lf 7047274535)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 774704900767711248) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620231151792) (lf 7896071249239915102252) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13282160193960349040712) (lf 140754334679156) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9740205143287027277828) (lf 3506557) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 61026049777679) (lf 6641539518842936737816) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966988999) (lf 1130481580922486792) (lf 14966988999) (lf 14966988999)) (node (lf 141303419314385) (lf 11812372500) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 810733699330375708) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 117658213859356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 138000521674774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153056760108089528) (lf 114362363281476) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 48932092846101) (lf 810743601377476654) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056381) (lf 8264952079822667284510) (lf 2056381) (lf 2056381)) (node (lf 942183) (lf 138001864065092) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 140753864360052) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1080950779503951888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1876165) (lf 7896026214343152943150) (lf 1876165) (lf 1876165)) (node (lf 7584194667) (lf 129751499767816) (lf 7584194667) (lf 7584194667))) (node (node (lf 24740152582155) (lf 1335312) (lf 24740152582155) (lf 24740152582155)) (node (lf 8781505959783715651750) (lf 6420241640352802766872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750363153) (lf 1130537656016338952) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 17181098006) (lf 2007157) (lf 2007157))) (node (node (lf 12147957909) (lf 13087522846) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 8264925057125391384604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843417) (lf 13154607172) (lf 1843417) (lf 1843417)) (node (lf 210014103650366) (lf 135253889826896) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 972878684850667668) (lf 864790088797028387) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532541) (lf 98967589650476) (lf 532541) (lf 532541)) (node (lf 1990851) (lf 1130533261190987832) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 1153051260133146692) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 819750793317302288) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 864790089333997620) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960495) (lf 8560181037701221892104) (lf 7449960495) (lf 7449960495))) (node (node (lf 774704907278172292) (lf 702645109250031640) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7717969971) (lf 7084360455804573614104) (lf 7717969971) (lf 7717969971)) (node (lf 14564352197) (lf 10403037198) (lf 14564352197) (lf 14564352197)) (node (lf 7986667575) (lf 129753378816036) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 1080950779503992862) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 1080949679992668188) (lf 1515577) (lf 1515577)) (node (lf 761885) (lf 16509747227) (lf 761885) (lf 761885)) (node (lf 3326211) (lf 135256305746036) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663780156267462668) (lf 963875879145463872) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 131953475846196) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 1130533262130511942) (lf 15638241477) (lf 15638241477)) (lf 3309881))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 117653516124176) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852041) (lf 8855446061760190873654) (lf 48933703852041) (lf 48933703852041)) (node (lf 1657386792662171728) (lf 114358605185036) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 783713206178758790) (lf 89620398800920) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 33538930286629) (lf 8855401009271242670104) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 138000521658388) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577798329) (lf 15570698344) (lf 16577798329) (lf 16577798329))) (node (node (lf 118209782145159) (lf 15033172035) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526453) (lf 7084324430306089467934) (lf 12953526453) (lf 12953526453)) (node (lf 12986944728738600517712) (lf 1130538757407031332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 1153040263003439142) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552459926) (lf 1080987063388209187) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 6715398563727063498796) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 1130537661385048152) (lf 7986798663) (lf 7986798663)) (lf 3227973))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 319523) (lf 10200743952) (lf 319523) (lf 319523)) (node (lf 175926223028280) (lf 8855220876281263800364) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577798375) (lf 1130537662458789992) (lf 16577798375) (lf 16577798375))) (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 6420169582758764707864) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485861384) (lf 8855401031261475225664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507192074449) (lf 1153030365653811212) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1224988445433233416) (lf 1080947480969109528) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93089501971846011145191444) (lf 7084261378811794538524) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103366625961301253300994070) (lf 1130522263658627092) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443580633) (lf 2097328) (lf 16443580633) (lf 16443580633))) (node (node (lf 7896026205551489900678) (lf 878297596391964716) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499755) (lf 6641611579735509680158) (lf 499755) (lf 499755)) (node (lf 123710025179345) (lf 1130504672680280102) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326229) (lf 1044942877501489220) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 1026919682631049378) (lf 85766739034128) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 614467) (lf 8265105209906579554348) (lf 614467) (lf 614467)) (node (lf 1621357445551784008) (lf 1153002877594271752) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 10201669766) (lf 3441023) (lf 10201669766) (lf 10201669766)) (node (lf 97318524510375) (lf 8264852997332330070040) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730767) (lf 1130493675550572552) (lf 16040730767) (lf 16040730767)) (node (lf 8892402629997261095088) (lf 140749300727828) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 86321931657363) (lf 85766739353628) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 6715389547731715719196) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1130531059885998102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852630077) (lf 114362497499206) (lf 7852630077) (lf 7852630077))) (node (node (lf 84122774184073) (lf 963865983540641827) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 8855256897381701435422) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 138004548419692) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 1153040264211398712) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3260771) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 589840) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687883271) (lf 8265006131814288850990) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429734148749317144620) (lf 1153011673687425032) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 24740957888517) (lf 98959536447504) (lf 24740957888517) (lf 24740957888517)) (node (lf 106114751783085) (lf 7895981166252251250712) (lf 106114751783085) (lf 106114751783085)) (node (lf 1974481) (lf 16845471756) (lf 1974481) (lf 1974481)) (node (lf 16443662517) (lf 1153029266813255702) (lf 16443662517) (lf 16443662517))) (node (node (lf 6641530511650192507012) (lf 878297595452440606) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 8264952078723155656732) (lf 101717107859607) (lf 101717107859607)) (node (lf 761883) (lf 13959913552) (lf 761883) (lf 761883)) (node (lf 141303419248833) (lf 134154915053656) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 253979) (lf 1080962877555081268) (lf 253979) (lf 253979)) (node (lf 499757) (lf 98967723868206) (lf 499757) (lf 499757)) (node (lf 7852597349) (lf 1130517868833275972) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 1153040265150922822) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764803079) (lf 3162479) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 819754091852234768) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453641) (lf 1080962874132201524) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194343) (lf 1153040260990173192) (lf 16175194343) (lf 16175194343))) (node (node (lf 25840603766799) (lf 774702701744513048) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 819738699897421848) (lf 12282388627) (lf 12282388627)) (node (lf 14564237461) (lf 1130511268139532302) (lf 14564237461) (lf 14564237461)) (node (lf 16577781943) (lf 108862791794726) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985504407) (lf 11678277678) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405158271937331252) (lf 95668115193886) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778327) (lf 2097403) (lf 778327) (lf 778327)) (node (lf 3514795) (lf 1153022670682914852) (lf 3514795) (lf 3514795))) (node (node (lf 846763051944411276) (lf 117658683621448) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516151) (lf 12885491776) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 1130522267685158992) (lf 16443547845) (lf 16443547845)) (lf 3506491)))) (node (node (node (node (lf 286739) (lf 3457353) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 819738698689216528) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 8264952087519248678956) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911047) (lf 1130534364192292972) (lf 16040911047) (lf 16040911047))) (node (node (lf 13745036271621) (lf 3187075) (lf 13745036271621) (lf 13745036271621)) (node (lf 8707709976289488486540) (lf 702645109585575960) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906513037) (lf 137997836312584) (lf 15906513037) (lf 15906513037)) (node (lf 132507191877809) (lf 101164599672846) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 878288799225069596) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 8855148809891132719132) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 1130537656821645332) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248886969) (lf 127555697705016) (lf 17248886969) (lf 17248886969))) (node (node (lf 31337759301653) (lf 963864884028997667) (lf 31337759301653) (lf 31337759301653)) (node (lf 516123) (lf 7895990176750040891422) (lf 516123) (lf 516123)) (node (lf 123709958062288) (lf 1130522264866586662) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326231) (lf 140750777352262) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 783713199668314128) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 7084360467899201519662) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 11812274184) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 131954482479139) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155279) (lf 98966247473176) (lf 105015240155279) (lf 105015240155279)) (node (lf 130856783577286) (lf 1130511267736879112) (lf 130856783577286) (lf 130856783577286)) (node (lf 7986913395) (lf 1153040261795479572) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537312403) (lf 1008892084880957468) (lf 10537312403) (lf 10537312403)) (node (lf 65424767508503) (lf 8264916049926136627228) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106505241) (lf 16845668388) (lf 48934106505241) (lf 48934106505241)) (node (lf 208914457788476) (lf 135253218738246) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 119307280507017) (lf 1008901980485607470) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056363) (lf 8855301933377975222302) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 17181311003) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 7969885260326791331908) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 783720896249823248) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 1080959575597318190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177957) (lf 7305793433487435923464) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293049483) (lf 13086818320) (lf 95118293049483) (lf 95118293049483)) (node (lf 105564995961004) (lf 6715398552731947221016) (lf 105564995961004) (lf 105564995961004)) (node (lf 12470512451469747699730) (lf 1130512367516958732) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2007221) (lf 1153051257046138902) (lf 2007221) (lf 2007221))) (node (node (lf 30238650343447) (lf 878307491057238046) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 7896026204447548293148) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 16846094424) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 135255500439656) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 963870386754863158) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 117659421818926) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 1130534361507938372) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 1153055658985029712) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 1080962874132037648) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852101) (lf 7896071254737473241142) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911023) (lf 1153055654153191432) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911371) (lf 878297595049787416) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 864774696171208728) (lf 1482805) (lf 1482805)) (node (lf 134154915823764) (lf 1130533258372415502) (lf 134154915823764) (lf 134154915823764)) (node (lf 16577896681) (lf 135251071254566) (lf 16577896681) (lf 16577896681))) (node (node (lf 118209782161559) (lf 13087801408) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719541) (lf 10603790366) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843423) (lf 1130511269615927332) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 1153051257985663012) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777399830) (lf 131952334995528) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 14362001480) (lf 12953575607) (lf 12953575607)) (node (lf 7449944167) (lf 1130537660848177232) (lf 7449944167) (lf 7449944167)) (lf 3408193)))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 1138821) (lf 1138821)) (node (lf 10773132750418740527108) (lf 1080947480969019408) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 869299194305118384) (lf 8264961094718503436332) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503777959) (lf 1108016358136594459) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 86871619387416) (lf 25841409253391) (lf 25841409253391)) (node (lf 129756332327052) (lf 138004682096667) (lf 129756332327052) (lf 129756332327052)) (node (lf 141303419347153) (lf 135249460641806) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013723795) (lf 878296495806578716) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 100066027552796) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 16845553686) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153056760913526968) (lf 135252279214136) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 48932092846103) (lf 1008913530458210348) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548467) (lf 7084360459103108497438) (lf 1548467) (lf 1548467)) (node (lf 942181) (lf 1130537658029604902) (lf 942181) (lf 942181)) (node (lf 3440925) (lf 140751985311832) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109418018) (lf 86866250678288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11953940559313576148996) (lf 8855247898978539700270) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040960235) (lf 114358336749576) (lf 16040960235) (lf 16040960235))) (node (node (lf 765696608578928779) (lf 107212852920336) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 131403384938639) (lf 117657945423896) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783495310) (lf 1130531058946473992) (lf 130856783495310) (lf 130856783495310)) (node (lf 16577880275) (lf 118757322850326) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537345173) (lf 1080971123422527516) (lf 10537345173) (lf 10537345173)) (node (lf 65424633159703) (lf 7084333436405832597532) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384921) (lf 2056368) (lf 14564384921) (lf 14564384921)) (node (lf 210014640652382) (lf 129756331606096) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 119309428007049) (lf 1080971124630487086) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575925) (lf 8265105202209998159902) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 1130517868027969592) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 1153035866970128452) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 94562832187408) (lf 11745468587) (lf 11745468587)) (node (lf 15503777927) (lf 819754093060210740) (lf 15503777927) (lf 15503777927)) (node (lf 1957999) (lf 1153029265873731592) (lf 1957999) (lf 1957999))) (node (node (lf 10537246853) (lf 123151745310736) (lf 10537246853) (lf 10537246853)) (node (lf 131954281685164) (lf 8264925054926368129048) (lf 131954281685164) (lf 131954281685164)) (node (lf 16309215443) (lf 1130533258238197772) (lf 16309215443) (lf 16309215443)) (node (lf 7986896951) (lf 114360215797796) (lf 7986896951) (lf 7986896951))) (node (node (lf 47830836371475) (lf 963857187447791646) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 8265006121918684200988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 137453853360282) (lf 16846258284) (lf 137453853360282) (lf 137453853360282)) (node (lf 3285391) (lf 17181802604) (lf 3285391) (lf 3285391))) (node (node (lf 10478020865789331144716) (lf 1080963977066709046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864795044384964764) (lf 12080185396) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6778560549) (lf 1130517868967493702) (lf 6778560549) (lf 6778560549)) (lf 3178809))) (node (node (node (lf 10134560903) (lf 3178869) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 105557948629008) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 1080963973643829302) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856946257) (lf 11812306956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671480967) (lf 819738699561877528) (lf 10671480967) (lf 10671480967)) (node (lf 29140480991253) (lf 963853888912949272) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254355) (lf 16845537300) (lf 65426915254355) (lf 65426915254355)) (node (lf 17249001689) (lf 13288996934) (lf 17249001689) (lf 17249001689))) (node (node (lf 100615985488007) (lf 14362632278) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526455) (lf 6420241643651337650206) (lf 12953526455) (lf 12953526455)) (node (lf 1826975) (lf 1130533259848810532) (lf 1826975) (lf 1826975)) (node (lf 3293453) (lf 1153029267886997542) (lf 3293453) (lf 3293453))) (node (node (lf 122606218043535) (lf 1080981569252753494) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 131955757547606) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 1130531064315183192) (lf 7986864231) (lf 7986864231)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 783712100156669968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231119024) (lf 8265006130714777223212) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1621357445551800420) (lf 76974940848136) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 83572078723204) (lf 3539325) (lf 83572078723204) (lf 83572078723204)) (node (lf 11142112669538808283150) (lf 6715326495137909162008) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040730823) (lf 1130484879457419272) (lf 16040730823) (lf 16040730823)) (node (lf 141303419314353) (lf 101165002326036) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 29139004465171) (lf 819740898585133084) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 123155772080156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 1130504671606538262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153055660596461752) (lf 118760409858116) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 48932092846089) (lf 819750800632234030) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564851) (lf 8855247890182446678046) (lf 1564851) (lf 1564851)) (node (lf 843843) (lf 138001998282822) (lf 843843) (lf 843843)) (node (lf 3359007) (lf 1153029269094957112) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 11677319184) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613957) (lf 8264961095818015064110) (lf 1613957) (lf 1613957)) (node (lf 7315742765) (lf 130851011411976) (lf 7315742765) (lf 7315742765))) (node (node (lf 24740957888523) (lf 1597456) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781442908838841073806) (lf 6641602569237720039448) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843385361) (lf 1130538755527983112) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852679221) (lf 792724803948953622) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516339626117) (lf 774708756708950046) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 8855220867485170778140) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777817) (lf 16845930564) (lf 1777817) (lf 1777817)) (node (lf 1720439936224313406) (lf 17181573200) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 7969822186296669536392) (lf 878307492533633076) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074925) (lf 100067101294636) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 1130534360702631992) (lf 1990819) (lf 1990819)) (node (lf 3309867) (lf 1153055658179723332) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 864786790262095888) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 7896071253637961613364) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927727) (lf 1153030365385375752) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 711652308504789016) (lf 1171471) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 810731500642664472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443449555) (lf 16845488142) (lf 16443449555) (lf 16443449555)) (node (lf 13798700558169410289718) (lf 135250937036836) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 87421443301523) (lf 1080953531370700830) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 8265105201110486532124) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 16510050422) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 17181884534) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 963877535526600768) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 12214403126) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 1130534361642156102) (lf 15638241445) (lf 15638241445)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511117) (lf 131948912115728) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 963875879145504832) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657386792662138960) (lf 127552744914956) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9346855575561) (lf 83567716098072) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 6346391615862070296604) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 1130504671472320532) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577667257) (lf 15839133804) (lf 16577667257) (lf 16577667257))) (node (node (lf 6715326495144419672198) (lf 15033983072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 774706002158518302) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457348696) (lf 140748495478820) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457297) (lf 1107986675215024184) (lf 3457297) (lf 3457297))) (node (node (lf 999903581552459918) (lf 1080987066810892384) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 7084333445201925619756) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798631) (lf 1130538760896692312) (lf 7986798631) (lf 7986798631)) (lf 3260741))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 548869) (lf 548869)) (node (lf 352291) (lf 774702701744422928) (lf 352291) (lf 352291)) (node (lf 175926223011896) (lf 7084360466799689891884) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638257863) (lf 1130538761970434152) (lf 15638257863) (lf 15638257863))) (node (node (lf 7305658333200028598407) (lf 3277175) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6936768500368374268044) (lf 6641530511643681980440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1486246156182241290) (lf 1080981565829988424) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 132507192074417) (lf 82472901722126) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1225023080250851340) (lf 1080953530968047640) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93091568025198314593337364) (lf 711654507863588892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 1130531059751780372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443580601) (lf 108863999754296) (lf 16443580601) (lf 16443580601))) (node (node (lf 7896026205551422750854) (lf 810742494416699427) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499739) (lf 6715398556030482104350) (lf 499739) (lf 499739)) (node (lf 141302345490649) (lf 1130511269750145062) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162391) (lf 140750643134532) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 1080949679992307728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680003) (lf 8855401020266358947884) (lf 680003) (lf 680003)) (node (lf 16175145191) (lf 1153003977105915912) (lf 16175145191) (lf 16175145191))) (node (node (lf 10201669764) (lf 3473791) (lf 10201669764) (lf 10201669764)) (node (lf 105015240155303) (lf 8855148807692109463576) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966907023) (lf 1130494775062216712) (lf 14966907023) (lf 14966907023)) (node (lf 9445818464107209818288) (lf 7674674278363839266836) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 99516071190675) (lf 107212853280796) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508531) (lf 7084324429206577840156) (lf 65424767508531) (lf 65424767508531)) (node (lf 1777753) (lf 1130533258909286422) (lf 1777753) (lf 1777753)) (node (lf 208914994790492) (lf 118760544075846) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 101715094462613) (lf 963865988708352046) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466523) (lf 864777994706092062) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 138004682637422) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 1153051259327840312) (lf 3522847) (lf 3522847)))) (node (node (node (lf 78582687194285503361908741) (lf 3309923) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1035927981061849222) (lf 14362001424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504451858498) (lf 8855301942174068244526) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16175177963) (lf 1153012773199069192) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652990688889487364) (lf 100066497314832) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030849709) (lf 8264916047727113371672) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 1130494775330652172) (lf 16175079633) (lf 16175079633)) (node (lf 16443662517) (lf 1153030366324899862) (lf 16443662517) (lf 16443662517))) (node (node (lf 1237015) (lf 810737553727979550) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 8855247889082935050268) (lf 135802102669479) (lf 135802102669479)) (node (lf 778267) (lf 16846028880) (lf 778267) (lf 778267)) (node (lf 141303352131776) (lf 135254426697816) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 221203) (lf 864791194952532022) (lf 221203) (lf 221203)) (node (lf 499741) (lf 100067235512366) (lf 499741) (lf 499741)) (node (lf 7047258181) (lf 1130522266879852612) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 1153051260267364422) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543626759) (lf 3211631) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 864790088797028368) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 8265105214304626065460) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192058031) (lf 1153049057083326472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 25840603750411) (lf 774708756306296856) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308953267) (lf 7896026202248525037592) (lf 16308953267) (lf 16308953267)) (node (lf 16443285653) (lf 1130512367651176462) (lf 16443285653) (lf 16443285653)) (node (lf 16577650871) (lf 114360350015526) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171548823) (lf 12080930868) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405154423445291032) (lf 98966650126366) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6376054815) (lf 1130494776941264932) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 1153029267752779812) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 117653516124227) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 117660629778496) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 1130531063778312272) (lf 16443547813) (lf 16443547813)) (lf 3522875)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 1400995) (lf 864774695634010128) (lf 1400995) (lf 1400995)) (node (lf 106115557171377) (lf 8855247897879028072492) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911015) (lf 1130537662727225452) (lf 16040911015) (lf 16040911015))) (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709974640019669132) (lf 7895909108658213191704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906414733) (lf 137999715434523) (lf 15906414733) (lf 15906414733)) (node (lf 141303419347177) (lf 108861181181966) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3422724115) (lf 10940022812) (lf 3422724115) (lf 3422724115)) (node (lf 101716973625493) (lf 94568469331996) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 1130538756333289492) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248755897) (lf 129754720993336) (lf 17248755897) (lf 17248755897))) (node (node (lf 48929945346069) (lf 963864884029186092) (lf 48929945346069) (lf 48929945346069)) (node (lf 417835) (lf 8264925058224903012382) (lf 417835) (lf 417835)) (node (lf 140752589668568) (lf 1130531060959739942) (lf 140752589668568) (lf 140752589668568)) (node (lf 3424537) (lf 140751448440912) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 810734797835190288) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 810743595270570030) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 101164197019656) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033287691) (lf 107212584452112) (lf 5033287691) (lf 5033287691)) (node (lf 131404458762415) (lf 100065759117336) (lf 131404458762415) (lf 131404458762415)) (node (lf 122059750949006) (lf 1130512367248523272) (lf 122059750949006) (lf 122059750949006)) (node (lf 7852679219) (lf 11812388886) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147925139) (lf 1008913529384468508) (lf 12147925139) (lf 12147925139)) (node (lf 30239992635415) (lf 8855211860285916020764) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287234073) (lf 16845684774) (lf 53332287234073) (lf 53332287234073)) (node (lf 1711431637323710524) (lf 17181491270) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 101715094446217) (lf 1008913530592428078) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056347) (lf 963857187447832606) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 17181925552) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 8560181070686570725444) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 7181017131) (lf 810742494416699408) (lf 7181017131) (lf 7181017131)) (node (lf 12027736550504384708614) (lf 8265105211006091182126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057823917) (lf 7674728314962298044424) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10537246859) (lf 117653516083216) (lf 10537246859) (lf 10537246859)) (node (lf 131953275027628) (lf 7084333434206809341976) (lf 131953275027628) (lf 131953275027628)) (node (lf 1761491) (lf 972862741059141644) (lf 1761491) (lf 1761491)) (node (lf 16443547829) (lf 11812503588) (lf 16443547829) (lf 16443547829))) (node (node (lf 47830836387863) (lf 86866250981406) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 8264961085922410414108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 15570108443) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 17181769832) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 1008906378532012067) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 123156980039726) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 1130537660042870852) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 1153055659521900632) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 97318390292645) (lf 100060390408208) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874309) (lf 8265006136212335362102) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080995317913796782) (lf 78074720927756) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10671480971) (lf 810731499300347928) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 7896071238244798824472) (lf 31339638579237) (lf 31339638579237)) (node (lf 134154513055892) (lf 1130537656418992142) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577896665) (lf 17181229094) (lf 16577896665) (lf 16577896665))) (node (node (lf 100615985488019) (lf 1335368) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 117658348077086) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321375) (lf 891802896575283236) (lf 15101321375) (lf 15101321375)) (node (lf 3326217) (lf 828759099599945766) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399822) (lf 131954482479176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 15033172040) (lf 12953575599) (lf 12953575599)) (node (lf 7986815079) (lf 1130538760359821392) (lf 7986815079) (lf 7986815079)) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 10773348927599370608674) (lf 711654505045000208) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 9445602264933595545776) (lf 8855256905078282829868) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266164902) (lf 1130538762373087342) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740205143286557491204) (lf 3441021) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026049810471) (lf 6346391613663047041048) (lf 61026049810471) (lf 61026049810471)) (node (lf 15839395980) (lf 138005219033115) (lf 15839395980) (lf 15839395980)) (node (lf 141303419347121) (lf 140749300678670) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14161207443) (lf 783712101566103580) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 105563585773596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068439) (lf 1130493676490096662) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153056760913395896) (lf 17181376568) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 31337759285257) (lf 1080958479508570156) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 810734799177547806) (lf 1548459) (lf 1548459)) (node (lf 827459) (lf 1130538757541249062) (lf 827459) (lf 827459)) (node (lf 3473693) (lf 1071986465498316908) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 963857187447488528) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940559313576148996) (lf 7084369475098456277038) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1126030764565946538) (lf 118756383326216) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 1155085) (lf 86865915133968) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 123155503644696) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 1130533257969762312) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 127553416003606) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190661) (lf 10940039198) (lf 99516071190661) (lf 99516071190661)) (node (lf 93694038668630720082395158) (lf 783712101901647900) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272279) (lf 16845832248) (lf 15101272279) (lf 15101272279)) (node (lf 210014640652350) (lf 130855843250256) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 828746454143238280) (lf 819754099167117364) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 8855401012569777553438) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 1130522266074546232) (lf 1925315) (lf 1925315)) (node (lf 3260711) (lf 8560262135479863541828) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 1080958476085461008) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 8264961099116549947444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211051) (lf 7674737322161552801800) (lf 7584211051) (lf 7584211051))) (node (node (lf 11610988677) (lf 123158389325840) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 8855220865286147522584) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 140754333827084) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 118758262374436) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830836371463) (lf 1008893184392323102) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653869361651826838) (lf 8855301932278463594524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794717) (lf 16846274670) (lf 794717) (lf 794717)) (node (lf 3293443) (lf 135255903092846) (lf 3293443) (lf 3293443))) (node (node (lf 10478164998020038606868) (lf 105557948653632) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 117659824472116) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 1130522267014070342) (lf 15906709733) (lf 15906709733)) (lf 3211577))) (node (node (node (lf 11208302727) (lf 3195253) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511141) (lf 1008911876090232848) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 8265105215404137693238) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856913489) (lf 101164465455116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745222791) (lf 864774695835664408) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 1080947480969412632) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587159) (lf 1130493676355878932) (lf 48934106587159) (lf 48934106587159)) (node (lf 17249001657) (lf 13960085584) (lf 17249001657) (lf 17249001657))) (node (node (lf 118208171532423) (lf 15033172003) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639129) (lf 6641602572536254922782) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 1130534359360454692) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 1153030367398641702) (lf 3326221) (lf 3326221))) (node (node (lf 855771350710796430) (lf 1080981565829988419) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 131956428636256) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 1130533263338471512) (lf 7449927751) (lf 7449927751)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 810733698323546128) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620096901296) (lf 8855301941074556616748) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13282160193960349040712) (lf 5534662808028219293704) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 83572078723204) (lf 3359103) (lf 83572078723204) (lf 83572078723204)) (node (lf 11142328850567594852390) (lf 7084261376612771282968) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027382927) (lf 1130485978969063432) (lf 14027382927) (lf 14027382927)) (node (lf 132506789224625) (lf 118757188632596) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 29139004497941) (lf 864776894858919964) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 131951865233436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 1130511268676403222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 127556503011396) (lf 2056435) (lf 2056435))) (node (node (lf 10330428896601853558792) (lf 864786796906020910) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564843) (lf 7084369466302363254814) (lf 1564843) (lf 1564843)) (node (lf 876611) (lf 138002669371472) (lf 876611) (lf 876611)) (node (lf 3408159) (lf 7969885253729721565240) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 12080021520) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369543813) (lf 8855256906177794457646) (lf 15369543813) (lf 15369543813)) (node (lf 7584194661) (lf 134149546344456) (lf 7584194661) (lf 7584194661))) (node (node (lf 15944059559941) (lf 94568939094032) (lf 15944059559941) (lf 15944059559941)) (node (lf 8781505959783715651726) (lf 6715389545532692463640) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192721) (lf 140754333794312) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852564533) (lf 828759098526203926) (lf 7852564533) (lf 7852564533))) (node (node (lf 10537312389) (lf 878296495940796446) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 6715425576528734748700) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272217) (lf 13288128539) (lf 15101272217) (lf 15101272217)) (node (lf 17248952545) (lf 127557845188696) (lf 17248952545) (lf 17248952545))) (node (node (lf 972878684850667656) (lf 98960878886964) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074909) (lf 11543314476) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 1130537659237564472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326251) (lf 7969930297422576746566) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1006706695) (lf 3260781) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 95662343831568) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 8265006135112823734324) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143666995246) (lf 7969930263337716285448) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 17043571204107) (lf 10939990040) (lf 17043571204107) (lf 17043571204107)) (node (lf 12282405043) (lf 8264952076524132401176) (lf 12282405043) (lf 12282405043)) (node (lf 14564352149) (lf 1130493675953225742) (lf 14564352149) (lf 14564352149)) (node (lf 16577880279) (lf 17181212708) (lf 16577880279) (lf 16577880279))) (node (node (lf 100615582834835) (lf 1080971123556745246) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 8855401011470265925660) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 16846340214) (lf 6510338135) (lf 6510338135)) (node (lf 3375365) (lf 6789149506826970382372) (lf 3375365) (lf 3375365))) (node (node (lf 86321998758028) (lf 1008911876090257472) (lf 86321998758028) (lf 86321998758028)) (node (lf 532543) (lf 117659958689846) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 1130537660177088582) (lf 16443613413) (lf 16443613413)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3342709) (lf 13355835527) (lf 13355835527)) (node (lf 130304812916909) (lf 5829873772398985314328) (lf 130304812916909) (lf 130304812916909)) (node (lf 57730333745161) (lf 1008911876090298432) (lf 57730333745161) (lf 57730333745161)) (node (lf 141303419363565) (lf 135249326424076) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 44531361898509) (lf 107212584845336) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 6420178592157042720796) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 1130511268542185492) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248985321) (lf 15973351534) (lf 17248985321) (lf 17248985321))) (node (node (lf 7895918115861830975622) (lf 16107462768) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 7895981169550786134046) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401457348688) (lf 140754334023716) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522833) (lf 140749837828152) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140077751713934) (lf 1080987068958376032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 783720897994670124) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 140754334449752) (lf 6912794663) (lf 6912794663)) (lf 3293509))))) (node (node (node (node (node (lf 286727) (lf 3293511) (lf 286727) (lf 286727)) (node (lf 417827) (lf 783709901133381648) (lf 417827) (lf 417827)) (node (lf 106115691389105) (lf 810742495758942252) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257831) (lf 140754334580840) (lf 15638257831) (lf 15638257831))) (node (node (lf 1122313) (lf 3342711) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 6715317487938654404632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906513093) (lf 1080987063388209224) (lf 15906513093) (lf 15906513093)) (node (lf 141303419363537) (lf 91268994875406) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1225023080250851336) (lf 1080971123154092056) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101716973740197) (lf 7895918118056491204636) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215052822) (lf 1130533258775068692) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443449529) (lf 114361557975096) (lf 16443449529) (lf 16443449529))) (node (node (lf 1253401) (lf 878307491996762156) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 7084333437505344225310) (lf 516147) (lf 516147)) (node (lf 141302345490641) (lf 1130512369261789222) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211543) (lf 972886382975057990) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 1026919682161262724) (lf 10603446288) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 8855446056262632734764) (lf 1614019) (lf 1614019)) (node (lf 16175145189) (lf 90169080578056) (lf 16175145189) (lf 16175145189))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 94568200896536) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040648847) (lf 138000521560072) (lf 16040648847) (lf 16040648847)) (node (lf 9445818464106941382832) (lf 1153022669609173012) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10268876947) (lf 963856087935901724) (lf 10268876947) (lf 10268876947)) (node (lf 31339772698647) (lf 774704902646890524) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 1130537656955863062) (lf 53332287348809) (lf 53332287348809)) (node (lf 208914994790460) (lf 127556637229126) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 119307280507029) (lf 963865983540813870) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056371) (lf 7896071241543333707806) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 138005085290612) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 1153055657374416952) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 15033171984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664485213765386246) (lf 963865983540854830) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132507057873069) (lf 140749300629512) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887652997286160605194) (lf 105557613084688) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 132504104607919) (lf 8855211858086892765208) (lf 132504104607919) (lf 132504104607919)) (node (lf 16175079633) (lf 1130504670935449612) (lf 16175079633) (lf 16175079633)) (node (lf 2007269) (lf 1153035863883120662) (lf 2007269) (lf 2007269))) (node (node (lf 17044108140563) (lf 819744752982736926) (lf 17044108140563) (lf 17044108140563)) (node (lf 100617327796375) (lf 7084369465202851627036) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955020955674) (lf 14496235547) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3162371) (lf 17181638744) (lf 3162371) (lf 3162371))) (node (node (lf 221195) (lf 864791188510081078) (lf 221195) (lf 221195)) (node (lf 12953559221) (lf 105564793733166) (lf 12953559221) (lf 12953559221)) (node (lf 7047258149) (lf 1130531062973005892) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 1153055658313941062) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617368583) (lf 3244399) (lf 2617368583) (lf 2617368583)) (node (lf 11068316684945203691532) (lf 98960878764048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166964745) (lf 8855401024664405458996) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194287) (lf 1153051256106614792) (lf 16175194287) (lf 16175194287))) (node (node (lf 25840603750407) (lf 783709901133471768) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308920467) (lf 8264961083723387158552) (lf 16308920467) (lf 16308920467)) (node (lf 134154915823812) (lf 1130522263255973902) (lf 134154915823812) (lf 134154915823812)) (node (lf 1112522164304265398) (lf 118758396592166) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615582834823) (lf 12215148598) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405158271937331224) (lf 100066161770526) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778271) (lf 138000521789476) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 1153030367264423972) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850382935736334) (lf 117660831105096) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516143) (lf 123158187999296) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 1130533262801600592) (lf 15369543845) (lf 15369543845)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 83567715745808) (lf 1466531) (lf 1466531)) (node (lf 141300197728433) (lf 7084369473998944649260) (lf 141300197728433) (lf 141300197728433)) (node (lf 16577781959) (lf 140754334613612) (lf 16577781959) (lf 16577781959))) (node (node (lf 9739988966106397196292) (lf 3375485) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709976289488437388) (lf 8264843990133075312664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15839396036) (lf 16845766683) (lf 15839396036) (lf 15839396036)) (node (lf 132507057856721) (lf 114358739402766) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 774704900767768604) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 95667980976156) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 140754333892628) (lf 119311441649815) (lf 119311441649815)) (node (lf 15638143161) (lf 130854232637496) (lf 15638143161) (lf 15638143161))) (node (node (lf 31337759301641) (lf 1008900885470511148) (lf 31337759301641) (lf 31337759301641)) (node (lf 11584834534455200006170) (lf 8855220868584682405918) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 140752589668560) (lf 1130533259983028262) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375389) (lf 1044953872617767000) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 819741997224149008) (lf 56628540203047) (lf 56628540203047)) (node (lf 1459221259681833026) (lf 7896017207143898185774) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7315742763) (lf 107761266884616) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 85764256006160) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 105563317338136) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855843971214) (lf 1130517864806744072) (lf 130855843971214) (lf 130855843971214)) (node (lf 7986896947) (lf 108861718052886) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321931657349) (lf 1080949679992365084) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258023) (lf 6641611578635998052380) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549287205854838808) (lf 1441819) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 7986864223) (lf 118761215164496) (lf 7986864223) (lf 7986864223))) (node (node (lf 119307280490633) (lf 1080959575597105187) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224227824150015983770) (lf 1008893184392626206) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 1130511270958104632) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 1153030369411907652) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 7181033515) (lf 819749693805658128) (lf 7181033515) (lf 7181033515)) (node (lf 15503909063) (lf 8855401021365870575662) (lf 15503909063) (lf 15503909063)) (node (lf 16175177901) (lf 7969876220142187741192) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988683) (lf 117660831105040) (lf 11610988683) (lf 11610988683)) (node (lf 1080969475564880044) (lf 783709902878392344) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1990867) (lf 1130522263121756172) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 101166076067876) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 107212987498526) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 864776895194464284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 16846225512) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 134156257230956) (lf 3227907) (lf 3227907))) (node (node (lf 1269899) (lf 1008906383028650038) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 100067638165556) (lf 12685058205) (lf 12685058205)) (node (lf 7852564549) (lf 1130538759554515012) (lf 7852564549) (lf 7852564549)) (node (lf 3408183) (lf 1153055660864077932) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292621) (lf 1008906378532012048) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 8855301946572114755638) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 81373255860236) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 810737553325326360) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 8265006119719660945432) (lf 31339638579221) (lf 31339638579221)) (node (lf 134154915709076) (lf 1130538755930636302) (lf 134154915709076) (lf 134154915709076)) (node (lf 16577896633) (lf 12349472824) (lf 16577896633) (lf 16577896633))) (node (node (lf 118208171532435) (lf 589891) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 123155906297886) (lf 12416639157) (lf 12416639157)) (node (lf 1827031) (lf 1130512369127571492) (lf 1827031) (lf 1827031)) (node (lf 3178765) (lf 1107982276497424422) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572064459407374) (lf 1008923970718318659) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 16107044936) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 140751447654427) (lf 7047274567) (lf 7047274567)) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 10469212176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151800) (lf 864785691287486508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 140754334629998) (lf 1908841) (lf 1908841))) (node (node (lf 9740205143287027277830) (lf 3473789) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 61026049810447) (lf 6420178589958019465240) (lf 61026049810447) (lf 61026049810447)) (node (lf 15839297676) (lf 1130480481410842632) (lf 15839297676) (lf 15839297676)) (node (lf 132507057660081) (lf 1153052356020912142) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 878297595318222876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 10469572636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1130494776001740822) (lf 135804116066455) (lf 135804116066455)) (node (lf 1108019664322756792) (lf 108864805060676) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 48929945329673) (lf 810743593928343587) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548443) (lf 7896017198347805163550) (lf 1548443) (lf 1548443)) (node (lf 827427) (lf 140754334040102) (lf 827427) (lf 827427)) (node (lf 3490077) (lf 140753461706862) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 1008893184392282128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1459221259480481796) (lf 819750794525327406) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 127552476479496) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559947) (lf 107212987154448) (lf 15944059559947) (lf 15944059559947)) (node (lf 7010555477762724118670) (lf 131951596797976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192777) (lf 1130534357481406472) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056519836713138) (lf 135249997512726) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268876933) (lf 10603749406) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855654) (lf 7895990175650529263644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 13153894427) (lf 14564384921) (lf 14564384921)) (node (lf 210014640521278) (lf 134154378182736) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 972861642219094152) (lf 819754092724666420) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575901) (lf 8855446048566051340318) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 1130531062167699512) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 1153040265016705092) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 810743593928343568) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 8855256909476329340980) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584210991) (lf 7969885227341442498568) (lf 7584210991) (lf 7584210991))) (node (node (lf 11611119757) (lf 131954482479120) (lf 11611119757) (lf 11611119757)) (node (lf 3691421747) (lf 6715425574329711493144) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 1130485979371716622) (lf 16309182611) (lf 16309182611)) (node (lf 7986798647) (lf 127554355527716) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 1008893184392585246) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 963856087936204828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 16846323828) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 17181818990) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020038606860) (lf 963875879145439267) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 123157382692916) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 1130531063107223622) (lf 16443580645) (lf 16443580645)) (lf 3277113))) (node (node (node (lf 13355786375) (lf 3228021) (lf 13355786375) (lf 13355786375)) (node (lf 97318390243469) (lf 1080969471201902608) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333810761) (lf 8855401025763917086774) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722695761) (lf 108861046964236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745353871) (lf 878307490654584856) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412501) (lf 8265105198911463276568) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 1130494775867523092) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577798361) (lf 14496956504) (lf 16577798361) (lf 16577798361))) (node (node (lf 118209782210711) (lf 15033720928) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703129) (lf 6715389548831227346974) (lf 106115288703129) (lf 106115288703129)) (node (lf 12986944728738600517712) (lf 1130537657895387172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 1153035864956862502) (lf 3162383) (lf 3162383))) (node (node (lf 999886538786652302) (lf 1080981571400237142) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864796144030826654) (lf 6641611587432091074604) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449927719) (lf 1130534362850115672) (lf 7449927719) (lf 7449927719)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 819740897712504848) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 963864884029227052) (lf 565315) (lf 565315)) (node (lf 1621353597059760200) (lf 78074452492296) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9195012228) (lf 3383707) (lf 9195012228) (lf 9195012228)) (node (lf 11142328850567594852366) (lf 711652308840333336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040845521) (lf 10402988040) (lf 16040845521) (lf 16040845521)) (node (lf 141303419117745) (lf 127553281785876) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 29139004465157) (lf 878307490923020316) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 6420241642551826022428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 1130512368188047382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 135253084520516) (lf 2056427) (lf 2056427))) (node (node (lf 10330573011789929414664) (lf 878307492130979886) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564827) (lf 819741998432305182) (lf 1564827) (lf 1564827)) (node (lf 942147) (lf 138003206242392) (lf 942147) (lf 942147)) (node (lf 3440927) (lf 1153030368606601272) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 819750800901554310) (lf 12214255632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 864786790799114286) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 135249057988616) (lf 7584194605) (lf 7584194605))) (node (node (lf 24740152582149) (lf 107213926793232) (lf 24740152582149) (lf 24740152582149)) (node (lf 8781505959783715618958) (lf 7084324427007554584600) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513271052884049936) (lf 1130484879725854732) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1675403390463279156) (lf 1107982275423682582) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 12147990677) (lf 783713199668355102) (lf 12147990677) (lf 12147990677)) (node (lf 105015777091751) (lf 7084360458003596869660) (lf 105015777091751) (lf 105015777091751)) (node (lf 778333) (lf 13288824902) (lf 778333) (lf 778333)) (node (lf 17248952513) (lf 129756868477016) (lf 17248952513) (lf 17248952513))) (node (node (lf 972878684850651272) (lf 1008905279020490804) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499765) (lf 117659287601196) (lf 499765) (lf 499765)) (node (lf 1876069) (lf 1130538758749208632) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 1153035867104346182) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964965) (lf 1008901980485435408) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852103) (lf 8855301945472603127860) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194347) (lf 1153035862943596552) (lf 16175194347) (lf 16175194347))) (node (node (lf 17043571204103) (lf 10201096216) (lf 17043571204103) (lf 17043571204103)) (node (lf 12148170899) (lf 8855247886883911794712) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 1130494775464869902) (lf 14161584277) (lf 14161584277)) (node (lf 16577880247) (lf 11812519974) (lf 16577880247) (lf 16577880247))) (node (node (lf 118207768879251) (lf 11544059948) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 8855446047466539712540) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 2097179) (lf 794719) (lf 794719)) (node (lf 3449251) (lf 140749300858916) (lf 3449251) (lf 3449251))) (node (node (lf 103364630364308) (lf 1080969471201902627) (lf 103364630364308) (lf 103364630364308)) (node (lf 4228309039) (lf 123157516910646) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 1130538759688732742) (lf 15906676933) (lf 15906676933)) (lf 3440955))) (node (node (node (lf 11208417415) (lf 3162487) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577741) (lf 85772107743256) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135754527527676485877828) (lf 1080969471201968192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507192107185) (lf 17181016076) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44531361898505) (lf 963859940656201752) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864341) (lf 6641539521041959993372) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 1130512368053829652) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985305) (lf 16376004724) (lf 17248985305) (lf 17248985305))) (node (node (lf 7896026205551489900690) (lf 16107724912) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864792845495992472) (lf 8264916051025648255006) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585320401457315920) (lf 96768163627035) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178773) (lf 891820490170613828) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 702645106632753168) (lf 1335331) (lf 1335331)) (node (lf 1441187619047702584) (lf 7895990184446622285868) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108203214782563847118569510) (lf 1130533264412213352) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p32552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x446213dc27b04de0eba88fd0431005447641687b6a23716cc33651198b82187a88bc61f222b429c425511384f6076c8734521883e173c21a451f8a3e152429051118a6641ea358c6b10bc616f2887c333220921563f388550c3544360c884f915e5442e2fc84ff089544268758063220f214c850c0950ed720b43b54355835642821a9c35307360d5284cc2012131441610190faa207060400a809c8ef3220c3bc51018a1e115287fc01102f943f610182352176025287dc5f100d608da87cc2030216062c193823702b21e263da831f90d61e2218dc31f07260c6a820c083208143de0b285710a3943d609984ea8b1f13142b5858e83070ee41e18c0482ff060c00e817ea1e7388471e83011c4d43c61048051044143be1ed8561211943b60878142912f225c3e1c8710f8543ae2f7861e8453179c11450e989be154a873c0af01b14396076802ca1c70fc41a650e1821e05f27facff5053d437e3f38854a1bb177c81a47498e92212a10bc2010076099410b50db827e0c6286cc0af01f1435e2b78552a03b072c80e8552825704ac20242478c22091a20ec3ed083907e62b981f8a1ab22a43f2c38f0fe61f92869c33911461f4644487d083f70fd40fd41e183920782868c3ed0cd9433e2b6858aa19b133c35b50cb909a21d64468874a193083412a802ca163018c85850c7865208da862c3ed082520063b387498e92200422450c3803e16f2860c5fd0893108422442ad855a19b285fc42100de112a43cc86b10f142f6105860d0b7942ee7fe8766a173183403a8242a16f024c3d4c7a9216b22343b450b39ffa212a858c4210892024c857c80111161d9a856c253056d342e6de82fb1a151ace2de871d0d66154a10dc2012076086a855c3b90e4d1c962aa87248867107c21950a988421112853c88b100142961948bdaa147080410b50a180e6027284fca111416055c500509d883e1714236843284e309c41d7509b8ad6162a84cc2fb0b8e00fc10c50978b8a11c430f5095840601ac193823521270d943d8c7b111161f4a848c253016203e2847c1650ae207f2800c3f320014236842857aa117070c1f0814b03d541c61ec9070a1130ee42aa855d210f15f4842c401210720dc41c87eea0d3072c0fc441d84a60b0c15e441b8412012c2f2830f044d029620e83910835028e052801101451d3603980a28e97003c3a6874a9de715f4771c7391d1b3f94417478d858640b2289c8890f190d262ed8628847f017c030806300ba022408090690a263c8c7468eaf1de63b8c02d82a720f23c9c105823f06860d241a38f0521061a7c79650839a8234fc003800105a20b341fc825d07920d9c1d787d504da1d3476887a92103171c10b507f8416090a289c10100be01742898eb1093a3a1283ec20b20f9144e080806100ba016c2898ef51d1e3b941538e878416184c121451380c20174743842900b6184c24e8cdb19b2115424c85130aa541f61a18244a0f7133428e50798416181c12150778d961c5a83ac4290c0a1152839c2dd069d41c61dc840090471ebc3ea47538ea6208c297506f84ba0b3a836c10f03011f5e43587d6a0d341a4190806100c6017402d8e8d1de63b8c153906b841608fa834c10100c201748348ee51d0f1274743506980b60c841059040a0cf109c1048059005921ee832861e90c7222c43147578eae21ea832c7af1099418e34e82d08f5f22343d4475b8eb61eba3c1c75b0f0502ce0e780b2a0c30a9415183aea0a321ac41147a5898212423b2c7a50afa1d9441d479ba0a21e6a82fc65305794176417857ca0b7184412250598416091a089c11302f5415e087817aa0ab03dc15e505387a2077a828c89f105d413e09e812b0059413609381370059412e40f857ca0933bd4744849d1de507ee2b981cb01ee07ea823c20b0c26091a3b8c8830ee140f60e4903ca08b04843fd878190d61e0242dc88310b5410e44687f6a083184c122481b913e206a81fc79110611f0644987c0903f2244418481d9072207a3afc75f103940f61e581e0a0771ff441687aca0730f2481148218a5e1fdc4468820a06f1fdc446884c9fc316847f08856a06b18cc328486d90da19e244ac7cb11122252819c253057140c63b18898913b02d431b902290db227444f886c90df050421d84ee8ec31d84437501587824052817cfe5111d40b61e48412a0570ddc7f1502986ae0e8c160502781a60782812c20d041e0eba811c253051540863f5879191261e4280fd00d07f9407608a81f8a03710ac2a9501982321ae427550178c7e09aa80ac5590c7e1caa809c2dd2023094c1e683aea01f07042ac81d4a01b22443f5500b879e40260988404a00f0b4414550058ab21ca2801c139037d40060e5816303f13ffe3d38ffd91161ec27fdc0e31d113fe64548ff787fa1fc63b287f0907b1d2441e85a09feb1ce47f9c8a50f8f21c43e347c5913e1f127f8c10f00593fbe0e581fa9fdb13342754891912622427f5c7e91fd3227c3cd4fe7914e1e8e41c87a29fcb227c44e4fe3878e104a7f0c88b10793f7e2008fdd913a227c3f44fdb8392035c1e881e09fb30f647ebc3b70382100406087ef03ae1d8e3b1879683bf072409981de880b07240ef4403880a0e042014fd58382155c1db81d48b03070c2b083db03d515fe2c0853f0afd3f4e1af83d708053f4631a83a90aa5) (ReplayFast.packedGroup 6 0x45a8dac5c30c3d427601e909ca36700f421946238c4603a28d8c077014146be1e58404a35b0fbc0fa51ab87e607d28d4c2df022d469e03b91a5808e027a85cc075013d1de617181168c471de43a74621855242e22c8c6230b2218828d1c84b0c3146862ef8494a33f01dc83a5193809a027a8c2c82d095d35b66b68d6f0aa540a61f89028a2c3139438b515d8ae607da8abd0372297171430e512f8c161152881d103218144762a484aca21b0fc41a750cba1961afa885c8a12213224480a456d8ada3fba881c8090f7208d287ec2a92103183483f50178e7e02927e8c781001d227e0be818111270fcc446c5731fdd222e3098454911306348a5488580f2440a441c06121f921c6234910890d717c48c248498bea44ba423c06122b92116233910c908701bc88e48418e3e3f4241cc3c3202d20de023809a905b18048b145fb865217ea415c06122c1165e03585968d63109c35848298842442a413c06f22ad2096100908083ab07040ea41e78386079a0f6c1c303d908561008214842708041094219840208620ebc1c103ad07660e081d883a707040e9442f883e10ba218c41f086110de20f843683df070c0f741eb838607aa0f4c1c303d108e610182388463080c118444b8842112a11ac203046908ce1018232889b108422647f388e2464a3ccc7f30f311df63f9877c901b20e440647e7907220da3a8c7e70ea11d663f387588eeb1f9c3ba476d8fce1db23e4c82d0f911d564168754900f20b44034773905a1dca405c87110151dee438877a8bff22242ff47cb91121f2a3f1c8930fc51d76449875c901f227c40747cd913e1f32265c86b09950b6e43582da903321ac44247e191061f8240bc883102d1f7e44687de8fbb222c3ee474791161d1a2ffc8490bfd168642385a0902b21142d0481390861682408c8410b41151e4158546901f20942a3480d9052151a3f1c8270a8d132e40c84ca890b205424247e1902212123efc80f09091f7640684848f93204c242438f8fc60e3a3dec7df071d1eee3f0838e8ebb1f741c742db8f920b6a128c7bb04a11d463de8250808b1d74022400f8ea2003a3a7c74f001d1d1e3a3800e8eab1d5400747598eb2003a89fc069227d44ce0379132a257119c8954229841208a285cc20b2171433638e90cc842f173410b50c180de4302847c1cb211d1e361f6878ca0fb01fc83e43498c0e0d2208bc1cd022d1ade38e86b68483082c12041dd839207720f1c1c903c5089e10482268447082411142258412089231ac71f0c691156214845485d3083c1744221841208820fbc1cb03ed07f60e581fc83eb072c0fa5005878a401282dc07f20b545a63079168a26301fc898507980f641e2823c083208d46761d1839d069d090e01685af048511162f78421222e11128cdc15b0059425e2389096a333185c38b5197835202823a6c1a90e9908de2f88203230608da147c07504160a9c121428985120e5414751958cce1a8a87dc6710c311e26035820322da1e2487d5193808210d28c8c143004603628c7c2d120220b4a809c3f120251e5e3cb838f10721f8a1a2c07506891ee63f387b8a31b06bc0249186867b0cf41d740b181f20b2c86c82d101621a5414650b3a16618728c5c04d06a91d262f78748a12f010484b9189a06e10d28c3c0750141461604b9183a166187a82dc20b0696416a8c0d1150c391d2e3a58802a2ff15cc255424584160914121833d20c10d161058344886b107c2e28434a2df018430f916f22e945f681083faa2e310848b8517b840608da8a4c2030be24522897c203227e0a6489748018bde20028bcc0fb0125091e03f820b0696091a8bbc5ef089141061059040a2eb00cc0cb8094a2e703bc016517189f2112a820c34320810d163088344a1bf1db486f861ca2df437c3b6516d821606340ac51018102440226ec4dd0aa545ae2528552a2d310a4040851708a9459e315883f8cba1684432888d107d43e603590f88bf701842fd5165910a21ac4344ef387ba221e2af8ef291031b9489e478b864244f2005c5f30c561b6c4408887111a1f9c41f878b0b42002c0ac51638d0a18a28b0c19505fe457242cc88d10b1457e2e786bea2bb0ca484980968eef222c3bb48679106219a053c0a701d11f6e44f87db071d456e1e6831ca2b3111c048511d89f24472223c76d0fce20242108446a23b10842fe911d22af0c9c8995155835e453289ec20b208117ee2fd80970d561b6c89e87b8a2a71b941a95151834602828a7c3c90509453602480a0a2731b9428f511da23a112a3fbc7f7111a01bc89c514b8082042c21a81590fea1e1644587848b2f165c2c89149864e08da8a3c2910cb944b6031912d0129025e1018096a28b18ac32141f983f243628a1c10b02b144063028429220141e61539078a28316c4016511da23a201a89fc5f5089144ae031912aa27b1f9c443513b911a20fc2d047fd841609123abc7570ff921fe36d8873111621fa89cc8032181431e89680908133080c03080978bf6431a000c097000202621a2c345048941b60d2906ca26f1e443ce50b5a16a1fda89ac0370a4144ce10185fd046d44c6303907ca25f201c88e8234a25b1db43f38809218144ae21085f909ee112a894c2a920f1449e0d980a2a24b214c30f485590aa1ee2891c32705fe44168499104a24317c419391052166)) (q (ReplayFast.packedGroup 6 0x11b484e534d861a13aa9a5c66705794d262b381eca68f170430e53458ab20f143954e8781063a1a9a1c7eb07f5437e23d85c721bd3f467e88120a6831f6c417533f8baa18a299ec46710854cee0c884f924d54ce62d385a900594cde21484aca66b10a42555333809206e2998c3a9073e073c0e580f9094e0ae2218d04308614cbe1b78318a65b13c4993532b8cfa1942994c05721d94c9e031844aa64b17b430f532380c64c860cd8094a63f0ca45e7531d8ce2186a98cd319042d4c6e10d8432a6331eb43b5925aa5df1584977514389e20c8402f818922854c5e28683508487082c1215313839a073c989531589461252989c2250412169c016531187b60ffa987c7af261b213430d52098c26020c904530b8c8a192c2de43fd8aaa0ff2984c557112948460a0921082eb05bc0ba802ca60f157c0e085570fc54c1612c82bca607109c247530187e615c40bb9068a5ff0fcc0b181f4a5fb15c40b281f6a5f715c40b29068a5f3155c97352f78aae4b9c81f857aa5eb155c973903f0af94bce3cd857e8efb1df441d52f181a6078a977c1ed25db1e6c2bd52eb9fca3fa41f492c703da194c06d84b2a5d3130c25852e7878203040eb42bf8cae3e5215dc2bf073a0aea972c13303b94b8e367834ea5c304cc27452dfa33a0ae296ec8a30e6d4b6e7ee8736a5b31f1414d52d78bca089296ac61104814b4e26a8116a5a3114425652bd86fa4af20f7c56707d21b640f752cf878e0ddc20b52cd80f641aa965d13d095d4b268b4888b069d4b1e1f485670e714b162f08224a53f046494f511b8b5a446a961c34300fe415a0f7c1570e763f9c0f7505f81b6417a960c379082d088e2f08222a57f0f2c94652bd8796105a95dc3ed058e1062947c7551029191e32686470b791cf61ee87368b1f1cf42c751e187d6478240ec73f251d141640e8504a573195c39c52b785ba0c6295ac6cf028a0d4a1fec3fd2567403439552b1827213aa182c3bf060a1ca2262c56b098a162a957cfe50e714ab62688116a5570df420952a986fa105a953c5e1044d4a960988318a5471d8433d527d87920b0c93e52a1899a146a94fc6b906314a76164929b8e7e4a661be80a4a52f04e418c529580f600b2436c65710d94a4e2b5858ca52322643f38576a51f0de4052486d90da1ce23a1c7430b1d49fe36c82d724fd4a361f58373082d4a2e1f487371fce07b244ac11d03a90c1644a8304a5130e8c1435287899a139a942c39d050d4a0e09f8404a50340bc394527fa1aa1cea93ec3ed0831136e26d8552a4f7097c3ae52798db21cda93bc2d70fb549d629c858c903b207445352738d9e1cda7f1c3eb06d63f8a938c1450d9e0d42937c3eb06e2105a936c77b0f4149ae03084670bfa0254857844aa4d3068c8704821833201044108432a4cf176c0258224a4cb48ec17e8822a4c7010c91d903b0a413fc603c8ff0a4c317f411a525f8b8e00d43b487670f5e3ff4412821923ca49761dd824b24b1496e04a823f000149662f8806123ca45ec16b83df0f770a7c3e387baa10301ec84052578be2187a341c6830c5149563f48400a4a7176431452518f52086291fc055247d479e2e991e6a49f15c47f752098bce0164904524d80aa17941898226a49700cc924c19510e145e6018805d22f1491e287888aa48b0c3c11350df806217ac080867521be024a285c4990aa5142628585090aa547c68f88218a24b1dac8925243853247928c0c5eb2301490602c920aa47f176c91ec30d044d48ee17e923a8e5b226c396523b8ba2086291cc5d3086548de3028628a46b0b741a8482390460d928f8d1f1024148ce2fb8234a46346fc3b350bb86a60c9c5ed50618bee018407f8299012642ec11a430b80fe482a122c275048a168c1138225060e09b483083af067e41aa13ac27506160882831c26d075d0aae155840720c548be01880fb245b017489f90af01211dbe3a3876f0189447e88f8432a457010417d8218a453012c1aa522780d60c9c8bd51bd88b601b48de52258bca089a90dc04308b6486c10c51f7a3ee2132911c2dd07e20d42910c3cd2045487e0258075241548762ed8224a4371ebc90cc84d21d5485e26690d6a42b010c2e9843305f61ffc3ad8218a42746fc3d352118d9613ba907c073013d483617d909910460da2905c6070bb648263fe907f044e404c11252078bce089a902d0d50e69480e34e8628a403179c112480584ee08923a9d17109f21d4c402474b821602a401c874aa32f01cc8cb474b88421d2c8b851ffa132171c43d51fd8eb2202422651fb8ade12c28fcc56f0a3147de3d78218a3eb01dc04f51f38ae641a28f8c7810f5547be30e91ed909a47ae8218432a3d3171c30f51bb8be246ea8f3c043086547962f88234a2eb01848ba51e3808210c28abc64f0d4542061599080a13b455c84e50a987e60d42828d051215145c60369170a3c30dc420951df8f861eea8eec57b0fc620c28edc61120fd214636d881910a1476617290cca3af096c2de51d58a9212c28e9c4fb0db547464268618a39f21348e6d043085d40de81b8618a397213c40b84bea3930fbc20c51c785220b328e2c2eb06fd41468288804a3871e447ea514980d645223c4c33309f61e228e0c5750e8946062248675230146fe85390c0a37b17bc22485c5222d46ee2e2861ea373171411b51b7825a) (ReplayFast.packedGroup 6 0x4648078b1aa8df41c43f48fe5079a1b2c7bb8319073651bc5ef9471a4f22fc2a37d08f02ca14dc0dd946d80e2027aa35c63f049609a2a34cc27279e2d7aa32c3cd28ca519e09893d2a8cb50141dc84010fd622443c883cd28c61564a2793670e560924803c0b50c6e401aa31cb0901c62ce29e1c3d905424f0c8385461843e1b2418d545fa79e308aa2ecb7f279e2c22a21d4431825516e0ad92aca1cb03cc87254598c6e1c9aa2bc3fb28ab3fac0f55453837e483e90781b8a8a314cc26690f48a7f14fc2ac81ed161121862ac872a8ea318bc3a888610c85513e3f587e903824a7ca26c2d50fb50cde1c68295066d507e1f281eca2e703d48b952f18ab20f14a2381d486770a6c1c6833a81e303c4a0f4f77843a04d418d4ec79eee3b1c1938fa0827704ec978544b81c60f949f254499d164b347705447a0624012a22c7c30f29510e9e78b4ca8831aac3ab543f851a1a5414252d987b241c412592d90fd150f62ac8fd8a8770f6c9e79439a0421002a1bc163274d50d67f58400a8670f3c952813125af078c18a80d325ad436e1e790daa8633fac0f6542f87b20f6c5c6542d82ea41a2a15c0b526cd50a603f907ea84f3d5c7a686711ea550961d183950752475aa11caf702ae2a8aa10c3a3072a0c5aa0fc0eb00592b9e5738c75029a2e82a0ec2e10d6d1d5e3ab8520a8370c5c18c80550449264e4c789930b7927f6609835f158927ee4fd89fd0b79506616f802ca82f0a6c19681e6a7170f0c2ac938b279d50563f594138f224f3aa08c2b928160af29a7d34f0929475e81291d7075d503e1ed83d717415036028921ca80b0f64a02540b80f61ff2a04d0210805501e7398ef501fa3a22a02c3d71875500e0808e72a8030b841d753ff81c607b29fec15703cd4fee9e4831ca7f30ebc81282570b794fde0068120a0c743342de4307879a0c1c83153f59e76122c0f053f3859e3c0a9f8c2d31e054fbe05a8494a7db1afc43c8812a7d704fc0f153e987ae407a9f3c1190d7213ba9f2c56503d94f8e1e880d705154f861688f02a7bf0fcc1d753dd828a06e29edc2570c694f660288804a5070f3c94153d782ae15940f553d5879a04fc9e9c0d703c54f4609c84eea79f156497353cda02a156481892e6a79716f49e2823d069d4f261d1828ca78f404c16853c58dbe1b8c2de53c38f8a1fa29e0c65f0cc616f2854c2dd21514efe36e86e126154dee1e682c5043e094c143466584b618d2330c6610cca16f2436c3e710d947b622d91eca6eb00fc9bd503788fa40da8c0c46123014d1e2f8934687fb0ee41fe532180c24c82991c46726454c6601d9318a437174c90d51b988e246e2997c6cb265d4ae61f392b8a1f717ac87d5351a6a24dd29dec5c326494dbe2e8936e8893018c224528b8ace4a2a952c3cf254922561de8894a4b700c492d517588fa45d29ddc5d92405490e0309242a47300ec91c53af808210ca265c42509950b6e10382da84a308141284751840a1d423f0c4230fc11f7e21187de890b108c24247c988461f223eec4230fb9448e0c59122a75b159c9d7527987c649e29cbc56b27594e4e29d9396a6cf0f149c952c38c124d9a930c06f24c1494e3029252a4d311cc89a4521808214820d2c1a52585491e0399268a22702049234829809e444a036c06d1051409e0e49026a7730f2c0ef53a78ae64e9a9a8c42926a1480602c92009117020c445422980b208a29dac3e91fd23f949da53b787de4bea9dac567275e07ac36781450a39413e20281e1015e413a9d9c13d03c54cbe16e813f265d4ec63f89070a75f0fa439b529f878a15643c8889103aa4a7c80252798ac649e29d6c4c109614eae1da83faa753159c7f48fe503d60cac39b53a787ea03dc0fe53a58abe15ea8d0d1a109214e8e16f9294a74320bc2bd4ccf8aba155c2bd4ccd999e33342a951ab82ee46aa2a2cfe50e721cd42a2832f0fb549b60f6926d020d3f4605480391fa14e7e2b2814d03d54e762b0857d110e20bc3298fe9083a036c0f6539b8af64e667468736a72f1524958c6cb25614e560b183f306994a5615c82bd015e4a52944c3cd25120c5a9c9c55903ad4e46327828aa71f130424a538d83ae4e2e3cc889b0e554e0e9c184b0a713155c2be5387878a075a9c2c4c309294e0e86c807d09554e061eb824b07f60e3c9bfc323053547b62e290eb006e47b29bec0350b8e21c29bdc3010241479603091e4a06f171481b9134a6f3410c8f350fb8b8243ea9bbd217233d4dd60419373a42e41d29b8c073021e068c0c0536f860208628c0c06f230142ce8598234a6db0c9c11b536b9a72352422c8d3ea143174c850510380de440a850c043214121260378848a147010c2e990a2a66301f499850c38042430a850c4332076428a3d6d22b032a42843d651038bfa440a915c5d324554cfe347933ea6d31e9c3c28158a6cf18cc33e866ca097412c3955365903e1caa141c05105054d8e02c935aa2bf21e435f47578eae457a9afc69126bd4d8615384b2850717841418224a6bf181c99f535d80964d6a91bc6910baa48da99cc1cd039e4ce29adc279258949162f29244a3e3174418091f0a6b31c3c18c53578bb6480a9aac82d09653ffe7ff90a28893117422453538c161a149295351839a073c1058083005942de85b90a2a69f07240e780d900a6123a84ec5f70cea))) (q (q (ReplayFast.packedGroup 6 0x4f1c1bc8be6842752b410982c9179a2fd44d682c917ea0b749808bf1079a158c95c8fdb280a2282109c21304564b54966906b00fe27eca198bdf28923a141958e9293f7529c109c213295a0b245e68bf5135b1b8c5b748a585920a823ecc56507d249e40ab94728dc70f94a5242a1979a2fd45ef8b6f07be5292109d4ad0396084c1e682c9082e0f3416e946f069e518c37186df0dd227ec3368317041209b49e283af135a195c6aa421384260a843658f770fb251b40fa47d982c2027a150d4ad0592084c9db82a117e22f7c5fa8bcd0cae1b64283cf0f1e26446ca3d42a197be4f1c5e683df276e2fc45fa92cf030e0bac1b487d90cae1b6493c85630ed6228445188a50f2222443af87c70ec2402c58d81c1078a15649b392050e5603ec08080bd24b618f4150867b064e11f4438850684272f34a5683cd082e52bc1758ab517be0b245fa86571fb62c6c961825d1c5a3b84787808d011615cc7f784a709463c1478391bf02021e9c73a821304ee3b3a961c3c503822fd4a4892058cae38a471d83230652481471f8e1f0de24b0c2518e371c7219dc719430986120ebaa58c4bb020d48161ef832905264812a57d1f300e6026c10e80490d960c6aa55c16329564e52a3cc57320d251e47f754ada78e2f9aa55c3510c2241fc03d81f4a95314dc0de4fe784a60adc81980db0ca63f9c9a447fd80ea1ff2a53d06b259a01fc0fa54a58cae15147f3cfe7258d4f1e1fc93c6a947158c95c5055858a094c82a501187ea40429bdc64d26f541561fa9054a9431b940bb8350a93f0514834549d8ace422a8d1c83d2345526e06b8494a933447428d53c79fb64f1aa48c08d17d951c6a3892c6a9030b74a3190130e3a52029e3d4990e8a35846b18f03278e02ac1ee94910fd61e443f48fe50772526a9f0c74527c15266a4c836f29320d641ee83b907f61fa43f58fe50f22526e3658bdf293649e42988bf0a9372c6c5ef900f24f204647f68bf0a933526416e83dd079a0ee420094050fd55266055949929263c52a4cc0ab0cde0974a498eef0d2a1a6c3448f0d1e163c3c2e085eb0c565254a4bc84d10b2190aa4ac5c10c35524e55a835f17bd52462018401076e2d36547835f1699523e1dc8728a91b028c720548b96fe151460050558cce4152a44c6cf2759521e1cd82df290b43947f754718ca651c2a41ce8101f63a5239ad1370a890cde19b8734a9030b7480983f10e3e4f2aa3fc56f111551f63658139063551ee30486e6a7930f349e48314a8f3056c872438387060a6aa3bc0e3282d02ae1bd80aaa8e3036c974543b8c9e4fbe26193eea8672f340718b6e8a7f01c403c81b6815702ac29f82d328652ede5db8b7ea86714fc952c7451e052ede5db93cd161131e663c93cd169914fe055943b079e04c429f82dd254914fe29f943b0156199c261897b2866083ca3852d7a27a147a952d2d725494e8e1cd83a3274551c609883cf03c6034ca19839b07460b7c8b984af227a0b02a1dc0ab0a7e0ee41ee943b05ba51c42005475a75a51ce7f381eaa8e30fc43f487eb1fd23f943c8943728ba159c938d3ad24e207aa847c5730cce423aa1dc0ab0a7e50ec1ee83b908021fac3c887e91fca510c93c944f28bd519e09c82df28b55196108831aa8bf517c5ad543b87722f0458d943b16dd514e3f58400a11f03dc9745009841e5062055c0ab0e8a358429f900907ba0ee420087e901561d1429f908f1e2a2f7c9d48b6ea11f0ee41fa83dd08021fa47f28bdf24f22fc407b908ea3330f748cc505fa58e417c9a4544f82ca4e9a055c53f0cde0f7414880ab28e62c6a496cd3312594f0e6b090099ac6404a803d03126cd02ae1dc80aa925b34c4809453f8a7e1d149f9853f07720f341ee84010fd624b480394671671401e4488791079a156494f93670e560e8c803492d879a40241ee853f077210043f48fe90a8a1fac7f2874528a6513c4969465176e2e8432b8f1527860ca439a544f879a501694f8b1a925b0ee41ee84010fd622443658f770f220f34107839b07460b7c496855926ce401c395492d87ba10043f48fe5169a24b493c8b5b21ca423a29fc53f28e20ee41ee84010fd61e44a02900b07ba0ee420087e91fd215143f5879128ba0ee41ee84010fd23f94a275471a8e619bc1dc947116720f740555471a8a614fa89cc53706a63a1c89c546f8e3e095c1d75463879a087c3648316a8a70f641e682dd077210043f487eb1fd23f9494f944f28c6514aa27c2dd07e64e540b183510d9e184439b855b03fa03cc83f541783863fa43e294170fb5501660093cf20162ce29ffc56f25d114fe805853e8a8b159c9ff429d8a8a0a7229fc53f280a0ee420087eb0f222f043a8d3cf163514fe29f94730ea14666447889b1fc34ea47fb453f879a519c29f49558d9e466229fd0710fd622443f48fe528de0f3412e94050cde0ee429f80e328c625544ab8ba10ab2513c802872b049e0a5c2e487350c861b4c36b8fe08a7f41c43f587910fd23fa41dc853f0232403ca29d349161114fe83887eb11220ee43f48fe90a7e1ca435c8f7728a64d245d054539fca51c429b9452a33705848cd4751a80a19bc1dc8750a8df51bca39c3cd201151bea02866f077251bc3a8cb39015710042ac83cd04ba1faca27879111224d9c802872b015617243a8546f877241c43f5879128de) (ReplayFast.packedGroup 6 0x4eaa4fec0ab29260dec0e9821313fa0f0c5478ba904d65172547ca8f07c2517c0a5908b03ce156c06d94f2951f0f0c5778a8f282a08ba4fec9fd16fd524e1bc80aaa9231e3c9e7545f8f3a3fa43c887e9279e2a3c5a9835f275531e6a768bf493fb0f8460d89fd158a0ee43a8c3ff1fd65272055c7510156084c63c8eef05a6084c3a880ab18f23bbc5e081d3052219bc63c8f150d121a5434d8f0f1e1a3c2c31d85eb292a212c431865c98f3524c5f34751a5060f1c0e983ed08260b1c0558213176e2f0410981d3078e0fb420982c718f20fa4a4880a30ea24ea47165449a96a0b02055d00b042651240558c1b18da2ea45a983e129315126a7a81d3042640ac1638bb718f20f842b39449028a07ac3d188a7275a49e436794f70a6e084c09c86cb063606fc9338716a893159c109945f275a49e436794f70a6e147c0de81b900ee5122a7bcb5b19124f34611545f87c2084c45088a70f221e8c0f5815728be14dc09c81b8a9eb074c10983d507da02ac60d8c6d17522d4ca4cc56701824f3c3c787951fd21dec9a481eb01b605140ab8c810a6e06f40dc8135293153ce33392e8a933021c08484b523ea5262a78c0f70959096612c80cd016553be1eb83faa9db4f3458d54eb8bb6175c18d47518f1e1d42a4cc56f29315246a488ab4a9d3053c0a58bb2a9cf194c06d82baa5974b2c15d54bb8a261e7aa5bcff90e71522e12c80b2a87b083410582b895a745cc569542f8bc2194239dc6d90e7519ae334866b0b79500614e90e6a60b05cc0b6802c95a70aec982823b00590cc61f18567275a0cc40f545458e3a500214ec04f00a20c6a0e9c1d306de084ca1783c729d20b641e7829d17822c6c2a2943d15a550bea1794e7053b084c0e982d905963c0c385829ca8ef20dc023801b01b150be10981d306b2539c16c94e90a8a50bc201948b0fd21fac1da8ad3296e1e4412594bb28ee51722a2cc43183631b45d483e704960f0c2a254e981562f9aa73c37903a5539690b8bf082770f3c09d429d979a084c0e98bc104960f9c165835907862f9c4bd8bdf12ee0fec3f48fe5053a15cc26192790ca62fc435184ab294e113c98554e389aa154a4fec9fd183552162b9901b290953861da8400a9bf3fa43e281e705360514a6dc22b06995366104820f062d52861f994a0a9a7072480d50db8d96436a971c6cb25c515160e180e30a8a4a2c3ce87a10eba1f1c197829a83a74a0c0e94ad3a85e0ed420087e91fca3fa45c68ad3273e4d249638c4d01b6194c9ff54b7a85e0ed420087e91fca3fa4a69824b296e2e8493c829d03c22ecc32984c30ade4e0aa69cb8d15a6527461d52718ace0fa47f48fe524e1534618a85e50631521e2b99486a97b02040c053df85ba4f7a59ccb390a89522e60d83b9045e3faca4552e3827e3fb25a6c5c123012ce63d1838e96570c5c2f0941a8e6b480424941d38e6a074c5a980ab16720f641098b2b0786092c11787e91fd23f943e28545161215cc5a682dd26020fcc5ad8fef0ac6036c39b92e305355116115834e969b2d4c5a682cb1ddd0a761f387c505391cd60e99445078e2ce4109873507de5342a22c3c7297a074ca6c8b3883a7074c1fc821305b2074c947c559076e08bc3f5879111224d9c395888d816a530a135c7910fd608be1ee840083a70704365821305d6536c6218c1b078a030412593cf03a6534ca22839104d6036c071888d175108b6117822d251d519603c817a83a70f043c787bf03a65194133544587820c5c18c82110232511219bc3df1fca1f3419b87daa9bb04b418c4fed8a623fb2a22d44503a5536e1e38bcd0d9607041e294db0182092c9e7878f0f2a1f0c1338211062e0b541f387daa9b7084c5e0546582325192a6cc2132989535e9748495091e014c87354d587ca1512a69c2d505ba1f6c1ef8c6ca9a30b34209500da01a10029c0ce751d16436400890e685b30b3c952426b87ce092c3c787950f221d8c3e287db0ef61f0c3f5829f0536081c081826b04ce196c32c80610b9a00d410c87a71ffa45ec16c938113ba20f2a67d00d200953361f78fee8d9312ec08446c38d921b0c9e054cb8ae64ba2a64c4c3095d531e2b99000a5c708ac9714c278ec6229a5afcfe529451cd61098c2707ce2edc39a86e316bd309e5bf86e3184d511ea2393cea88b5114133537f8f3a1e843ae87c726fd31e663c8c128e5b1e6439654bd87de52f2a62c3e717822c6c5b787358e6a4f3aa61c637270953061ef81c10f2d52fe2a784e8a97b1cfc20b54bba8862e84a5cc78f07ce52de7f48544834305140d054b5a27a12ca0b0c16122b9213e42d884ea9674a1420a54ad87de105aa3ac60d0cd922962b383e905ba0d3c96186cf028a51d2109c213114a0fb4a56438387061ca29e3c3c5201d22969e38be706f222929c8c735272152be327947389861a92452d473114a405aa53c4d30dba1b0ca0e54a58c8e51ee31a85bca7232c6c9b380b5272151ce10983ef07d60a82452c21307de0fac4525449826a027a109c213295950161f4856728e64b1a96ac2c50e894b3e29b851e84270de41094fe787d23f9a109c78d04254b0e16e834c84274f1c1098be6a40b41a403c8fee84270de4109511ba1ca07d2848d09121b20a2a742c73f17e9084e9e38213079a104c5f349fb8ade12aa4d6c3cd04ee0c340f142138426)) (q (ReplayFast.packedGroup 6 0x291a283c3c50f2222449b38861016a141aa74d02f0e55508e0b3823b06a52b9ea118ae68f5b00dc3d654bba4ee52ec2de505980fe4162a32c3271d71008e0119464a84753a4a1154df97be2f5c1ad8be69d530bec75440238046007407c54bba186009c07c549f825e537aa16cff924f14f4e2b9949ea1a7092c86953b38ae250b282fc04703690bbe0e0905f05de076215bc3d127a5079e0a582b6833b0674a5d81e686070f4406893b285430c0c7ed82a08e770f8c39d526d81c649b29f8c57120f50a8615083f927e153b61f894eca57f088c8788229092d0a8615080ab17ad0a861818be7257e2f7c15083ed2a124af455a550985ae07241ae882917e2358c90b42a1859a4724150430587d60c12a83c2991ee153963f494e0a76b15bc9da54df81a60772a6dc3b90e5552de269855282c343940b0802c8d67183c359546b84960eec3ae51c9879647229f1c64f27c509a63e0875d05ea09a281ad0350c66541a176c24b07861f043ae82ed28d551163ce87a10eba1f1c16a9445053552162b981c9204a409c80e9484a8130d84a048894a9273faca7752aba81e1e7293fcecf201f524c8075277804a007c07c47cba4fe0eba1c6c38d05aa536c14d46b586ba0ce2283c63705110e3e1ef927685d31ad426a82e8860702ac5eb8b1b06060e3c9558b6f296e15641de83e917ce4aa455a850717be0d6c3ec919929de2fc43f587910f99141e1f488a9077a094c1f883750a0e53b43e587e90f3a503c1ff4507877a0b1420087450a0d52de5b78b1b28670b0c1f683c929bd1d461f487508d6f0f74a5b44d789ae1ada9c8c8a90e714aae0fd83029d0b3fa47f287ca86070c0c5e692ab071e0f245b7943303a61e743c88bcd01562f5c58d85590dc622545fa8ab505921cfc1be8e8527211cee2b1873a8a0f141c78a430386062f34955c3e717ce2c6c1db80ab17ae156445490710fd61e4444893670e5602d431b87cd270a2fc4a518bf491530f1445452a986c245f444a502d8986455a454c8a111523fdea078ff68a0f503c3f5430586e61052181cbcd071e0f248168bdf060a0c0c19b8ab4860702ac5eb82d7163615641f383bd03820e3c08e889506ba1e3c3ed824906050cde1f792aa860b02ac5eb902d17be2c6c5e6838f07920b241828bcd17ea195c5ef8bd71636072c2088337276e2fc4a5186d91142503c283433797ae0b5c55a835d105234d4a72430587de0c149548ab4860b0b5c2ac83bd0382047444a835d060a1e3c41486b9066e2fc436785710a62133438884e724a61462816c3ef2a120dcc816838eaa130e3c1648bcd17ea2c6c2ac80ab17ae4c045f894a311421e4444a94c71569541e2d1866c82eb033c0ba4829829e20a2a82c2e306a1540e298907a86070ef42ac8303201d53167f48fe503a64b1c06d94c49107119c2fe8882aa03011c0dd54c58ca60b028efc6050b790bbe17d82ef23be099a82fc3bb20bd526617982668f9b403c8028119066b1ae47f642b787c21f347f4833503ce08ac06d82b6a323013c8c8540f878a526293fc4d1099e0ba2869c3df0cae158c93f505f8f1e1e543ed87c3071a0bb4133482987c61b648699278871f02ac58d8bc117ae15641de92e70f221fac1c7835910522dbc82f931117cd417e414838f1782417c55a8b6f16361564973878f1fd252741b98bdea0bf0df41c74829871e0d6458d855917824b9c3c887eb1052100c5f34829871e0dcc0fd940e871f2c6c2ac8bc125ce1e443f580ab17ae0ef41c78b6f10522f9c63cc3db080120a61c78bc120be029441494c517990e3e58d855917824b9c3c887eb01562f5c1de95011782417c052838f10530b1c63c438f9782417c1f7841707262c6c2ac92e70f2a1f0c3b180c101562f5c1de8bcd281e092c133838f29562ad21c7c0a507de105c0558bd7077a070408e83e7071e0bb42b98e751d3620a47f75501845e2f9a742cb6f07920fac20a94df16de2f343718e84a9ff0d1c15b54fd850e53ee02894f98bb6089aa7bc6c1219953d60258226a9db3fa47f2927107461f2aa6fc253113a22843ce87caa2731b940b59138a98319cc39554b58c6e124a964c3e529bd05ce0b992c8a22305ac2b79110a9331e44448900f05fe4012a4ac66728e5524e1809004a0bf1cfc63c489d878a15643c8889111391f2e1f4905e8f2701240a143038f261e643e5889b06061cac1088637050d4f5e1f093d6913b4d9c44e872aa7232dbc5ef8bcd07be503c20a839d27220a82a34c15b05d1517e30186e6a8bb016490354438f261f2c1815415858e0fb420a540f81562f5c5e08bcd17be2c6c16b824b078653049e753a9802a007404d46c78d8e16f2396c559078a1cb49b35349a78a1bcc989c42b084e139a748cf2f1c6a03fc7484fe381fe38aa5dbc2651df52cae18c8055062d2a3e013801901b122962b383e903d50a8e1f493a88427011c85c41d387d24d22055c1d303f602ac1b782a303a602ac1f882dd04264a0c4528b7f175251741e1826a914b229493883c30f1e1fa49e7822f16a5229660d83b907b6100493887e885474a0c1e380ab06d6074c1f88fe3058e0b741098bb70d9622949388b2b06320c5c11d82a30f1e01549899469075e354c31f8bc093fb1b2c94b40ab8156524c10982d3254902ae941949301560d6410989fd182631b4a21940f2042) (q (ReplayFast.packedGroup 6 0x39b22fdc6cb03ee09bc34c869b0c4a189c378868d095e4754189941d284238f431a82bd218617ea53cce351e5e3cf423d8e911e5e3cf48e5859085bf0e8c170947a83ef04b413783590e7e0dbc1bd81f70d0e1a247448a41147e289c50183b90ea107de261873f06f61c2c37a836f0e020d64137866f05d612bc0fb913d0d2a0b7c2a6cf3523f61534361d0cb141e14a453c454d89722ac42948bea85bf0bac7738f2f1e7a38d47a18f45061a480423d86ab1d3907de9658e890d4618dc7704173a0b61462096c26f0ae607dc1e6854d0d0e199c0b9870d0dfe14ec298812d095905d61e6884525120c6410f8bb682e709bc2a686870ae612b42a686810d1205cc13781f7079a19f4422857308521b0c804417384de15343438573095a1c0413781f70a9a1a241e6867d108a1a1c2b984291e1e3fbc8ae839d01020a2c0ba912e825b28d4096817306320e6c16f9062a1cf445422450cda83a095e2de8257294905ce16e83f302e64b0a848c55f210d3bfe72795171cc107de2b9826f1dfe153434384ad0a6215cc897808103ed418ea5e81f4825b04b4040915c9dff15cc137854d0d021a1c8319077095a15cc77f50638a9a1a1c33e873f04de15cc37a84ad0cce197c33186cb0ae610a4247843925063fbc2aa95190736418a096c139025a227c8ae50098e2e3bfe8b481f69de707ec1654eb1a73215f271ec39b07220c5a5dbc2e1278128d682391ab11151b1601280d88a9b09bca6544a98afe1296841840284df09bc33e86670cc6197c34484a9094a15343628a352512087ca5d871d099e34c42a94a358d8a1a1c33e86f5091e10e4a5d82e12199153639f84a504de03cc07686530d962d342a6855514692d36365867d0d120f3442286870dea1c34247843910de4c0c9e09009219928d645d897109723bcc4b54845841254ca252c26f0d0e19f494184a48d8b1b3436294ba8a8b2edc76644a5891e10ec873931484e713dc222426f89863bfc13782730c9e4dec12982c50d9648848ca928901aa18943788209260652949d190cc84e73bfc327854504de1b2c77f80db04e61a6c2479385270609dc86c856f2726129418d807900f6138c5a690772a421b3c51a8e3d1e4638cc4228eb09c7b12e4a9a8e3c84e73bfc365854504de49dc1e686a321224a2431286270de200849c2938304e61524a0e94a4a19714b4a97506788523cde2a584aa9dff130c13786cb2506500477f869527093bfe13786cb0a8a3bfc07a80ef2506500406d94031a6212448d08495084e10ec32290091e6e432c29d853109c613640bf831b236e419a865c68d200641dc3678ef7146a4efc90b83a128793cde1f8943d269243349e54eff8e7e0b2c13786cb0a8a4a0ca00951d2806124424a84270d1a3bfc27192c506353bfe93b80db200641dc36793bf1dee28d69458a010a5228d2778c3c72189151613780db0ae61b2c2a2854d084e4cd425a869f0d323bc22a6c3cd0a9a0c5c18d820f0282521a2a6c3cd01e603b4104821d21ca4024a6e454589861b2c1379283280203cc076857303964cd424891a1095610ec8a090090732506a18ec3cf27d509be39f84c30e1a1c2c37a836f063a3bfc34a8f37079a0b1496683f7091e125421c938304de153425286350a8a1854a5d4f378d964a0c43790e709293bfe38586a30e1a1bd41b786cb06b219bc77f431d89860dbc07b92cd0e7e1c3438586f50d9603cc0768573039619bc17593352a6e1a5416583cd091e21bc24a900904ee0c74773812d21d23cd48728d4f194211ec4b64f359e663cd47198f311e723cdc2e4847d21f61aac865553786b219bc77f86a2a7bf072c9ef4f0f81aa3c3c249553583362ac2824c55f0af93f061db81d69f6b41247da845d1f8154ce1068286aa634124727951788b6395a824c46908ea3eaa81bcd9b194e36848f68d98845f0ee41174ee79e5e38d479e847b1dcd3bfe31b8ef51c563be477b847b206e545c24694028bf71bc437e90751d0e13c47808eff1dde38ac2fd8ede9de338ac7788ef923da4122a97c527142140de7158efd1e023bfc77c8ef10be640daa96c3b5045d54ae309930aaa53175c2ed8316a73715549cd55278abe0f74846552587ba4032a91c81f0e513b9e79e8e351e7e3b9c76a85c1268e00d48fb53fb8abe0f749cdc3b921193c3e02c93fa9e0b157c9cd4ee1947629041f383fc969b3c2c7868f0f1dc23c1c5a68f04aa433cbc7a08ee71e7e3cf45a68f249c7b38ec7148e371c6238f42e19180aa2f29b4a8b8a72a36f0b7c8db5141a42e12448b58455087613448a0551f944e290450b83b721dd0c4e90084e90626139aa8ec013002203e29fcc3cd27f139e60af81b89cdb39b4a8e8e7901f638caa8ec0fd01fe386a7f1c0771d1f012c04f479b8f3607aa736ce8f1cda040470f4e899d123f8c77a52ed8ac24bb40f54e9d9d3a3d0c3ab8f1aaa3701ac9b64125826a049487253fb879a014c02b93faaa33257c45c896312d23f6448654039dea500c715551787ae0ff2a0cc3cf03924094a0c83aea937193c261949aa01b0ee4806948eaa2b15f43cd81ecaa270f9497750f98bee43e2a88c7e70afd1206296808d09721202a87c2cb0d4554362ae85008d8f1b04363550b850a0a2c02a92a68447480411190f109250bb61f4856705da228495c55098a7641340df48618542) (ReplayFast.packedGroup 6 0xd922ccc6bf0b32489a5f4c6f70de23e4c1cb8be906d217642ea862705a20b4c8fa918f008e124a5f4cbe90de21bdc7e14be98de21bdc37c8fa30de21bdc3758fcd0de21bdc2ed862706d20e5c30185d91f6e399c3d38ffd1f263da402180a305a2061c148926524c20c845f44e678de21bdc37586f90bb617647db8e671d853d96021923a9d873da40218f7d24763e42733c6f10dee176c31385d906d23edc169825d21463da21cbc5d90dee1bc41cb8fb70de21bdc1cb8e630de21bdc37c902f072e3e8c2ed86eb006e11747b493b31f9a49941908bd8872f40bc1cb85d90baa176c2df86f90dd61bc47618e6708e63ee2761d1b108ce11cc7cd819b1f5e3eec7b29169006a3b0c9328321064e44f47b951b18c7e390c729903ba146010c81d4ea586023a928c7c2530baa176c8d3849b26f60a32850c2651c7140be1cb83690bb217542ed86f90de240bc5e9918f0de21be42ed85d50bb20da41cb8be317b60d6c7cd8fa51ec618fc850518f8dca0da45f186cf236140be5f182eb0b7e2014817918f0d9e2f6c37291b19d4e2faa8c7c35f156140be7cd8fa51ec618fc021931a9ff350e47ea4fa78f221fac1174ea787ba158c96d822e872f189c1cb8bee97d31ff47bc4bd99f8645a489e8ec9064e3de2295c6f10dee3d1a1cbcbd90bb2189c2ed86eb0dee0e5c402852a956f01d49df43978bb62f6440286f10dee1bac37c85db0c4e0da45ec8ea717d238f455b8be105ba0c5c1cb8399231e3e4a55bc35f156d3a9e5ec86f10dee1be42ed85d91f463e6c753880524223e9a753c62706d231fc37b85d917b2484437586f90bb60c6c09f88050de2189c7d18f9b07720c6c08c8fa716b23a9ca779021278d3a9e7538c730dca32127d3c45908e63e7c8d88e489d4f1b3c1ee85631ff21cf25ecc62717b2189c5f786f70bb21bc437c85db0c4e0da45f48fa7205e2f841ad8ea6a05f1bc437b86f90bb61764372902f05fa3a9e7d18f9b08b211cc753502f8bb2176c7b48f65273211cc8cf8e429f4f189c1b48be90dee176437584ef0d9e3e9c1ad836117c22adc372813317e62c742b19005205e1cf27d3c6f10dd61be47d34ea79c923d8c7cf830100ee3a9c9dfc049013d4e8e08c84ee9d1b15842be8e8d27594ccea5680a507920b328d2c79b23493ac62af8eb08437086c21b52939da63f2c17e8fa0910322044454ecba66642e21b4c6f70de24a4c1b44bbd879252ca33dc187014619ec0cd84731f3519ee7298e4908b2064c72d91691c490da630b86f10dee1bac37c85db0c4e17542ec85bf1d964e8c1fc83690c7e21845de83c9296615541618497016a035c27784e70232133424784b50cf6149c2ae8b170afa0f1481f81d88cf72c645e583c503b21e543b086570cf52ef65de8527250e2efa9d9c45d031e3f0c8b48ec89d971bc437b86eb0df2176c31385d90b7e2fbc5fa8ecb27473edc7b48fcd1f46010c9ced23b207740ec21b4ecb8a4e4e721b4cfcf1f4a3dac7dc82fd0086498c22c923b1f8a1eac8b487d71d96064c1b4452b956e14ac9cec4e7099a2fca9cccf6708b23d929bdc3950722127424c944905821b94445536f87de4eca9a4c3eb06e6104a99bc14b07c24bb240fc5590aee207c802532f8f2222449b39345016a52d289bd3c7226e07aa94bc895226e4e7a414c2d710510db616e836d252d4c8e1dc863f2566538298ac1cb242d4c262b99001143d4bae746857ea1ab092c86a92b8a59b0ef40ea52cb87ce3c12962c03526454b0e1f093fca52b0f2ca565289824e516a8e5c3cf265d46de01f936e8cd30ef498444d781de522a173c2e709ad19963348664a35700d4769517d87d24e728a0d43d252944be2b392ea8e9701a43a54889883e2222825c555209544561f18c3482830edc0a04ee38abe3b8c2bd50cd8a1e29e2865c429041654aa831c4e5062940b61e18728a0130f040eb417582721b2c9c9933702e93cd63c88fc0984f309c7ea4f0f877243ba773d27917393b869b2857a9d3b0e6490b4e918a6e1152402c37b28f905068be81d6825b050409686950d3e1bfc3869385091e0a745a68439100a0c6a71ac5550af52d36271848e8c1f138418c426f81c6544a096d283025a1cfc0a0852504de130c74485552a3d15361ed939e8a3701fc87043f7986a1f6462042df911612ba10fc0e3283d05060a0821f0d1209bc34f84af08521a6c34a83f7079a125424782770d9641dc21c94d9062e183c16f421f87ee400c1fb81410a360f3433e88450d0e09bc7448ef70d861b2ca5392892626087c9e0451b898605041379157079a1a64346851b23aa211421486050c4e1bc437e90cc87ef0dec0968141169a0b24162826f0d121a7c5db84af1d0e1a6c34a866f05d61c041b786f507ee15341758d49060e3b9a5dbc54b09612d361bd826f176e1a1c7448b4d223a1bd477b91f90d852d361bd826f176e1a1c744867d02823bdc3618451092a033c5a64bb78e1640b40a0451b8d321a0425741f78ade146a0a0c14103ee400a53cc08108a91e6e00d801101b11b163cd857c8cbf184c2de45fb981e1f6460c414183ee09bc33781410cfa1a04343865f0d123a24365928320ee29e4361856f260621bc2478439269e12b49c286c50d65050626181f70bf641dc94186cb04de19bc25791d514f2183c275814123f61154361801b01b2))))) (q (q (q (ReplayFast.packedGroup 6 0x32cc1d58399090e12241458cb51f3645123dcd03b08ea424a11cc7b90471424e7f18ca0a077353c7cfc2090bb63e7a817d13d262e222a7e7c49d19d53f3624d8e108eaf380c6e38e051a0a1aac3ab465f8e3e1c74214865e9f9714447e14fc789c6183a223c44701293f166d184871b393f0e38e861106961b9a7dfc45b0a413eee2438cb49f7332bc23b8cb09f6f126c6e54faf87560e647d74fb38b82170c70684871bd53ebe244848705153e7e38f871d0852477a7c8c6971f21382e38f83ad0a96373c6e08d0988521aca65fc031006632fa415cec9085a19bc7c88d091b0e376403085c10ce2376c3048ddf10d611f47cf84e309c233fc4158ddc9a133b242f384270e3e0eb42a582090d66182c6848e150ce23d42684cec90c1610b47d78e0b1b221704030886b08fa3e7c27184e11a1220ac7084faf885a19c433a8d8f1bce026424487b719a61dac0188faf1bea138c2708d07105638327d7c47d26413e96018810101251d2623480610e91363e6c48d85090e363a7c8c71f1f213e7e6ea8dc51bee182c7644f9b8e3e19bc3388cb51f2309e4a174f8b88d211d46e04f858b824c727becdf308d232c27bacf751b8a11b46f14f799b6a11946d84f7588e211dc6e14f739a9611dc6a24f718dc214627b5cd4108ca352a7b3cf6708b611946e24f679baa11c46e04f65890e3832442c50f03562212764c71f0e3a082421385e70b793b1e2f785f11b0d3b166ec84871ba536ce6dc84871b653b066fa84871bc53a0e6eb8dc708ba32ca740c5c50b863732735c0751d1d39a639f83792829398e2e2845b21d5397e1e581e28d03180434086288eaf0bfc3ab4e478ce618ac13286429c8b0c348784e438be242ca712c3a329fd388e9d2908329dd37c61e482c9083135ee32b888697b312f40718874955b0f6c2b0908691030f0c31f904a90eb15842aa95148fa7158482547a98792227237cc0370b9610ca10dc5d304351bde0288277044a168ca1446eb80e601248a8452b8a56389472d46858f5e48ea2ccc7a92475115619383650fa611547fe859688ab1f543e988751ffa1662168d093226505d637886f706d205d41688057009a1bac37c805900a60044301845527761a147238f8b08ce3e4a342c6f10dee0da434286f922d212746f881bb2906280a22ac6850636220421f916908aa06ec3728aab155a4a4c5ec84791cd60bf47214881910235ec7e184631f9135ee23384791f7d22067318e5f08be396a342c6851cc6066471146858336065475542d182ea1bac37b86f105a235ec02484ee85a30b4430186290dee1bc434e8685110239a2342c1750d0a0b4430186290d3a012c37b802f0de23914734cf931f1611647c24e4585a2180c314869d06d21bac37891690146061c7cc8f711ebe3b0419392648d0b0b4430186290d3a1bdc3788e4482eb0b4430186290de21bdc0ba86851af61a74722cdf11f0a11cc7c94e259f5e11cc7e14df185a2180c314869d1d0135ee6bd8e531cc611ac72f4d7b9af611e42398fb29af73edc2378fc88d0b1bc437b86030dd60b441b481751af618a43428e631f9a37f47e1935122d23de4764818f064e38946f884b5092a3e4c5f48f69006a4992712c6911f251a1616886f10dee180c1b481751af61a1423c819b1be337c416886030c521bc42618f8c9be30b44301862906d21be437586f127761a447df8df11f9612548b4935117d23b1c8d592651da51a1616886030c520da437586f11cd632f472d935122d23914712819300d60c9c74093bb246e1a1424a8e6917d217dc72182fd06ca1ec48bd4e818de2391a6bdc6290a5635ec22f84671cbe4eec7234d7b9cc6118c2618fc88a5714ac731845d1f6d14ae22c84671ca505d637b86f102ea14ac7a384591e4114ae0ba82d10c061bdc37891f51f5e3f0c2358e8124063e2a0bac52b02ea0b44301862906d21bac37891f52172464c0518f751f8e3a0c03981871d8a0c9c7b292671af600ec9324f658de2180c3278f8b1afb4eec24a41758a560b4430186290df21bc4244848d1afa35ec93394f917d21a94051946d02e935f6295848d06d21bac3788d7d04ba47d485c919301463dd47e38fc500e6061c2e482fd1d8a085419388229afb122437586f723ea028ca3691a5223a43d26bdcd7d1af64ddc7b3452b8de23d94295845f09123cea7b2c2d10c0618a437b86f11eca3dcc7b586f10dee3d947c94f73a4063e4a7b2c45f1eca0b4430186290de23e347b5c69109293d961688603098618a2733c03501252fa613b92008cf709dca0645d58bfa42fa1b4c6f10df23c52168c6f90de217648178be90baa0b447cf84591f350b462ea8e6717d20e5c81783690bb2189c2ed85bf0df21bac30186f127320b44169867b0522097481d8faf1f760bf410a87a70f563ff43eb926106ca3b0c7b94e819f6611647df45d58baa1764740848e9d870c843fe4e819cce0e5c1b4862705a2463c1694e678bb217542ed86f90dd61bc473387d50f5e3a047d28f6b1f723d947e74e81872e1bc437586f90bb617648178be91cce1f543d78e8127323e1422c80431f3e48ec7e34e679cce2fa481785d90bb616fc37c86eb0de24e64790845900863e7c9ce8fc69d033d7c10b91a71d01399e3018397233e1b943fe916917d2176c37c86eb0de23dc47608f7d1ebe3e640c9832705fa) (ReplayFast.packedGroup 6 0x41b468185210e0237e20f4c1a7147e069c36783490e2e069c00487571bea43ec42690431b8a171492693af1a05069e3ab86cf0ca60d2421f80070c2a17e425a80090a960e842c486ff0e8a1c3474081a70f0622ac30c884b214e01b489f8c870aaa1cbc2bb882f1fd207a45d894cd20d20a9c37b849691570e641d084128f0719c46a947578692353a0d3c39907421e0a003c3490e3e1c7410488ab000e16f48618019044a069c3ab86ff1c0d1d5e00489f90e0e49341a4843f061a40dc5f48f9104ee37246dc8d07197e1714924430d8032027a0d3c2090e3a1c7c2de8019044e430c1a4843f00120e641d38d4f13f21d5c1868319034e2fa665a8f91206d0c3600489f905d60c340048be88eaf00244fc875697d3354c7c88cf91b3251046d349f98ce227b23abc43f0692021c81b85e19f22354a0d3c1af0141001e45586cf0692002410485bf0b4e17842f280071aa619c46e38e070e1a36dc3ab80550e4632cc01b911f0bf24cb40d34723835e028a003c3490bca17842d385bf0bf2002410480071bfe37247068619109a212c82190a71f7e01b489f8d071a4a33ac02a810f00f200b405791b319a5001e45585310c5617942d385bf115617e43678349096a10840048209000e324470186ab0e5e1cc470385890e1a36dc3ab8055034e200c89d8205040e27e4390c7210e464d042bb41a78d9e0e841d3806d227e348c6748079034e043c870818101e241fc1a740078c5617e421086191096001c41e86d11909001e2fc86191096429c0039176915717e43678349087e1084004854b0a9e37cc6e285190b8a22ac2f085e51bea37e4338862b0d561864426884b2276429c101806d1b161c5c83e8d2091571714004871f0e3a08242de88ab1bea28fe7c88d9e915719c431588ab13ee1b448d1487d9ba244d470c434990fa28fc2ed868300120eac1d08be906920ae45e4cbef0cae2f225f4c6991b5921f62ed86831aa921467c88ca685a30b44231845d1b850b466578457195500264288be928ba0b44004887d09c635046508cd188ce352a5f4c2d100123504650845d1a751a0e3008682947f0a0c7c8867b092d0a0e2488283091d21f61cc83a70a9e1b2c9ac84ea90a321446a7485d9f1632b422d8caa90a3002416887b99a8211a465047839f22104a307c69308310b46004804b1d1e0b44a7c945d244a1e0c6eb8ddd1ece028c03a8ec700e6347c6c3807119ca152c1d083a7030e06cc0d78db10c1e33fa3c1c00905a2517402594f9244a3a3c038807300ea1e0c22d8d4e8f07028c0c3854b07420e9c6e38d8519c634746e68ec71ece449c0d78daf19fa183e17f860e85a3028c74780710a960084004871f0e3a082416887831bae176c3dc85bc8f073a3c03980091a3e01d46c3807119ca061c175854b07420e9c763860f1b6206cc428460f83fa0d64193834d147e2d9c071909485a33a3c0c382eb00e601d43c1846508b621741ac887d05a20e641d38d210c1e347243ec399074e362c6c2860f835e183a168c32705a121761cc83a710a206cc0d7860f1b5d2146004854f1ef2106c9a647838f06353c74780710012152c2ed93548f073a3c038854b00121e0c6a787b98c0212ca3c1ce8f00421c7c38e82090b7a176c6d046b388ee117c6eb459d9baa37cc2308ec0801300247f1859c80131ee47cf84290e3e0eb42a5820910a2371c2f3945d0cbe1acc6c68e0510ba4d8c3b88dff0012172470184e10f0637ca42ecf9f1b411dc69b18be9092900264288f9f0f72371c764860b1c02152c21482090e3e0eb42f386b31c0a197c6c685e924020974a2e8487091237fc668862b0ee237cc3c180091c051e0e175924d061e34146db8197108d0026018820305d6153c35c86ab09d61afc18680091b6e0234423477190a23e7c3dc8dc70bce122466880311d92182c70084871bfe18ac90082090cbe3634101854b08521c7c1d686b31c0a17a4a2e82eb04ba138c2708d051c061aac35f887310fa002441e8783011a4fda004c87310ee20f43b88009018921463dc847b08fa3e6c286482b90ba1aac8af450d87320e9c104850d2402179ca2e8ec904ba197c2f4860b10a220ac6fb84e309c20c643868e1690573b242f482090bce197c21f8d8f0c363e147e29363105637d4707870d1b71363e900825d109a212c42c8ffd2486363c6f3c62b0ce2190a6c7cd8f1bce4d8c6ce4d8f890e3f3a428cd8f1b2218ac33894971f0914366e18dc5207637348518d85227a222c190849b09e214346e58dcf0bd6424c3558850a14717c424d8dcb2126212c7fe9243093a338a849cf851b923e446cc4f9b8f723e6c6e28e8120771bfc6e84f9ba8ba1b2c7d9459d8f723e7c6598cab28ba16742e186cb197116763dc8cab1d92182c65b945d05d6480412e8f9f1966428c2ce859f1f3632bc23b86751962138465c86bf10ee216c32190929f371ee46558ec90c1632dc2f492011f3e32cc1d58399090e122481d828b10b23e6c98650a384121ee465585e70cbe32941018ec90c1632dc2a584290e3e0eb43598cbb0bd2517417580591f3e32cc8518caf090e40ec65a885d10b618ac3eb88110d5632e492692451952138464d832906ca066465850a384063b242f4945d05d611dc65884e119721aac35f8873107a18ac849ccb526c6329a81dcec90c1632dc900825d1f3e)) (q (ReplayFast.packedGroup 6 0x13a447e84910d7218dc09980b50e5a2492345c8910f22109c80293e7278d0cfe214842708f2119c7d4433d867e0cf230ec05d01fe11ec049460980be182230ac063006a42da304c035031e02522f2c52105fe41122e0c3cb2575148e1e1863f0aaa1caa286c3cb209d0e0616187a8861f172c8d9402f805e3cf479784611e4907a60f48eaf09f63caa0f4c4f909ee3ada0d3c53b09dd00be0178f3108ca3c8a017c47708be3c9a004c5d91059001e2f28d45000e51743658007005e00242f386f70a9e13aa004c00728ba0e641d38319027200bc764920100120eac24384890516028c18781a70a4641dc0039201090e0eac1cc84890516028c01785e51d9200241c08cbd0d3e07a21c0c6cf0dc20e0438d41e9800e3b24304800903d2143465b43818d162ac43a0819b0701148e1cc83a7063204e405181a71b7241dc38d86090d3e36ec286c67117dd0c3e003945d07320e9c18c81392402121c1d584890516028c0178ec90bd20bac0048f9f0c02180c303869d061e32a46d88db91b6a36ec6df8d83084218ac8958203100636f42e486ab22750c3e1d383a10c06181c1a7830f0c3a2f6c5588bc906be0b0c5f1430f8a96153c28c8ca5197632b4658832909ee31c20d3c399074e0c6409c8db71be654d4659402f805e001ca2e8399074e3f1a017c02f0bca3512017c007034e1c7c213871d0bce42f43868e170012001ca2e830f090e1c34286920104ba386470785c3005d14360038ec9034e181c6a741a78bca001c90081a71f5e36720d3c70d034e001ca2e830f0df61c3c6a785250bca3b2421685230c2a3ecc2864523800e1c349b18e0f0e1a365c030870f1a9e1704329800728ba48044d6852500122c5c2ac8523046e0f8c77146f9878a407c9a2458b8b161d12349cddb1c2a13dc6fb461d8c02180c3038e151bee36ec6c8819b108d179600384b50ee234ca141c6732289001e00384b5050510d61538bb6814306cc050402fa1f6213c6f34007805e351400384351bae17943858de08bcb001c00485e126ae366a2f0cdb107420e9c30186071bbe28fc6c344359f3e353c017c02f1a8a001c6a0849b1aa902660308e42805f351401787210e6217ac2f086710b820024349872f20861be404c8525086a143204cc5e10b82001c00482090e6618744258ffd0e9237342f2865f1c1602646c24749801210d601b84348e6736bc6da8dbd0fe6493467d46f98df21ae422446f99a8a178439086710bd61cc4349872f2086170400485250df21432397c5eb0ce2170400491d08d2717842e0800923a232ac2f085c100124732017c7210e6217ac2f086710c561704004802f109a212c8218ffd10c634cc34987490e5e32ac65c91b30a42325c3998c9a8e93451c743472f8d26410c2f085c100121cbc9218d851b2646cc2908cc519ee1cce13b8e448e5f178434980090e921cbc10187328d2749343494749893a33b2399d0430bd618ac35c87330dea21f2399c5c10e661aac4b7913a8e671274677402f8bc2170401747318bc2170400380091fc637048e790fa8e5f127466f4721800e35022f0c5e11a651a4e38394be800f001c14145238a722fb2003c0070a4a148c92694be8a47001c29284498a9e139a036c1930ea5001e004800700da148c3ab86931b8a36d46fd85c30bde46d4426884b20863ff48538fbf0892340c65887211b16416c8de8d208e4301bc8a482370baa348419084f126e11bb603191768d271d5c00384b50012358c2c4838197da15542af8577105e20c47f288910e7a1cdc3998be307021cac338873f17dd1a2e5f58ea717c517e634587828a47001c29185f91aad11262f784488bf3001c2fc468780c600cc0ca80948bf31bb46ae45239bf637e43748dfc80db001c6ae86fb000e01b46fd43498fee1482036c6f51bf900be0048618800f352c3ab8349000e358c2fc866f0012452c42590a700da148c3978721096a108434985890d0e00ba390d2291a2500be004914b109a17146458cb5005e1bfc65c46878bf219bc873914a8a47148c3438d548a47385c3458dac86933744003869f1b3100be31586ab2276081410389750e621c82003c009000e00bc1a485231b8a372c37f870d1d0227e43c18d988a4700bc291870d1a95148e1a4802f000e00241cc83a10a46355442885890e8a104c3c1886b1b0632a43a48e6290d717144358d2c8a4735542e286cf07420e9c428922906a234d4004922910d6148c1958d128a471b3c2a5854f087e148c63884ff1a2e188468c4349805e001c1a480091be638043868db70d9e0e841d388ab1b1a28fe1a790a493f336144358dae90a317140048db51cc6212c853886b1b164204428486b80de21aa455c7831b412146004806d22ee018c0348ce7193248a466b47838e3e0aa4a3a41e990a232d2017c0070692381c70b8dd11b5a002438f802f0b4619b414882a92206365a0d3d127197900be2e28009005e10d48219218805f00bc01e822504ee3352003c757034e001c3388dad1f22383a003c349000e168c3ab81a70bf21b3c00481e91d021c4c30c884d20861bdc70c8dd11f7e343a37bc055247907a63ab81a70bf200249268dd11a1e171402091ee834f1d5c3678653069210fc00386150bf200242a5854f034e371428c85c503d228fc6fa86710c3221344259043214e01b4690807f0686) (q (ReplayFast.packedGroup 6 0x109c25a848f093e09fc32786370e42229c3d188a1112209fc2aa872b078624f445f94d50cce260a390c55f04fe194c963873907ce199c4a14679a9d24b1a24fc27f0c6e193c399849f0cfa19fc8e487210aaa19e4395472184fe18dc3278733093e19f433f91c9111e3f9413f86530abe1ce41ee83e70cce267a33cc3b90786261a24fc27f0ca6244c2af85550786199c3958917111e0f9c95742d18f22402215ac3db29c10ace22d8e64855f0f64200427f8ca616d42d784270cda127c4a782d1055e0acc66a82b512f615ac3d2930304fe3674698901a856b24cc4ae83e90aae221a157c5b5093e169c21382af19a50ace24f85b50b4e109c66942af8b5e16d4336849f129e0b444ae8679056a0acc1578fe68d8b1e44a15467999aa24cc21484ad0ad61c844bd42d18b5e16d4336849f129e169c21482d10ad64c0c25682b505660abc3288cd51fce321a168c2d112f612f424f86c50a4a194c2bf88350ec2109c24786370cf10b4632986c50b6a16bc336849f129e0b444bd8757114e1f9c2928c710afd0b464a788b7085200ac0108019084e15ac29e8535095a22b4465809d119e05f4157814d1a62406c1688d1e893f130424f485d90ba3a0a24fc5af0b6a19b424f86c5096a25ec292857f105e07ec214912f1271335e00383ab07320b0c1434cd5884e035c248494f885215cca78445f8586117a362c6530b6a16bc336894f0d89334e328848e929f07ec276897b067e27b44a792c7114222447ed85231311235e1e584128d331a6446b49e786b60ecca4993d68a9b15347f5931091fb279c47e48ab915610a42138f191e46116c7984cc59fd641c265fc555266d32f6440891293cf14a44f34caf8aae0edc5564c998aaa0ee455649b3884e26cc7904c91807a24ca645c03d122d22ce01e88b2990f00f44854c7198e2235c25c89ec98e312f425b88ca97d3420c1ff45798af240fc3344be387ca4a5a5ecc3e524d92ede1f98163246927e6365853b27a10c661e3831891ab14ec46a49e9a042075218cc2dd06d60c624e0c3ef258126ce2148f2d0ee2116c7a649ad87ce3b8a4c9cd631ac2406a4bac4bd0af91b1619f86c491ab0cfc213842b007a4b84492487d8fe208ba3d8c73d0d9e161a3d4c55f0e791d5e96388b68e5f0b0c81c46c5807a249234cc95d01c626ca345c1e91d6516161f7924e8a570ddc778445f87da42b222bc09706521ec41b1433f8032008404f84270852115c22f85af0b4e18a42148427067e115c22f86990a55117e7da846708fa11cc7d64457867e117c22b86990d1610a4213858508b2119472844578852109c295433f867e115a10dc04304351a2e21484271dfd117e22f8427085254c473085a70b5e18a222fc5a70b5e10a4345845908bd1a2e21384290b5e169c7258e4f08ca18a47284587885210ac8fc45859c9611c472c445f88e218a472c44578852109c22f8e4f1cae115c72e445f8852109c22f846308de3eaa22fc429084e3ec422e8fbc861b15841f086c4814300f4050830d0982163c22f44ed8982426a22fc5b50b5e10a4215856b0aa63cdc256866d055e34ca21bc56b26690c360e48924814310a421380a0807b10a4213868b007a02860508437061a4dac69f84570b0510de2148d4108b6115c3b88d4e861b0c34050842b086e117c2c2855288bf10a44ba8771005d10de21585870aa50c3605084291e5a21f422c85831e8d02863978429084e34ec7908f171a72117c3ab8f1a807b1a2c21480210032109c3998771007a3c5c78e8469013e38ba01ec68b0e661dc4010830d08ba116422d8f3d1c6e0284785803d016a4d9c8aa87910f323a7c418889b0afe401417f87a8807b1a2c186845b0e661dc422c8f3d08ba38dc0508f0b0042006473d803d22aa0d5404e8e9f1d6a061c0858437106215fc27688d4886f503c8228891200a173c21b40a180420064050430d8d1610a439987711e4e11d4718802106191dc62d785a70852264c79187711e59264e4c98021003211744d6809f1c8126b64c984590b5e169c38487711e5d264e2d785a7084e3c843b88f1892eb11ac22b8f24915710a421388ab1e2e118478e48ab88ae11b4793487d8852109c79084571e590cfe19f8429084e21f4725845f1c9921f623584591ca90cfe239833e8ee31a6431444ed8ee216d42d785a70b72109c27684970d72511c37f89930c9e0a82276c427085613b424b81190c6e1fde3fb93c690d70814103875c90c70f945ec484f878e39a22c1c5831a8635143ab8f3a8ee3109c21584e90ee24c4a397c84f0e5e109c2c38d3b1a72406a428c119278d213e2138f188eaf161480d47218e4214942ac875710624e92423c3c70831207e1ee83fe8f53235405589c08eaf12d4213932e8d171ea44f487570ab21a2c418855f0afa1c8625a87208fef40c49a24733896a1cca3d4c4c10e651dc635c811925e11d5e29287568b0716246b085828eaf1d5c39987a9129e072c2c187708f53158426089e88ee3157c4f447578e6612d43b885830eae27a22c1c5890b06358c80d4771896a1d5c4f485891ac11d5e2ac8427085615ec40f88310d721e449e3811909d91d4e9b39345016a1d2631b84968e67109c98184910c6e02d4398d00726891cbe2138f208e43109c21584e7091e124435c8637016a1cb237dc4270856279c29484e7091e) (ReplayFast.packedGroup 6 0xd162f8861f109a212c3d78ffd068a3574650910f014606a46894345806a4794412829120dd0ce66b180b10d3e1bd4380870d0fbe080412787b1067234b46ae8d570f061aac6aa85ed264a25bc5f788cb10990ce62a5854f0672362c1a28f7d103e375219cc54b0a9e1194238847d06720d1440f8cac868b01d405181a923260d147b343399b0e36144708ca48163358c47580b1049f1c0446a40b18162358c45986b311d61d34696806106b2001c1279257109a212c42987af1ffa1dac8f283df0dea35e464a80350432209404a82d728d61f3c19c81910e1a37ea127c8eb11661acc69686990c3a162c47588b31a5a17c410187af049e44ea30ec6b312dd162e369874c849f358c45987b10b161acc47580b11a5a17c4003861f1096214c7fe876b23ca19641278de91aea324c01a8219104a1874344474d816223ac3598d630f6222cc2c580070e9a35d46c885c700c208da3a6c0b111d61acc6b1800711fa018447b874d0dea35e247ec8b31a5923de2f5800700c245ec7fe884b277a1d343808d768e9b171c11b40b1994223ac3598d630f6222cc2c5854b0962001c1cc854b074201c43a68d330822344c8348d2d1a8a3554695806b016219d42e382911c8523ae3d88d4e9197195489d46b39ac61ec4465870d1bca37cc23584790d66371c65988e180ee464a465cd630e1a3dca2c5c58b1b4236744708477119523862c58d9d1b42001c6b385c71b0217c432987010dea187c6d38da9109a212c3d78ffd236e443c67c8d190dd6214c3b5884b1ffa21343d78da1000e359c2e38d81191e329c01a91e50c3a209492e82188d130f0c92c458b8a961044344858a91ab001c2e385c31aed233e7dc847b08fa378a459cd63116634cc3448782916722cc69948cb8e1a367a459cf37086b10d4743481fa082207a2c5c70d0b1521b66c484771b150d162a5854f068a207e28e888a8cfb19f481a47df800e34aa3d8c70b1ac51e96148854b17921a7425547498bc6197a399c2fd17a51a6642692568c630e841d386cf147d16e600c856b01da16e41d0839920d2409c7f884048b73006426081c90ad6154c2dc80d321ca180e088901d072210122dcc1c9092243a40ee45b587b60edc2ab85afa872075a2d3c3610a99160e8388feb29a912a625e9086872f01649009221240d0cfe30183970c5109fe00a90fe814313fc792403d8c6219743ef88648033235400c402785ba49c200cc01912f613b42c1801912f609fc01340198b4e149498986b900321554a47888f1fca157c00c85a70a4a0cfc3d888fc8033169c292803d003223dc48f852913b64b8c989855f13761ae41df85550e52223c44c8fe90fce02842be4429897a12a2050c27f085212d405084aa8b4f109c00c896a814315bc2b980a0886f15549d244278aaa4fea159c557274a420c010417da38620c2021c3b30085028600c88f71296122c4ed404386c20ffa015c36f24e1009e25a843680430edc40f40198032010c7ed88b28033010c13f801907da0b0c20e802111961e92010c0d719aa12843994019804e2384159827f0b6a16bc2d384290056008400c85b9297612cc257856f096a05f404e80a1120e257434c89f713da05340468e1c814302844bd8427128623ac4d483e9273e14a49794427814225ec2af8043084e233c43680d70e9123860218fdb0f4a0fbc465c043079209fc2d788e10586094c9a49410804f232c01387a585663242013c27f0086009c3d288e1814225ec25e85550486322a467c0a112f612f4371890b0aae090a465cfdb008522ae1f588aa917f0dac83943718abe4ae2121c3e71af5009e021827f0b5e009c1f682c304a60dc4a0840278056008400c8027048522ee74a95071f2d1e961f682c32065156e7758f5505323a4a215c3ef1be10ace159929d00850ace021873f0592029439f80210032026c47082b30ab625c2021c043085612d4050897b117e1e92455c36b24690ace4b882b31175156e387833e89170fa49cf404389161cfc0e480432036156c21584b5014222ac4bd448b917e10ac25a80a1091625ea45fc4c3085522de3848f5a915b39dc76882651e511e96648855f0f4922ae4b0888112fd1e9601e8cbc891726cc245477187ce43523b0c1c307d22ce23abce8520b91bee2af886c8b0f4d949d2442b88560064213802701b21242215c04329a6156c213848f0c6e10ac19f8525014225ec2c384b90ee222aa2c3c8bf07861554770451587da0b1c209442b814225ec02184271312157c2aa83c3007a249424794d30c6e1cac44c87e70aaa10a4215857b0a4a1bec2c3851503ed183e1e591e08b97157c97b404384fe10a479b80a10986010c19f897b091712d44c489ed0abe2202021c54b00861c244c940438eae0e641d085b50b4e122c021860f0ca1010e2458429004200642138da30ec2109c6cc84291b42366c2e5800704fe17bc6b38da5008619c48f7448b8eae109c3d288ad092e122c54748ad8b6a169c42ec6970ca1122e81e848b1aa51e962138637092e2a3c1cc80210f4a455420247a5884e1d5c214885d131218fc26189ec8ec3027c42e4757a0ce09fe13f80a112f51cce698901b07320eac00382848e4314f4276449f8e7e17021b8c3710f1909fe24f827f084e1c84247867d0cfe3e32159c429084e023472982b31cb51c86261827e893f)))) (q (q (ReplayFast.packedGroup 6 0x32e403f915088ef001c1d3839901620c5c1278bd286cf0d14127833f0162001c1cc83a71ae236d42e383671baa43ac42687af2132340c272868086cf001c6b880b1068a093c035820b07320e9c32f85e30d010d16127806b067e02c400383671ae236d46e284770b161da4426859d22d2348430483448b3b001c6b885c7264a37ea2c5c00726f235c223bc0071ae2171c23b8dd486cf093c19f80b106ce1f7c2e3858b1b5e37042f790eb109a212c42987af214e1dac84c9171258a33f468e86eb1955162e6a085c708ef43ac9bc884c86cf0064035888b0c26082c19f861701621c7c89e86e50d8e1c5a127c06b067e02c41278f6706ce11f423885e919550d9e7b38dc508ea0d162f48cb0849f02c419f806b06ce093c105834508ee197c2ef8df50bd2001c6b888cf1962126c01a8df7247617ac8328f8488ef185c6ea85ef08c216746f184770f5e21347c28df70bf2367a23bcdd50c2e3df40038d710a96153c10b821319990d16003847d08ca11dc1a28d6f195a374c2438dd90b16376c2f58f85109a1ebc10b82131995162e2fc8d9a868b11dc23e858b0d26233c1a28d9c8d27126c2f48cb68b17082c32f85df08fa162c2f48cb48b1717ac23e80070bd2233c6518f85109a1ebc2c543679ef217a434c424f8416093c6da8f791b7a11c432f85e31b5d093e105824f08ca11dc238869306ce1b4c3a4865f1d8a3d9a3a4c5e30bba3722369cdeb1eca3732349c47108ee119410586930cbe1b4c2f18fcd1bd51b4e7db8f748d27006438f871d1ece37746ed85e321790d9e1278465000e17ac1b38f671bba35bc2728cff1f0a17b6832909886cf17b41b385e9911644f4051816b1d95093e2f683670416001c6b88df90bd23dd47b386130cbe126c2ee8df71bea17ac338862b0d2621943d782170426093a349c0750cba0a4483f45e98032001c6b885c70416185c38f871d0bc6139432f90bd0b7a340c2ce8df70bd24264338930e8bdb082c23e846908ea37e46ea87491b890d9e1058cb1197211942388cad0e9232aa035c33f0162001c1d58399074e01ac1b388cf0d261a642f6874d194632c465c8471195613942438489062a326c65a8c97051a1b4a3a6c00707560e642a583a70a9e11f423a8d711bf23714272848709120c546818df5051a3334369c2fb04ca2ee234ccdb508fa32a2349cca508fa362a2f6c007074e0e6435c8317074217b46518cb105fa11943a68cad22d20d3464e8327179d17b600383a707321ae418b847d08d235c46ea80350d3248ec3a887a722d23ff48a48d2086cf0cfc058800700d6358c69a85ed1ae2362c349863106cd17b60038ca11a5a34ac0cd937d0c62171c6a08d5d22d21b4a035c06b1ac634cc34f833f1ee6358c058833f1a6601ac34f86950f121bac2f6848e8f13344c6968d352242354a2f6c04d241e028a1b2c7f105330d6ca77406b867e02c46b182990fbe171c03586eb1a961ba41b28d951b0633dc2f6909903321ebc906884d07f2187c3a284c110d90d9669a806b0dd61f7c6a58cf30be2171c84c819905f6425c3d587af0fae21341b29257065211dc23286e91bbe37b46e7848709363d447c28e1486cf1ba46fd406b9a9634b43ef8d351a26171c0c9832700d645248dc936d0f661ed423b87af0fae42641b383f90e8a34ec27284c11a010a6619f80b1000e152c2a788d5053235a46b88d650be21e2434486eb1a2a0c9c035914923724db47fe8d6b08ee11944258ed31ada186c24d84871aea19c46b94789800e35a46b28d710f1234540c9832722090a6614c87898a9e1bac275429981620cfc3c48d3505322354369cd2d2a36344a14cc0770a960e843d284b5093641a46a584710da6360c6dd8daf1a3636cc2f8806b1f0a213442587af1ffa085c11a8cc705220a6486c8ce08da734b468985f103260c9c91387b51ffa1f5c42583650da60bf42438e111f0a38323d2c07723263dd23c4c0b1067e3dac6a08d351a9634b44218d12867f02c46b18d4f0dfa0cfc3c1c5e10fbd1a666da82fd1bf1178634c8d348893377417e8db0867f02c46a78d331ac61a6c19f87090dfa1bc42f08007074e0e6418b854f0892494c27586eb0ea2152c2a7851903d22f52224cd4f0892358a3a8c3a707420d3c6da8d8b263e37ea2f0c60704264d7c31485d9092d0cfe6a78d631a661a6c058800707320e9c2a785e11952328c384833f0dfa0c5c65c82fd0e9a181c31485d909cd1d3665d8ca907420e9c652834f263d17866a78d331ac602c42f047338c7e27aa349c007074e0e64340c3171b6a1ccc6fc45e1800e34ac34d833f0e1200d422485d924a61a0431485e119a235022f0c3a70742181c1a7854f0a9614642f08beb17b61b643498dfb1b7e36543d2819b1105112637e870908911b4e6d782fd1b991ace1af87508d330bf46ab4689800e1a246b48d7705fe33d2344cd0b05fa0c0467d461d800e35e417d8d0c886b48e485a8fa4868b188421a40b1816223aa19cc0611ccd093e2a5854f199a11c466440b19a66358c05887df049e1044386869f0dea0ce41a286890c3a028c0d481ad1aba352c689878919e51a262f8847d08d211d46ea8dc5093637dc3449243093a339a344cffd10963e142438df48c3b17c4658846508e232b4655849b196e18743d7884d1f0a3eea30ec487196a162e10b8489192d) (ReplayFast.packedGroup 6 0x34bc6998969076a0f649d587e91fd21f6c17983af07e6535449a42f384123b340ed83cf1d320bcc4b2440d99863304739840d0595131e2db85a9002e007c10480b50cfe257c34b87cf0fbe258c1e582cb12d21a3c2a28eef07b20ff4328897706ea131c04d94028d2f257c33f83f103f602d4105820d0f9e24d481e83e912d24eaca6287e88cff257c1ac820b041e0c843eb881f069e0d3433f87330412151405a8017003e02748b488ad0d2e099471c81011e661a7442146978412389c0808ed30d3a1a5c76b4733841202fc05a8017003e02748b488ad10ba0994713886d011a1cca436c63f1209217610582091db23ba471c91330f661edc3d7876b24764b147a78f3f0e06210e7a4869788d225b2347c2651d9919fe3eb886d0fae082c421868f020212d405a85b70b52082470f8e271c52328464f94030ca219fc3488e3b1c6e1f3c2e3909d230207747178e3109be45aa347c0b504160824436885d11061a3ca018ee51da61a444428f308d1f082c10486970d1e3b7c7668ef9110b23740468246910716dc2d4865090bb16dc2d48e3310ba38aa436c017003e026a421c0b5002e007c06d80fb108621b404d8e2b0d2e39b2436c017003e082404d90a11c4d210e07d85b70b52005c00f8651013625f431f8e38903f0e443efc0b503c21f3a3ebc7cf016a4b923eac3eb07964092206c3eb081a40923e7c95f0182243235ac2d70d690e061c088308f9b0af4a1e80f08f733a1441745798ac2155c29685788f630f6ca1a821e8f57149c3d2c4b90afd1e260a6852925d91df632984ae8ea314e4276474d8aaa1d26294814d07d24bb2083c77d020d1bce294857a8ad715ac93a46ed8ae60e9e7f79205074d1b4e2948cce8d8f155c9d246b187724acc200469986f606e2349c3b713d20082344c79111221f32340c4eb2652139a335cfe90b0119861ee83b30ab24aa232fc79111224f1c80c87288cab0f74782464788de10d2319c03500c23ffc8bd463186560c9c7b7461d9d7e0ca475d461b854223422d6c0af009e00622d5c5ab06de0b742d685a30695184618d9201092d17e6319860b049917b679c8e9301fe38fa2dcc7c904a115b61dc8c788a6b228445387910f4607b4260d3c71fa24d9a08ac4c1219e07242b585350a7a00ec2dc85530ada12b48ae811507e652f22f4d367268a02d431b938e8bc70fa47f48fe503a61ce406d8653272d0cf630682a9067a090200cc0191fe1143600c850c8bc300649b745df80324fe212bc01904ad049600c81248b7f0064a8445bd803250622cec0190d8d162e00c930482c300640b045898032466a2c3c01915a5152e00c866a8a5f00649e044f78032446a251c01928f111de00c917288c3006487240f1803203c222bc01923ad112600c9424888b0064a4043a78032413a1b3c01922810d8e00c8646869700649e543458032198219fc01927890ce600c904c84e70064985424f80324322126c0190b7900b600c802c848f17c403085c7006a091c8bd824d012a0d748fb9256849b171c89242478be2171c8c140b180c2497c19c409781fe42c2035c36f20e5016e02a920a8077016c6b186f31ac6016c058806b067e091c01d8d33074e0e841a7800707321bfc18b88d5012e162434f87451a5a34ac69a8d5d1aae128c1fc82030be2178419486ab1aaa315c1b189b70caa44ec3ea40979a5a1bfc1d383a1069e34d46ab82731a8a01f423d8ca1110a4554689912319e500ee058833f00d6016c6b186ff0de6001c01d83f91a5a34ac69a8cdb1aba1784033845680771bfc46a8007074e0e6418b83a10de60d3c6968d2b1a6a336c6ae8d57040617c42f0806706521aac04b8c51136e1ecc7fe822f0f5e44ec42587eb24760854126861b0f8200ec41c4247816201ac02d8d631a5a34d431886f31ab906d62aa858680d7093c058805b07420e9c03580b106960d146b1833f00b6091c37f8689036a3f2c1b341b5800e0e9c1cc8315036a344c56d8ca1031233ca1b3c00706ce36c46b78ddd1bbe33fc2f693bc86cf235400390eb109a212c3d790a70dda328c654909919350d2e6b180b1067e016c27186ff048e001c6a08d2b1a76178490d4345849e02c419f805b048e1ee41d083a700d701d403581ab014509ce6a084611a89093e058805b048e152c69982a926c1091e1d383a10c26433481741a380ea464a035d1db06a241aa02dc0b1068a01ac105805b0cbe178c00383a707320c5c1278bd30416197c2f1878280b700641b38345049e01ac105833f0c2e02c4003871f0e3a152c2a782731ada17bc224844508ee18442de86b10b7e1a2487580571096429c8b8932708963454651805b00d2091c1a5810f03463374078905688ef153c003854b1ada11246b4871709ca33d40cc90510a5d1116035836704e6153c003854b1ada1124058833f068a093c30b8399074e1114367851918c2418c38b4445803201ac1b382730a9e001c2a58d6d08920cfc127820b0e3e1c746bc86110b7a16fc2224449800e13c427b84f91af23f0c68a427381620d14127800707320e9c22484e5062a2f4c00c833f0b8e02c4035824f0e3a1c7c10583450892178c2de84e50c220d9c23b82731b620bec67f44778c3a36fa224c0b1067e171c0358367068a093c23b84490d1217bc87580571096214c853876b22e234d417e92c51a4e)) (q (ReplayFast.packedGroup 6 0x3bb42fb85b10b76145c19086e706d2112ca32436986d225a228bc2ad0a2e2354467451791e21444372899a8a230ee4156820b1dda17dc1ea829107ea0fc41ff8f5b08963ae41b48327128e3f7c9d64369855a194c1ea839106d23d34a1386750ce24fd437c890c889713c428885171e8e3cb403792610f6e201c225817508ca3d321ffc3f50772082c77683d511f20ca419983ff0fd23fa4452893491f30fc41fa83b907aa251c47c9435114923e62b786cf028a540a478c20b1dda16c400f80290b76258c1fa83f1030a1b9c75c8f5b0666272c4a3814d09f613fc4788f471d223cb2156c2ad1eae0ab4396840b1df90ab647b872d055923de2db85b121a10ab678185b70b620ab2477c3b707b61584657840101fa50c2421c3ed0586210a475c3b71ff123961d984a891bb0f7484848d587e22712467c9e10cae267245ec4bd1af51f561ba91388e5b1d443a2468f878a15547fc835786024032142c95f078a155410682090792258c1618285108a02d431b938c866b1af435d85a082ef05dc4b2890d076e08241ab83dd066a1f7c3f5868e866b0f741db801700520d641ba872d02860cd21abc965121a05dc1ee88a90abe1d441db81c107f2082c106820f04121ea439c86cf0d1e1fa43f58fe90f222244a078fd526ce403c3b8934505ee02d446787db06ea09841a783530faa0d5c7ae8391028a1d14a1f82950b022dca347c8a90f521b3c1db820b07fe0d64a0783530f3a05142c0893482ef259448688bd07e605dc467868f0d9e0f7445487a891a31e4441886d28d1f082c107868f069d233e3f587ef0f221f9c33488ff199e149c47c48cb89f64eb2462c527199d22f6105820f06ea4e5245dc3db264522ce3e788b8915b083c104915a8bc70f6c1dc85670bc64952442c87d1075220e1dc93e90e511f5e2b0908a8ee31554a47472da99e0ffa318c1d329ce4b1a2f4c5e90fd518762af87388a8b155480643158b6e16a499541db87b24232098c54507de0fac0ed8391041e08241bc8317062a04c4396820b0c3a1ba4052413182321ae400f802902f604c4978890c8c3b1dc4318861d1d7918c619986311ed91dc67bd86311d7d076e4af854507da258c396854507de24d40ed89648e5b15141f5896683b7076c0e183bf0a8a0f5416b824b0fca226c44184098aaa40b215fc561043d076e15f81db0a8a102494c83eb07da266c1f7801f005205ec474814b1d71102615f8409258e194c0ed854507da0fbc105801f004a03e445d466d8a5a4cda204c2bf03b615141f588a70f4610244da9299293a23ba204c8a70f4653542a283eb118a229c3d188a1038615141ea82d728d64a64a4e88e4857f076c44185550a8a0fb41f583ef07aa24ec4a2894712820f0c2af82d704960afc204888f0e5618dc3368739114236aca35466d8ca651ca204cdab0fb50afe4a0893b0b6e16c42d486510cda256c3b886570c7e38220edc54507da0fbc2db85b10b521cfc868865103b624ec4ad87d71281076e2a2873f11060fb42b081db1302265495c88a70f46535445e41db8b6e16a439f86510b621514868888307da10244cc81db057e270a204c6b90b6e16a439f86510b62151486883ed07d610244e9872d057e266a204c56103861514204873f07da0f542d885a90ee226c4291888f1fca1cdc93c86cf134a14c431487168ee30b5c1e183d507420e7ca358771114249e490b89f291071d444bb45459a661512339c7390ce615f2396c63f13a51516781854512be18fc39f897c8a8b34c481283cb078e257c4b2890d002e00a42a2814311ba047474c45458b6e16a4104837d253619447868ed90a8a1cb2436c9c90972273a396c2fd0e59217631f898e9087083410783c9104734c41d7481f8e8215aa34bcedd1e2a0bec34b47df8f222244a07927e8faf195c31f8f948fab082c107910c8e6718fc488470186fa25a22f4c791112217a21abc8910f220efca07900f1ec505de105820f07e605dc37283568d2f0bf4978468f86b200822dec16b22a5131e3ae9342881b0ef495443cf91361fc4021434d85f642640cc882283b718fc4e1409b92be131c106820f0412026c0ed8cc31ce2330473a834d12d20fac1e783af121a0f1c4b282fd288d0d36263809b03b639d41fc8e7305960fc41a6890d1f4e4f3a1a6ccc3002e083400f80250b7a25941b092e511b9076e04d85b10b52082c00b820d003e16ec1078209004a03640e4834d1a6a3b3c77783cf05960fc422b834f0b7a076c4b28e9b06023c443748f14879f07243ea434d802e009406c81c9013616c42d4820d003e16ec1078209081a25a41e78d331d9a0d34347867f07e2115c2de81db12ca0bec74c468f802e083400f802507e6058c2de88dd06c225921a6c20b041e0d3487183f30cff258c93b8ffb12690f3e00b802501b210344b4820b003e083c16590e3028a0f3c41b939502d624d44b983db0aca07ac7f487e9045d0f3e0e4867f03b60f3c4b2836111ba14ec0df467f87e20bca206c1c907d60f2c179c03b2049026e26382f3002e007c1ba809b11ba103470d42f3802e009406c82f303b60f3c1ba8965002e007c104809b0cfe43cc3808e408cff2374206c08d12d90bce00b802501b2072417985b10b5216ec107896307e200ec22b42f386e6005c01284c70522103406c81c904960d64106820f0596) (q (ReplayFast.packedGroup 6 0x184234847b1e563ce42438f51060e09940fc430780d23d2c750803f045620943d38ffd046a126c24e855a83e3065c0348f4b1ab635740f884d9224e38fc234847b1e56142c79c41f19e0201642f382251ab6089c18393d91cfa49147ac819700d23d2c75081f104f3449c71f41f18b86018401c861f046e212c42983211ffa1dac11a809522f20a440c381891d263adc0f88022832f3c040348f4b1d42356c7a284631c7e11f42508f2b04f23c4c1a681971db6016492289051eb23bac2e1916e832f01a47a58f0109423cac1a68f4508c638fc23e8ea10b8e065c8b78eea832f01a47a584631c7e128479582791e263a847a2819708fa41040db8ab0869b17c42f58eeb1eaa020c87e427989423cac0348f4b1e8a118c71f847d1e023a8413c8edb048e47fc1a68eeb0bd60c847aa82a9208d09e60348f4b1e8a118c71f84a11e5611f47808ea11ab6241477585f122ea1dac42991190b223d443378279090e3ce433a90dd1ea912867508f4508c638fc0348f4b08fa018c2508f1310021a1a250c0691e963a847a284631c7e065c01984a11db601649228f590b8621c2250c19726f9118e7a284631db6238479580691e9617bc25085c71d4247fc789911700d23d2c2f7804d22e2465c75b44a1809a01a47a5846523ea3caa231cf4500d23d2c23184650941118e7a2846309433f8c795446380d23d2c2f785e71e024f6473e804d1d4251b4735809f1d263bac03982030e963ada131d0c11dd507e62448e7c80d301a4780409790b621da042d22d1ea901a645b806880e3118c04b406980e23a4c2ec8ea11ab635747a280851c7e4ddc026882d1e563d5421080690bea07e424490b91cfa3bac04f80390152080c0398eb703d2042c8fe41f99aba356c9bb85d9230902167a280711d4200cc0cb80851d2617640fc869d09121a0c9298e7d1eaa3cac233922e83f33a4c0438f390bda11e40fc8f2b24a61a6c7ad41f980ba02443b390a7218248b477591291ea902167508f45032e00cc0388e9300ba021c0428eb7010201fc7958eeb08ce07e42f690c683f3176424486831cfa48bc7aa40859d423d140cb803300e2021c0a281b7010e3d140fc80850c0a2ac49dd84791e7107e6749805d010e181c04193bb1e5607a42f6846722b104060088f451d2619ec73e80fb0202147c0f48a10820319ec9ad86051af901c67508263002201e4038807d00f63adc71f8f2b1dd6062401981f91db63c0490e94f9116e3d144a18467020242bc2ea426384c60aae45b8f4484c735746ad82631db64dcc79588e91dd60164750895d1c7e00cc0cb84671e024874a7c9231020319ec73e80611ab64c840488f1302020c1c1558f38891b1b2c38a42639d42098c77583dfa0f23c02131c2631e56127404c8f3884c7257471f803f1ab6357404c8f3904c644b42338f45094224e2131c195032e256c78941f992ba38fc01a807900fa3adc795933b1e8a138c2708ea11eb2062408591f0816346fc795409981323d2c4ae8e3f016200d40308d5b1aba290c4b681011cfa014c057802d09a2154c2b790751e5646fc3b387a7012a25047a284e309c23a848db8f588163118c23c8f2b1e8a129c83a910109c61c3c7aa84f11d6e3a8487c8f12813302c473e80991c7e01c4029809e813302c473e8f01091a3d4433b85f10b8e036c6ac8d5b1aba018401a847b048e4d1c04c8f13109a212c42982910f5e3ff43b58825043245ec04a826304be0b5c1ef87bd0eba49643e887eb23021ad41fd8f2b028a06440a7807d03f23d14203850918f502c606d8d5912ba38fc030847b0202437c058495d809a51b24adc70f1e89253e24d8f54929748ec4a3c7031eb1251628f81e917d510d621a87ad1cfa16b4750494380f201f40f44941832e064475085ad1d6d0b9636f82e506a124f6267855282eb1c540ba871a92770b14811493989b2154a499c2ff032a2aaa0c0c01500220602492c6010bb6458a468c8d10cd1247e1ee855f2721245e144945d0925244e2c593a692230edc846490b8dca4442483c3b9286906361db87e90fd63fa43c88581031a07522c3c3f10b0d169e1d985a6920b001c904405b800e016a47fc3c7138123f60e5901091f30e6c712482986ba20a2478c075106d23a600392408617001c18548bf87d622fa224c39d08912356003921e919f176ca7a46498c924f6a3dac007191909a61dd826885df0f04177422d840608b23d9c3df26fd0e361ef9416870f0e1c1c6433b87be0cea1a5c3f1069510c602084308e030eec869461b877a403a2c3d43d0b0d095e2978256860f001c183444586de1112122c007048916f629d92b08b270dec4fe44498756112228bc43b0921144625c84bd17dd112e06d83ff8ade53ca1b4c03b242d0d0612993e28667201490089f8855b2fa42bd421587b20fe4148866f042a08346b18d61041e0ebc78182091dba0fe42d885a90b760b3c2ef83d10ea22594486868f0c3508561568657003f082c77683691eb6007c19983ff07e2258a00fceb9042a3c5400f844b11e1007e1a082ad003e00a446783f50e0205ea225c51112c508561b48f5b055a082c77685f704123b741ea8359065208cc3d987b50f5e20641ff83f307e225044ce88a511e23fa427885bd0fd21b6c47494e10086164c10a43ff86d23d6c4cd89c507fe23c21b4c2ad0416) (ReplayFast.packedGroup 6 0x175ca7580831eb23a44499404f80be3b6c027803f1c7e00cc7509131010a1c1475b87fb1eb2042c3c0937480bf3c0402f803f1c7e41e433d8e9301f639f202fc05b009e00fc71f80091e3e00cc75080410c0e3c0483c8e9300ba023c3b490430f5e0214789922b26ae3b6a02dcf0100663a840048f1f007e38fc79c846f00b6013c02090791d26017404884310ed1016e1ef85ec809f00fc71f80331d4206540c48f1322623ada01fc0091e3e00cc75080410c0e356c46a87fd1db6084c73e83df1d2602a401f8f3901fa3c043108f5500b60314132804e80b7174c3b9885f1c8e013e9af8f50807f4cfc7a8826500123c7c05183751e260bec10d403380d213c401980991c7d00ce01f8f3900123c7c6ad8087006e11bc0278eb700be00cc76d923f00b64934789807b1eb2063c2f685cf012247ac3b44033809e3adc01f8f390066018e03c8f128067002478f846f006e019c019404f807e3ce4303820b1ab6043c898807f28523c4c02d82911db6018c79591011e8a066c02783df1d25013e0048f1f08de00dc02e80ff0c8e025473e8767009e1ddc053802c80c7356c03f805b1db644c478980091e3e00fc79c846f006e021c1058063086a17b404993790ed1019e2cc8608807f0aac0808e3f00123c7c03484f111163cac22e8607267e3d441058d5b03d244c403f94291e26016c01f819b1db63a4c98c8066820301a42788099a31a467c7a286eb03d102160048f1f0e1e1c147a292691eb101a603480798e163d6a034c0091e3e2adc71f83df00d23ce42f6846f148501a61ef8e93156e38fc7898607007e3a1ca1482411e563adc0c7806880e34d5c780406980123c7c22e8beb0faa2ac201fc6071e26002478f8d5b1aba00fc795808328fe016c76d806908e613747a240699e02002478f869d0c52175c9318f58807f181c0048f1f006e117478082a90d3a4d5c7aa86291db644fc2eb88030d0a3d62019cf5900631bf47ad40098066015c0188e3f001242e47754009806600fc7a584e31e8a00c471f80691e5608ac03785fd0dd63adc0f48f0112ba00242ad80a3035a11347898809064e08e2034c0311c7e356c6ae9377007e3d2a018cd5b1aba00fc7a580851d6e00c404c8f2a806300cc01f8f4b00d23b6c91f8f131ab6015c0428eb706163bac08784e31e8a066c1048d5d08ce01c474980790b5a39f4018925b24d61d9c2788ffd22660c840c281f321d101c60348edb007e3d2c6ad803300ae021475b830b1dd617f42718f4508ce21247aa86011e0219ec9dd8e7d1e7200c40384085806600fc7a584e31e8a01a476d923f1e26066c0438d5b028a06f40428f2b267a3bac02d807b02023c02042c033007e3d2c27180691db648fc0438145037a3d14789819b00ae356c6ae937326a2139400e8eeb1eb2115417582291fb6050a034c0331ab635740348f2b09be45ac04240998c0a485c53c40859d2600fc7a580691e563c04302808527763ce2042c03300ae00fc7a58d5d00d23cac9a88eeb1e0200d42718f4508f241849a98f5480d300cc2718f4508ce018c21f803500d23adc0f48191088d01a604c8eeb006600fc7a584e31e8a44c4789808500d1026601984e31e8a119c01a8d5b1aba4cec2fe8eb701323ce424484871cfa3d4487485cd042e099498c87a70c6618540c38ffd064203ec9308e93052207cc0114099806a00cc2718f45267617f475b80711d2601e404c40858ba200d496282fd24a101a62728f5880cf16b473e403f8066138c01f83590c2e4584019403f80663c4c033803f1db5019e78980851dd6019c71f819700d21c347ad406980663d140348eb72082069483e807f068641b42b884df1ee1065e0c3937d06ea44f4795408580ce38fc01a803309ca3d642e18061010a061c0d88f4508fa441c92b40859e02019c71f8061006a00cc2728f590b86185c0428f4508fa495c11b884d06421c443d78411238a0862042c4e3006501a623e81911561019e0198059835a028a01fc5e70ded00ce01f8f2b00b23adc03380331e2601a47a58ea108c63d6492591231c7e068c775405980b2019e0cb80691e96170c1834059807e3cac0198f13032e01a47a58ea12496462c71f403f80b200cc789819700d23d2c7508d5b1aba00fc76d89051dd6138426c8f590b86448c75b90cd0c1645ac2a98f550ab63a4c24c80671e7208d433a8854807f065c0198f1300d23d2c750803f010a38fc02684e11eb20d5475b912303163bac93286131d85021602c80331e2601a47a580851dd607e4123408580663c4c750819500d23d2c84c87a70f0a065c889888b1d6e13c402f810b0f16056202cc0331e26065c78080691e963a846ad85ef0be217ac7958eeb1eaa2414889888b0c420aa476d8eb709e238fc823909900be0624085832126d100ce78080691e9600cc2f7834d1e5500ce0cb8f0100d23d2c7508d5b1aba07c4775847b1c7e09e40198edb00b2179c13a8905048a4f641128f2b00f601fc73e826d08d23a4c75b833d01f60624042447b809a06cc8c34279832e09e43838f5884f307c4775819700d23d2c75091b70f4e1e1423d827908d23cac820913d1116450c75b447b9d4246dc3d7884d00d247a47a5430789c23d620f8c1f11db601a47a583070b8e3a842318f5910f646da231c4e1032d0c1e0f88edb032e09e40fcc0691e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bb42d885a90b76083c4868215003e409413d85df04fa39fc4b28f53042e1a5c34787a706b20f5c7fe840304661fb42f885f72545018e7ed805f85a6016e02d83c9002e00941e580d9081e22e402ec7cf1cfd016e02d82f300ba072c49a405d80b616dc2d4805d05220b0c328805f00c640946a9863f12bd018e0e48d510e6618fc142885c80bf016c02f90250e82358202fc7411ac501760f2805b117216dc2d885a90b7652ec4b180e319b2336c812405b8b7616a42db83ef0b620fb4a5d88f7081622e449a896301c6195c74b40598aaa1ac201fcfe91fca2294019d2b5275900c62b794f300620b140778033007e0eb41b4403f802e485c0e480d911663302019c04100661b0401f859c8067010401985b3007f09cc332403381de03d429884cd0ade00cc372907b02e200b47f6805709cd00ce29881fb01de03d4020856f006641ec36e824d0a621334275803b09ce43a421e93388067133429884eb0672415a018c667008215bc01f8033099a14c415d8059227a00c49504059857614c437283f120f60af483e88f9072a0ea41d5805c80831334298856f089e3dc2019c0f501de00fc020805900b60ce42988033037e013494386e91e05016e37a8f0280b301042988667099a15bc83d8519222200c424e805b00b1017612d94f708ae1674313871680b70e841d59410808300ec02d82b10ade14c402086e520f60d1c1a184cd0a32127422783f1007e013c80b805f00ba208a02fd4f71046189c12682570cca0f4c346848c80bb465438b90770bba1b0412b83d280b714c426680410dca15bc28c83f10cce0ae499883ab242d0106333856f0082016c1d083ab0571016e2b780f50a6207ec266805b093a4a840bd81cd0aa5016e333856f008201662b79217266212aa027c1c9242d01062668531227a3dc4a05403f8cce50f401bc39f0742485a019c3391cf200b2018d13d02e5008e03280a90c4500260118f4b00123c7c01884751c7e116c795804f00663c4c01880091e3e008c7a5846d1e72116c795804108e23d1423a8e3f006e06ac0d78eb71d4242643d38ffd244e3bac01f8f00806f00cc789803100123c7c0118f4b08da3ce422d8f2b008211d471f807708e23d14780803f1dd6455404e8ea1002a42643d38ffd244e3adc287849d113d00ce0118f4b00123c7c01884751c7e11c4019403180123c7c0118f4b0b8a016479580310c3e0d34780403180123c7c0188e3f006e008c8c48f4a80b3002478f80311c7e008c8f68f4a8083008c7a585eb129d00c602c80311dd601d48aa8ea100823cac0118f4b00123c7c731884d208614847ac86ff1eb501667a280231e96010479585ef00123c7c4a286eb212e3a82020cf0100623bac44584f10c2651fc03a820b00123c7c0118f4b0b8a084c147913d1d0e3a4c19084d7007e3d140208ea10fe61ffc3ad805900963b6c84c8f1320823adc032888880b301d41059187005a05ac17192d280830124375802d0222147201fc2131d0e135c152913d0642184c1478e93111613c403a820b00463d2c8c6850f1d423adc0858065224e3c4c817818b05c60564016878700961ebc84c8eda8067449c7a2403180623b6c0198f5126ba3c02019c0311db6012c0118f4b00123c7c7808fe301463cac04f803320860c3c73e82770f36402c110403380de200c8bb403180463d2c02e884d001246ec78f4023804638fc0188ea100b200cc7758f1300623a8401f80231c7e1bac85d8eb6806300c476d803f00123c7c03c92151e2500c60188f450e1e008c71f80311e8a48a475b805b1d42042c0048f1f008200fc789818b0bca251a02dc0231c7e00c43918f448063008c71f805b0a4a00c4750923f00be1bac28f4031806200fc0048f1f00c63c4c7ac85cf104213c40334063804638fc02d8f2b007e00cc77580091e3e106c0314067804638fc0198eeb00b63cac01f80091e3e017c750803100c70d247ac405f9e2600cc77580231c7e016c79585fd24ce233c1e6803f1aba01b475b9371248e46749ef405b919e499c2ed8209233e181431494a704ad00fe0118e3f00123c7c45b8f4508b23cac01f804f9fc63b6a01fc0231c7e002478f88b71e8a1164795846b1e72469c73e8605267e3d441328f01240647d42eb80491eb23a84180821a8047018c0198eeb00c2002478f8037007e008c3db876b100e4c8404a8f45031e3adc8808066807f013c76d80091e3e11742378f2b1e721814038402380663bac03080091e3e00dc01187f50ffe1db499080951e8a063c75b91010161008e0198eeb00123c7c01b80231d6e165c219402380123c7c0118f2b009e3b6c8808f4524d23d6492691e31d41008e0278edb041200cc775806100123c7c01b882724c244cc75b82910642016c404876d007e0254750818700aa043c02f84610045017e0278edb00663bac030805f124a3c0202dc03304c5013e027805b0ed20176821805c80cf4304795405f9dd63d542ad923280bb00248f38f1e80b700cc77580091e3e013c01b93210c123d1475b91011e5600cc77592131295013e0198eeb00c2002478f803708ba11cc2378f2b1e8a3ce4880849d1d6e1c0c1938f5924761e9c7fe82310936156a01fc45d0d0d00ce30380091e3e00cc750803f1c7e016c02f8edb1e0241e434e8e9300ba013c78987ad08ba11cc3148f2b1e8a) (ReplayFast.packedGroup 6 0x34dc2718d46842f15542af841f084215ec41a880b042e275424088c6842f155421284230abe47741c2857b10622244394883b0fe20e2c782859f0b36165410b8fd310fe1afa0fec55f0aaa107c21081fd120223342bd8835101612044f241fd83fa08c44a9423583fe04043a8818f13dd03fe2b8841f084216141f78e5f015e41a407f80531e36143c78b4131826241a2119c73f0592472210ac571022105be2128423038615848ee412989aa05bc09491a883ff1d444958555116207fc48e87511256157c0808929083e1094210842323ba15ec0e188351212202c9db88d90902248a0ffc7511256157c10a8909020224a421284230caa47740cd835903fe236410b835f123206ac48d41ff8ae205948008d110656246a0fec5610469040611981fd121204040ff94c7123507f611982410ea224ac2ae81c303fa4e82120c2330ea2155449541ff8ac6109421081fe84670404119855d048208d60e1823484834ee4119855d046225241dc8555084a108c8ee838b211908e63f894e0846f0fbc0484235884610942aa91dc84671d44469823112ae158c3a884f1084a10849dc905313ba26441dc83db0f62538405589ab0fd226fc7f4881b13ce07ac0f6850113a2051406d86cf041a130c33382df205108c6a4f813303be4b941c980cd2512027401683910a7614fc0fa422587ea020c0fa421b86ea0b4ca7641018202237a10ac4250846070c8ee42138796005a080c213029a0404484814f12360fcc9e9419b87720852080c19b0aba084c0a6814f0202086c20f8425084615541dc91dd042a34dc6a3818b09c633c210dc1451292271c1f991f2841f083c2a9421787660d8410ac42508460ab41c591dc82030f2c2028145029a04048d689368203040403e841f08423c5c2718f248427066c21084250aba140c3af88331c69083e268808483371d440cd892a841b1d14150419b8ac61d44106819b12ad08363a89283137e082c4ee882913a20fcc1b083dd1fb626442b1842508424eac3f4881b27a6140a105c3cb07de005a088c3cb07de0442104c73f11fd07fe1f186d90a021d7c96e41fd884a108c2b1880e83370fa40cd939e83f31d042c641f3a42e13340e781cd03e605a422892a083e701bc016843b09d107c62f48400837b00ec2a940218fe200820d8c123014d06be31b86a083570b74a50419b8f3e1d7c0cd41a589f63a9a0d1c425084621f42a3419b884a10840a68502832f0b741b794d100e248d20cac08303f906461ee824b076a131a028c25307260b8c143893b00a200b20c7c1c906d1062621184250fc506161e2904a82f701f483a4177871209842d740198ae602140bb83a1073241a400c840482ef0724301855282e70ed446e405580aa53e20b8c7ef0fce1fa47f283dd0abe1554339805882d715541dc88dc82c31aac8e94017802e1bb20acc017122504c600b85ac824b005c2fc4115802e16aa088c017074d043e00b81148033005c00c4101802e143207fc0170bc103c600b825681df005c09240d9802e16fa062c0170b3902c600b8d088153005c2c540a7802e058204ec0170b11026e00b854a8133005c2974093802e13da048c0170945023e00b8476810b005c2304083802e03c203fc017088901ee00b836280f3005c1a54075802e0d12038c017067d01be00b833880db005c1394069802e0932016c017005901761d988dc80530f9c7fa401f896e220200bc01f041e01c40348969117234cc00b890d0ea201b44bb83d707b2259c4b1809b11fa05da00bc01f00d225a445c8d33002e0f541eb805d00dd005e00b8fdb12bd005e0348969077210043f4801f04123b347818d2f00e2005c106802904ba01d43ed824b04be258c77d83f5062a1f3203ac8b90136259c00f820b1dbe3c0c197832300121bd4777406d80d225a400f82090ab21d44036897712be538476680590fd609941684071926a007c3a889770aaa01c44b481311a66210c33f88b880e3070c00f820b04120f6c1dc806d12be3b3476f86b10802097c3f487eb0eba3fa42c088b9065a01be04d896680db0ee400f82090d62100431b87eb108a141c1e8890c80d3007c1068209026201a41e48fdb050e02d448686370e6101a600f820d0412453c09840678abe0092031c3e71179017e1f38555117901760e483d12049016e2b087b080673f947f48567006607aa012c4bd1101007e00f805b0e7e22e400f805b004a16ec2d485b7058e16c4a5d82c9058e258c49a81c312be092c1e180e30136336466d8967071a1e3c9e7890d0796409420394d50f663a2a012c01f00b60fbc0e582c91172005c0128d63204a0f2c02e405b92d2017c2aa8063003e08241dc8edd00b60b147ed890d12c60f64806868f1ff21ae44b281191159016e02f83b90aaa018c45c809b12ce0f5c20086b10fd21fac7f2863704163bb41dc820912be016c19787a880bb036402e405f80be25da031c05f12ee25a42aa83b911ba22e400f869f0d2a017c031809b045e1fa47f2934f097200ec4369279242e278a031c8b909720ee400f85550d3619bc0ff825d07ba1ac4200900d0fd23f942e4855f0e721ea42f9862b05061aac42b8859107a213421184250c323534407405f8b1e007e00f897c80b7357c76e927b1ea5007e02d872d00be016c45c80630ad60a8425e896904123b746b18d610416)) (q (ReplayFast.packedGroup 6 0x30942af928305a50d0e19884b906f21cfc94a8c4716ae157c1f38c1f279e511c97b878f0d7214947f292730e2906be41788311fca224439c872b0ca606ba198d28307de2c641988263068620bc7f28bf306e22f2a1a1c5552091098e39f8262867f2ffc1218c248663157c97a8bbe86171cfc8e442638592211a0b0cbf10aaa098c522830b0522157c5b6833107b60ee425481610e8a2be44f88d611ac61acc19c8c77184a404c0b88c6682c30cc45228b6d02c2326419ec4b915e50ce6002855507b654b4358900d0fd2172431d8fe50f524b1c35585f3107d0586522826306162db4198855f02c20b1412e8555148a0f6c1dc84a9193212d419c80db1d12501c11787e91fd23f94478863086730f6c2aa81d325161e747f487a311221fa4453877129b6010c96386ab0b92025e8a280970d7d05862aa83db077212a414886b3193212e44428e35183e54b4358900d0fd218ec7f48fe5114a1ea496385f30cba45940b0433184c62f92197c30f0af90cb61878327800a0f0c1f485550afa221c41788311fca22449d6902d0e561aac2f985c90c7620fa187c4b918f50c2e522830b065a0c9c187432d95da2b4402dc3b900b50c9e7ed832718822cdc195c8ef0b690c9e1f4855501c6160c195430f948a157c187831907860c9c576805b15a10c9e1e1832706420cb44d18c4102e24a0c617432d87d20f0c2aa87b101c60cae19192ee864f030497b85b5064714b463d432196a2016c59b431997fe160c60c430f948a0c2e2aa8ba707722374158c4b91759098e5f88a4504c60ac413283ed061e094c16187b906150c3e5228263056209942b08bf3004a2efa182cfe5275a1b3c7f488a5028a0d4c11d927105c60032179c55528662d7416fc4bd22f90b4e0128b5d060a4bd2158ca4504c615542af82b1176a0ae425e83c91fb60b0c2be8b0705a3227441842b18e7e49f42e0831884c7291413182b085770b7494f42b185623f6c15d42b18abe0ac4187855505a2313c59b84bd1d1a15f4367882f10623fa43c888a505be22540a282d285a315541f486e305a10ac6583855905e5098e522826307962db41588ad107ce5354071928b0f421f1c7ed8ac30786092c3b0829b0e7e4a341978ae4856329145b6826307961cfc946817f1d72052c5ee426384c60b2418c82b1151a2b4456194b9279d0ac613182c906321554158426d86d609b2158c73f056205fc16f8eb90f3a052c3c88b4b25f23042158c73f07d60dcc9468bbf07260ec41e3927105621e3c59b8895185d0c662af8aa1160e2df497b852d17590c5606b872e861f2b443718af8861715542af857d060f12f4182c4b919090bce5c5806317690b7ea6a949d1871068e1e581a285a722ac61742bb8abe155415c83e90576009457c8c4f05a3038c977852d19090aee5ff86e318490ae65be802517690ac61f481c329aa038c125928b0d9e511211ec259005901ee455851b117d01461fa816306ea0b9411e835100f60142155c17f1d590aa6a888898854b0f747ef92b8851f0f2c6b19484850b0f1446e427d82f61a8213dc8310d8615ea13bc79104ed09e63f5907084ef00141e28559278e075c08580390edd09d61f481c31fd23f9419887da84e74d9c446934484db0f1c16e929f04ad05c6002856707d20ecc20087e91fca1ce439b85f30a8a01640b886bb0d7a459a132c2c704c71cfc781425f82e208ba12dc2c306f23bc212bc79d11424eb445286cf028a22aa123c2c903471cfc18240058346157c0028557084a108c98388310afa12d40e0880d1132091c3cc825b03ae02d412b425b878a001212bc72b0c6e1252126c6cb0631091e00281a30aae070421284230abe151a122c6e10dba01a2120c6e5115508d61b99016842f072c1b441ff8a6607ca098c3ef0ae204c42c241fd8ac61ada0efc71f242d06f61ba81b7837205740b3800c800b00140d1c75112f1062626685710379044626693b481ff0f3ca6d40058aaa00140db89290aba044448480ff1262062425e81a30afa20bc7f2837124f22454a1b891a836f0014088890901fe24c40c484bd0346513c9db8915123a0f646bd4111800a03fc4988189097a109421181c30ac204420c4c005116103fe00288b1000a03fc4918527125200c448a83e70abe13340d184b9036e06241c281c312124edc843891c836f0f9c2af81a3000a03fc29288a10f3a1cdc15f86cf21ee24220d1c00511b203fc296892283371144006c0cd01a600b2002c0ff031e001429385290336003447d419b800a14a429392830aaa0f740cd88fb1fb6107c69b82291a5204cc6788357137900369dc89d4800b157c2aa8423084a00144a981c3101e1f8c3ce888f1fb6263429189f5119a066c15f89d9093e269a002c00504162762002c3dd0336068c480841f1a6e0034002928320a604cc1148cf11a5247c42a241a38a5a27920cdc55f0aaa068a0b7c1c91d3a077a057c0af036e14fc023802c8053092c0144111901e417200cc0ed0031040632980db23f503fe08081ff046a15540fe80ff042e04440b788da8223085c2aa8571260223cc0cd811111e9066e1f1855f084a108421191dd1e0a066c6a38d3d0656143c68842178abe1554212842323ba14dc6a340ff83fa15542af8425084605bc10b91dd0aaa15ec41a880b083e108412080ff116a12044a64241883e) (ReplayFast.packedGroup 6 0xc3c158431987720cc420087e91fd215542af90870972526c5d681ed064203f42da4263948a0c641ee823104c50c662aa825d045e1fac448877129b63f6c1ee833f06790c3e15f831913460ce2131c555077201642008637061e098a1a1d367016a530c02c433f80b218dc1dc8401061f1fac3c8830e867b1fa47f285c90cde2cdc493855f0e6e1ce4197c6ab0cb61964196c02322890bce1be878c8573405414fc89710710256006903c80c30584030806f012a0b1c94d428187920df428a4105858614aa04ac161148a0254644810518464f349dc8b5a820b0df41f683c905860cdc46b8bb328662d6a04ac161148a02540fd93b9060e0412128c7c906ad04162aa855f057215f441788311fd23f943c88891020a4f3c9b393c7268a40144c58c25016e02f431e86391d1a074c45292c70d5617cc06f810b06860d5a082cb5d004a2ca204ac55506fa0fb41e482c3066e235c2af8095113a20c42be84bd05e62ed204acb5d05be2c1a037cc8100c2291403780951832423c5d385610cde275c148832c812b2914640908f174e15540e382c50c9e2d4404a8507113a0a041cb8496812b1584418832e80df32042aa89d700c20a440b08a45190612f40fd8ba703861584012857d183220c441d87911fb62d441e2818526ce4f1c31c80b7017a02541ba837b18d6316c1f0830d05ae046c43a87e500ca01ba04ac5550ac215f4418879126ce02d40c28637078a0a4404a8c5b07a61f7a04ac5550ac215f44188891200a1ae43c893c70232061431c83c5107630640e189d7079a4a7c95b82d518d60f8418688750fca0194085806f86860942030c06f00c22fc4522873f09860cfc79d4061948a31046408105174e0afc7f4882f0f421f1c3bd879d11221f0407183e50ac2070c0b08187067a30641e1824b053e0a6c3ae85f7078615544eb87290e5615f42e486ad0c6e18ec25a84b9069a12543b680b504ce040c01a806101290cf65228c41190204145d382bf0f3a1e44037864f29362d44187d3ef26cd04160378161148a32042af8105183208c45a8830f25e9041662083e71902157c2b98104832f0f340e582dd02c60fcc97f946f01de065a082d49b16a20f14082406f867a01bc1e78a4487a7517424b43cf879e2fca037c16107a629146448c4d0cae0f9c0558c65077e0fbc0e58573298e02447f7920518ea004ca4f80db05ae2d6c0e093cd0f76308c12483c90a7601bc21d84e900761f2a1e9ca4517e6155425e824317950cf66408a450aaa0cf21e7cbf11796218c5b643ad87de024409780d11cbd0eae32e886706c50ea62e483a78d7e21e41a543a18db620641a5439f8c86008e42d8362800b00140114335800a0cd21c6c0050a690e2e00284c0871300143a7400f800a003a1c2c0050eb10dae0028746801700140054363800a20421abc00510290d56002913a869b00142d0434b800a204a1a3c00510790d0e002875486830954054433187b60f645c54323811a52c2123c3c9048d08b604686c884271d04a4641618ea2022e52281610426022c116908f041908b60458af70426320452280ab18ca0d841dc8c4d07b20fec3f58791045a2d6c147c559112908b60458213148a31340b0820d0ae632041dc8af707b202ac632836107f61fac0e5949b1846092c261822d0c6e4e1424780d3007610e42a9893d041e02648ea422d9122536c11690aa802f0f4400b422d8a8609a2045c213148a0c8c147816106620d1c0b5908f0115071e1628340811729141a584b90ae608bc3f487eb0fda1f04448877b188e00142aa94db0c6e4e1405a86410c761dc47f283b907b2092c13382010abe1ce439b86530cb61aac1a192e9102607140e380db10324b6408186db011608b21a5c4b92936307a1a3ca45060e0d1a1a4c55502e50d1e0b5833184262f92082c30f0aaa15f44438831106a194c448877b25d21cac06d863727de0412169c08304b10a3e1098a450aaa0a3c1698aed15f20ee425e88dc85a7084c0b08a45051e07ec169855506620d1c19ecc4100c6320a147c213148a0a3c191caed0772155419e88dc851f084c5228161051e0cc412e8323068f1554a0483c50abe0f74a92842711ba08bc7fc80590fd206642e48fe50d6e0a0c41587a88647157c1918345a8764d9a191c5550f2220c4191857a86632d44213852d16ad0a3e14781fb06624f3c3c887eb0f2a1f0c9c5863b288e17243c780c1078a07042af822f06863102198c3c50aaa30645ff83d90abe42342968c1e851f15545a88263965205cc25c8b5684272fc410981fb02c108ce81e9027025603340548224842705845598a4504c6084c1198fdb060e15542af857d10621e44147824306610a3e633866916b908ce1098a4504c61cfc1648233051e0cfe25c8bea851f157c2aa857d10621e441478331966e19a4617428f8aaa0f9c4438653295d084e522855507de0a3c198821305a50cc619f84bd18490b4e2af82d2851f0fbc39f828f148a098c2af833109722d5c0e083c5183e4f3ca23938b01821e3c3ca85c90c761f0c6238343800a3f941f3824b0fb61ce439b8267040e1abc32d82f527d90cc62af8a450aaa15f4418879106624f3c3348c08866315542af857d1062224459b8b2907ce0f0c443872b0986194c2b9863729ad098e1f78331097a12e41a1826319090d0e19884bd0686))) (q (q (ReplayFast.packedGroup 6 0x12d4a53950f0c4e189403482cb0c6a1a941d183950e16506a101c3d70aaa0d7c7e983fd110603f63f487eb0fde3f943e087e701f9080629687a4833715c40429385033612b207ec5c9077215542af87390f524e942be865b0cb21aac29686bf10e621dc1a3885b102e08141018201050612fc96c80fd04cd044e0898ad718a614b42134113839615d4103835f1592282483887e91fca49e429081130115081e1dc855529de1fa43f58fe50f2249e4235852b040e2fdc52b92e7165d081e2aa83b929de1fa47f2927908d60f5c1fe88830b92081c4c2855f0e720cbc3d44207877253bc3f48fe50aaa49e42ba808b0fd6220c1eb820707f914ae93c8575031e022a103c5c90772092c31d855f0e721ea4103865b0d561d7435f8873068e08043da9216840f1ab4103855f0e72196c1d345218aaa282428ecabb02e6146e25c8ada8a335134938451582ba5412288c3db0ab24c8a1c3c0db070d143e21c848e822f0e4c08b450d830243b2008c0110285142e1ba94aa8a130b8c09392ac88473fa47f2856f0845141e5eb82d717bd02a621d80a88a0b0f74a164501840a081c3ed44f7878a0f0c54044e98cae19e2215c73f0855139656586d915a11386313864d0d5113661e2865e89ab036c3be419186b60b5c0c844a3a7ae195c251438b82160e2a263c5550f1113062aa94da87c71554250414f8a52157c1f186d9029e150478244998abe1e3c3c887991fca20c444d92c7298215f20a7d279029e1262253c7f108050d0631583a886130f9c96587e50da21b5416d4071879a072c1f9836f05ba4adc595831728de518c18480710681128e3d188a70e7512862ae86f2893f4f5c607442986c210a224ec52905590b6e16d834a86830d04854401787e6005a24dc3cd05770dbc15d44998db21412076c0ed0151124e1e59348891b0b1c11a44879872422c5c543518db23c121a7c71906a20d3c241c625285112061f2878882ef0f74a7283b9233209d40bb9344831b12dc2bf417d876e155c2b083db031a15ec156817d25d911f625e92f488f715840124477876a0ecc526430b858e0c2a0c6c3b708ee0634988878f032619aa23cc391113911de7ea83b7031a06649884475876a2bea239c1c10f2e4b9a154c4bd0552148a237cf2f0d3e3d1a188ca970a5a2e220c5c56f225d05f60c5817c836304bc0d8418d8aae0632184c311061111b638e893c88d700dc131411587e20452234c3c50fbd118e1e2868888bf0f6ca2b441f8aaa107a080c8a10f3a4b1c08081d2873b023408340b39fde0e740594433877e060a20fc3b9055900de219803724fa10cc01b84cd05860f2429880410f1a4d242b783ed0586094c37a846328221464253845e806f11a4219841f05920f2401b446988661cfc20f41ff8ade00ec0ff44678cae26b220fc113083b15545218a49147612dc12144199016120a209c2fd1d490ba611d845e84ab0954059404d809a0124274428b8ade07fa0f9d4fd051500de01b84188227044c20f41e7a68a1cac1df8b44822714c401d81f308660ba41f682c304b6094c39f83c901461074209934906b21bd438581fb022600ec28885550abe079c82e4113893a15bc08985510a31079e7978d431c663cc41d7847d05aa2f6c55881e716d5107620e845f0c1a1e34231c3730dea41f496b42e988661cfc01d8511262a0ba20f9c56f03e50ba62af855505d215f4088882e8483051412042e996c6090c5b841138ade044c01d83ae82f308ec0bc915282270ba428c851d08a2044a230d0470e121bc430390590a3d10ce219841e88af14c4088443388660e5c8e0845708650d360b292fd01de0d3222ec3d707b2296222bc0a302590a6636682988103133428c808120f5115625e86fa889b12e464c4447a76220ea222c7eb055d091629893f10a621b84122443d887603542494435898612aa219c4210ade3f6c26685310082193c261848f007610ec21c81f30836050c07886c109d510c606a8916884b3fa47f28423a8e2074a210d1c1083f00ec6b09216849f0214127441b839a538a127c24f019e00b2203c5612a2910161ee882f1fc220ea0d5c36f0355093e127802c87a74a9c1e9440387ba010a083c1070afd0c26003830887bf0f741f3911483ef021426a916b03ed0f3e22786e10a3d06561fa8194848b13340628245053310e4273424f849e02ca0b4c3b3210d057e1d9829881a305a40af40cb819603421cbc4cd0b79057e0af802c86cb057c09181b886af0b2440e434d8a6e1a62053d2fb07364bf40b280ed014e06c4969433f8ac21d9415f431f8f820ecc1ec824b293251aa068c0d10059003e18f800e867b0dbc911433987660d92198c88b09550c862e4832c804320c441d940f00410c16091840485cb1cfc95e403387e20dd401982e5060a432c24a41f98a7a07e218cc3bd03ad098e030872102c1018613183f900c10c3e09b81b884c72fc403083b904c60a445228555061e157c1ee84a900b2151420087e91fca17243d487390d5617cc315865d10ca21a41aa8819040a254413a86da861f07ec13142b1844a1524091877884c729140308263189a0ac42c18bb28563098c0308161148a083462683d9148a02ac6328573200231d41ad823116b6156437c888d0281098e03083b902c229142aa93e10cde098c19884010fd23fa418c855f210e) (ReplayFast.packedGroup 6 0x1c92089c37707de14ec3659393200621bc902809e812308241f782cd2055001e8058a21012200dc1e68007016315d419440918aaa157c1bd8b25049605b41e18b55098602c45a3834d16a249e4450889108121cac35c86370226024409a829d0e6a0c6a089c39b0722164a058c3e705ba4bfc5db939501b61b3c11587371fe60a6a035c12d00e202c40359283151101ae0588129027601ac08984548a431c4c90e8e3c88ab098c29483e70aaa3b8c329813b0032532a1c1c20f299501ae05881290aea01ac076d2e3011501ae1c185290276053c2aa83e700c64b2c7718be10d9e194c1f9836f00d642a40768520870729dc1b888a111223f6c2918a508253072c2aa83691442018c5aa857307ce2d44294814f25963b8c5a386cf0ca60fcc0358e870869044ea5381290ae2044a058c0b1250629fa0b6c63f08a902c6941821706f20fbc0b6873f0162211a0b6c2630a520f9c2af8379078e0fbc71a882f10623f943e288910e6e18741af86cf0ca60b7403588ab02da1554115852101b6021459586b9070514862b98a35096507865128523143104c68d7813103c1143e2918ae88997118c64144bf91221e441e29367278e1cac05a81190c6e1842256d27915c109f6294810c8163130c2b981cb072a1b2c13e917f0c96191434880b10e25127604684b9021109f6261857303960e54a65827d22fd120e1f385571dc64b2c32c865b0da2157c97b848286970d2c1b184cb0fc24772241c55f0aae15ec41888911dc607041e281b50e5221ac190412d825a085c1f3855f0aae0704131839f1dc64b2c2bd86590cb61b444188891078a06d4394886b07510e7e13185570a52149c57a80630d8504b60388217025a0e7a230c4c3072a4ba421a817b0d450e7e1f3866f0aae070413183c508c2333c77192cb036a20c432c865b0da20e7a230c5290a4e2b04229c64f098615cc0e58309872a10f422992e8821b0f9c12583c10aae07046678ee3259606d441788311076196436c86410fb61e444358309021a0752096c3e70ae6072c261839525d203cc21a82630aba0f042ab90750d9604b422e8525199e4bdc0d7873f141911762b981cb10de114e01d820e825b157426185570a521b4c0da81af0c6e04b441b9384873f224443587290b920e7a1fec4b925e90f5e41883cf8a5a15ea1d3d279159504e61e68138874718dc0da43958cc611b404c806d0a1d0636296818c86bf0dc45f0927916b90d562938a8a864b155c2af8ee30d6e18740cc8c2681fb155c192407184be01c2078c3d70aae0edc25440ef859e15d4952407181fa03c403880ef17ee025c2354343a98e30a204bc3dd0aaa025a077c0f101fa01c42aa8a5707ba3f5c1188b2e80e303bc0cb81ab0aaa117403843298e8a04e2077c0ef14c2300c2aa900b16760c961ee8fd681df06ac525837b01de098c19287a924f21b3c5db8a58864b0f747f294e481df157c1ee8a4b0a6e03bca7241ab87ba157c2aa900d00b208bc0b585c90fd212e47f287390f5218ac2f986ab0cba21944d0835482730dec29d86cb0b260db438d871505c2517a038c3b908d61574846900d1d4e149c35c86d900e229b204bc3b90aba025c20040f1835611ac2ae825d07b215548388097a01a01643f48fe50b923a9c39c86d1012d001e261857306f6072c09c880528ce14ec365886f09d611b4a308007049e083c88e845301e106ae19281ab149a41c43f48fe507b20164320863b0aaa4034461855f0e721ea432d86ab074d0c9607e81ab064a30342aa8fd904622d12192c325046203f2192c3f903060abc3f5879107b20d0c0fbc16b09722d020d5c0fd07f215d416c81ab0abe0f641dc82af0fd23f9439c87a90ca61b3c2aa837b07b2421c84684b50a4a15cc21a84b101e641d483b41ab8abe0f6429b83b9055e1fa4077cfe50e721ea432986cf21ee153ca53853702ca0dec0e583cf299601b407781f72a024e1207ec25f01f9066e3658fec824b155c4884113898602140cd92e9095a192c09240fd81fa15d4089832515be284c56a81ab07b2022c1019088864b15d41928ac90356022c4428555274a149c5674325864a282422381ab0aaa1b0c9d2432587b20ee42aa90710fd23f94192851b11b90c9602c86370a8a1ae41f983f90aea0dbc0d580710116157484484b50e721ea432986cf2a1e48d424190728227044c51d811301fa0ca4192855508d62fdc0b9832f897230b2194c5750356022c192c52907ba15749cd411381fa15542ba90710fde1f9c2509301011503f607e81130aaa284c1dc88dd040712e457a411381fa2f8407e83f9040e11ac1678fd30fd60d7c1eb83b90aea1d146d5886b04060b2a07ec1130772155407e8a0b11ba12e457140fd87ba044c5e290710a8a03f402c42078aba0f5c1dc855506be1272089c113040e2aa2165c55f07ae0ee42aa83fd29de220c35b85c90fd218ac7f287a90d561b5c1d5420787ae0ee42aa835f1fa60ff444187e90b923f942af8e230d6e1ea429685f30c561aac35f887313420d1a089c3d70226080c10383250a8a109c35c852505962a9a192c46b0db23a9a165c35907ae0ee42ba907104961fa47f292790f52022c3678329064a1c5c38a87db0d3611846bf420787ae0ee42aa83f90aea0ff4a7788830c6e1fa43f786b91fca1f9c2af873924f215f4329808b08d6)) (q (ReplayFast.packedGroup 6 0x70c0138fdb165e155c2be883103321f8c264853b09b1066600380b11706158452b8c33097a022c013811318563f6c59785570afa20c43c89367016e061431c83c5026220bc7f493d718520fac1be825d03860fa42dc8518826311ac045c0b117ee295c00380b1170615844cb80250115044e00380b11706295c2268c2c81f704443c740b1804e001c0588333253a044c19983c708d604c407d81978576095a07dc3c50fb20fa42af855514b230f425e849913f215f40c2888710ea4d9c2168c37106a19c407d8527083104c623583c72772087409841138666157c2aa83c708d6044c2be882f10623f9493c8b8520160aec57e41518972312a081c4bd020502c6013800702a2065c0cc83cd006e02c433782190356087616e8592835706ac52c42198fb211aa0ccc00716c5065e1e68b870d960db41cb83f68327241c9eb41518666009a0a0c5610aaa06d42bd882f106209d43c8826126cd04c63ec8b3081db155429184b7252101c6032838b03a900e62b08fe9054616040f681410d26054401c4027804e2b240038b830aaa01c43a48c2e80e3009c0388007170615844cb803714ae2fdc045c32f064d01c60138ac9000e2e0c038874d185d01c601380071706158401b8a57004a2fda013c131000e01c40138a970e7e0f1c0458ad10fb24a34565408b8ac2239c3378a07006e2ae419384b9159d01c60038131011601c4013873f06f20f1c0b085550f120f5420b408b80e21584013873f06f24b8c045852d166a0fa478a8199032644da045c5550ac215ec211882e80e3009c1e385550abe086439f83c725c62e2c0a7928d1709009e0388a9706f2009a01ac1190335009e2aa856115aa281c01a84bd006e3a342be84e5004e20ba038c19701da01c4296852901da0f1c2ba846b0116087461b82570576082450d421d8a5a1f5c3ce8463166901c62aa85610af608741158070843b20bc1bc802681db15d410e852901d908762aa9337043a08ae3a4846a843b15842aa857b105e3fa41f48f05114a1b3c0a288ab14b230f40128bf8804f0fac01341978abe15541e3819704332bf410c83110af508662af882f10623fa415d8463090e053c5c241978abe2e3c515802527aa2dca038c5550ac24cdc2bd807117f230f488488308263001c0988acd25062a0c54b832b140d05b612f8acc807300e40024131800e4a0c5b1813102fa2c3a098c561166615543a48c41187e118c1eb4129857620c2089ca2b097a2e3a081c157061901c657e8cbf166100d65038ad5004a2ae2014c5551e1d001e014800700e200d46158a57276e30bc2ae810302262cbc2ab929d186612f42be882f1fca49e41a14113800e01c4014803518560eb4081c071000e00a401a8c2b276e30bc1f78a5717ee040c59792f90f1e1e647f2889b06fa148c619873f295a0e4c28592791851040e0038071005200d461583ef05ca08aa01ac1132016296c59985570abe00d45fd819708d630d41ef86d91d6212e461f403583964f34a2392f525ee311435c84b50a4a15cc0944029800e2f0c0148035000e0f1c0818a0715aa15542af84bd04162a0c9e6857d157220bc418846b1fca0aec1d34103878e15d40818a610aaa04c452580371fb6022c50d84a1029e20c415d8a588263155429183c311321d8c3f3928314360754250811903362912081c20b078e040c01b846b0a5205b44188b0f0576053c5e24103839615d409885290205082659d8067163d04c62ba81310aae4e94418879125f20aec1b48bf9029e022a0b6c57f097a2cec3698c4e82632cec1548b1e806b001c014820914ae2b242af820b165e085c6178529029e4bdc614824717ed00a60038071178d006632b8028800f001c51e8035006e001c10c82630032017c098852702d9006600c803500e2001c10c83ad18be157c25e83711fb6229c59f87e7271108662298035806a001c51e4035803208649db800704c6157410e822b006a09f425c816c84fb155c97a8243181908ae1be82cd0259087610c873f000e130c79d84b917a508660038071180a157c00c8231167e060e97a81818972316201acb21004a2d1200cc007003200d47ed846b02da0604293857f105e3f940c183710263120c5a24035800e01c401a8019041604c42b994cd01b605b429681810afe20bc7f2839d030505b62aa816c83070dc45354181896e12e4535416d94ce018c631413194122b7c55d93cd150904b61f788d6803301c40038035085601c4003803502da0dcc0e5812d07de15cc7f79069079604c40c0801882db01c400380350e7e072c94a812d8aea2aac5888bb904fa040e1b4808a806b299456c803508d614a40818c5f06e212f497541038a5219bc241949b167d00d65328c05006a05b462f403594ca2b6460284c304960f9c4dc81cb030615541b48c5b0a5212847718f05036a20c441a86530cb2196c36886370c821f043bd94cb068e125406d87a7016a099c0818035043102462aa84bd030a15f431b88310d8a125a035c37124f231ba003c06b000e0dec04882370d963dda003c06b00e204b40038037079a02c2003c007043a294453b910b06e108762af855700c6307409dd2f5026b12e463f412d80d615cc0e584c30a761b2c094c39508ba12c2003c0072016024410493b7032e0d7c450889106ee08dc09a8f77043a035435c93c90c6e) (q (ReplayFast.packedGroup 6 0x1c42ae8529061a0f749cd407188d600aa036c5550ac24cdc2bd82d1168d00ae015807101f61b2c04582eb00f6213c94180750abe1554292807902520fc416e836f022a49c4417857d096a04fc21c806d0dbe53da094c3110252149c0bb4079869a2a8203ac219005501b603a82dd06de045403c806d089218d20bbca8d158605dc5724197aa5a0b2c15187e882532b045718177151503ee175807b011600ac4278129005601c404582eb00f6213c94185550d96529c26685310532351c7a180751e8213dc07d85610af60fa478281b5106221ac2f986ab068104a62af80710aaa04a42bd8831112220bc7f482eb00f60fa478288a50d9e051419e8311077213043b884050b922b94056c1c30af620bc7f4883107d23b8c78281d3114a21ac31585f30da213f41b191dd015a1f82094c427153903ee27b9527153901c603885290056086413140718252070c2b0807107b615541dc8e35266e1e24418889110d613043b885c90caa3b8c2f986ab0c560e82038c1290ac215542bd8831105e3fa499b81c301f60bac03d83e91dc63c144528145028e4a0c36782eb067a01c20a0c46f1ded01c64488791181e2d1c038936704c24d12094d28301f615542af857b106200ac0458427068503ee01582eb109e01ea038c5f3112240143558891078a4d14802886b0fb6172431582da806b0ee4254402ba506022c175807b006a01c407d8555154a2b1c5488af107b653940bb802b15d103ee038803501f605042aa812916ba2d541ed8788825315540be8c830d9614a43699337106204a46374141811600d407d80710aaa2c2c5d58bb5040e1b4c5d18141106103ee038803501f62c742aa856109e205f42658831079e31fa07dc08b032d01c601a808b01f6155413e84f703320bac2af819b157e238c1ed89070b0207b424c80708337144418b4199951222ec54040fb806a03ec2af819b0aaa0fa43a4824103322d42120c5550e9205f460c801f18f5066e045803501f6157c2aa832516fa2de457d86d3040e20c45bb81418d9604a61b784be80570fc416e802a81f7108401ac08b006a04a45528ac715220f0c1368ae90fb2050457c85250336046407d93c6825300d404583c7048204a42aa874904c504a65858bb50da604a41b64241811600d40cb83e90aaa0934120852d16b1090699b92ed04822f82126c5550116065c2b0826d08c61e7441887d70af614b463941978aaa2c2c2af846307ae2ec201ac08b049a00d413e855f078e095c5618a810fb2065c55e42578116148c012888f11223fa412b909f114909f62af8a95003e2a7a01ac08b049a09f41668a81006a0a72166c08b059a09f653e8a95279a2802126c31d04fa0cbc2aa874916520a7408c824d182219b460f432f84fa0c741f485610aaa00943c48a4484fb0c741978379078e0d5c16e827c86af066c08c8555053a2c8c3368b26853b15541e2829c865f0c74166c5610a460b34440431d878e022c2aa831d065e0d5c5be8afb025212821abc55f0aaa0c92197c31d05ba0de41e3827d84fa1b9416e8379078e54a42989076863b022c2aa831d0abe0c945be814f16ed0c96291801f11321f9c2508bac863b022c2aa855f063a2bec266853109b22dec41884b70af90c762af808b110212f418dc4b714650c461af8aec85c30f6c1f08ae0854f0da4131423d96e2148c5b0423b854e08ec11e413f89ce04fc247427987ba0c9209fc4cf00d9043693c8abc814b148c527408b85d607ec03dc32f026201ec39f8379078e13c4052928d082e0b241cd86cb1656506c29085a50b461b9a03dc007004e04c4197807b06f204fc08683eb05ba49c43c7824d239604642aa93c713fe022c548410d827e13c42aa810d0a4e09e41cf831084f30c749ea80b515ea09e4560413f954a017c500410d87ca15742bd92ed105e055c7f294a315d101ee098802706260cbc00380270262043429484f1049a01ec2aa86cf259504361978007004e04c429484f107160d5c09f814f160204345bb413f8d961cfc1bc83c7063a04fc86d831b07360b8420a93d9281a168c373871287170db4294855508cd0db60a78ba2865f0db40988027065e00a42ae837787b241c40d29454865f0db41978131000e0d34213436d804e0cbc0038a9d02620db42938aea86db15541378a0c86bf1f64570432f865e04c401380070aaa128441d87f120e20c4c2aa84a110624a0c1a1c22b16050cbe0988027000e0cbc1a1928306be070c1ec855d005215541dc9071120e1fac9f281eb0f2221ac038835486bf0f642ae939b069b149c54f4343953a2bc44318a0c865f0cbc2aa844709410cbe2aa848116d10ca654e93d715c10c5e00f8aea8627155424043119522128c543430d829e2e72098c13104c50b3625a889102010a7624c81d482630a7409842bb898615bc21a9383089e0a7e0369384853b00dc1e384cd06d20e941bc86cb0a620c4c18b429b8d4a1a9c312806c84fb1b2ca0d427984960a7c291427384f208ae3c8889104e508662b794a7099a14c4020829900da01a404c88408263098c09894a708d6130c1b4804100da4d3a0d5d08d024a11d2098c13104c506669918b28826315d43a2803727e5044e31f83c309d1022e25e833e804f001c0588b830116044c6158131004e091c3ec8c28804f02c452b8c33097a022c0038b830ac2) (ReplayFast.packedGroup 6 0x4eea4f81dd09ae048c016408ba8a2098a03ac15d0a11001603a80050026022c2af813b16f207fc2ab826304560656450879d106200e42bd413b80260014045855f098601d42ab813b032a4b9c97b878f0f223fa47f281d5820200e413141958026001403a813b0abe088c1e08557037629ca09dc55f14624bd4081c4b91749022e03a8557000a004c074808b16f229446028c1d0ac20ef425e857d105e20c47f4879103aa046401d828b00262de408188a50a760dd49ee408b80ea00140458561032a11f409d41958ac205c653b8881096e29ca045c075000a004c5d593cd146101d658a80058116001400980fd06560edc2ab88dd00cb12e45bd400582e2022c00283b70aae003e1ed90ef08021fa47f48fe5084a16043d4856f09f62912002c08b02e203a40028a4d14aa15841db82a507b6155c4758401023e046c3f487eb00ea3cd2002c18701d201941ed8561076e155c0e090ef11d61004007800480cb15841db8a6b054a01920b8c013144d022e1208561032a03a40458b21121e0ecc3d881708117155412082570ac20ed41ed908d056a1fa47f485811fca1ea4045824c84af09040ca80e904ae2cb4590890f0dc605c212bc195048215541da83db0ac22ab425484b916b1093627d82628483004c57d81950aaa05cc10cc4b9160906560098a150ac228640748a1d0aaa06549d2821906ee088e0ff8262843322bc0b841eb87d2155c63d822b11421e7441893ad03d613ec2bd41bb8a4e04820cdc5270fb231a203acfe903860fa4280807482cf0dd40b381ba800b1fa43f5811f02363fa43c8858103da3f04435800483232e542938b9682ef05dc60c40bb9fd23f9401cc8cb1149003e01c83b70aae0f6c2b081c320e209ac3f488eb03ae3fa47f28501023e046c05d858103da1cdc27d80e7001e45b201cc1c303220edc0af80390fd101c61ad8070832b0f6c0cd40fb88ce01d2077c4eb09de134421d819481b3058ca3440138026024e0e582a6802708c400980e901de024c06c80fb096a12e40cc822306fa1cfc10c4223877a305c847822b088a2ff207dc0d90026088c07d4239892e08a423442238aae15742be883106fa4a6c39f82c71e2a503c00340fb81b2155c2ae80ef0afa20c44488791105e070404980130cde03a429d8433270e02dc9a2872909b2172426480fa81b3024c077801301b212e459340d981d22c840b58b25077e14ec1be873f006a2c9a049c0ef0026157404980d925ea12d4074837d25361cfc16380070433088c34b40d981de036425c8b1681b3024c009853b06fa1cfca5683b1162e00d62aa855d0a4e05d401a8576812703bc00980930332086425a81cb01b2511a10cc4b9169e12e425a855d09e20f740c994e10fd23f943d487390d9e194c5a4816306ea0d4c2b983308333423c003409381de157497a855502e615f441788311fca22440cc902d02c60fcc35c8509034e024a103c8c514b9081609b843b2a021242077c01301de081425a80e906fa4a6c39f82c7000e088c34b8a16840b004c07781cb01d20df494d873f058e52b400383990ae6130c1ca94cb041e3e841118ed3026e3aa2077c01301de28840adca73022a2312077c0e9002603bc2b9908f2002001c0c9827314b103be50e81932611036635c803b034e15cc1ca8382802708c4009404b897a00662ab82848027004c2ae804b01b20fbc2b981fb298e08dc7f780db003210ec0d386b90122511c60a4019949e29c400c8a5881b315d40fd82d88097004c2ae804b002615742b981fb2002001c5918be1168e2cc41dd82a480970fbc2b981fb298e3fbc5918be11662036c00c401383f6001c00985570aba14ec077837d046e04dc21d81bf008e012c24884b50afa11a441840138ae607ec00380ef07de0df411b9205002610ec0d380d9008e125c99990350dd22c3c0ad8b1c824f089409381b8834f04dc21d81a683b7149c076415b8db2195c7098701161902be1dc81da802b005409780af03b9045e0b18375040a04bc82f81dc813b527c08b815b05a6027208bc3f5044a41a409183050a92045a102d00102c60ac20cdc2391075066693c8b46832749e47ee815e82ff0d6c28241778a46320a052c82f10623f944489279014a2f8209fc82f10623f94448810d24f2143a094c1fb000d04860da864101590456115883082172bec9dc8b7881d30ccc01540c394a230742aa89748073155c19583db0072081413a40658656155c1ed856129c223ac3f487eb1fd21e442c081ed2012019408580c30176048407487770efd040e24f8c1881f7203c31686430fba215a078c5c90159022e15a84230fd101fe128930680eb229400281d280e3055c22f40358d72548a015c02b05d601ec2ba825b006a01fc49692d51ac100d6941806d005600d4175807b01160974235866f079a096c162809700e900d6175807b0056096c235855d00da022c7ed855500e20b8401a8ae1141a040c57840358aaa1574078832b006a2a42078c193141501d61948a89113a1e72038caa5153a280454d80f114f901b601583cd05d601ec12d8071058a071c496846b0a5201d403683dd098d01d601582eb00f601c42358529058a24b412d808b084e0c32038c02b05d601ec12d85750e8a4f0c2ba82eb00f600ac12d8745011601d403884f1029a05fc75c407580560bac03d825b0116))))) (q (q (q (ReplayFast.packedGroup 6 0x15841f2800114d64ae432b88a7280a1e8c3f381ed01ce0114235800514ce06345044045918615840a6815314120014829838d143900060008a4508d600142aa804514260da42988a7b0a5a3522022c56107ca4ae445387a303da036c2358a45048612d48fd8369206a4d3a000c7d90aaa0efc3a48001016629c41ba800314ee0fac022852714f501161f28561038615ec4d692ef105e0a5c28c4003877e155410d40018aaa1d241df83e50ac2070c95c86570226090c23388a11146229c7f294050cf212dc27d84f909ea2244435815502a6019431e86390cee203439480e5090a1f8435d82770eda1dd41c287f906c6000c21785ff05261d7400082f705ea0112011c6bd00460a0a053c0a71411077e2ae85a70a52093457e41b186ea30d20b2c55506c21294250401b80360012097cfdb0009048e0028a94820f001455f92f71511038600280e91576282456f847b1531032e2358004811302240708106816715545098aa504060cfa053c313145902160158a0880370adc09181b1010a006c06540858ae604bc09181b1010a02ca00ad2fd014e059400a40c5870e4bfa020c1cb03be01042668531048a0314340426b849611ca12bc3bd05d60844a2e93a304ad09867ed8a5084af510c966425590522cc2126c36107b2107a120c5290aba15ec41d87f111a21d242018b02824315542ae8120844702eca768359005105c612985610aae15f4418847902e1087e1ba83e91fd23f9401f81ed258e222c26a421ba1de003c117420f879a164a0bac3bd10623fdc41d41718abe155c3ab40d181a2030a09ac4c30729042e1f892de807315cc01c40f1804e30c202cc25d00b101b60c3806c80f70bac03d40c9819e0952058c2eb0161031e2b3832680a30b1402840398396083a001c0c90006031a002c223026a03c4002810b00b215842ab81710afa15ec25e8c21045622843ce803882e303a460383bd0ac2155c4178831017608ac0da8171184104d6002805914a503c6002801300b22dea002c03b0216155c009800500b203a429d837d0516098c2af8527118a20c44488135078a1cac078872882e318f4056413591221e445ba81350c36086c7b04135a81e2dd2085c22300b200149dc855514322c9c02c8005277214ec1be80e916420efc1fc80130216158425c80350a4e1cfc0da80ad0c7a2cb202cc05902e205d4002801306fa14ec10f92f9288e1e3c35c8fe5026a1cfca448714826b4be43c7856125ee00ec9dc828b017604d210fc0591485086e114875280b305c40ba85610782155c0ff805882eb05d400293b9162d05d62aa821b02e21584002837d0e7e14ec0ba86b9205a22643f381d4843705c42b080052772086c5ac80251445086e00293b90aaa05c42b0801f144a24bc25c803282e3004c5b5800502e2155429d873f06fa05d435c821b113240b210dc5550fce157c0eac57b0a4e088a0b8c0052772004c0b881d503b72c2c51c84b90abe4bd20b8c171146507562af801e834b15740ed40fb8ac2155c2bd882f1fd203ea0c5cfe9114a10fc27f818b04c5066e163860e81bf037c57f4197804a318a033c067176105c65828bb10abe11f20b3cb8900c62ec209acb57060e2eb42b092f4820729ac00f8a6681db03b451c40df8b9628b2061c37d295101961f492ef09f64a2a019c561004a0cfc19340298abe0902007c0bb0fd1002e0128baa800b00140e482a7005220bc005800f14a21eac60b40298052002c009800f16f20fa4528855f000a3fa47f2821f03da22949638bfb01b6051432984c307fe12bc01985fa8053002c007855f018600140e4882f06d2003c0058a5100262de460e86e317f6086c2fd400f800a07241b480e900260014005855f001e019401480df04c6155429d8133039215f42bd84b5033602ec03a888f0786102439586b90c6e13ac9c28549001a0e54255807702cd037e2aa803d820615f2014c0650cde157c41788311fd23f9406f81c3043e074c45293ad258e036c06e86530be600f42aa87e309fa00a206fc831112220bc7f28555205a1ae4099853b28a213ac2778ba5174e13242a484cf085a10e425c8ee706ea022c21f80990869022e2938835101620bc40d950d12aa11fa032c55f14621554032888f113222447f48fe50fce15f42bd84b503a901962aa8a65077640b435c8a7328a201660dd826280534ffc131400f801e002c2af802900b2155409a857c80b3019c00740298052003c005855f105e3fa410f802513be04d41934029801e004c00580671755003e005855f02e1002e002800b001e221401485610ada1fa43f58fe91fca224471a877100721ae404540298026157c2aa80650af9003e00580131452003c2b08005039238d45298527054d003e1ed80e908ee4212005c24d001e061c01483db00b219040e183b5056a1fa428085450ac200947f481ed01be16047f287b10f5218740cb86ab001500a612682b50fd23fa42c081a50051003e12683db0ac20ed400281c906d2098c2aa93230376003c53d424d800a07241b48257049a00140e4801304c609841a484b90aaa04cc29d83dd03263a9ca928059173e1b3c35c863706ea13ac38a87170a921a6c230426182d612f412dc4b91761095e00281c9002603a41b48191084d093600281c900260da41318a330a4e109a120c3dd0559057693c86b92501) (ReplayFast.packedGroup 6 0x145a02fc05f0416000202fc0010396006c50682a70002006c27886c3084d016e2ab840c807b0cdc29d83c907de072c2b9823708da41a409b80d50876036424b94bf04e1009e1ec8168800300040138b628003009c000805b00be01ec2aa803d014e157c1f380f901be11ac0b080fb00fe225497c8b7480ff157c3c78fe50e72194c03f40fb82460ff454f40df804e017c03d800100b600f405380fb1526234429480df16e903ee39f82c91e0503e62af8555140228b43348791106215ec2968a32814f2854261873f04323cea01ec55500be01ec02d8027000219bc07c855f07ce03ec07f846b04c6029c29284cd09b21fac4189071007903fe1f3855500ca3f5c02240fb940228b43308a3081f3155402f807b00b6009c5818a7d15fe0f9c07f816b03be18dc25a846b04c602be9a78368814f155c97b81ab16f1019654e88d11725017e02d802700020164002846b006e017c03282c90c9e130c9c2837d0e7e1aa409c94fb177901961f3866f00ca011411588310f562e92032cb03160a12e4844405f8002009c1f38555000a11ac02f8a31048e28cc517852706a1017e00283e708d615749cd8527146501160e083e70aba41c47538125012e1fac36886d509e6247c98386590089016e0e482a70002009c02d812f00f6526c02f8065029e1cfc1e580a7251a2e42053c02700b604bc000949b0aaa01ec02f8065094220d43bd8529077e06d431b9385016a12745b540658e7e13c42aa83e70abe2a640918a9f00f20efc26187ab097206bc4188def1f921c3c448946b1e0e0bc4816405f8aaa13c4013805b025e00042af805f0a5212842138835174a1dec26184b9093a3bd40a08f3b016a1a545a681dc80bf2a7403c80ae80b7289c013c00100be016c013806504c611ac1b484c300fe358433e934e80cb1554072874904562a0a013c0270ac200041f282bf0f46229c39c865300ca098c03fc36909864ffc4fd81cf00fa03e2032c05f00b6009c15f87a3114e15841f287390cb2038c94585f30f3a070c368855504de1d2427987e3008a0d52013c05b00be01940138a1b140e01fc334826308ae1e3a032c05f0aaa016c2b0800107ca029c13180fb0a62118c45088310e721cdc2be86530d9e12d403240fb80f6158450e89ff06d23584511873f0a5a039e1268a20814f15543a480e5045627fa02dc05f000219bc002846b014e016c01383e90aaa039403387ab04562cd202dc0a7000a11ac02f8561038600041f282bf01c61e747f487a3105e229c3d587d925161ce436a86d10cb2155402d826f09e61f8c0228b49048e2d3a022c8910f220f149b39005268a21ac02240a780be1554002846b0002029c11580e58ac20652053c00508d61f642aa80370ac2287c51184c303aa087c417405f8392017c09780a7054e009c2b083e90aaa0efc3c48acf03762ae2053d49b000101fe3a68a0680cf0efc2b081c3105e20c47f280bb0a02224439c8737036a1ca436a86d10c561af41d5405f83920a9c0008fdb00be0c4c071928b0d9e1f6415f8fe9105e1eac3f4879d000a03a41f281c315b62b0457183bb29c251ac0908aeb05aa149439f837307d60d3a02fcfdb000a03a427880a70d860c4c0028a05077e0482022c0b70b920942011c56f007652dc15d40018002008c0228b8f00be2c2c03f807b154a2e6c468846b1702076c033407f8aaa0f9c2af8959000a11ac29d825b0afa3ac403f88310db22e6c24d8ba280ff0f142aa83e70abe15f44438eb11062196c32c86d10f22224426c81d7200a132405b86bd00fd017e2aa8b8f07ce157c4ac81c9025e0da403d8aa5176a2e6c2508529077e09344188835106626b478281b5175622443bd85130cb6196436883cb0e521af419a8bb1068e12e404688570212190c05a80bf0172078c0448119070a05240cf404580460004022846b0abe017c0128b72808b008c000804516c613c425e8371114e1f9c2bf852900f101162ae8023097a0004097855500c615f4013893f15fa20c4059818503821e444488b870c7a18e49668319200a14ec1be8119016e1ae435d84ef09d610b42648167008a1f8a059c3dd11c902c61d982ae8047000451c8a2b0aaa0c6c1214001800203a401583cd016204c401180b3057e3fa441787ab0fb2164c16e8c728167008c0008131005603a43ec8a7105ba083a011c0010162218c05883e505d604c407483cd00da00ac2b087d92572195ca02815502a64f542aa8243096e008c464838c8047087450f40018002008c05989af01ca11ac6018151018d03961f480270fb230f42aa878915aa0dd429d812f167605442aa83e90ac23ac42be882f106202ec0c5803f281e3a1c7ce40b380460004059846b04c603942ab80e681cb12f42b0857d10621e4407280e7831e0822072c005004e19a423e8ab88167000425e8023004e15842aa83bf0fa615f4040c63d105e02ec05640458116110412840238aaa000415f87a3114e4b1c32980e325161b3c371879d04de0cfc29284b50972008c022826300cb15bc1b491fb0102073c07c40458a5202ca011c6590cb60164002812f08d61b44631889107ca070c1df872903ce21ac011400180022984022846b000a281c522802706d2072452e8a1b096e15e2022c5551182009c3a48a07000a0efc24c905314364d9c9e3811f023603ec2938a5c8003)) (q (ReplayFast.packedGroup 6 0x20bc7f28555000600cc337812f00020a4493c84ad06162a6c1f4806680070724153801700b6155402e84b900660004001908f025e2a7a001c00300b501ae0978aea80b700cc000803d025e2aba01ec2c7034500ce09780330392000401e8ae903f62a943ec82a6807b3f6c019855f025e005c25e85550afa04fc03d4033825e005c019825f040605aa019c0011fb600f400b812f006612f41014033802e04bc2af8fdb00b600040358903158e1554019805f154901ae00b812f0abe3f6c02d800100be01ac03dc18f04c501ae2af80170aaa0efc012904b0afa0204091405f879608ca02dcaf1004a2afa01ec1fb01c100e60fd8a98804f07ec000401b8cde025a00bc12f1405004e2b793ff000f03d402f4001800e024c0004007802e004c26180010ae6001c0e5852900f9004e01380010396006c235836900262b4200dc01b002e00042b98027039600f401c80a71506130c09a846d0e7e12c414d8045059218dc9c58ab8807b006c00b80010ae6009c0e5803d01be01aa01ec0010036009c0038a5b14360f740ba82068037005c0008573039601fa00bc001004e072c2af8017083a0da400d846b189e2cdc23e8bfe803700042af801b002e00f420e83ef004e001c468852904aa2cec25e857f106a1dec10483bf209618dc59a822d064602d406d849703ea0324054403d802e006c0138001000e072c1b4805b11a214a401e8b3b08522cca02dcc41166e0f7402d403d800e234450d4017803600042b9800705d6072c2ba820b06d2098c41485290e8a005c1678dad1f26137426d8ea31f320c0495f8f5e802f000410581cb06d2098c0138007002e059461a40358a52107a00dc55f000215cc01380070396006c01a803900f611ac01e88e715aa2a0c25e81c10aae0ef42be882f10623f943c8889124f20c649668acb017a02dc08d803b159e061439483730aa6149c31e86390d721aec264875323ba10b449c87e104a2022c2218388807b000401a80270abe006c01c807b079200f203dc01315722b5423e8a828073009c51d4035804e00040038039006a2b5403d8acc806b006c01c8001004e072c1b48263000e00d41ee8089009605d44628c4a81132cec03dc55500c500d62ba8001004e1d1400383bf0abe155462284bd0afa14ec4178fe5187e49e40d8803480d7004c55c8a8301fa2b32031c55f016500e60138a6104be296a00dc0270002006c56a820b004e000400d816c804f009c0008007039615cc01c84c306d204d413192e90a5201ea01cc0270002072c1b480390a52098a01cc437004e00040e5836900c6082c2b9803907ce157c003882f106220d47f2879111221dec1b887390e6e19a44978b5d0cb6196429486d10aaa0efc395872901e6172419a803b16b2154c25c849d0992022405f80b904a20e140e291dc80c700042b98027000e072c031836904c614a403584c300fb04d4258807b877e0e8c022406b8abe38d4417883110763f943c887f106e219a42018b5480c70004013806303960da41f1826280c7009c000857307ce157c00381cb105e20c441d8fe50fe21ce4201865306d2098c2948063098601ec974406383960da41318371112215cc1f380070aea01ac00b82cf183a0eec3a28f931b5a36ac2aa872909ba51ac17b8ea280bf10d401d841b089e154c00684d3053d00e600081cb00fa000401380390aaa017c261857307ce157c00384f10a521284771873f077e194c0d7917f02f64ba201cc039004e157c000800703960a9c468852901cd00e600081cb054e1554000857300be009c0e580070a5204d4974949b0986128441d87f1080629441dd81b5007618dc01c80d30929017e0138001000e072c02f820b00c601f61b48a4480c71554468852908ce289202fc00103960a9c0008027000e155429484a108ce20ec2538a76804f02c406c8001004e072c2b980630e7e0da402f846d098604d48bf92e9053601f416490750d4218dc9c58aa680bf02c402f8a7e80c702c406c805f0abe000400381cb06d21554131806312062a4407c8831282603ca07cc7ab15e900f600382eb0079036602f855f0002072c2aa80b113fe0da406c8a13045609ea06cc6c308cd02c601380a78002001c175800500a70f2401e402787ce157c00080070ae6009c05887e91fca1ce4329855502d61ac425a86370962011624784950076014c01c402780be029c013800103962a242ab806315e2036411588310f562baa013c0a700be0f9c2af8001000e0164002846b0aaa018c07c80b1004e54943588ea70fd212e435d86bd0daa3f9402287390cb2451442b8921068d03e60538005000215cc00381cb01be1554031800508d601642af89df01e61eac63f40f3877e0f9c41788311fca224439c87370e521cac32d86590da21af419640d986d22bb2053c001000e017c05383e7039627fc50681750d8e0da436140a7800215cc0e58005014e036406fc4c30c9e0c2206cc001000e0014235853b0326157c1df82a50aaa0f9c5128a7102ea4bfc0b1837500ea15f4079824f096a0812053c555000a11ac51080a702b629da053c00508d6119c2938a7280bf0004105805f0aaa018c0008007077e006c1f3855f014e0abc01387e90d6212d425c8fe50c6e1ce4247865300762bd421d80392995029e2b981cb15e201fe2618135299601ee01d803901a6) (q (ReplayFast.packedGroup 6 0x6425b8a668053001c0018b4504be2cfa012c55f01fa11f462f4021980a012c606401f800e0214532817d025228b2003c00700020084012801f0052098c01880070042009400f802904c6155c2af800308c620c42be84b5097212f40208101176100a600085290a4e00a40168ac101fa4e2c5758637058e1cfca4a402d8a5213c42ab80010456415407280788053149c294802715824f3457a40278a4e14a42ab855f00022bd402584bd15d60e042be401f804a001c010855f004e11ac131801f0062000200fc557003e19a43c887991062226c2be9345096a18dc057401f940a284c00f8a0e804f13c436140258abe00840038001004e00a423582630062000c016852d164e00945ac402d80062a040128a908053000c2948354804f001c010800313fe14b45114021800a009c1be8020804f001c013855701961574000800504a600dc01482c50c9e00b41ee891f115205d439b86530afa1b3c32484b50d4a10c48ab86250c4e1bf40f994f900d20e4414482e706cd00b60028001000e032c293855d03d641545d240298052155c06585270aba000401683dd03260cac02581750afa096ca1b8c72805b0ef42ab80cb0a4e1574292800118fe12f42be882f10623f9405d889109b249e45d287290a92024426f8c6902c61ae407740298196149c002800100520b0c1e48337286628ca014c55701961574002800114e60f740c9891f115205d432987a90afa192436784b504be29ec162864f22ae1a9431286270dfa01a48ec8a6c804f001c0658527000a000417980050196000c000802700522d3c0c98b4900ea193c1628667098610f42c340298aaa000c5a7806316b1009e0018a22800f001c014855f004e155c2bd882f10623f943c88669005a002c019846304c500ce93c810d25f2282a016c55f0aae15ec41887910cd220ec3f8882f1fca000c01a940f0566041c256846a804f157c0038029000615541df857b1062224439486b9004e098c26685311fda139c02b8143039a0da2013c0070aaa157c2bd882f1fca00a40019279150e1d240138b00805300a42ab80cb199e20c43c892cd1122503c30d90050d720bdc29d82571da900a6065855d000615542bd882f1fca49e45894007800e00a42ab83bd06e6157c2bd88310f220c6405a800b036a18dc11c400b8002002c2354029800e00a42aa855f0af620c4448802d000209940018b0d05522c72016c003000212340f0402986e600863c68000800f157c01e80070aae15ec01085570abe15ec41887910cd2224400183bf0002283408381b5200a11ac35e80ad03f60192003c03d005215540034029807a00a4001855f077e155454481b50af620c444887290d7a1aec016826300664c04581403d807a109c02a405181d6014202ac53b06ea0004002855f00060efc2ba85550af620bc41888910e5201543a282c529da2c0c0b1830f024d015635c8fa30e360bfc17e8eab00aa3da201ec0cb199e20c41ba853b281e3c2201aca0d02be282a016c003000207ec1204029800615540038a20802f072c1f8825307921cbc1d780d5019e0b8c04182e90059002e16183c905a2333a003c3b3000600a41b08a7e8007009c003800300da2d9400080030016155402d400b800e000c03680350abe002c2aa80030392005a01ac555000e000c03681c9145a005e3a482a680172e6c0128fdb16e9001e0e483690006157c00383dd06c200d413140078002002c00b803d00ba000c2aa80070002002c163852910521284419851316ce0f2c8d7812d204e04ac08c83590342089202ec0030aaa0004005805b8e92005a01ec007000200f4005401784c6004e0e486670025002e00180170392002c15340338abe15ec4178fe51fd2070c1f481d3114a4b1c9d6850101ba051c2f9862b0695002e01980010006001c1df81b50c6e0c542af800b10522f840128bba8067072415380010006001c2af85550af620c444883bf036a18dc18a882f1fd2122c02f823c8017000c0e4800b000e157c0008555077e15ec0da8637062a00cc10a805f014a098a019c5550006157c0e4836904c61d2451480ed1465001e00181c900160004003908f03920a9c0018a41000e00040e383bf036a15542af857b10622244394863700da1d245d284b90986123c7978f3b0452138c38684131da5001e00181c9000e002e29482a6800f0efc00185550abe01b40e480010af606d44188637112200cc003836902ed001e2af8003000e000403683bf036a18dc2aa857b006620bc40d88290e92002c0e4803b01ee15cc9d382590aa611b40a284c90a0610fc259809b0872125c069815918d231bc0d28c0e8017002c5bc403387a2094c06b830307a60a32003c003000e005e294807a800f0efc0da8a770c7e0982001c001002e04bc0158033000615540038ad9038e1472003c003025e00ac00b851b025e000c01580010066071c55d88ed0cde0a44063830b1531000e019812f03920004001805b0aaa071c02e84b500ce098c33391fb0ade001a033c017025e000c02d8555000200cc0e3805d0972064c571405d8abe15f40b9883b06722af202dc07b00b6005c25c8033025e0004035805d06162a7a02ec00300b6005c25c812f0fb22b8a02dc5550066157c097857d00b6098c02e8067042a2a4a033c1c903122a7202ec55500020fa4225840680b7) (ReplayFast.packedGroup 6 0x20e978802c81030f741f3802280e3027ca3692d080c3014401d866100e1013e2b2944b17b21e74043879110a206fa001c035058e007c03d840f00060b0c1f6802b006618fc1e1808300724f34016806f0416070c007803707d2021435c8783025646bc09e808f009e01840408829273e501400c879d0ca609a4124823b058102161f483ed0e4e223c7f4949d273e0064030817924e20b8c04a4083806a007c1618033058e01ce01593b900d501be016820b004d000e1638411000501ae9e6802c80c7003c00f4049a7521e4a012c005004a098a023c049008e397a02dc24700d6242c037800500c6531c018805b03a61e743c8834480c7036c97f805b01c6008c12983f1058a4d2a02cc2f300b2003c02e80730106018c3c6927d06b2047412982c30792156497887f70d7218dc1b9870d050e017c16b825681070164007825305860f2406b950b056d020601c814d004d01fe315832080030004283407d80022b9a03dc001054101e600094de80eb00044e6407380022a8a038c001158901b60008c0080d7000453a4069800230ea033c00118a901960008c2280c70004584405f80022e8202ec0011731016e0008ba880b3000451b405780022bba02ac00118f901460008c0a8097000456e40418002317201fc001182500f60008b7e8077000460d403980022ad201bc00117ad00d60008bcc806700045e0403180022d4a017c001168500b60008b1a805700045fa402980022fb2011c0011885006e0008bb329462e3200ac1c305d900260f480a10011004e002816f04c50036006800504c614dc276400d800a098c29b801500020834261800504c615bc29b81c90026008c01d801b21ae106c26980990c4e46840068451005d009e0008b6e804b15a40fc401b800231f46248583175d001680587210002009400281fb1732009c00d87d918a9006e000811703362e6462e8565038e006c6054027a7720004012820d14d100969dc8001004a002c1df8005013a009c0bf8ba0804f00040058025077e15940388bde804b00040028117001600845b78565004a006e00d82b4804b00040e38bc08037006c3f440218002083400fc001148d006e1ba83f107d23f9439b86cf0a2a508c006813a801700045f340058e420004002800b01e2297c007c0010155002e9dc8231000a402c0008a6917323174662944a800b08c4007858f000214ec099800b000a064c5d0837500ea006c972400f801600141fc9053059e003c0c9801f1709003e09981dd016a414c8388d2f1d321fa43f58fe5063e528c5c0400b8a76003c2628001001e002c00283db09e21f6461d837520a63004a9687e91fd23f9401f93e5258e222c06d86532991002e29d800500161314007c00520a60fe416783bf0a76003a00fc13303ba14ec0de401b837e06e4039800c801f0f6c77b800f0801002e2b283bf0f62000429d8133077e4b940bf81bd14dd0016005858f0009002e9dc800a803300045ef400ba5ca00045d48c4314ea038c0058c6d06ea04cc29d81b680170f940e183bf02ae0b5c36c92c303de1e743d0879f0eba1f1c3e88295067500163908001000a4ee4106400780020832002c001277229d2001c861000300040fd80050056032c0748001020a0f3400582c5000e0064001889d11421fac1178ee68007006400280e90056000408280030016032c12e82eb00362c0a00cc00501d200ac00081050006002c16280070cde1554065825d079a0bac3ec80e5113a025c5a3400b8aea0014074802b000204143a280370271001e00280e9125a0002002c0010032423c01880290abe002c1fe8007172a00c42af802900164bd425a92f90f220014010810102c1002e014801f0062002c00c8007180e045410040218052157c00f80310aae002c00c80070e9214a497b8026803f00a4018855f001600140038abb07fa2b6a005c01f000a001c2358021001600942938ada8043000c003801f003200042aa846b000a2a143a4814f0c9e2bfc59e801799ae005a00fc019000e157c0108033003e00b400381831809007e0108005003d00ce01083c50aae0704002800708d600c401983dd006a14a436982790caa06d441788310c561b54368850111220ea480240358656001c01c8000806700642358021000a001c56c81150da500c60038a3c805b0cac07e802783322dd2010c007000628740fb8b3e800b006400080050502008400c8001000a0b14337802720aa032c02c8007012e00140038001172606040b840278042032c0038027105e23145334027800e00842ab8a6507ba0f14065855d0032000400282c504a63f9493c873d0c3a298c367865307e20dd4111810b057a508c0288a2c8043006400080050502001c0018019019601643378097167d0066003855f005200b400c8021181a0ff40cb4021803200a40168007279a2ee200cc029005a008400c846b004e002a016c0290abe008400c8007010a00940818a4c8053001c0018b10804b11ac294800a804300640038001000a00dc1e482c3066e00840059433032100860038019000a0f2400082c3066e15540018a1d168a0b7c57f40198aaa001c00080190abe00a41e2801f004a008423580270af606d44188891200a172405681fb00ca012c5cd4019800e01640658019012e317a00cc0290032001c0258bd0803300a40038a6514d6)))) (q (q (ReplayFast.packedGroup 5 0x1942b18021041600b42ac802b2572018c45080510f22225404f40218042423c0118045005e007c03183b9010210043f5809b0f224f3c030402f813200bc0318040805f0114011802d0076015c00f80c10091008e011930100420014049805a804750dc0319301000a00bc016801f06ea008401180c1251e00ea011c08102c60fcc2ac93670f1e1e443e287eb045e008c01d80c504d5027ea638076813700b404ccfdb021e026c10580a3003e022404c409d803e028c0448e2c8137082c006801e81333bcc715408f811e00b204bc3912509011600f80070986193c022889281270f7401683b7003e001c048c22b28a5023e08e8052811700ac041c019046901f603e82aa80ef207c01c406f818200a612582b8803b007403b808300523e1a01bc00b0086009a002c00504c5006600c8743003d00663a180018002023c01b83bf00060b24019824b01220794a63806f00320704060808a8123000c16480330496023c01b82c7004e0f94071837d27720242000c08f06fa0002048c033005a156406082ef2701000639f80030592024401380e30066092c047800107d649bc1728393005a4b24a48400180060b2401b8091004e0f940e1803305d60004a35879d29a9024600182c90066092c0478037077e0794a63806f003207042ac80c1071e1e3c44781d9060240b2047c08f235e00e439f80890146046404783cb006e0244724835d251a0062048c20b00060d641b9802707ca038c0ce814b0031023e01c802d059200cc0608049006d022602a8038806f018c01b4009836613b4004401d9f063e2400e8f8e80ef3e040448f7e80130dd4004404d88c61faa004c01906f60df401b800b001213340c98262801306a40d981ad09d60134377809f00ee4b3c0048262805311c4014408d897600a2044c4650051020e22d8028803b11640144011803a0042035c27f21d90026004868a80ab02340144053801e00da024c029011a097400781d1030e04740248e212322386a024d477009239ba00ac21100a6009c0078037002a0be417e803300620f2401c873f06ba00ac3718019000600d41f582531d0a0a1c447945880a7082c031803705f60bf40414015806e0d64013873f005601ac00a83cb0006431401a40298052207c029875100a9014e02983dd00520224047405380a600a2047cb17076e07c2044c10f0051010e007803706c20ecc1ed80430a9a1fa4211826280a7178c5b540318062018c02940319fb600b400f8031004e023c3718088811f50cc01a4031803e4a7403d402f806201041db802e80630ecc1de80308117099c1c787be81131cfc0154085823a030474c91911ce5) (ReplayFast.packedGroup 4 0x440168025000a008c29b80c306ca011c81e809508a2147c03886f10912007200cc019028a001c1be93b9005a14ec0ff8263004e013c0ff826300360ef400380310056008400b82370ab201bc0d3815d007d009e0ff826300360ef40038029004e005c0fd823700d2069c2ac815c8053001c001837d00363bbc95588a4804300c401e80210051005600a8ecc803302340154015800e00c400c807b002a3bba00dc00f00360104008804b006201cc028401b80f60fe43a24011800e004401a803b008a014c016802b051e4f343c78fe50092006c02c803c8093003c0c3808f1d32005c1f7850d23e50116001803500a600b4008826300560a3c5af878e8077003c01a8053011e00b40088263030e07940a6803b000615645f1403b9d5a01ac74c40358022061c1058035007601f2008c187031e003c016808f25e21ae4266853109d6004402a914d193e0da201dc493006b00d4012802f0425009601280359fb60062017c02f000a00d2017c02f006b207c044402fa07a03341e59027010e0342011c56f000a01da00cc0030032471a010c01f016a030481e802c802f0084011824700564c04131801f041600b4018807700a60a3c3c78fe5011e1fdc31b80170ac64ae401a402383f60084105802d0046022c9e6801e8047008403680832602)) (q (ReplayFast.packedGroup 3 0x1ae417b875d04ae18bc23486430012215c713823f06d5004e0088007000619bc1dc83dd001e01e41fd87eb11221e44009826303263a9c0fe86d50da201d402f8099005a4f3c9a2807f2009004e00383b907ba003c03c83fb009a00b4009837f0139004600383b907ba003c03c83fb0fd23f94033927904c614c4088821700b9001e008800d005a0f740034011802e000c01b8038800f0ee40488002800b000c000864f1be210c411380968007001c0088077000e01ec0028019005600542058003003647cc010401b8dc600aa00ac019000e0df400a853b061d0056003803100360bac1108014800b0064003837d00f6) (q (ReplayFast.packedGroup 2 0x1c0048001001e1cfc26184e1000900260048039001e014c0168003000e000404280328013000c00380012536028c0018007000200bc71540078016000c337800f07ba001c03c83b907f61fa43f587911122004400981c30086140401c853b001a00b42ac93c726ce4f3c08f811b016e4d14802861b0b92) (ReplayFast.packedGroup 0 0xc29c8000800713b4000c01f0006001c000929b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32552 : (runProg 6 (evenMask 217) (s32552,get4 s32552 0) p32552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h62 h63 h64 h72 h80 h84 h100 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s32552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4734 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5426,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2602 113),Z6660,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3852,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1138,Z4906,Z1138,Z1138⟩,⟨Z1840,Z5738,Z1840,Z1840⟩,⟨Z2871,(R (R Z6981 u24 24) u64 64),Z2871,Z2871⟩⟩,⟨⟨Z366,Z4099,Z366,Z366⟩,⟨Z1327,Z5061,Z1327,Z1327⟩,⟨Z2210,Z6204,Z2210,Z2210⟩,⟨(R u124 Z3091 124),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z562,Z4314,Z562,Z562⟩,⟨(R u29 Z1468 29),Z5218,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6404 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3417,(R Z7645 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z930 u84 84),(R Z4757 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5469 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z6749 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3882,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1173 u24 24),Z4931,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2012 103),(R (R Z5972 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2887,(R (R Z7200 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R Z483 u42 42),(R Z4149 u100 100),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1360,Z5089,Z1360,Z1360⟩,⟨Z2240,Z6268,Z2240,Z2240⟩,⟨(R u62 Z3175 62),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4381 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1492 93),Z5253,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),(R Z6472 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,(R Z7711 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z984 u84 84),(R (R (R Z4788 u20 20) u72 72) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1773,Z5536,Z1773,Z1773⟩,⟨(R u62 Z2752 62),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z261,(R Z3993 u72 72),Z261,Z261⟩,⟨Z1200,(R Z4956 u100 100),Z1200,Z1200⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z6042 u16 16) u80 80),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u124 (R u106 Z2975 106) 124),(R (R Z7342 u24 24) u64 64),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R u106 Z505 106),Z4198,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1392,(R Z5117 u100 100),Z1392,Z1392⟩,⟨(R u45 Z2298 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3309 124),(R (R Z7470 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4452,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z5322 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2523 49),Z6536,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3528,Z7776,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,(R Z4822 u72 72),Z1105,Z1105⟩,⟨Z1824,(R Z5611 u100 100),Z1824,Z1824⟩,⟨Z2817,Z6863,Z2817,Z2817⟩⟩,⟨⟨Z306,(R (R Z4060 u20 20) u84 84),Z306,Z306⟩,⟨(R u93 Z1287 93),Z4991,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2176 106),Z6128,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u124 Z3033 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z543,(R (R Z4256 u20 20) u84 84),Z543,Z543⟩,⟨Z1425,(R (R Z5193 u20 20) u84 84),Z1425,Z1425⟩,⟨(R u45 Z2386 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3335,Z7515,Z3335,Z3335⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4538,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1565 29),(R (R Z5359 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),(R Z6600 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4738 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,Z5437,Z1639,Z1639⟩,⟨(R u113 Z2612 113),Z6673,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z146,Z3861,Z146,Z146⟩,⟨Z1144,Z4910,Z1144,Z1144⟩,⟨(R u102 Z1963 102),Z5853,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2875,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4123,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1341,Z5068,Z1341,Z1341⟩,⟨Z2217,Z6220,Z2217,Z2217⟩,⟨(R u124 Z3095 124),(R (R Z7437 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z567,(R Z4332 u100 100),Z567,Z567⟩,⟨(R u29 Z1474 29),(R Z5225 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2478,Z6420,Z2478,Z2478⟩,⟨Z3427,(R Z7654 u24 24),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,(R Z4769 u72 72),Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5509,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z6780 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,(R (R Z4938 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u103 Z2023 103),Z5988,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2892,(R Z7271 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z491,Z4167,Z491,Z491⟩,⟨Z1369,Z5096,Z1369,Z1369⟩,⟨Z2249,(R (R Z6293 u16 16) u80 80),Z2249,Z2249⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,Z4400,Z599,Z599⟩,⟨(R u93 Z1496 93),Z5263,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),(R Z6488 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3489,Z7733,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R (R (R Z4795 u20 20) u72 72) u84 84),Z1042,Z1042⟩,⟨(R Z1788 u39 39),(R Z5546 u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u102 Z2770 102),(R Z6838 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4009 u72 72) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1242,Z4966,Z1242,Z1242⟩,⟨Z2083,Z6064,Z2083,Z2083⟩,⟨(R u124 Z2987 124),(R Z7382 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z516,Z4211,Z516,Z516⟩,⟨Z1403,(R Z5128 u100 100),Z1403,Z1403⟩,⟨(R u109 Z2318 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,(R (R Z7474 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4474 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),(R (R (R Z5330 u20 20) u84 84) u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2527 49),Z6552,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3559,(R Z7802 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3822,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1117 u24 24),(R Z4833 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1828,(R Z5653 u100 100),Z1828,Z1828⟩,⟨(R u103 Z2829 103),(R Z6880 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4066,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1304,Z4998,Z1304,Z1304⟩,⟨(R (R u106 Z2184 106) u110 110),Z6148,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u124 Z3079 124),(R (R Z7418 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z547,(R (R Z4270 u20 20) u84 84),Z547,Z547⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5197 u20 20) u84 84),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2409 109),Z6360,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,(R Z7551 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z746 u16 16),(R Z4572 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5369 u20 20) u84 84),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2575,Z6616,Z2575,Z2575⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,(R Z4745 u72 72),Z883,Z883⟩,⟨Z1650,Z5448,Z1650,Z1650⟩,⟨(R u113 Z2616 113),Z6692,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z163,Z3874,Z163,Z163⟩,⟨Z1148,Z4917,Z1148,Z1148⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z5930,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨Z2879,(R (R Z7075 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,(R (R Z5075 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2225,(R (R Z6233 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u124 Z3099 124),(R (R Z7441 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z574,Z4351,Z574,Z574⟩,⟨(R u93 Z1484 93),Z5235,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),Z6436,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,(R Z7670 u24 24),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z957 u20 20),(R Z4773 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5516,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2693 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3979 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,(R (R (R Z4942 u20 20) u84 84) u100 100),Z1186,Z1186⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6004,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u113 Z2921 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z497,Z4175,Z497,Z497⟩,⟨Z1376,Z5103,Z1376,Z1376⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u63 Z3229 63),(R (R Z7462 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z607,Z4406,Z607,Z607⟩,⟨Z1500,(R Z5273 u100 100),Z1500,Z1500⟩,⟨(R u113 Z2514 113),Z6500,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,Z7741,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3797,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1065,(R Z4802 u72 72),Z1065,Z1065⟩,⟨(R u103 Z1809 103),Z5587,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2782 u126 126),Z6842,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z290,(R Z4030 u72 72),Z290,Z290⟩,⟨(R (R Z1252 u72 72) u84 84),Z4973,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6080,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u63 Z3011 63),(R (R Z7402 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z524,Z4229,Z524,Z524⟩,⟨Z1409,Z5142,Z1409,Z1409⟩,⟨(R u109 Z2324 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,(R (R Z7481 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z671,Z4495,Z671,Z671⟩,⟨(R u93 Z1534 93),(R (R Z5341 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2531 49),(R Z6568 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,(R Z4845 u72 72),Z1125,Z1125⟩,⟨Z1832,(R Z5666 u100 100),Z1832,Z1832⟩,⟨Z2841,(R (R Z6932 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z343,Z4074,Z343,Z343⟩,⟨Z1311,Z5008,Z1311,Z1311⟩,⟨Z2189,(R (R Z6173 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 Z3083 124),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z554,(R (R (R Z4276 u20 20) u84 84) u100 100),Z554,Z554⟩,⟨Z1445,(R (R Z5204 u20 20) u84 84),Z1445,Z1445⟩,⟨(R u109 Z2421 109),Z6376,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3375,(R (R Z7577 u24 24) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z767,Z4677,Z767,Z767⟩,⟨(R u93 Z1590 93),(R (R Z5403 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),(R Z6628 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z907 u20 20),(R Z4753 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1656 u80 80),Z5458,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2649 u60 60),(R Z6708 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z167 u20 20),Z3878,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1167,Z4924,Z1167,Z1167⟩,⟨(R u103 Z2008 103),Z5960,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2883,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z459,Z4139,Z459,Z459⟩,⟨Z1356,(R (R Z5082 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2236,(R Z6248 u24 24),Z2236,Z2236⟩,⟨(R u124 Z3103 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z581,Z4370,Z581,Z581⟩,⟨(R u93 Z1488 93),Z5242,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2496 49),(R Z6456 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3458,(R (R Z7686 u24 24) u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z962,(R Z4780 u72 72),Z962,Z962⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5526,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u62 Z2736 62),(R (R Z6788 u16 16) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z250,(R (R (R Z3986 u20 20) u72 72) u84 84),Z250,Z250⟩,⟨Z1196,Z4952,Z1196,Z1196⟩,⟨Z2048,Z6020,Z2048,Z2048⟩,⟨Z2946,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4192 u20 20) u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1383,Z5110,Z1383,Z1383⟩,⟨(R u124 (R u106 Z2280 106) 124),(R (R Z6310 u16 16) u80 80),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7466 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4425,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5314 u20 20) u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2518 113),Z6516,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,(R Z7762 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R Z4814 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,(R Z5598 u100 100),Z1820,Z1820⟩,⟨(R u63 Z2802 63),Z6850,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z294 u72 72),Z4051,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1267 29),Z4980,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2164 106),(R (R Z6110 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3018 63),(R (R Z7406 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z536,Z4237,Z536,Z536⟩,⟨Z1413,(R Z5153 u100 100),Z1413,Z1413⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6341 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3327,(R (R Z7486 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z696,Z4531,Z696,Z696⟩,⟨(R u29 Z1555 29),(R (R Z5348 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),Z6584,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,(R (R Z4862 u72 72) u100 100),Z1134,Z1134⟩,⟨Z1836,Z5698,Z1836,Z1836⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6938 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4082 u100 100),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1318,Z5043,Z1318,Z1318⟩,⟨Z2198,(R Z6188 u24 24),Z2198,Z2198⟩,⟨(R u124 Z3087 124),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z558,(R (R Z4295 u20 20) u84 84),Z558,Z558⟩,⟨(R u124 Z1452 124),Z5211,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2457 u16 16),Z6396,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3385,(R Z7617 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z773 u80 80),Z4693,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,Z5419,Z1606,Z1606⟩,⟨(R u49 Z2589 49),Z6644,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4735 u20 20) u72 72) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5427,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2603 113),Z6664,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,Z4907,Z1140,Z1140⟩,⟨Z1844,Z5739,Z1844,Z1844⟩,⟨Z2872,(R Z7008 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4105,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1328,Z5062,Z1328,Z1328⟩,⟨Z2211,Z6208,Z2211,Z2211⟩,⟨(R u124 Z3092 124),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z563,Z4316,Z563,Z563⟩,⟨(R u29 Z1470 29),Z5222,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2466,Z6408,Z2466,Z2466⟩,⟨Z3420,(R Z7646 u24 24),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z931 u84 84),(R (R Z4758 u72 72) u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5494,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6763 u64 64),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3883,(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1175,Z4932,Z1175,Z1175⟩,⟨(R u103 Z2013 103),Z5976,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2889,(R (R Z7237 u24 24) u64 64),Z2889,Z2889⟩⟩,⟨⟨Z486,(R Z4151 u100 100),Z486,Z486⟩,⟨Z1362,Z5090,Z1362,Z1362⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨(R u62 Z3176 62),(R (R Z7453 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z593,Z4397,Z593,Z593⟩,⟨(R u93 Z1493 93),Z5254,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z6476 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,(R Z7717 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z985 u84 84),(R (R (R (R Z4789 u20 20) u72 72) u84 84) u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1785,Z5537,Z1785,Z1785⟩,⟨(R Z2757 u38 38),(R Z6805 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z264,(R Z3997 u72 72),Z264,Z264⟩,⟨Z1229,Z4960,Z1229,Z1229⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R Z6044 u16 16) u80 80),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u124 Z2976 124),(R Z7361 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z506,Z4200,Z506,Z506⟩,⟨Z1394,Z5122,Z1394,Z1394⟩,⟨(R u45 Z2301 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3310,(R (R Z7471 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4454,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5327 u20 20) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2524 49),Z6540,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,(R Z7781 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3818,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1113,(R Z4826 u72 72),Z1113,Z1113⟩,⟨Z1825,(R Z5613 u100 100),Z1825,Z1825⟩,⟨(R u103 Z2819 103),(R Z6868 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z308,Z4061,Z308,Z308⟩,⟨(R u93 Z1292 93),(R Z4992 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2177 106),Z6132,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 Z3034 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z544,(R (R Z4258 u20 20) u84 84),Z544,Z544⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5194 u20 20) u84 84),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3337,(R Z7521 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z722 u110 110),(R Z4566 u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5363 u20 20) u84 84) u100 100),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2556 113),Z6604,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3656,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4739 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1641,Z5438,Z1641,Z1641⟩,⟨(R u113 Z2613 113),Z6676,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z152,Z3866,Z152,Z152⟩,⟨Z1145,(R Z4911 u100 100),Z1145,Z1145⟩,⟨(R u102 Z1966 102),Z5874,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2876,(R (R Z7071 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,Z5069,Z1344,Z1344⟩,⟨Z2220,Z6224,Z2220,Z2220⟩,⟨(R u124 Z3096 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z568,Z4345,Z568,Z568⟩,⟨(R u29 Z1475 29),Z5229,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6424,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3430,(R (R Z7659 u24 24) u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,(R Z4770 u72 72),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5510,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2682 49),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3958,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1182,(R (R Z4939 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5992,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u49 Z2895 49),(R Z7277 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4171,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1370,Z5097,Z1370,Z1370⟩,⟨Z2251,(R (R Z6296 u16 16) u80 80),Z2251,Z2251⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z600,Z4403,Z600,Z600⟩,⟨(R u93 Z1497 93),Z5264,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R (R Z6489 u24 24) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3493,Z7734,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R Z4799 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R Z5547 u100 100),Z1789,Z1789⟩,⟨(R u102 Z2772 102),Z6839,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z281,(R (R Z4012 u72 72) u100 100),Z281,Z281⟩,⟨(R (R Z1248 u72 72) u84 84),Z4967,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2107 u42 42),Z6068,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u124 (R u106 Z2988 106) 124),(R Z7391 u64 64),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z518,Z4212,Z518,Z518⟩,⟨Z1406,Z5132,Z1406,Z1406⟩,⟨(R u109 Z2320 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,(R (R Z7477 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4490,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2528 49),Z6556,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3566,(R Z7816 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),(R Z4834 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1829,Z5657,Z1829,Z1829⟩,⟨(R u103 Z2832 103),(R Z6882 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z340,Z4068,Z340,Z340⟩,⟨Z1307,(R Z5002 u100 100),Z1307,Z1307⟩,⟨(R (R u106 Z2185 106) u110 110),Z6152,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u124 Z3080 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z548,(R (R Z4272 u20 20) u84 84),Z548,Z548⟩,⟨Z1440,(R (R (R Z5198 u20 20) u84 84) u100 100),Z1440,Z1440⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6364,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3357,(R Z7560 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z747 u16 16),(R Z4574 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),(R (R (R Z5376 u20 20) u84 84) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2576 49),Z6620,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z904 u20 20),(R Z4747 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1653 u80 80),Z5449,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2617 113),Z6693,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3875,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1160,(R (R Z4921 u20 20) u84 84),Z1160,Z1160⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5938,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2880,(R (R Z7080 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R (R Z5076 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2230,(R (R Z6236 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u124 Z3100 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z575,Z4352,Z575,Z575⟩,⟨(R u93 Z1485 93),Z5236,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2492 49),Z6440,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3454,(R (R Z7672 u24 24) u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z958 u20 20),(R (R Z4774 u72 72) u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1735 u38 38),Z5517,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2708 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z244 u101 101),(R Z3980 u72 72),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1193,(R (R Z4946 u20 20) u84 84),Z1193,Z1193⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6008,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u113 Z2933 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4176,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1380,Z5104,Z1380,Z1380⟩,⟨(R u106 Z2272 106),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7463 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z611,Z4408,Z611,Z611⟩,⟨(R u29 Z1501 29),Z5298,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),Z6504,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,(R Z7747 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R (R Z4803 u72 72) u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1810 103),(R Z5588 u100 100),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2787,(R Z6847 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u102 Z291 102),(R Z4031 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4974,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2121 109),Z6084,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z3012 63),(R (R Z7403 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z525,Z4231,Z525,Z525⟩,⟨Z1410,Z5143,Z1410,Z1410⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R Z6332 u16 16) u80 80),(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,⟨Z3324,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z692 u16 16),Z4498,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1552 u126 126),(R (R (R Z5342 u20 20) u84 84) u100 100),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2532 49),Z6572,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,(R (R Z4849 u72 72) u100 100),Z1127,Z1127⟩,⟨Z1833,(R Z5668 u100 100),Z1833,Z1833⟩,⟨Z2843,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u103 Z344 103),Z4075,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1315,(R Z5015 u100 100),Z1315,Z1315⟩,⟨Z2192,(R (R Z6176 u16 16) u80 80),Z2192,Z2192⟩,⟨(R u124 Z3084 124),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z555,(R (R Z4290 u20 20) u84 84),Z555,Z555⟩,⟨(R u124 Z1446 124),Z5208,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6384,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3378,(R Z7596 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z768,Z4678,Z768,Z768⟩,⟨(R u93 Z1591 93),(R (R Z5404 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),Z6632,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,(R Z4754 u72 72),Z908,Z908⟩,⟨(R Z1657 u80 80),Z5459,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6716 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3879,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1169 u24 24),Z4925,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2009 103),Z5964,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2884,(R (R Z7191 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z465,Z4143,Z465,Z465⟩,⟨Z1357,(R (R Z5083 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2237,Z6252,Z2237,Z2237⟩,⟨(R u124 Z3104 124),(R (R Z7446 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z585,Z4374,Z585,Z585⟩,⟨(R u93 Z1489 93),Z5243,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2497 49),(R Z6460 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3460,(R Z7696 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z979,(R (R (R Z4785 u20 20) u72 72) u84 84),Z979,Z979⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5527,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u62 Z2743 62),(R (R Z6789 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z255,(R (R (R Z3988 u20 20) u72 72) u84 84),Z255,Z255⟩,⟨Z1197,Z4953,Z1197,Z1197⟩,⟨Z2049,Z6024,Z2049,Z2049⟩,⟨(R u62 Z2953 62),(R Z7320 u24 24),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z502,Z4194,Z502,Z502⟩,⟨Z1386,Z5111,Z1386,Z1386⟩,⟨(R u124 (R u106 Z2284 106) 124),(R (R Z6312 u16 16) u80 80),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z615,Z4428,Z615,Z615⟩,⟨(R u29 Z1505 29),(R (R Z5315 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),Z6520,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3524,(R Z7767 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨(R u93 Z1083 93),(R Z4815 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5602,Z1821,Z1821⟩,⟨(R u63 Z2805 63),(R Z6855 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z300,Z4055,Z300,Z300⟩,⟨Z1278,(R Z4981 u100 100),Z1278,Z1278⟩,⟨(R u106 Z2165 106),(R (R Z6112 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3023 u60 60),(R (R Z7409 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z539,Z4238,Z539,Z539⟩,⟨Z1414,Z5178,Z1414,Z1414⟩,⟨Z2382,(R (R Z6342 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3328,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z714,Z4532,Z714,Z714⟩,⟨(R u29 Z1556 29),(R (R (R Z5353 u20 20) u84 84) u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,(R (R Z4864 u72 72) u100 100),Z1135,Z1135⟩,⟨Z1837,(R Z5711 u100 100),Z1837,Z1837⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6940 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z354,(R Z4083 u100 100),Z354,Z354⟩,⟨Z1321,Z5058,Z1321,Z1321⟩,⟨Z2199,Z6192,Z2199,Z2199⟩,⟨(R u124 Z3088 124),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z559,(R (R Z4296 u20 20) u84 84),Z559,Z559⟩,⟨(R u124 Z1455 124),(R Z5212 u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6398 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3395,(R Z7641 u24 24),Z3395,Z3395⟩⟩,⟨⟨(R Z774 u80 80),Z4694,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5420,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2590 49),Z6648,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4736 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5432,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2604 113),Z6668,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z139,Z3855,Z139,Z139⟩,⟨Z1142,Z4908,Z1142,Z1142⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5775 u100 100),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2873,(R (R Z7053 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4106,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1330,(R Z5063 u100 100),Z1330,Z1330⟩,⟨Z2212,Z6212,Z2212,Z2212⟩,⟨(R u124 Z3093 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z564,Z4317,Z564,Z564⟩,⟨(R u29 Z1471 29),Z5223,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2467,Z6412,Z2467,Z2467⟩,⟨Z3422,(R (R Z7651 u24 24) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z932 u84 84),(R Z4764 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5495,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2659 124),(R Z6778 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3884,(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1179,Z4933,Z1179,Z1179⟩,⟨(R u103 Z2021 103),Z5980,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2890,Z7240,Z2890,Z2890⟩⟩,⟨⟨Z488,(R Z4152 u100 100),Z488,Z488⟩,⟨Z1364,Z5091,Z1364,Z1364⟩,⟨Z2242,Z6276,Z2242,Z2242⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z594,Z4398,Z594,Z594⟩,⟨(R u93 Z1494 93),(R Z5258 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R Z6480 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,(R Z7726 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z61,Z3773,Z61,Z61⟩,⟨(R Z986 u84 84),(R (R (R Z4793 u20 20) u72 72) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1786 u39 39),Z5538,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u102 Z2763 102),(R Z6817 u64 64),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4002 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1231,Z4961,Z1231,Z1231⟩,⟨(R u103 Z2064 103),Z6052,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u106 Z2982 106),(R Z7369 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z512,Z4202,Z512,Z512⟩,⟨Z1395,Z5123,Z1395,Z1395⟩,⟨(R u45 Z2305 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7472 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4470,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5328 u20 20) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2525 49),Z6544,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,(R Z7790 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,(R Z4827 u72 72),Z1114,Z1114⟩,⟨Z1826,Z5638,Z1826,Z1826⟩,⟨Z2820,(R Z6873 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z314,Z4062,Z314,Z314⟩,⟨(R u93 Z1293 93),Z4996,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2182 106),Z6136,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u124 Z3035 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z545,(R (R Z4262 u20 20) u84 84),Z545,Z545⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5195 u20 20) u84 84),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2395 45),Z6352,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,(R Z7530 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z724,(R Z4567 u100 100),Z724,Z724⟩,⟨(R u29 Z1567 29),(R (R Z5367 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),Z6608,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4740 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1643,Z5439,Z1643,Z1643⟩,⟨(R u113 Z2614 113),Z6680,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z159,Z3868,Z159,Z159⟩,⟨Z1146,Z4915,Z1146,Z1146⟩,⟨(R u102 Z1969 102),Z5898,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2877,(R (R Z7073 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4126 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1347,(R (R Z5073 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2223,Z6228,Z2223,Z2223⟩,⟨(R u124 Z3097 124),(R (R Z7439 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z569,Z4347,Z569,Z569⟩,⟨(R u29 Z1477 29),Z5230,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6428,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3434,(R (R Z7666 u24 24) u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z953,(R Z4771 u72 72),Z953,Z953⟩,⟨Z1712,(R Z5511 u100 100),Z1712,Z1712⟩,⟨(R u49 Z2687 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3976 u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1183,(R (R Z4940 u20 20) u84 84),Z1183,Z1183⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5996,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u49 Z2902 49),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4172,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1374,Z5098,Z1374,Z1374⟩,⟨Z2260,(R (R Z6300 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z605,Z4404,Z605,Z605⟩,⟨(R u93 Z1498 93),(R Z5271 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,Z7735,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1051 29),(R Z4800 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1791 u39 39),Z5572,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2773,Z6840,Z2773,Z2773⟩⟩,⟨⟨(R u102 Z282 102),(R Z4027 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4968,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6074,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2992 106),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z519,(R Z4215 u100 100),Z519,Z519⟩,⟨Z1407,Z5133,Z1407,Z1407⟩,⟨(R u109 Z2321 109),(R (R Z6325 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4493,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),Z6560,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3572,(R Z7831 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1122,(R (R Z4839 u72 72) u100 100),Z1122,Z1122⟩,⟨Z1830,Z5658,Z1830,Z1830⟩,⟨(R Z2835 u127 127),(R (R Z6886 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u103 Z341 103),Z4069,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1309,Z5006,Z1309,Z1309⟩,⟨(R (R u106 Z2187 106) u110 110),Z6160,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u124 Z3081 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z550,(R (R (R Z4274 u20 20) u84 84) u100 100),Z550,Z550⟩,⟨Z1442,(R (R Z5202 u20 20) u84 84),Z1442,Z1442⟩,⟨(R u109 Z2412 109),Z6366,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3359,(R Z7567 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R Z748 u16 16),(R Z4576 u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),(R (R (R Z5377 u20 20) u84 84) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2577 49),Z6624,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z905 u20 20),(R Z4751 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1654,Z5450,Z1654,Z1654⟩,⟨Z2626,Z6696,Z2626,Z2626⟩⟩,⟨⟨(R Z165 u20 20),Z3876,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1161,Z4922,Z1161,Z1161⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z5946,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨Z2881,(R (R Z7117 u24 24) u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z447 65),Z4135,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,(R (R Z5077 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2234,Z6240,Z2234,Z2234⟩,⟨(R u124 Z3101 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z579,Z4354,Z579,Z579⟩,⟨(R u93 Z1486 93),(R Z5237 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2493 49),Z6444,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3455,(R Z7678 u24 24),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z959 u20 20),(R Z4778 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1736 u42 42),Z5521,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2731 u101 101),(R (R Z6786 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z247,(R Z3983 u72 72),Z247,Z247⟩,⟨Z1194,(R (R Z4947 u20 20) u84 84),Z1194,Z1194⟩,⟨Z2030,Z6012,Z2030,Z2030⟩,⟨(R u113 Z2939 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z499,(R (R Z4190 u20 20) u84 84),Z499,Z499⟩,⟨Z1381,(R Z5105 u100 100),Z1381,Z1381⟩,⟨(R u124 Z2274 124),(R (R Z6308 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7464 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4422,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),Z5299,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),Z6508,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3503,Z7748,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R Z4809 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1815 u100 100),Z5593,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2789 63),Z6848,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4032 u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1254,Z4975,Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R Z6100 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z3016 63),(R (R Z7404 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z530,Z4233,Z530,Z530⟩,⟨Z1411,Z5144,Z1411,Z1411⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6336 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3325,(R (R Z7484 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z694 u16 16),(R Z4515 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,(R (R Z5346 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2549 113),Z6576,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3843,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1132,(R Z4854 u72 72),Z1132,Z1132⟩,⟨Z1834,Z5693,Z1834,Z1834⟩,⟨Z2846,(R (R Z6935 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u103 Z345 103),Z4079,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1316,(R Z5017 u100 100),Z1316,Z1316⟩,⟨Z2193,Z6180,Z2193,Z2193⟩,⟨(R u124 Z3085 124),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z556,(R (R Z4293 u20 20) u84 84),Z556,Z556⟩,⟨(R u124 Z1449 124),Z5209,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2435,Z6388,Z2435,Z2435⟩,⟨Z3380,(R Z7604 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R Z771 u80 80),Z4679,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5408 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),Z6636,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z4755 u72 72),Z926,Z926⟩,⟨(R Z1658 u80 80),Z5460,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2651 u20 20),Z6732,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3880,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1170 u24 24),Z4926,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2010 103),Z5968,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2885,(R (R Z7195 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z471,Z4147,Z471,Z471⟩,⟨Z1358,(R (R Z5084 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2238,Z6256,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7447 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z586 u16 16),Z4378,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1490 93),Z5247,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2500 49),(R Z6464 u24 24),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3462,Z7698,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R (R (R Z4786 u20 20) u72 72) u84 84),Z980,Z980⟩,⟨(R u106 Z1758 106),Z5528,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 Z2745 62),(R (R Z6790 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z258,(R Z3990 u72 72),Z258,Z258⟩,⟨Z1198,Z4954,Z1198,Z1198⟩,⟨Z2050,(R Z6028 u64 64),Z2050,Z2050⟩,⟨(R u62 Z2964 62),(R Z7332 u24 24),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u106 Z503 106),Z4196,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1388,Z5115,Z1388,Z1388⟩,⟨(R u124 Z2287 124),(R (R Z6313 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3307 124),(R (R Z7468 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4431 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z5317 u20 20) u84 84) u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2521 113),Z6524,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3525,Z7769,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3814,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R (R Z4816 u72 72) u100 100),Z1095,Z1095⟩,⟨Z1822,Z5603,Z1822,Z1822⟩,⟨(R Z2810 u39 39),Z6856,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z302,(R (R Z4058 u20 20) u84 84),Z302,Z302⟩,⟨(R u93 Z1281 93),Z4986,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2166 106),Z6116,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u124 Z3028 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z541,Z4240,Z541,Z541⟩,⟨Z1416,Z5179,Z1416,Z1416⟩,⟨(R u45 Z2383 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3329,Z7490,Z3329,Z3329⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4535,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5357 u20 20) u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2553 113),Z6592,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1136,Z4904,Z1136,Z1136⟩,⟨Z1838,(R Z5712 u100 100),Z1838,Z1838⟩,⟨Z2868,(R (R Z6944 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z357,(R Z4084 u100 100),Z357,Z357⟩,⟨Z1322,Z5059,Z1322,Z1322⟩,⟨Z2205,Z6196,Z2205,Z2205⟩,⟨(R u124 Z3089 124),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z560,(R (R Z4298 u20 20) u84 84),Z560,Z560⟩,⟨(R u124 Z1458 124),Z5216,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6400 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3399,(R (R Z7642 u24 24) u64 64),Z3399,Z3399⟩⟩,⟨⟨Z776,Z4696,Z776,Z776⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5421 u100 100),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2591 49),(R Z6652 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3649,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4737 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1637,(R Z5433 u100 100),Z1637,Z1637⟩,⟨(R u113 Z2605 113),(R Z6672 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z141,Z3857,Z141,Z141⟩,⟨Z1143,Z4909,Z1143,Z1143⟩,⟨(R u102 Z1962 102),(R Z5779 u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2874,(R (R Z7069 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4108,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1335,Z5067,Z1335,Z1335⟩,⟨Z2214,Z6216,Z2214,Z2214⟩,⟨(R u124 Z3094 124),(R (R Z7436 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z565,Z4328,Z565,Z565⟩,⟨(R u29 Z1473 29),Z5224,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2469,Z6416,Z2469,Z2469⟩,⟨Z3424,(R Z7653 u24 24),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z933 u84 84),(R (R (R Z4768 u20 20) u72 72) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5499,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2665 124),(R (R Z6779 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1180,(R (R Z4937 u20 20) u84 84),Z1180,Z1180⟩,⟨(R u103 Z2022 103),(R Z5984 u24 24),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2891,(R Z7247 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u106 Z489 106),Z4165,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1368,(R Z5092 u100 100),Z1368,Z1368⟩,⟨Z2247,Z6284,Z2247,Z2247⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z595,Z4399,Z595,Z595⟩,⟨(R u93 Z1495 93),Z5262,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),(R Z6484 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,(R Z7731 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,(R (R (R Z4794 u20 20) u72 72) u84 84),Z988,Z988⟩,⟨(R Z1787 u39 39),(R Z5545 u100 100),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2764,(R (R Z6828 u24 24) u64 64),Z2764,Z2764⟩⟩,⟨⟨(R Z271 u38 38),(R Z4007 u72 72),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1236,Z4962,Z1236,Z1236⟩,⟨(R u102 Z2070 102),Z6060,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u124 (R u106 Z2986 106) 124),(R Z7376 u64 64),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z513,Z4206,Z513,Z513⟩,⟨Z1400,Z5127,Z1400,Z1400⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6321 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3317,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4471,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1527 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2526 49),Z6548,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3540,(R Z7795 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1116 u24 24),(R (R Z4828 u72 72) u100 100),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1827,Z5639,Z1827,Z1827⟩,⟨(R u103 Z2823 103),(R Z6877 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z317,Z4065,Z317,Z317⟩,⟨(R u93 Z1299 93),Z4997,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6144,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3051 u127 127),(R (R Z7416 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z546,(R (R Z4266 u20 20) u84 84),Z546,Z546⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5196 u20 20) u84 84),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6356 u24 24),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3351,(R Z7538 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z745 u16 16),(R Z4568 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5368 u20 20) u84 84),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2558 113),Z6612,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4741 u72 72) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1647,Z5443,Z1647,Z1647⟩,⟨(R u113 Z2615 113),(R Z6688 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3873,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1147,Z4916,Z1147,Z1147⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R Z5906 u24 24),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨Z2878,(R (R Z7074 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),Z4129,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,(R (R Z5074 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2224,(R Z6232 u64 64),Z2224,Z2224⟩,⟨(R u124 Z3098 124),(R (R Z7440 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z573,Z4350,Z573,Z573⟩,⟨(R (R u29 Z1483 29) u61 61),Z5231,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6432,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3451,(R Z7667 u24 24),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨Z954,(R Z4772 u72 72),Z954,Z954⟩,⟨(R (R Z1733 u38 38) u42 42),Z5515,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2688 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3977 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1184,(R (R Z4941 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6000,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u49 Z2908 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z496,Z4173,Z496,Z496⟩,⟨Z1375,Z5102,Z1375,Z1375⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R (R Z6301 u16 16) u24 24) u80 80),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u63 Z3228 63),(R (R Z7461 u16 16) u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z606,Z4405,Z606,Z606⟩,⟨(R u93 Z1499 93),(R Z5272 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),Z6496,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,(R Z7740 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1057 29),(R Z4801 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1808 103),Z5573,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u102 Z2776 102),Z6841,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4028 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1251 u72 72),(R Z4969 u100 100),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6076,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2999,(R (R Z7400 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z522,(R Z4216 u100 100),Z522,Z522⟩,⟨Z1408,(R Z5138 u100 100),Z1408,Z1408⟩,⟨(R u109 Z2323 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,(R (R Z7480 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4494,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5340 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2530 49),Z6564,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3574,(R Z7847 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1124,(R Z4844 u72 72),Z1124,Z1124⟩,⟨Z1831,Z5659,Z1831,Z1831⟩,⟨Z2840,(R (R Z6902 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z342 103),Z4070,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1310,Z5007,Z1310,Z1310⟩,⟨(R (R u106 Z2188 106) u110 110),Z6164,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u124 Z3082 124),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z551,(R (R (R Z4275 u20 20) u84 84) u100 100),Z551,Z551⟩,⟨(R u124 Z1443 124),(R (R Z5203 u20 20) u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6368,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3372,(R Z7576 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z750,Z4675,Z750,Z750⟩,⟨(R u93 Z1582 93),(R (R (R Z5378 u20 20) u84 84) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2578 49),(R Z6625 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z906 u20 20),(R (R (R Z4752 u20 20) u72 72) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1655 u80 80),(R Z5454 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2628,(R Z6700 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z166 u20 20),Z3877,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1164,Z4923,Z1164,Z1164⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5956,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2882,(R Z7169 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z455,Z4136,Z455,Z455⟩,⟨Z1355,(R (R (R Z5078 u20 20) u84 84) u100 100),Z1355,Z1355⟩,⟨Z2235,Z6244,Z2235,Z2235⟩,⟨(R u124 Z3102 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z580,Z4369,Z580,Z580⟩,⟨(R u93 Z1487 93),Z5241,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2494 49),(R Z6448 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3456,(R (R Z7684 u24 24) u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z960 u20 20),(R Z4779 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5522 u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2734,(R (R Z6787 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z249,(R Z3984 u72 72),Z249,Z249⟩,⟨Z1195,(R (R Z4948 u20 20) u84 84),Z1195,Z1195⟩,⟨Z2047,Z6016,Z2047,Z2047⟩,⟨Z2942,(R (R Z7305 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4191 u20 20) u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1382,Z5109,Z1382,Z1382⟩,⟨(R u124 Z2278 124),(R (R Z6309 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7465 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4423,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1503 29),Z5303,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2517 113),Z6512,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,(R Z7753 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R Z4813 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,Z5594,Z1819,Z1819⟩,⟨(R u63 Z2796 63),Z6849,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4036 u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u29 Z1255 29),Z4979,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z6108,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z3017 63),(R (R Z7405 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z531,Z4235,Z531,Z531⟩,⟨Z1412,(R Z5151 u100 100),Z1412,Z1412⟩,⟨(R u45 Z2333 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3326,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z695 u16 16),Z4529,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),Z6580,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3845,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1133,(R Z4855 u72 72),Z1133,Z1133⟩,⟨Z1835,Z5694,Z1835,Z1835⟩,⟨Z2852,(R (R Z6937 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u103 Z346 103),Z4080,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1317,Z5042,Z1317,Z1317⟩,⟨Z2197,Z6184,Z2197,Z2197⟩,⟨(R u124 Z3086 124),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z557,(R (R Z4294 u20 20) u84 84),Z557,Z557⟩,⟨Z1451,Z5210,Z1451,Z1451⟩,⟨(R Z2456 u64 64),Z6392,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3382,(R Z7611 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z772 u80 80),Z4680,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1604 u127 127),Z5418,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2588 49),Z6640,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,(R Z4756 u72 72),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5467 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6733 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3881,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R Z1172 u24 24),(R Z4927 u100 100),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2011 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2886,(R (R Z7196 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z476,Z4148,Z476,Z476⟩,⟨Z1359,Z5088,Z1359,Z1359⟩,⟨Z2239,Z6260,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7451 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z587 u16 16),Z4380,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5248 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2502 49),(R Z6468 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3463,(R Z7704 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z983 u84 84),(R (R (R Z4787 u20 20) u72 72) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,(R Z5532 u100 100),Z1765,Z1765⟩,⟨(R u62 Z2749 62),(R (R Z6791 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z259,(R Z3992 u72 72),Z259,Z259⟩,⟨Z1199,Z4955,Z1199,Z1199⟩,⟨(R (R Z2053 u38 38) u39 39),Z6036,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z7341 u24 24),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u106 Z504 106),Z4197,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1391,Z5116,Z1391,Z1391⟩,⟨(R u45 Z2297 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3308 124),(R (R Z7469 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4451,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5321 u20 20) u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2522,Z6528,Z2522,Z2522⟩,⟨Z3527,(R Z7775 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1102,(R Z4821 u72 72),Z1102,Z1102⟩,⟨Z1823,Z5604,Z1823,Z1823⟩,⟨(R u103 Z2816 103),(R Z6862 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z305,(R (R Z4059 u20 20) u84 84),Z305,Z305⟩,⟨(R u93 Z1286 93),Z4987,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2171 106),Z6120,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 Z3029 124),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z542,(R (R Z4254 u20 20) u84 84),Z542,Z542⟩,⟨Z1419,Z5183,Z1419,Z1419⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3333,(R (R Z7511 u24 24) u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4537,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1564 29),(R (R Z5358 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),Z6596,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3850,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1137,(R (R Z4905 u20 20) u84 84),Z1137,Z1137⟩,⟨Z1839,(R Z5713 u100 100),Z1839,Z1839⟩,⟨Z2870,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z360,Z4098,Z360,Z360⟩,⟨Z1323,Z5060,Z1323,Z1323⟩,⟨Z2209,Z6200,Z2209,Z2209⟩,⟨(R u124 Z3090 124),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z561,(R (R Z4300 u20 20) u84 84),Z561,Z561⟩,⟨(R Z1460 u84 84),Z5217,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6401 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3412,(R Z7643 u24 24),Z3412,Z3412⟩⟩,⟨⟨Z830,(R Z4733 u72 72),Z830,Z830⟩,⟨(R (R Z1629 u16 16) u64 64),Z5425,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2600,Z6656,Z2600,Z2600⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32552 ok32552)
