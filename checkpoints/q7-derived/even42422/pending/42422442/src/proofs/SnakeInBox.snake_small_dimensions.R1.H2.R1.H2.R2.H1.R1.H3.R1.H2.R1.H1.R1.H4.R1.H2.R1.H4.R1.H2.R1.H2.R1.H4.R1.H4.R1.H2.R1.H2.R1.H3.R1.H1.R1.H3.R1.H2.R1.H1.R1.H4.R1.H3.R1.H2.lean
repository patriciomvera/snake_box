import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s30963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 9076770976141740277840) (lf 57349)) (node (lf 61026049777679) (lf 9371846801737359360040) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 1116998268757852224) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 8560226073697495678984) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 900812293645844612) (lf 94568939159596) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 136902151184567) (lf 900814488709169196) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 9150593984532266614870) (lf 1777753) (lf 1777753)) (node (lf 68727597867123) (lf 7969885229540465754124) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429905047) (lf 900825483422752832) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 8855337970971087274030) (lf 1630403) (lf 1630403)) (node (lf 193520556818520) (lf 138004279754856) (lf 193520556818520) (lf 193520556818520)) (node (lf 136905641238745) (lf 127555698065512) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8486322024707295297670) (lf 1117015865977405536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 1117010363385823284) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 1130538762373087342) (lf 16577847527) (lf 16577847527)) (node (lf 3375389) (lf 114360350015526) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3482023) (lf 8781713156148537688168) (lf 1597587)) (node (lf 7583686697) (lf 9371909852132142661672) (lf 7583686697) (lf 7583686697)) (node (lf 132506252353741) (lf 1008916274136858696) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438324303) (lf 828740406157099020) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5167751181) (lf 1080958479508570156) (lf 5167751181) (lf 5167751181)) (node (lf 1564851) (lf 1116987273641574444) (lf 1564851) (lf 1564851)) (node (lf 8120901705) (lf 9372063014101892137072) (lf 8120901705) (lf 8120901705)) (node (lf 136355885498596) (lf 130851279847436) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1564815) (lf 918844280247222339) (lf 1564815) (lf 1564815)) (node (lf 56630687948871) (lf 9150548926545760272430) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990885) (lf 1130533259983028262) (lf 1990885) (lf 1990885)) (node (lf 2089211) (lf 13959856208) (lf 2089211) (lf 2089211))) (node (node (lf 128105521160359) (lf 1144052854756982908) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996939) (lf 7896071254737473241142) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803303) (lf 7969633025762309292040) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375413) (lf 972891881070067792) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 8264925065921484406828) (lf 16308953267) (lf 16308953267)) (node (lf 186924762071122) (lf 1117004865827618892) (lf 186924762071122) (lf 186924762071122)) (node (lf 1144046262788341934) (lf 1062930885316018188) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 122893) (lf 100066497314868) (lf 122893) (lf 122893)) (node (lf 1024061) (lf 9372062976718496792620) (lf 1024061) (lf 1024061)) (node (lf 1827037) (lf 16845438984) (lf 1827037) (lf 1827037)) (node (lf 140204444672183) (lf 1107986672933322766) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 88255274414894044227608610) (lf 963882476215304259) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259987013) (lf 1008906378532012084) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1130534361507938372) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902529086) (lf 7305793441184017317910) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15772000427) (lf 8264925063722461151272) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323595) (lf 9371864823832450269238) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052579048063176) (lf 1098959682066612232) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506497) (lf 9076689904751377694788) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 878301994170105896) (lf 11208351879) (lf 11208351879)) (node (lf 105015777091751) (lf 7379517379178834346028) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 1008923970718318670) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856721) (lf 7674593209172499939340) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 945853788350218387) (lf 138551552344116) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 1130494775464869902) (lf 6510338135) (lf 6510338135)) (node (lf 9372058511608756486326) (lf 1098960782383546390) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811084653856798556166) (lf 131954482479182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 1144024264971190324) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 1130538760359821392) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3514795) (lf 107763145932836) (lf 3514795) (lf 3514795))) (node (node (lf 103915460010125) (lf 9371765736944066543656) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 9372080996614564446262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478797) (lf 972878683709308936) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408207) (lf 7969930297422576746566) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3228003) (lf 9076843033735778336848) (lf 1138821)) (node (lf 131404458746023) (lf 8855355982071061905448) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192783) (lf 9150548936441364922432) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 114358336749576) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9814001136676590682123) (lf 900814488306286627) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 136352328261814) (lf 9298059827641410191404) (lf 136352328261814) (lf 136352328261814)) (node (lf 729175) (lf 9298239994716249522262) (lf 729175) (lf 729175)) (node (lf 8389599349) (lf 108861046964236) (lf 8389599349) (lf 8389599349))) (node (node (lf 153937533648904) (lf 107215269249088) (lf 153937533648904) (lf 153937533648904)) (node (lf 5167980613) (lf 918829986730311726) (lf 5167980613) (lf 5167980613)) (node (lf 15101321433) (lf 2056340) (lf 15101321433) (lf 15101321433)) (node (lf 1121531563521933528) (lf 891820488291565636) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57727112241189) (lf 1135030264486920288) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013001) (lf 1117015860944044084) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 16846340214) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 135251071254566) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3342711) (lf 135255768875116) (lf 4630585349)) (node (lf 532525) (lf 9371954888128416448552) (lf 532525) (lf 532525)) (node (lf 131956429430988) (lf 8855446071655795523656) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826438094895) (lf 7969633027961332547596) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 94567463469188) (lf 1135014320024813612) (lf 94567463469188) (lf 94567463469188)) (node (lf 2056371) (lf 8855401020266358947884) (lf 2056371) (lf 2056371)) (node (lf 136904298930377) (lf 1130481580922486792) (lf 136904298930377) (lf 136904298930377)) (node (lf 69827109511255) (lf 1071938084704993294) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1843393) (lf 963880277192015939) (lf 1843393) (lf 1843393)) (node (lf 98531217821735768159698950) (lf 9150593962542034059310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 138001864130628) (lf 1990887) (lf 1990887)) (node (lf 1711436586065756220) (lf 14496727128) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 128104447385737) (lf 774711498374479912) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 9371810780636921724982) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915945) (lf 78074452492296) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522869) (lf 13960151120) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 1387141674136125476) (lf 819749693805723692) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 48934106587207) (lf 9150548943038434689100) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129856946257) (lf 9933258764) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 106505) (lf 109964249595956) (lf 106505) (lf 106505)) (node (lf 138551351550124) (lf 900815587817979950) (lf 138551351550124) (lf 138551351550124)) (node (lf 1827027) (lf 1130511268005314572) (lf 1827027) (lf 1827027)) (node (lf 140204310421719) (lf 7969885230639977381902) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125905692598437) (lf 1080976068271767619) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453641) (lf 918839882200645684) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 16845930564) (lf 7315693605) (lf 7315693605)) (node (lf 1148555360443678942) (lf 8560181045397803286550) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1417261) (lf 864783491727261736) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 1116992771199713334) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579047833768) (lf 828752500516749320) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195205) (lf 8707800059272789360708) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 900827139132686376) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669463) (lf 8855256905078282829868) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 1144031961552699470) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990160) (lf 91268860657676) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10000416900) (lf 864791188510081078) (lf 10000416900) (lf 10000416900)) (node (lf 17114325167) (lf 7527136368864564609070) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 1130517865209397262) (lf 8523604055) (lf 8523604055)) (node (lf 66528440295513) (lf 1098968478964940836) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 96218610196615) (lf 139646433083459) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502125765) (lf 1080976068271767604) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 1130534362850115672) (lf 7047274567) (lf 7047274567)) (node (lf 3490059) (lf 8560262117887677497380) (lf 3490059) (lf 3490059))) (node (node (lf 846771849111306380) (lf 7896071247040891846696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806791) (lf 8855337980866691924032) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792429645) (lf 7305793433487435923464) (lf 68726792429645) (lf 68726792429645)) (node (lf 3424597) (lf 9002947965552190685254) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 130855843250256) (lf 1138823)) (node (lf 1071961176664260774) (lf 963862685006020648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 9150666030031676768320) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 129751499767816) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11476787339) (lf 918841537910636588) (lf 11476787339) (lf 11476787339)) (node (lf 1007677) (lf 8265060173910305767468) (lf 1007677) (lf 1007677)) (node (lf 8120901719) (lf 9372081014206750490710) (lf 8120901719) (lf 8120901719)) (node (lf 8389566517) (lf 9076734909961325903884) (lf 8389566517) (lf 8389566517))) (node (node (lf 19059408908) (lf 1008913531800387648) (lf 19059408908) (lf 19059408908)) (node (lf 125907571875973) (lf 963865983540903982) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305041) (lf 1130533258909286422) (lf 15101305041) (lf 15101305041)) (node (lf 1121531562716496056) (lf 13154549828) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2751766537) (lf 1117024662070427760) (lf 2751766537) (lf 2751766537)) (node (lf 7969930299079227113608) (lf 1135039055815114804) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 7305541231908302716936) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 1044942878038360132) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 925761) (lf 9298275998224501112872) (lf 925761) (lf 925761)) (node (lf 679955) (lf 9150666034429723279432) (lf 679955) (lf 679955)) (node (lf 140203907735783) (lf 738671712144752652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828891447050372) (lf 864786796906020910) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362575925) (lf 8855446056262632734764) (lf 4362575925) (lf 4362575925)) (node (lf 1117015867454570696) (lf 138001058430984) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 69826975162455) (lf 7969669057857863204878) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 352291) (lf 1080973874818842696) (lf 352291) (lf 352291)) (node (lf 1035945575462789314) (lf 9372026949020989390894) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 138004682702958) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 16375775348) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1044928033423917192) (lf 7895981175048344272936) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162629) (lf 9298059833138968330294) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388457) (lf 101165002981384) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506487) (lf 14497022040) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617434119) (lf 3539327) (lf 2617434119) (lf 2617434119)) (node (lf 1499191) (lf 94563234906156) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 9150593979034708475980) (lf 65426781003847) (lf 65426781003847)) (node (lf 7584211025) (lf 9076473701182937939980) (lf 7584211025) (lf 7584211025))) (node (node (lf 1225023080049508360) (lf 123151745187875) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 8523358271) (lf 1008901980485484590) (lf 8523358271) (lf 8523358271)) (node (lf 2056403) (lf 1130531059214909452) (lf 2056403) (lf 2056403)) (node (lf 140204310323383) (lf 9076770939857856561166) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412490009117514285188) (lf 1135019269370642508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852101) (lf 1116998268757737524) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 1130534361642156102) (lf 15638241477) (lf 15638241477)) (node (lf 9408965512754617893054) (lf 114359276273686) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3020201997) (lf 1008898681950601256) (lf 3020201997) (lf 3020201997)) (node (lf 121510062301325) (lf 9371909859828724056118) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 828753600028393480) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 114362363281476) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73733) (lf 1008913530189774888) (lf 73733) (lf 73733)) (node (lf 135801968320663) (lf 864785691690139692) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 1144037459110920270) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 1107986672799105036) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659603) (lf 900827140072210486) (lf 5838659603) (lf 5838659603)) (node (lf 12953575609) (lf 8855301942174068244526) (lf 12953575609) (lf 12953575609)) (node (lf 1843423) (lf 1130534357884059662) (lf 1843423) (lf 1843423)) (node (lf 1693419988264484952) (lf 972868788909965350) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 127004935774343) (lf 1080981571400237142) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035271) (lf 117653516173364) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 16846094424) (lf 7449927719) (lf 7449927719)) (node (lf 3391763) (lf 1044936279760633894) (lf 3391763) (lf 3391763))) (node (node (lf 8707709974640019669132) (lf 9298023796645367906344) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 918839882334961728) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016382146554406048989228) (lf 9002893888271801679880) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359067) (lf 9076770970644182138950) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3195245) (lf 129756868477016) (lf 1204363)) (node (lf 8781505959233624260750) (lf 1134999473396236328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965257) (lf 9372062987713613070400) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 666610819571761164) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 1008900880973791267) (lf 1155085) (lf 1155085)) (node (lf 1564861) (lf 9371864818334892130348) (lf 1564861) (lf 1564861)) (node (lf 729161) (lf 9298276029010826690656) (lf 729161) (lf 729161)) (node (lf 139104933028069) (lf 9076770938758344933388) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 19059408908) (lf 1135012670153392192) (lf 19059408908) (lf 19059408908)) (node (lf 1026930679425286276) (lf 1135002771931119662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942187) (lf 16845668388) (lf 942187) (lf 942187)) (node (lf 1040507) (lf 13288767558) (lf 1040507) (lf 1040507))) (node (node (lf 101716168335525) (lf 1144046259834699888) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443753096) (lf 1144052852273938484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 6051171642093026263048) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326247) (lf 972886383511928902) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 3557187603) (lf 7084333445201925619756) (lf 3557187603) (lf 3557187603)) (node (lf 1089988771729391762) (lf 9372081006510169096264) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140203773452463) (lf 891794099475628044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745222795) (lf 1008913530592428078) (lf 11745222795) (lf 11745222795)) (node (lf 499765) (lf 9150666019036560490540) (lf 499765) (lf 499765)) (node (lf 1007711) (lf 1130533257969762312) (lf 1007711) (lf 1007711)) (node (lf 136905775538391) (lf 90169483231246) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 864791188308672564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 1130517868833275972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9335178535360133824700) (lf 936849887629803542) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400875) (lf 9371720700947792756776) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 8265060179407863906358) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136905372803273) (lf 972858892500008968) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506491) (lf 16510287990) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 878297596123529256) (lf 10134560903) (lf 10134560903)) (node (lf 11437512784544503578662) (lf 1116987273641361452) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 9298239989218691383372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584161873) (lf 8707601870102859120652) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161191059) (lf 131954482479156) (lf 14161191059) (lf 14161191059)) (node (lf 12953575607) (lf 1144009971319865390) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 1130538755796418572) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957968363702) (lf 135249460641806) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 30239724216359) (lf 117653516173379) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 109956397858868) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 16845946950) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 7969741127546529169444) (lf 3293443) (lf 3293443))) (node (node (lf 90673421238057828838834188) (lf 7527091329569755938856) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 9371954895824997842998) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 91268592222216) (lf 16040943787) (lf 16040943787)) (node (lf 3457357) (lf 127556503011396) (lf 3457357) (lf 3457357)))) (node (node (node (lf 110512261111943) (lf 1144006675268616232) (lf 110512261111943) (lf 110512261111943)) (node (lf 9076626847213796245654) (lf 9150449846254446313516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 1135043453861691470) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 8560172032700990390284) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642899) (lf 1080971125167358006) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 7527172397661583638574) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 137998776827926) (lf 1843297) (lf 1843297)) (node (lf 136905775554745) (lf 107764488765508) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6715398561535624495238) (lf 1135024766928781398) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595147913) (lf 138546787237940) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 1130534364192292972) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 107763280150566) (lf 3408153) (lf 3408153))) (node (node (lf 3154436111) (lf 8265042157312772997160) (lf 3154436111) (lf 3154436111)) (node (lf 100949364644900102929432590) (lf 9298077853035035983936) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639757) (lf 8560181037701221892104) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375457) (lf 129755660517446) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 118761215164496) (lf 286725)) (node (lf 91277957943849737030778894) (lf 918826688195428392) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436465229) (lf 1135012667535769664) (lf 5436465229) (lf 5436465229)) (node (lf 132507057823917) (lf 8707800026287440527368) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 900812293645844612) (lf 864785697394393132) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 136901614297257) (lf 7896107278036934131756) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288983) (lf 9298167937122211463254) (lf 6510288983) (lf 6510288983)) (node (lf 8121131123) (lf 8560181039900245147660) (lf 8121131123) (lf 8121131123))) (node (node (lf 963870385950048390) (lf 918839882200670272) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1663171) (lf 9150485876150976970798) (lf 1663171) (lf 1663171)) (node (lf 193520556818512) (lf 138004548190316) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905641238713) (lf 130854232948846) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1384489) (lf 1135030259721961507) (lf 1384489) (lf 1384489)) (node (lf 119310502109321) (lf 1135024762163740724) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 16846274670) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 118758396592166) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3195253) (lf 130857453863016) (lf 7158066364012550996100)) (node (lf 532527) (lf 8855446054063609479208) (lf 532527) (lf 532527)) (node (lf 132506252353737) (lf 1080973869248528456) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438324271) (lf 7231763265011608305676) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5167751181) (lf 1080971124496269356) (lf 5167751181) (lf 5167751181)) (node (lf 1564843) (lf 1135001672419491884) (lf 1564843) (lf 1564843)) (node (lf 123709622509769) (lf 9372081028500401651824) (lf 123709622509769) (lf 123709622509769)) (node (lf 138554908754148) (lf 675621317495668750) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1826959) (lf 918844288233209928) (lf 1826959) (lf 1826959)) (node (lf 47834057990151) (lf 9298122879135705120814) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876163) (lf 1130534359494672422) (lf 1876163) (lf 1876163)) (node (lf 2056435) (lf 1044953870738718808) (lf 2056435) (lf 2056435))) (node (node (lf 128104447402121) (lf 1144052852273938499) (lf 128104447402121) (lf 128104447402121)) (node (lf 7181295691) (lf 8855301946572114755638) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404873) (lf 8559928836122088685576) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391797) (lf 1044949475108126800) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 16308920467) (lf 8855220876281263800364) (lf 16308920467) (lf 16308920467)) (node (lf 186924762021956) (lf 1144026463994495052) (lf 186924762021956) (lf 186924762021956)) (node (lf 1144045712696983726) (lf 1071938084570775564) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5435940877) (lf 105564055535668) (lf 5435940877) (lf 5435940877)) (node (lf 12953559213) (lf 9372080991117006307372) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 1130481581190922252) (lf 1810643) (lf 1810643)) (node (lf 136905775440087) (lf 12349194254) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88255274378863047984037892) (lf 963882483530252364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 1080963973643681844) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1130537660042870852) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902398014) (lf 7674728322658879438870) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745452171) (lf 8855220874082240544808) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 963870381587415094) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 1107966881321369608) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522881) (lf 108864805060676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 864783498371137576) (lf 13355835527) (lf 13355835527)) (node (lf 135802505339063) (lf 7527091331768779194412) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881991) (lf 1080981565829988430) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587536) (lf 7969741114352389636108) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10000416900) (lf 139648916504628) (lf 10000416900) (lf 10000416900)) (node (lf 1564855) (lf 8264961095818015064110) (lf 1564855) (lf 1564855)) (node (lf 6510338127) (lf 138001058480142) (lf 6510338127) (lf 6510338127)) (node (lf 2039929) (lf 10067542038) (lf 2039929) (lf 2039929))) (node (node (lf 88859811120682653817520134) (lf 136352529055822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745161) (lf 112155421147188) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 16846028880) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 8560181053094384680996) (lf 3547567) (lf 3547567))) (node (node (lf 130304812884133) (lf 7379562412976084877352) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 900825483825446976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 1044936277747367944) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457359) (lf 8560226107782356140102) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 127557308317776) (lf 1204357)) (node (lf 131403384938639) (lf 9150503887250951602216) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223439) (lf 9298122889031309770816) (lf 6510223439) (lf 6510223439)) (node (lf 139104127590573) (lf 8560262102494514708488) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597722763) (lf 900814494413422636) (lf 9597722763) (lf 9597722763)) (node (lf 136351858475176) (lf 9371846803936382615596) (lf 136351858475176) (lf 136351858475176)) (node (lf 66526963769431) (lf 9372026971011221946454) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867061) (lf 8560226075896518934540) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 18791202838) (lf 963875884313002048) (lf 18791202838) (lf 18791202838)) (node (lf 97926681079912863791333380) (lf 7896125293534955274286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321425) (lf 1130511268676403222) (lf 15101321425) (lf 15101321425)) (node (lf 1121531563521933496) (lf 936856484565352516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2751782921) (lf 1144037459110920259) (lf 2751782921) (lf 2751782921)) (node (lf 128107132035209) (lf 1135030259721961524) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 5239505895649074839560) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 891820490707484740) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 135256305746036) (lf 2483134469)) (node (lf 925741) (lf 9150666016837537234984) (lf 925741) (lf 925741)) (node (lf 131956429430984) (lf 9150593976835685220424) (lf 131956429430984) (lf 131956429430984)) (node (lf 110621361578709332567834670) (lf 8707502790911056789516) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 112159649513604) (lf 1144008874291871788) (lf 112159649513604) (lf 112159649513604)) (node (lf 2056363) (lf 9150548925446248644652) (lf 2056363) (lf 2056363)) (node (lf 123159866687688) (lf 137998642511880) (lf 123159866687688) (lf 123159866687688)) (node (lf 69827109511223) (lf 1098959682469265422) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1835200) (lf 1080973869248479267) (lf 1835200) (lf 1835200)) (node (lf 127008023060679) (lf 9298167915131978907694) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 138003206307928) (lf 1892547) (lf 1892547)) (node (lf 1711436586065690684) (lf 15570468968) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 128105521160329) (lf 7084324435803647606824) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053954476615417994) (lf 7896107283534492270646) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 128108608430249) (lf 675621317093015560) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359031) (lf 1044953873154637912) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 11363716799950764785700) (lf 864785690750517292) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 65426915254343) (lf 9298122895628379537484) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211053) (lf 828744804203675660) (lf 7584211053) (lf 7584211053))) (node (node (lf 5435924489) (lf 112163272884276) (lf 5435924489) (lf 5435924489)) (node (lf 1564735) (lf 918829986595897390) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 1130512367516958732) (lf 1827019) (lf 1827019)) (node (lf 140204310421687) (lf 9076689875064563744782) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905692565637) (lf 1080976073842098252) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 105558351282228) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 1130517868967493702) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443678910) (lf 7969930271034297679894) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3020251173) (lf 900812289283096616) (lf 3020251173) (lf 3020251173)) (node (lf 130306155323589) (lf 8265105215404137693238) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052578913616040) (lf 7231862342004387381256) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293509) (lf 8781587035567761784900) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 918841537642201128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135801968418983) (lf 9371765739143089799212) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 1080987063388209230) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507124957392) (lf 936849886958714892) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1220740) (lf 878307492667850806) (lf 1220740) (lf 1220740)) (node (lf 2089151) (lf 864786791201767470) (lf 2089151) (lf 2089151)) (node (lf 8523604047) (lf 1130522263255973902) (lf 8523604047) (lf 8523604047)) (node (lf 66528306077785) (lf 11007066148) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 127005338443943) (lf 139651063988302) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147973) (lf 1117004865827602484) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 1130537661385048152) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 8707836070477622345764) (lf 3408145) (lf 3408145))) (node (node (lf 1062952877763674276) (lf 8265006128515753967656) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523106831) (lf 9150485886046581620800) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792233005) (lf 7674728314962298044424) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473749) (lf 9076734941847163109446) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 134154378182736) (lf 1204359)) (node (lf 1071952929991475342) (lf 1008898681950814248) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223437) (lf 9298239982621621616704) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368016167084) (lf 130851011411976) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624270987) (lf 94568939372588) (lf 13624270987) (lf 13624270987)) (node (lf 516147) (lf 8855355984270085161004) (lf 516147) (lf 516147)) (node (lf 6510288969) (lf 9150666047623862812768) (lf 6510288969) (lf 6510288969)) (node (lf 7852564533) (lf 114358605185036) (lf 7852564533) (lf 7852564533))) (node (node (lf 2326540) (lf 1080969474624847936) (lf 2326540) (lf 2326540)) (node (lf 1026932878649893058) (lf 1008901980485697582) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101272273) (lf 1130534358420930582) (lf 15101272273) (lf 15101272273)) (node (lf 1121530463204868280) (lf 936857584076980294) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 7046766629) (lf 1135039058432458864) (lf 7046766629) (lf 7046766629)) (node (lf 8560226109437932765320) (lf 1144046255204073524) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 7674476113383164837896) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 1098986073566904388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 11216124835161132335144) (lf 9372062974519473537064) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16309215443) (lf 9298239987019668127816) (lf 16309215443) (lf 16309215443)) (node (lf 132507192058031) (lf 747678911399510028) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112161729912964) (lf 878307492130979886) (lf 112161729912964) (lf 112161729912964)) (node (lf 532541) (lf 9150593961442522431532) (lf 532541) (lf 532541)) (node (lf 136354476007624) (lf 1130511267736879112) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826975031351) (lf 9076473702282449567758) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 417827) (lf 1117002666804314179) (lf 417827) (lf 417827)) (node (lf 963880284776317062) (lf 9298276001523035996206) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 138005085356148) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703804) (lf 16509993078) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8560118005452542083208) (lf 8264916056523206393896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535388872717) (lf 9371846809433940754486) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 882786899952435208) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 15570763880) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 131954482479139) (lf 4764917767) (lf 4764917767)) (node (lf 30239992635415) (lf 963864884029063212) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 9298167931624653324364) (lf 65426781003799) (lf 65426781003799)) (node (lf 62129722695761) (lf 6125057699778824273932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1234031381231878163) (lf 123156241842228) (lf 1234031381231878163) (lf 1234031381231878163)) (node (lf 4228309039) (lf 1080959575597154350) (lf 4228309039) (lf 4228309039)) (node (lf 2056395) (lf 1130533258238197772) (lf 2056395) (lf 2056395)) (node (lf 140204310192311) (lf 118756785979406) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1026913085091496068) (lf 1144026463994478659) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874309) (lf 1135012667535654964) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 1130537660177088582) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 118757322850326) (lf 3187075) (lf 3187075))) (node (node (lf 7315234853) (lf 1116985074618105896) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323533) (lf 8855446061760190873654) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 7674593206973476683784) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 8560262135479863541828) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335881) (lf 1080956277062172707) (lf 335881) (lf 335881)) (node (lf 7010591510958326464662) (lf 7896071249239915102252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1117024657037197390) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 12349177868) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 918841538581725238) (lf 5838921751) (lf 5838921751)) (node (lf 12953559225) (lf 9150449847353957941294) (lf 12953559225) (lf 12953559225)) (node (lf 17114587351) (lf 1130537656418992142) (lf 17114587351) (lf 17114587351)) (node (lf 1693419988130267224) (lf 1044926382948024358) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 100617059360903) (lf 1117010368419266646) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 123151745400884) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798663) (lf 1130533264412213352) (lf 7986798663) (lf 7986798663)) (node (lf 3162391) (lf 12349390886) (lf 3162391) (lf 3162391))) (node (node (lf 1062952877763625100) (lf 9371810772940340330536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 7896125303430559924288) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091627) (lf 107761266884616) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391835) (lf 118760544075846) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 130856380121176) (lf 1335435)) (node (lf 4362461229) (lf 8265105207707556298792) (lf 4362461229) (lf 4362461229)) (node (lf 7584096337) (lf 918844280381472840) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574799) (lf 5534662810227242549260) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 106501) (lf 1008900885470511148) (lf 106501) (lf 106501)) (node (lf 1548467) (lf 963864884029276204) (lf 1548467) (lf 1548467)) (node (lf 991321) (lf 9372063005305799114848) (lf 991321) (lf 991321)) (node (lf 1135043461982863588) (lf 118756651761676) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237135) (lf 1135012667535679552) (lf 1237135) (lf 1237135)) (node (lf 1026932878448541828) (lf 1144009971320078382) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 106994141370981130044981282) (lf 1130511269750145062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007731) (lf 972891878654148688) (lf 1007731) (lf 1007731))) (node (node (lf 92919941079177) (lf 1135043456478969976) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 7379562420672666271798) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 6124958618387998687240) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457325) (lf 1098987173078532166) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 3691405331) (lf 7527055302971760164908) (lf 3691405331) (lf 3691405331)) (node (lf 7852417093) (lf 963882476215320652) (lf 7852417093) (lf 7852417093)) (node (lf 1144046262788374758) (lf 936830095749414924) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11745222791) (lf 1080959579020197934) (lf 11745222791) (lf 11745222791)) (node (lf 8389107765) (lf 9298239971626505338924) (lf 8389107765) (lf 8389107765)) (node (lf 680011) (lf 1130534357481406472) (lf 680011) (lf 680011)) (node (lf 136905775538359) (lf 8560036925811680657422) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1466531) (lf 1144024269602144328) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 918834384642424884) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1130522266879852612) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 972878684648833046) (lf 2089087) (lf 2089087))) (node (node (lf 3154485291) (lf 783718697629237288) (lf 3154485291) (lf 3154485291)) (node (lf 12248998395249496195084) (lf 8855355989767643299894) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136905372803241) (lf 1044916486538067976) (lf 136905372803241) (lf 136905372803241)) (node (lf 3350935) (lf 7674737355146901635140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 92369915904040) (lf 11208302727) (lf 11208302727)) (node (lf 11437512784544503578646) (lf 1135001672419278892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103366625961301253300994070) (lf 9372026965513663807564) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107241) (lf 90169349013516) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 136350381572148) (lf 12013723795) (lf 12013723795)) (node (lf 12953575599) (lf 7084369475098456277038) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 9396248588) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957968232630) (lf 936831195797913622) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 30239724199943) (lf 117660831105102) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259970569) (lf 1008916274136809524) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1130533262801600592) (lf 16443547845) (lf 16443547845)) (node (lf 3416479) (lf 91270471270436) (lf 3416479) (lf 3416479))) (node (node (lf 95119232770189) (lf 8264961092519480180776) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 9298239977124063477814) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 882806691161735176) (lf 15772246187) (lf 15772246187)) (node (lf 3490125) (lf 129755526299716) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110512261111941) (lf 1144021519011135528) (lf 110512261111941) (lf 110512261111941)) (node (lf 9076653869361651826838) (lf 9298023798844391161900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 1144050653250650190) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16309182643) (lf 8707745985290935238668) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145171) (lf 1135007172595253302) (lf 118209782145171) (lf 118209782145171)) (node (lf 614467) (lf 900815588220796974) (lf 614467) (lf 614467)) (node (lf 53332690018385) (lf 137999850569766) (lf 53332690018385) (lf 53332690018385)) (node (lf 136905775456473) (lf 108864000393286) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8486322024707362447522) (lf 1080987066810892384) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119311039013061) (lf 139646433083444) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 1130537662727225452) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 7674737338654227218470) (lf 3424537) (lf 3424537))) (node (node (lf 7449468967) (lf 8855337967672552390696) (lf 7449468967) (lf 7449468967)) (node (lf 100949364644899552838074382) (lf 9371864829330008408128) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639725) (lf 9002902895471056437256) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408225) (lf 134153707094086) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 8707908152260916215888) (lf 77978150488493595035746308)) (node (lf 131403384971431) (lf 7896125290236420390952) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434569) (lf 1144019866924728384) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 8781587002582412951560) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 109962438189190) (lf 864785690951942188) (lf 109962438189190) (lf 109962438189190)) (node (lf 136902151184553) (lf 8265042159511796252716) (lf 136902151184553) (lf 136902151184553)) (node (lf 5973401673) (lf 9371954913417183887446) (lf 5973401673) (lf 5973401673)) (node (lf 66528306159669) (lf 8707754992490189996044) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5972877321) (lf 918841539252813888) (lf 5972877321) (lf 5972877321)) (node (lf 1728707) (lf 9298059828740921819182) (lf 1728707) (lf 1728707)) (node (lf 193520556769360) (lf 138004682408046) (lf 193520556769360) (lf 193520556769360)) (node (lf 136905641107641) (lf 134152767832180) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2751782949) (lf 1135030262339436640) (lf 2751782949) (lf 2751782949)) (node (lf 128106595131529) (lf 1144031961552699444) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 1130538762775740532) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 127554489745446) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3162487) (lf 134155988795496) (lf 1089541)) (node (lf 925743) (lf 9150593959243499175976) (lf 925743) (lf 925743)) (node (lf 123159329734856) (lf 8265105225299742343240) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826438291535) (lf 7305550241306580729868) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835723) (lf 1116987276527599660) (lf 112711552835723) (lf 112711552835723)) (node (lf 2056383) (lf 1144008871808450604) (lf 2056383) (lf 2056383)) (node (lf 136904298930391) (lf 9372081032898448162936) (lf 136904298930391) (lf 136904298930391)) (node (lf 138555110105316) (lf 101165003030542) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 12819030159) (lf 109964249645128) (lf 12819030159) (lf 12819030159)) (node (lf 98531217785703672605851654) (lf 9371909855430677545006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 1130537658029604902) (lf 1876131) (lf 1876131)) (node (lf 2056427) (lf 1098997066267263064) (lf 2056427) (lf 2056427))) (node (node (lf 101716168319113) (lf 1144052856904466556) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302214667) (lf 9150449851752004452406) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404841) (lf 8707502788712033533960) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424565) (lf 1062963873617641552) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1089971177395601554) (lf 9297942734051098345516) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 186924762071108) (lf 8265105227498765598796) (lf 186924762071108) (lf 186924762071108)) (node (lf 1974385) (lf 1098959682335047692) (lf 1974385) (lf 1974385))) (node (node (lf 122889) (lf 109955995041827) (lf 122889) (lf 122889)) (node (lf 16980123837) (lf 819750793317351470) (lf 16980123837) (lf 16980123837)) (node (lf 1810635) (lf 137998642544652) (lf 1810635) (lf 1810635)) (node (lf 136905775440055) (lf 107761669537806) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88255274414891845003001860) (lf 1008918477656555596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852103) (lf 1135007169977434164) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852630117) (lf 1130538759554515012) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544365527102) (lf 8560172038198548529174) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15772016811) (lf 9150368779262130241576) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 1008906378532208694) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855486620552901755048) (lf 9933225992) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3547567) (lf 7969930296323065118788) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 878307491728326696) (lf 11208417415) (lf 11208417415)) (node (lf 101717107859607) (lf 7896026213243641315372) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 1117010363385823310) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507124990184) (lf 8560036924712169029644) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10000416900) (lf 139651063988276) (lf 10000416900) (lf 10000416900)) (node (lf 17114325175) (lf 9371765740242601426990) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 1130511268139532302) (lf 8523620447) (lf 8523620447)) (node (lf 66528440393833) (lf 101166076821540) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88859811120685952352403462) (lf 138546787237955) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135164195684672269221896) (lf 963882476215304244) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 1130531064315183192) (lf 7449944167) (lf 7449944167)) (node (lf 3358987) (lf 108862657576996) (lf 3358987) (lf 3358987))) (node (node (lf 130303739076749) (lf 7527136365566029725736) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 7896107289032050409536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 1107986672530669576) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375445) (lf 8707800060372300988486) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 8781713142954398154832) (lf 1335429)) (node (lf 131404458745999) (lf 9298077839840896450600) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965263) (lf 9371909865326282195008) (lf 7583965263) (lf 7583965263)) (node (lf 130307497500845) (lf 118756383326216) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476770955) (lf 900827139401121836) (lf 11476770955) (lf 11476770955)) (node (lf 1116998273120780456) (lf 918828887218683948) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510288983) (lf 9298276023513268551766) (lf 6510288983) (lf 6510288983)) (node (lf 66528306044981) (lf 8707800028486463782924) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 153937533648904) (lf 963875879145463872) (lf 153937533648904) (lf 153937533648904)) (node (lf 125907840344261) (lf 8265060175009817395246) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961617) (lf 1130512368188047382) (lf 123709890961617) (lf 123709890961617)) (node (lf 1121531563521802424) (lf 972885281584382020) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7046766631) (lf 1144037463741677664) (lf 7046766631) (lf 7046766631)) (node (lf 128107668906121) (lf 1144037459110920244) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 666609719791681544) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 936856486981271620) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 532521) (lf 9298239969427482083368) (lf 532521) (lf 532521)) (node (lf 1080987069898653896) (lf 9298167929425630068808) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203907735787) (lf 78074720927756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828891447050372) (lf 1144021519279570988) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1126004373065187498) (lf 9298122878036193493036) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 136354476007638) (lf 1130485978969063432) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440148023) (lf 9933275150) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 303139) (lf 1080973872671359048) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 9371954891426951331886) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 138004280049768) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675347516) (lf 15838904428) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 828755251310133384) (lf 7379472340983537303592) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679437) (lf 8265042165009354391606) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 738671711876317192) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408183) (lf 1098997068683182168) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (node (lf 1387172460931489842) (lf 900814488306352172) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 48934106488855) (lf 9371909871923351961676) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913489) (lf 7305586270103599759372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 663565) (lf 13086867508) (lf 663565) (lf 663565)) (node (lf 4362592311) (lf 95662746533934) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 1130517865075179532) (lf 2056415) (lf 2056415)) (node (lf 135805995245751) (lf 7969930266636251168782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 774711505958748292) (lf 1117004870861127756) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 48933166964745) (lf 963875879145439284) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 1130522267014070342) (lf 15906709733) (lf 15906709733)) (node (lf 1148555360443547838) (lf 8560226081394077073430) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7315234859) (lf 92364211650600) (lf 7315234859) (lf 7315234859)) (node (lf 114912724033677) (lf 8855401025763917086774) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 7969732104954111623176) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 9002947964452679057476) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 963877533915988008) (lf 1122313) (lf 1122313)) (node (lf 135801968418967) (lf 7379562415175108132908) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 1117015860944044110) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506990739664) (lf 972878683977744396) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1237015) (lf 900819991971561526) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 7896071250339426730030) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 1130531059349127182) (lf 15101321431) (lf 15101321431)) (node (lf 1693419988264583256) (lf 891803995617148966) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100616656707719) (lf 1008923970718318659) (lf 100616656707719) (lf 100616656707719)) (node (lf 110514274869385) (lf 1135019264605519924) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 1130538760896692312) (lf 7986864231) (lf 7986864231)) (node (lf 3457297) (lf 118758262374436) (lf 3457297) (lf 3457297))) (node (node (lf 1062944631225090188) (lf 8855301938875533361192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806735) (lf 9298059838636526469184) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630988) (lf 7969876220142187741192) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3539285) (lf 114362497499206) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3506539) (lf 135253889826896) (lf 1335431)) (node (lf 1071961176664260750) (lf 1080956277062484008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583965261) (lf 9372026958916594040896) (lf 7583965261) (lf 7583965261)) (node (lf 8855504637150434525356) (lf 134149546344456) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624500363) (lf 107213927071788) (lf 13624500363) (lf 13624500363)) (node (lf 417835) (lf 9150503889449974857772) (lf 417835) (lf 417835)) (node (lf 8120967257) (lf 9298240000213807661152) (lf 8120967257) (lf 8120967257)) (node (lf 112434676557187077582389300) (lf 8560262104693537964044) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 2326588) (lf 1080969471201927232) (lf 2326588) (lf 2326588)) (node (lf 918844288368394372) (lf 1080959575597367342) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764496) (lf 1130537656955863062) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2056315) (lf 972886381096009798) (lf 2056315) (lf 2056315))) (node (node (lf 57727112224777) (lf 1135039060579942512) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 1135043453861691444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820872) (lf 7969624018563054534664) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3211559) (lf 13154844740) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 9372080988917983051816) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 9372026963314640552008) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735727) (lf 101165003014156) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171471) (lf 900827139535339566) (lf 1171471) (lf 1171471)) (node (lf 8389140541) (lf 9298167914032467279916) (lf 8389140541) (lf 8389140541)) (node (lf 778323) (lf 1130522262853320712) (lf 778323) (lf 778323)) (node (lf 113038991888536552793096246) (lf 82472901722126) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1351843) (lf 1117002671837872200) (lf 1351843) (lf 1351843)) (node (lf 1035937878814244998) (lf 9372062977818008420398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 2056376) (lf 1990851) (lf 1990851)) (node (lf 1139548161054572732) (lf 91269531746326) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1044936279962468488) (lf 8855211866882985787432) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928820162573) (lf 918834384776822838) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899561) (lf 891794099207192584) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 15839199340) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 774711505823563816) (lf 4765048839) (lf 4765048839)) (node (lf 65424633258007) (lf 1008900880973856812) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907527) (lf 9371954907919625748556) (lf 65427317907527) (lf 65427317907527)) (node (lf 7584194665) (lf 7969732107153134878732) (lf 7584194665) (lf 7584194665))) (node (node (lf 10134659219) (lf 123151745310772) (lf 10134659219) (lf 10134659219)) (node (lf 8523341879) (lf 1116988373152989230) (lf 8523341879) (lf 8523341879)) (node (lf 1126021967398977738) (lf 1130534357749841932) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 135805189939383) (lf 129751902421006) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026915284114751620) (lf 1144026468625399884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 1144019866924613684) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 828753601907441700) (lf 3195139) (lf 3195139))) (node (node (lf 7315234829) (lf 1134999473396023336) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629957) (lf 9150593966940080570422) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 7969741112153366380552) (lf 15906726059) (lf 15906726059)) (node (lf 3457353) (lf 118760409858116) (lf 3457353) (lf 3457353)))) (node (node (node (lf 598025) (lf 1134999476013858856) (lf 598025) (lf 598025)) (node (lf 9076653869361651925158) (lf 8265006130714777223212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 1135039055815114830) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662515) (lf 7305793435686459179020) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777044238822162438) (lf 1008906378532118582) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115624304824) (lf 9298023799943902789678) (lf 106115624304824) (lf 106115624304824)) (node (lf 1827031) (lf 1130538755930636302) (lf 1827031) (lf 1827031)) (node (lf 136905775554793) (lf 1098969578476568614) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005875364007) (lf 1135024764781297750) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 131948912164916) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798631) (lf 1130534363923857512) (lf 7986798631) (lf 7986798631)) (node (lf 3293463) (lf 7674728331454972461094) (lf 3293463) (lf 3293463))) (node (node (lf 1433647) (lf 7527172394363048755240) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 8855355995265201438784) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507057873101) (lf 7674737322161552801800) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473755) (lf 9076843028238220197958) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597579) (lf 3309933) (lf 134154915053656) (lf 1597579)) (node (lf 385069) (lf 8855401018067335692328) (lf 385069) (lf 385069)) (node (lf 123709085556937) (lf 8265060189303468556360) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574767) (lf 6051171644292049518604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 368653) (lf 1008900880973979692) (lf 368653) (lf 368653)) (node (lf 1548459) (lf 1008900880974069804) (lf 1548459) (lf 1548459)) (node (lf 6510288969) (lf 9372081019704308629600) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461982863588) (lf 127552744914956) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1564823) (lf 1135014321366990912) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1130522264866586662) (lf 1892581) (lf 1892581)) (node (lf 1007723) (lf 1044949472692207696) (lf 1007723) (lf 1007723))) (node (node (lf 128104447402149) (lf 1135043453861691459) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 7527136373262611120182) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487591464) (lf 828740405888663560) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359023) (lf 1107994372333289542) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 7717969971) (lf 783720898397323308) (lf 7717969971) (lf 7717969971)) (node (lf 7852466245) (lf 1008918473160114252) (lf 7852466245) (lf 7852466245)) (node (lf 1080995317913796782) (lf 972858892768444428) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95667109314694) (lf 1135002774548742190) (lf 95667109314694) (lf 95667109314694)) (node (lf 499757) (lf 9372026947921477763116) (lf 499757) (lf 499757)) (node (lf 1007691) (lf 1130537656016338952) (lf 1007691) (lf 1007691)) (node (lf 140204444672231) (lf 91268994875406) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1351717) (lf 112155421147203) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 100060793061428) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 1130531062973005892) (lf 7315726437) (lf 7315726437)) (node (lf 69826975227999) (lf 1107986673470193686) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11745468587) (lf 7084333443002902364200) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386380) (lf 9150503894947532996662) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789159081) (lf 1062930885047582728) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375425) (lf 7969885260326791331908) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 107213658423336) (lf 13355786375) (lf 13355786375)) (node (lf 101717107957927) (lf 1144008871808237612) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 9372062994310682837068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107217) (lf 7231871351402665394188) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161207443) (lf 136347495456820) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 7379517380278345973806) (lf 1581247) (lf 1581247)) (node (lf 138553499295948) (lf 16845471756) (lf 138553499295948) (lf 138553499295948)) (node (lf 9150697582724241866934) (lf 972859992816943126) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 56628540203047) (lf 123151745400899) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333810761) (lf 1117002666804314164) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 1130534362313244752) (lf 16443547813) (lf 16443547813)) (node (lf 3449251) (lf 1044936279626416164) (lf 3449251) (lf 3449251))) (node (node (lf 130303739125925) (lf 8855256902879259574312) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 9372026953419035902006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 891813890416492552) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539277) (lf 130855037943876) (lf 3539277) (lf 3539277)))) (node (node (node (lf 92368171745412) (lf 783720904101576748) (lf 92368171745412) (lf 92368171745412)) (node (lf 9076653868811560468630) (lf 9371810775139363586092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 1144052852273938510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 107761535320076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 1135014320695902262) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 7896107279136445759534) (lf 680003) (lf 680003)) (node (lf 1585320401457315920) (lf 138001863835716) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775456441) (lf 114361558532176) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8486285992611741450374) (lf 1080987068958376032) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035269) (lf 1008923970718318644) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 16846258284) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 108862791794726) (lf 3490073) (lf 3490073))) (node (node (lf 7449468943) (lf 9150485872852442087464) (lf 7449468943) (lf 7449468943)) (node (lf 1712209) (lf 963875879145553984) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 108860778528776) (lf 130307900154029) (lf 130307900154029)) (node (lf 3440993) (lf 135253218738246) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1106053) (lf 3195235) (lf 8781695128555888640080) (lf 1106053)) (node (lf 131403384971407) (lf 8265060171711282511912) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465225) (lf 8855401031261475225664) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091565) (lf 9002947931467330224136) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 109962438189188) (lf 878307491996762156) (lf 109962438189188) (lf 109962438189188)) (node (lf 105565532897448) (lf 8855337969871575646252) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901719) (lf 9150666042126304673878) (lf 8120901719) (lf 8120901719)) (node (lf 8389566579) (lf 9076689873965052117004) (lf 8389566579) (lf 8389566579))) (node (node (lf 18790662152) (lf 105558351306816) (lf 18790662152) (lf 18790662152)) (node (lf 1613893) (lf 9371846805035894243374) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 138005085061236) (lf 123710025179345) (lf 123710025179345)) (node (lf 136904835801273) (lf 1507476) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 22542605918217) (lf 1135030259721961539) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 1080987063388209204) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781959) (lf 16846323828) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 130853024677926) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 135255500439656) (lf 2483101701)) (node (lf 368681) (lf 9298167911833444024360) (lf 368681) (lf 368681)) (node (lf 131955422757064) (lf 8855401035659521736776) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826438291503) (lf 7674485122781442850828) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112711552835717) (lf 1135001675037114412) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466539) (lf 8265105209906579554348) (lf 1466539) (lf 1466539)) (node (lf 136903762043081) (lf 1130480481410842632) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023543) (lf 936830095883632654) (lf 2023543) (lf 2023543))) (node (node (lf 122058542596238) (lf 963880282359513160) (lf 122058542596238) (lf 122058542596238)) (node (lf 98531217821732469624815622) (lf 8855446057362144362542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 16845684774) (lf 1925351) (lf 1925351)) (node (lf 2072701) (lf 1108004265522020440) (lf 2072701) (lf 2072701))) (node (node (lf 128105521160357) (lf 6420241649148895789096) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 9298023804341949300790) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 9002650693891923230728) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506485) (lf 1107999869891428432) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 64324987412517) (lf 9371729710346070769708) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 8855401037858544992332) (lf 1761367) (lf 1761367)) (node (lf 62129856946281) (lf 1107966881589805068) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 663567) (lf 109962102112308) (lf 663567) (lf 663567)) (node (lf 16980091053) (lf 864786790262145070) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 1130485979237498892) (lf 2056413) (lf 2056413)) (node (lf 136905775308983) (lf 7674737325460087685134) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 95119098552453) (lf 1008918479804039244) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874311) (lf 900825483422728244) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 13154345028) (lf 7315693637) (lf 7315693637)) (node (lf 115457101795695841518534718) (lf 7674737329858134196246) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8633859947400709554314) (lf 9297942731852075089960) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 1080963973643878454) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150634525732254580904) (lf 828744803935240200) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178821) (lf 8560226106682844512324) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 900812295390167080) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669479) (lf 8264961094718503436332) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 1135024762163740750) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587536) (lf 8707610877302113878028) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1220754) (lf 864791194952532022) (lf 1220754) (lf 1220754)) (node (lf 1564847) (lf 7379562416274619760686) (lf 1564847) (lf 1564847)) (node (lf 6376054863) (lf 1130512367651176462) (lf 6376054863) (lf 6376054863)) (node (lf 66528440393817) (lf 972867689398337572) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 100617059377319) (lf 138551552344142) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614661) (lf 1008918473160097844) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 1130533263338471512) (lf 7986815079) (lf 7986815079)) (node (lf 3391755) (lf 114360215797796) (lf 3391755) (lf 3391755))) (node (node (lf 130304812884109) (lf 864783492666884136) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 8265042170506912530496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 12349145096) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391829) (lf 8781587036667273412678) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 129756331606096) (lf 1597573)) (node (lf 855780147877691534) (lf 9371864816135868874792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436448841) (lf 8855446067257749012544) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 127552476479496) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624254603) (lf 918828892922937388) (lf 13624254603) (lf 13624254603)) (node (lf 516157) (lf 7896125292435443646508) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 9372062999808240975958) (lf 5973401673) (lf 5973401673)) (node (lf 8121131061) (lf 8781587004781436207116) (lf 8121131061) (lf 8121131061))) (node (node (lf 18791202824) (lf 963877535526600768) (lf 18791202824) (lf 18791202824)) (node (lf 112713432342661) (lf 8855355985369596788782) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305049) (lf 1130522263792844822) (lf 15101305049) (lf 15101305049)) (node (lf 9187586568371679461560) (lf 1044942875622441028) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57727112241161) (lf 1117024657037197347) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 1117024657037197364) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 828739306377019400) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 972885284000301124) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 925737) (lf 9372026945722454507560) (lf 925737) (lf 925737)) (node (lf 712787) (lf 9371954905720602493000) (lf 712787) (lf 712787)) (node (lf 132507192090799) (lf 675621317361451020) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112161729912970) (lf 107214061076526) (lf 112161729912970) (lf 112161729912970)) (node (lf 1548349) (lf 9371909854331165917228) (lf 1548349) (lf 1548349)) (node (lf 136354006221000) (lf 1130494775062216712) (lf 136354006221000) (lf 136354006221000)) (node (lf 69826975260759) (lf 7305586271203111387150) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 319523) (lf 1080973869248479299) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 9298239972726016966702) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 138004548485228) (lf 1990891) (lf 1990891)) (node (lf 139104664527037) (lf 15973122158) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1044936279962468516) (lf 7527046293573482151976) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388921925) (lf 8855337975369133785142) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388489) (lf 747678911131074568) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424567) (lf 1108004267937939544) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3506559) (lf 4764852231) (lf 4764852231)) (node (lf 1387172460931489828) (lf 918828887084269612) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 65426915254295) (lf 8855446073854818779212) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584211049) (lf 7969669056758351577100) (lf 7584211049) (lf 7584211049))) (node (node (lf 663561) (lf 117658683621428) (lf 663561) (lf 663561)) (node (lf 4362592303) (lf 963865983540690990) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 1130522263121756172) (lf 1728715) (lf 1728715)) (node (lf 140204310323415) (lf 114358739402766) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1026915284316102818) (lf 1135019264605519939) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259986953) (lf 1080969471201902644) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 1130533262130511942) (lf 16443580645) (lf 16443580645)) (node (lf 1148555359906676926) (lf 9076734915458884042774) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 59926403964965) (lf 963862685005807656) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960662733) (lf 9298122883533751631926) (lf 130306960662733) (lf 130306960662733)) (node (lf 109412288176133265261412394) (lf 90169080578056) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3211591) (lf 9076734940747651481668) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 1008898686447255592) (lf 73735) (lf 73735)) (node (lf 135802505322663) (lf 7527136367765052981292) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 1135030259721961550) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 1062950676525318156) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691175955) (lf 900819985864613942) (lf 3691175955) (lf 3691175955)) (node (lf 175926223028284) (lf 8265006131814288850990) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114603743) (lf 1130533258372415502) (lf 17114603743) (lf 17114603743)) (node (lf 13872496543863466164312) (lf 936839991890935846) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 127005875314855) (lf 1008923977362178134) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311039013063) (lf 1144026463994478644) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927751) (lf 14496522328) (lf 7449927751) (lf 7449927751)) (node (lf 3358995) (lf 127554355527716) (lf 3358995) (lf 3358995))) (node (node (lf 1062952877763674252) (lf 9150449844055423057960) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 9371846814931498893376) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016824881924623630630956) (lf 8560172030501967134728) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359063) (lf 8560262136579375169606) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 127557845188696) (lf 1597575)) (node (lf 1071961176664227982) (lf 1116985074618318888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223433) (lf 9298276011418640646208) (lf 6510223433) (lf 6510223433)) (node (lf 9298226494919463764140) (lf 135249057988616) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 909820592747806859) (lf 963864884028997667) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11585104751533025017898) (lf 9298077842039919706156) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 794713) (lf 9372026976508780085344) (lf 794713) (lf 794713)) (node (lf 139104933028083) (lf 8707836057283482812428) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 19059408908) (lf 1116998268757762112) (lf 19059408908) (lf 19059408908)) (node (lf 8412634141899923931268) (lf 1116988373153202222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 1130538756467507222) (lf 843877) (lf 843877)) (node (lf 1024123) (lf 1044943975134068806) (lf 1024123) (lf 1024123))) (node (node (lf 7046766601) (lf 1144046255204073539) (lf 7046766601) (lf 7046766601)) (node (lf 8560262142083443769480) (lf 1144050653250650164) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820840) (lf 76974940848136) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309863) (lf 936857586492899398) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 783720896652492844) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 9372062992111659581512) (lf 16309182611) (lf 16309182611)) (node (lf 140203773485231) (lf 882786900220870668) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5301985295) (lf 918841538044854318) (lf 5301985295) (lf 5301985295)) (node (lf 4094074925) (lf 9371954890327439704108) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 1130531058946473992) (lf 778315) (lf 778315)) (node (lf 140204444672243) (lf 7231862345302922264590) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1368227) (lf 1135017065582231619) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 9372080992216517935150) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 1130512371275055172) (lf 1990819) (lf 1990819)) (node (lf 1139548160517701820) (lf 891813891356016662) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1044936279962452104) (lf 9150359772062875484200) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551661581) (lf 7896125297933001785398) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 936830095480979464) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440955) (lf 16376070260) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597689991) (lf 878296496611885096) (lf 9597689991) (lf 9597689991)) (node (lf 65424633159703) (lf 1080958476085526572) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 9150666036628746534988) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584194641) (lf 8560027917512914272268) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013707411) (lf 123158389325876) (lf 12013707411) (lf 12013707411)) (node (lf 8523341871) (lf 1135002771930906670) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 1130537656284774412) (lf 15101305037) (lf 15101305037)) (node (lf 9372063017957968363734) (lf 130851414065166) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1368103) (lf 117653516173347) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 918844280247222324) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 13288562758) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 7305658340891777351716) (lf 3219847) (lf 3219847))) (node (node (lf 59926403915789) (lf 1144006672784982056) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 9298167919530025418806) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 8560036922513145774088) (lf 16040943819) (lf 16040943819)) (node (lf 3391821) (lf 9076843027138708570180) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4899282953) (lf 1135014319756378152) (lf 4899282953) (lf 4899282953)) (node (lf 9076653869361651925142) (lf 8855301941074556616748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 1144046255204073550) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880275) (lf 7969876222341210996748) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159251) (lf 1008913531129298998) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 9371810776238875213870) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 16845488142) (lf 2089183) (lf 2089183)) (node (lf 136905775554777) (lf 11141283878) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 127005875298439) (lf 1135024762163740739) (lf 127005875298439) (lf 127005875298439)) (node (lf 119310502125705) (lf 136347495546932) (lf 119310502125705) (lf 119310502125705)) (node (lf 6912794663) (lf 16846225512) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 8560172046994641551398) (lf 3375385) (lf 3375385))) (node (node (lf 3154468903) (lf 7896107275837910876200) (lf 3154468903) (lf 3154468903)) (node (lf 100949364644900102929465358) (lf 9150503900445091135552) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873069) (lf 7969885227341442498568) (lf 132507057873069) (lf 132507057873069)) (node (lf 3318163) (lf 127556637229126) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335443) (lf 3162479) (lf 135254426697816) (lf 1335443)) (node (lf 385065) (lf 9298122875837170237480) (lf 385065) (lf 385065)) (node (lf 132505178579145) (lf 8855355999663247949896) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856700463) (lf 6124958620587021942796) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 630797) (lf 1008913530458210348) (lf 630797) (lf 630797)) (node (lf 2056381) (lf 1080958476085739564) (lf 2056381) (lf 2056381)) (node (lf 8120967257) (lf 9298276037806919712880) (lf 8120967257) (lf 8120967257)) (node (lf 138555110105330) (lf 129751768203276) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1826967) (lf 1144019866924638272) (lf 1826967) (lf 1826967)) (node (lf 47834058006599) (lf 8855401021365870575662) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 1130531060959739942) (lf 1925349) (lf 1925349)) (node (lf 2072827) (lf 1098992668220751952) (lf 2072827) (lf 2072827))) (node (node (lf 101716168335497) (lf 1135043458626453624) (lf 101716168335497) (lf 101716168335497)) (node (lf 7181279307) (lf 864791189248278582) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205353373736) (lf 7674485120582419595272) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178801) (lf 13289062470) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 7895990184446622285868) (lf 12282388627) (lf 12282388627)) (node (lf 186922882973764) (lf 1080976068271784012) (lf 186922882973764) (lf 186922882973764)) (node (lf 1144046262788374702) (lf 1044916486806503436) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1006739465) (lf 1135014320159031342) (lf 1006739465) (lf 1006739465)) (node (lf 8389107757) (lf 9298276000423524368428) (lf 8389107757) (lf 8389107757)) (node (lf 1558312547588390986) (lf 1130538755527983112) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 140204444672215) (lf 936849887092932622) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29140078370853) (lf 112163272900684) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 963870381587218484) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 1130533261996294212) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529118) (lf 12349259798) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11611234443) (lf 7379481348182792060968) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082885) (lf 9298077847537477845046) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 1071938084302340104) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408193) (lf 8560181070686570725444) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134610055) (lf 819747502097350696) (lf 10134610055) (lf 10134610055)) (node (lf 135802102669491) (lf 7084369473998944649260) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 9372081008709192351820) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192074449) (lf 7305658327697637818380) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161436819) (lf 138549404860468) (lf 14161436819) (lf 14161436819)) (node (lf 17114341567) (lf 819750794927980590) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 1130485979371716622) (lf 1826911) (lf 1826911)) (node (lf 9372063017957162926262) (lf 1044917586855002134) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88859811120685952419553314) (lf 123158389325902) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933703852041) (lf 1135017065582231604) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 1130537660848177232) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 12349374500) (lf 3482023) (lf 3482023))) (node (node (lf 130303739125901) (lf 9150404808059149271080) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 9298276005921082507318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 936849886690279432) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 134153572876356) (lf 3359055) (lf 3359055)))) (node (node (node (lf 109960357789828) (lf 878297596391964716) (lf 109960357789828) (lf 109960357789828)) (node (lf 106115288719529) (lf 7527172396562072010796) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798001593970114710) (lf 8855446079352376918102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 7674737324360576057356) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 900825489529700416) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 8265042160611307880494) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 138003206013016) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775325369) (lf 118759605043288) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8486322021408760414342) (lf 1117015860944044099) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 1080981565829988404) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 1130537662861443182) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 8707800042780114944038) (lf 3522841) (lf 3522841))) (node (node (lf 61026049810471) (lf 9298059825442386935848) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412365) (lf 1080969471202017344) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 7969930263337716285448) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490145) (lf 8560262142076933308496) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p30963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45e609781628303019409b8271030145de29f86eb224141fe09b907ea2eb11341935131825e44c283fc26520fd45ce031908ea29f15042b2864f0b31422e2c4914e88e301a4845446b88e211aa8b8c7990a361eec406446780ce119a85fc30100ce11cc19b483589ca42fa40cc835103145be0ea8547076e17c28a1c551228545b601b807e8f67211c3d98296a2d715342e8865b0c290fbe2b783ef064945a6019807e866b0c042be83790669459e09b907e90531ad44148798a2cb1b1c23d51638356021218cc2ff06314586019807ca2bf147c31e479f806201f23c9c79f0f25457614e820e906700c403f477390661dca8adc2ff007a456a2f8c5cd0be1119e2be830106ea119a3e8c2f904ae0a848a287978f2e1f428adc3d9062d0f5e1eb83c709a911ae23584d4a2b311a4081515783ea02f28aac0390155454e35b8538a283012c8a0426f84d609bc15648298f7620a2403c835100e146a8a8c13702fd20964198824a29f099c0bf514d8ba218f28a5c65b0af218f28a1c2ff228545260e282aca28f04bc2ba825702c5450e0209142a28b04bc2bb8162a17315fc85c47678ece02228a1c3810631450617c857308960c9a81cc007002e40e289fc12f016e058289ec0072277004c07251398f921f3a3cbc7f70f2d44ce3e891330b2944de26583dca26b14bc32151338fee204a898c1fb02c111f636c86370a7111ee23d84c908f9426e034909aa25f19c42ad8538a25b0bfc81c512b8072440a893c257224d0a862b98457064d09ee02c808284f309e4150827aa24f04bc89351298e9a190a233c467066d449e2b5805102c5449633886f90db90cc61808330a247018c19a507f80d241fa85ac46506611a9636090b481ab0354071469f8d4a148434f479b90421e6a890c5690b35447e2af8154a23b09c413481aea237022c054426384c6097c156511981423a3288bc2e104e54456206841b082a30f2889c5690ad63dea0a1c12d0056075c0a146df8ba2185a36dc6db0a521b7a888c137030316240c0510f85b6424a886c0bd037e022c0f8510b85fe135c18d510989ea11d2883c25b10961ebe41887aea20b07ac0f981bf0155440e04580aa904720d44115101827206fc01150ff83ea18f287ec0150a7143ee2bb832585f20c9287cc2f900aa0c9a87bc04101c943d609b85850a71118606e8461087143ce0cf858500b605f2878c59921df0584876c641101d1e7e419879e908b211442387e4a1d706f410750e98816308a3f4c8310fd1439e17f8383006e0c62872c5390e4619dc26a48398af2170a3adc8390eb61fec280482f907a1bb43aec75d105d0c2e17b830aa1c700ac0178e368f9b20cc3e650e1825a050a86fc05900fd436639190d8a1bb0bdc2a083530615436e31e81bd0559436633984d4a1af15041ab859a816713dc175874e815f02bc00480b2a1ab1c8427986d30e99434e2dc841f0cd9434616f87210d6e1d32867c2bf0bd61caa3e0c7ff10021f0239bc72105be13bc3a68581058a136439b85d101d5433627790cb8e420b7c3a750c989b61cda863c409218b186c80840eb8e3e1cd439b86710aaa14e2073c0e7001603aa043c135006a15740d28152810b021c00380848eaf10d4010801308f211dc2c383348eab00143ab8754a187175c1d5433980ce0ce2860c7210d6e1d34264867ca17f140c3a290bda0661fe23bdc8310ef50ce618084730b0e0ce285dc551062542e609b8265034205fa85bc64f0aca167285ac2e50e9542ce12082aca1630b1c0aa47518e421d42199c301066542be2ab83d50635207e419881ea15b1e3c40850ab8abe010c18b47cb8fee1f2a3c7c8350f1d0cce233836f066542a61b890a78afa428a852c3010665428e1808334a143160c2c58210a1370c0484d5037828e008a3f1d0370fc5427e2e8863aa13b1c840c085850b121d4284dc58b066942662c4817ea12f04dc0c047df8fbe211c3fc50958cf21b72849c1bd042942462c3908f86020ce2846d0790a05422e180858b0671422609b858b030141f6304907ca10f135c20e83dea10b0b0c17a4827908e1f7a40dc8271035420e338869a8f531ea464a860915691ea6302860f15611d8e3b187a8a1031c7c39b47c9906a1f2283fc58b02fd1fbe42387eea0fb107c1f0507b8f061fea3afc75f0fc541e681a87faa0ef0b0c82a50758f4a20c43c2474b8e421d2a839c7c9106a2042838c7a5106220f2837c1bd042141b62bd85c0a0d706f4306814903d5172e28e86d88b93172428e85caa0d314a4297863aa0cf147428f863aa0cb07a4156813d046a092a831c7611081418604c85df20a9417e2c086d8a07f0af481f505da06620da82dc71909d6186c39f504b8572412a82cc27d054e086282bc13902760ab282ac1bd03dd414e1188229150d41461d484d4a09f0a74108504d8e3e0b1c30787388e531c5c394504b8e2e1a2c394503da07a0bba824c7bf0f0720ec3c15047893611023d1c83b0f454116181830509a9410e1e184d4a08310bc22e503f8bca1caa81ed0350f7d2b7616782cd15b940ee11b825aa073156c18c48058f1a190641987928c7f18fc29386408f871d8c3e147538ea6201428d5037904221323cec8470f3940d641d8838a067211c4225031908a211c3de47618ec21e223b5c78310761daa817c40909c6140a816c2b30229) (ReplayFast.packedGroup 6 0x49662c39194a4af1a9c3a152558fb62102929c83d0eba1bca928c3ab09a9493e41f87d9077949363c18778a49707a40e08610a49300fc0a6524782ce083a922c553029d490e03390a4a483154c91fc03502a148f62bb8160a3bb01848ee523b85d61d3289cc40d082a44e291cc4ef0e9948de031918ca46b197c2e24813902616623ffc55f06f61ffa41dc061107544e618590fba27243ea231c55f08c5486601f9218a4670ab4918c675048948be032826522a148b601f90aca45700f418a522986d20c62902c5432409489e2af80430635489628f81c70559488e2ec81c6a44314bc28f86a0a0ff066483f446380860c6222fc46308be135290fc3bf09a9410e1e89042a43b0d9c3ff521b8a2612aa1bec55106fa1ffa0cec04303391ffe01e87fea2630ef425fc7d9097d06760ce91ee8ae315c48985219834e47ba90bc067214d48562a5830aa41b15f490651918a964642909c3a70bb9484602f9156a41f018c853520d86e2448a905c58b02f946168c2807ea41319641a38598a40f1dcc3c65073861641cc2cc520580560744870520380b601fa856c55d02a505160178341028a42b48905201898211e28ffc51d214547f601a8082a3f7154c0a851f98f1e20442cc51f780aa15dc89851f580b20e1403f505da0ba1d128f9c057106547c601a807ea3df154c0a951ed8abe054a8f5c2a303dd47a61c48084866b017419a51e7806a05328f2c05d214d478e01a807ca3c30dcc03f51b78ad646da3d6c56b031e05821f3c7ad04b50f861f084c507cd211e2bb805503f60fa442351578aee0154320915702c1477e3048666a3bb082c8edc585212d20ee105883aa2f745ec85b5175886e19e407050dd8ad2204440787c90f9a437420183248bab014c8ba408d83be175404651d98a021dc43fd51d78b1205f28eac1c50a71474e2aa8712a3a3038401151cf90221652899d133064947362938610811b02340e3503f8b0240fa8e5c5790a9a196c2e151c980ba01f28e3c3b121b947162788514a38741a437051c189b21cc28dfc53d0ca644ca8dec53d0ca616528ddc583211d46e63da8780a31715048c551b78a8219642cc880f0c8245ba8dac3db09a946ce26b83dca16f00b485b51b182522faa8d7c0f3064d46b60fc8160a3570a6413e4f638ad615dc7b14f5d806e017403f459f8346016c040459d9eba06347aa45178b3e145c2ce51a9901e16528d3c05d2149469627b8126a3470ea404b505985c241628cdc2a704f946461d9830aa2f741cc89751778ad20c928b7c04d03f215ac0b0512f8a821662878c583066d433e3728596a19b1e5c8a250b78766437284ec7130ce21c42423c84721f540fe83486d6908f1f4c3cc8160907716140be48318b160cda410c57d066d2056822917a88fb160423e480d80724642405c56b21e120262b590b6900304dc84e47ff85fe466a3fbc34b22ed1fd6325916e8fe70bfc89747d180aa1f42150c2f905411cde38b90ce8e5b1cdc86641418e2e1cb2096c12d02810516096814482cb04bc0b2432785f20c9a0b0c12f02c1057e097815e8e831c643a047478e321d1a3a1c7190e851cfe38c873e8f8b1c5c81f432985f20ca2395c7170e551d1638c87448f171f143c5477f8f8a1dfa3acc8010eb11fc640087fe8fb720043ed477d90021df2002c7f700091dd63fb87748fb320843ec47d590421f523b6c8210ed91e9641887a48ee320ec3b8476990761da23b2c83b0ec91d9e41d87668faf20ec3eb47b5908e1ed2069c84701a5022642380888f57211c3d545cf902a173a28dc80d0a351ee6405851a8f6f202428d44bf8fea12fa3dac7f1097d1dc63f984be852f1ee414b476f8f6e0a5a3b4c7b5052d034e3b780d28ecb1dc406940898eca02223acc769011100163ac8004a343160c19843ef809e0fba8cfc0590f3d451602a9144a2830d348a051238602448a88fc135223d050e2a4814288c30c1423050fb80aa43ea861c3032185432638f90c88667019c19950b1826a42c2857c2ff215d42ee17f90ba8cfb1c8c33e41c78272071a3a4c7210e911d36390874c8e9f1c843a7417d826e05f20bdc13702f50eae18183aa82ab04d40aa4153826a054a0a7c135029d054609a815082f304dc0bc431585fe0c5218dc2ff0635177639285dc8e6b1c7c39a47338e3e1cca398c71f0e610cde1808336848b04ec1224439860a10e20a6c13502991ce638f8738a33b0b04394431785fe0c5a189c2ff062509c60328270a17f161c85f50b980ca42e286ac2e521a902ce39080b2a11301a484450ab85fe42aa826c4db2099466e1e68316a3330a9c1518274a133067c83f41f384d244920b1c56b025e42640b141ed83da0a740f951978b0e428a8cac05d2145464e0f382aca323038c00c80a8a1e30634878518f80ba46362c190a2a317159c84c9126a2b7174430850f3806e0e3a3c4c55722b5082602c807c840b1e2414b88010f7105fe0cf805b026e43cc2c28205041205fa3ddc05b033e422a3ccc7bb0f3105fe0bf90ef84ba0ab285bc18d025e42dc0fd90eea313015c03f518780fa461600480bca1e304bc0fd864f21e1460e8768598a303040c005807ca2ff16042e88538a13343b42cd4271826e09c484c517d826e099c2c4817aa11704dc84550b58b0e42d23f3c83b0fcd45d617c9174a2f7436426a80dd0871)) (q (ReplayFast.packedGroup 6 0x47529e5c39527960e5a9fbc0b900454fd644d889f0a7125ee4bd897d0a714fce2d7866ca6770afc99d92faa77b1a2424d86ec8da31b449de53f1a79e001c01b908f072d4fbe116822913654fb610893e704294fae01e8398a3ab415c8ea82aca7d32f1405b8ae2a7cf01848a84aef95de087c4f553e58b7219aa9f1d0fd0a72007405e53e185fe0c041c753dfa6f2281a9eed10d27b2018c1cb53db841246929ecc05722194f5e01e831aa7ab006408153d3845a088c4e053d18cee14e29e7c399071e017484753cd80ae46929e5c30d08514f2604881c6a78f48ec9a380b2a78b18649e1c4f70e914f0631c8538a77f08b41188a22a77b1b2c29c53bb81424ee620192b6a76f070490953b58f860bba9d9c6c124754ec631a8664a75f133c1ee53ad8bc61caa9d5c30d0ac11f163e2906325f54ea63438806a74f1aec3628538a74b06f40f5536f8c5e18cc29c5139883244e286ec33d21b920d638c8834a09f0b6c827533f86824dba15bc56b267d092e15b824a828b152c0a252098ad248228bdc35322f546de1a991b6a54f0b5c95353658a7e4d929d1c3ff256d4c1e26d9306a3230ae408a402b805646428d6c04d2359173e38e85cea7430af408c526f85aa49ba9cfc2c1022d48560179214a47b015491e5229808248a28b7c18d22dd42d618090b48543014c15053718ab24dc296dc2c525b549060d49240906301a4418511f8086447a8bfc2df219645fc3a6539d85d218e40b5906e88231044281539b8572127c2809399a0f604529cbc16d00ae06c29cac2c127271e0c08a5391858204529c7c167222d49be274926ea71b1aec3629318a71713bc172874ca713135c2108514a70f1394280538582d618cc837538389c214029c0c63501654dfe66784d4a09f413c17a50bd8a0242f43a1524785c2491a91dc4f724754a2e108821501164a2a9bec2b524f13ac62258eb0a6f7183c8645379813e045a9bbc2e90c6a1d2a9bac4510ee1454e35e9152a6e70bac27b80b30e9a18c48a951a585d646929b8c03b03ca05521eac3c507aa13529b7c5690a824dbc24d9120a6df203c3e691e589120c9a315c5cd0c551c6e38d871d0ea51eb602487ac9d770e148f24da39b46065c0c58eba9b47366c0c68da2984b128424f849118494db64e2822313dd4dae23286daa6d317449b3c5830c754d962b386e50b354d8e2538710a6c3001c851535fa072428a8c1d18302c14d76375859aa6b71b2429c50ff8aee015432090ff02c14d66017854b21c14d5e30480aaa1fb005c87e51af8c821f348d79144a6ab0eb49a9c54106154d461b3934ca11b4234395534fa0f21caa9a6c3cb21554d2601d9348a6971b4c13e53498ab207940a853478b0218f29a2c03301c94d0e0778754900b20148705341806202aa99fc53d031e166299ec2c10e55482e034920aa6771e2c421872aa6731afc23a43178aae00dc1bf8316a66f0ddc23c514b8ba2452a99ac6970e694cce4028160a66300fc976532f8a5e185a996c055101548160c99204864f012c193532b8ba243d2994c2ff06020e52993c55706f60c5e1e58316a64b149c30b5323813e29fa990c65f084d207640e87cb06154c7e2bf817ca63b074498dc09f11214c662fa86010a714c5e182830108ed4c5627a86c7020211e2989c0f901fe008a988c4b308f54c3e17f830307b94c362ff85f30a714c2e2729269217a1402984c5290a3a1a82983c60507c949a616a9268a60b4bec83d8500a607102c2719301a5f64bfe83d8502a5fb133c2658478a5f70af404e8116a5f33f1c70083431fc54bde1aa83531c1d4bd67e88df306c23f62979c1d3049d4bc62e983aaa5df10bc2448440a5db15740aa43af89760ebc21f52eb8d7e085e279874c8427085c1518212a5d318141ee52e7885e1ed2972c16704f14b8e31a92dca5c3059c96fd19904214b76174874ea5b7136484052d98b1205ea96bc69104994b5621a80e0a5a70b1484052d1898611e2967c06102f14ad695a883ca59b13cc86552cb856e04fc12752bd8ab20542932c2bd24ca1a443c5884325794b260b4817305154b1e06c92c58cee10e2961c559029d4b06360874ca57f18743a0526989ca49a295ec5eb0281092e14a81cb049541c63489070a5770a4c12652b98b7606da95bc39d07794ad63f48440a56705cc88b52b1800a1ee2957c6030bee14e2949c4e925254ab61688742a52b13ac94a52ab908649da954c2bb0d221ca2422c42f090e1aa422088450e854a6e26c82c709de0b94840874d0e9e17ec94d529f858e4a7a953c61d0e890f8e26583e28ddf163c3774763849a1d8c3f652a5858e4a8e26c8734a543055c12c5071857641c4394529f89b24a2294ec58502f54a6e2c080eaa53340cc3a2527b827a49ea94bc78b0fd94a5630d8744a5271aa43a152918ab2054a947c15904b14a361ce83f6a517018401152898c0e42028e1c58123854a1e2c086d6a50b161c198528389d60e7493e52818bbe07ba93fc6290e8941c6838824ca4fb1d143f183f6a4f702640f652798d121ca2935c4eb24d549de344919ca4eb42ac73d52738eba212a938c2db042949be3598742a4db03cc12d526b85aa49a63558742848f08dc3d941d9848e0762933d25b0775499615b811981460462931d25b0231498683385790b89497e9268106a4bb0ef492dc7d90f0d) (ReplayFast.packedGroup 6 0x21c4437944d2a8e36442dc90d30bbe4e34a3c867f0e15364650d8a13010a27e4a2290a5063e3642aa3c80d29da551c2dc90d3083e0f6433583930c66423aaa3ca1b142627e4a2290a5063e36d2aa2d403107d550e0f59541807647baa9fc5df0cd954f6a448c92aa7701cc92f553994aa1f145c355378aa607b2a09cb290d16504a842c2d92109545e5949489aa1a412a864d0c902554dde8258a24a19343245139517053a0abc14c82c32a3a53cc4d992fb0f021c5c4ed89d1046e4ddc51482d50f66072ca9250c98256545c161822721914dde9bb86352912413aa9ac57f27cd54ce3c195318f7e5102830c2c10f0640d4830552fa3221e143c587a510860924395813d0bbe07aaa96d49320c64eb2a95d03324d62dcaa94c2c10f0220dc830d39f20c21caaa93d26d1435548616a9294a1934324a9055258576548c97d51ed808647b2a91c7850f4a0922a90cde71e0e44ec8b0551f80160912a8ec9d11366270451389db046e546e0dd82bf25f60b4c38b8204aa332b4410e8a54aa2f516c095551583721ecaa89d075049954460099404aa1f2d048ce950d90821d848c8550b8016004c03e5479858251e49cf550983de07aca83c03b215951dea3b94951381536e00d800d01555356a6d8ab0a91753545585435a86a522c5ec5435a86a326c3568c84a86b1aac3598c80a78318dc9e05115a22a50d46274fb98db63ee2a82c01d001e02a29dfc49b277d54069dc8a1298435404635841918415406206950092bf26344be861b12bd540e24c849b185553fe3e28a22a8a3126c7d853efa8a2041a959c073144529d69f794ff14e903f607e92b2aa03101c61454ff844e27aaa56c5a1295921464288744a9fb04e409b8210a9f71564309416b82d6084a8a4c725229153e607e80f700450196a788065041d53de64d82d517a953d62db842aa9e753cc4d9822b144553ce113822f156153c610a820f0b0a4542a77c09d013e2a42911c091244553b63cf8031002202a2864c073136517e626d90c90bf24f4aa75d3cd00fd53a63c192faa9cf1ab493654e5886a1352a71c5bf00fd53863bd810aa9bf19fc977544d85c651324a2c945128e008aa6ec8370e554b0617292c0a9b7103454e52b1835e06dc02d90968fb71f6c1de415b82ba056c95854d9843a2ad2a6bc073021d07fe16990330f5607fc3d954d5a52a2a72a13c481091e509c54254d380ae01f2a68c03d2235533e27a812688bb139c41387ef07ee12ec22e54159656505459354cd8b721c4aa65c09f1c7548561d89214a993126c22254c784562c9aa62c78529871dec08454c189ea040409354bf8b0e1b62a5ed03324fe2a72a5dc2d305ae2f622c4c5890db152e63b0884ea81f503c97d54798f1651e2a09cb2b281e504aa5bc09d156952d6a5a821d043e26caa5ac9c1044e2902a59cc932963126c08754af89ee4112a56c5890e1552ae82482eea77f525c926d24d021d303e9df89eb045e303aa2cc79f00625162a54c5a30ccd49f6275927ca863015c02d820ea7a71c7c91d80b309ee1604a184aefa7a62bbaa53c10f249a044aa52c4291e41528e16992bea94314ac298863aa93f0b7c17a513b806644eaa4ec4f501fe049aa4dc01102f152663038664a92f027c0895495843e08bc593549385824de2a48c19703163dc2a47c4f325b952361c58084a9172f543548bcaa91316249f65487868237d2a42c073290737640c68e0ea79b01649e6548180e63712955d2ab273d094e16082d30e2e045492f87810f3a1ecc1298202a8ff177ca0fc2c1283d51f608a87850ef6126c085547b8cbe0e42a3cc84302814d5e9ab81e8a8ef089410f8a22a8eb51a412d5473854e07a2a21c07328863762a38c58900c205f2a37c2c1022a4aae3c592aaa8db0b5c949546b8c5231aa92fc2c124be0452a34c7ab0f01519e42087612721461e02b9186a8cb016408154638c7248bc9f391a4a8c30b6c17a518180b24602a2fc215041e1614a2ec05b22a1516e16e82f4a8b300440555111836e06bc02d9110a3b7016c8ed545785da04aaa2ac481021d514e17386350c724fb2820c489208151460768126a89f02dc637544d8d8e040413b544b80da01d40d885bd1859512603a8499021d0ed61da872aa3531d4c8d45447800e05e296cd2d9211205e4032847aa88b01cc03a89f8a887373c0c48e0ea8830b34177480189ee0bac4005429a8522f5aa1fc2b50e5150f63698750a87719a42de8424a57f1aac95f41ff83fe1d02a1cd3b918e150de30481eca6e702cc3169372a86b100c6355433882a3112a18d04501d518e6174863904224ff62c493c2900320049fe93c2a85f1814864542d8c1207aaa15c2b326f150a65138159165549fe275927ea667014499954278b7e1c4a428d3b510a1509626184cf07c9508e2dd8664a84306f4174863526ee4fb42c4906ea83f1cac831939ea83b13041f1541b8e4a070415654198c32199aa0bc057010150563e28a40a8274bec5204295837207aa0ffc29503fe0962a08c2c1281e04529fbc0bb27ed495639b92552775503e831919ca81b4de4586540ba20a001c886540980ca05f2a03c4dd09a9501605e91a4a807027ca00c7d927714eee2f593baa7ff17440f548018302200403091a4a2bf14748af53fda3ba20040328126a7f703cc08553f981324e7a8eac2a7053a))) (q (q (ReplayFast.packedGroup 6 0x1ccc33f80e7261246443c287a5049a093c11a8237027a506c1568bc527d2441432181bf0c5252f475447af8c7e445421487af2021504e07e927b85864dea883c147014e07b2823c0fd165b0b0ca0747af8f5e2c9c30d8b128f5f1874a35411981fa0b0c16e8119171653fc12cd46f171107fe079910682af0ae4a97411981fa0b0ca078b2d05ba0bd414282b902ae046412c8a75208e08dc0ff87810f4220dc9bc904b18a61824088927b049109665948c6d23221e04819927e8233055c38c82b9165a504c08c8a75208e212442582370d561da43d781f704b1504e59492bf844a324a0ffc7190d5607fa823d517165529d6a448bd682af0ae464e8a7520ea045208cc2b9165a0464a9e95170d16412ca87883d257e1e9453a4119993a2cac5eb94a3192903f608c80fd208e055c095889b058a4e042fc94d529de02bc21480e71c75055e0ab812a913b0b4417748998c0a1cc20abc11914aa03f482389b32826299c1628ab7046e0b6c15c889d1132546455986ab153a13aca8f8ab1285e53bc5488111073a100c0ab551f89d61aac66d88490f064642a7bc40d07e150062f394010f0d4c1e17f83032a0a4c1aa1dc41f26ef16f43365257835e4ddc0da4119823204aa66dc61b0e7d092e33886d882af0b543c0878720661eac3b6874704b2096c30c815700a203bc10982110ae202d40dc879501a2022403887548233027415e80fd058a411c1259381285e02bc66d89d116ce2e34a8c940f02322e245a087810f0e1aac16a90330fb22dcc27593b90e8e177c30c943b0cc9336e1629381013a0af408887850f4a495ca8c940f19b653dc14982bd2975495e15e809d285e04443c287a50f0e1f64503951f2a01336e04e8cdb058a503c15e809d285e04443c287a50f0e1f643c0809d057a547ca92823724ad54965dc93b91789547e2ef81d30e6619fc127424b857a411c07e82c5049608aca79940f170e313c5e99519023208dc64994278f0a1e94a5d424b85b61c7c1629057013a0af426d85f90e6a19fc11594f3281e2e1c64b8bd30e320b54a13824b2a3b41d4088551baa260442a8cc2db29ff0a1417a54e1858a1cd2a1ec2e5287953062be8538a97b001c05e5047a08e04aaa45c2e32981411e07e871f05ba0b1482b94bd016617e430c948b136629545208a9105724de43c08785104e1fa454e82f5016e100c1ce828507ee2acc25a868f208d536616282f4a97b522c55b8a4105ae52f452a94b785721e0408a548b81fa0b14a45942f057a52dc10e89c115a25034142827f0f0a2ca457187a5298f08dca5dc68f049952dea2a80fc8edf1e943b7548b843a531aa2ac2c528b52cb6a5d8ae305aa2cb2a13cbd3046e50561028110a8270b14a07c2dd04fe0bd296bd247054e4e3a950d4e10f09488e33c951e81fb03f409541cd840e488a07ec0fd039a52dc9508bd725ae2e2c11b82b9156a04443c087850f4a0924a6c8b2b2702327438c825585aa095296bcab504563252950c27f296e39cc4068f06a4af092412ac1cb0f65073607e81cd2542095497d87850f4a027496b9257043a2ca4568868b28a94a860e680fd25ae495c9505377806a4bb292bc2dd24ad4a8607e81cd04aa4ecc96b82dd254216ec17a829b289a08745968b1d09d24bec3c090332676503c2ef867f29fe1992950c0fd039a095410e941484ab4b5c12a8a5529122aca936c16723324324972525785ea0a6c14e938f2193046c923425594aa0b7417a829b232251343c28aa70fd2073e34892ee839b03f496b81cd039e43245338a4105a60b7492b8a55046e46443c090330f56095491d92eb0d4e49b4553525794aa299c11b82b90b7646443c287a5049a092433f813d22221c2a864d0c9039f0734a8c81cd039e087457141cf846e073c0e692d72a3650542dd9412839f4ddc0e6d2d7039a299c8648a55046e0ae416e91910f021e1481987ab0ef61e9412682490cfe04f40e7825525d62a9c07994270215095655b82d52915073e9c085bb156e1c2c0d782d50d4e4a820e6d2d7039e495c5a081cd270208ac5c341cda5f61e1c3ec8b8d2a722dcc27593bb16ce16ec97d87850ef61e0415f871726760b5481985df039a434c33287b316b6186403a87470d4e095438884810219495e0e792d705ba495c27b938121a21d3405986bd0c6e08ac5e98237282616d4115897aa20f0b54359910724dd53fe38594b58c321a9c39f5257839e4b5c92b92fb0ec20afc38b822b17a6325c11b82d52a4a51160e58296a4af4bec3c287a50f0240cc04e85bb288a2f645e2941309d60a4ca2a867f24ae1c2aa2ac2bf25e651e2a22c5bb046e504e97d87850f4a1dec15f9525049a04f433f81b70e2601b4a2a52d7a5ae546496b828504fe43249bbc21d28254b5e142827f039e43265338a551566364615c9191046e1a2ca8941cf839e4e04a9c92fb0f16210c825822b1925073e0e78b8d17122d0497d952b0f0129d65ec8c9b10df08dc345824c839f4bec3c588430f0a1e9415f904b17aa08dc96b40fd94ea03f451389b325f61e2c421878113a221bc4ed951d046e54940e78a29270253ca0e7c9d113b608dc4d9871705720b543d981cf0e5521be4e892fb0f16210c140937681fb04ac86482e3144e26cc17a829b296a53fc4d992fb0f16210c4e8937713664bec3c387d914264eec50380fd013a) (ReplayFast.packedGroup 6 0x42c0878b7d01da1b248d28225170e18b4437814927c5057616182df281e2004a7f82b923221e143d2823b02ba2ca4a638ae284770ae416182df281e53fc91d937b0c0e370439981bf0cfe19c412786a1027a16c40f693410361057616182df281e53fc0ae82d3257e089411d42538bf64f4a11dc23705720b0c16f872120ae48ec27b937b12fa313c9bc87810f0a1eac3d294e7049a31fc33f86c90e66182c8bf415d844a2f4a0adc15b144e1c5c4e882b91382046416f80fd05861c8411d89db05a6094c512868b209620dc41e88410f4a1d849fc815c84a708dc16f92eb2476286c353919101e651d211dc11902b6289c4e893b30f5d056e08c80fd208e056a0aec2d3046e1ecc0dc906482b70b0c53a81c909ee20040ad8b8b1306261c5958c9917ae0ae41128237192a432ca278dc12476186463781b90d4e41d4a91824d027a1a14346944b02ba026404f81ed0f52314a0aec23705a60ae4aa387810f0e1e143ce88270f561ecc3b6877b0406096c25e84b90e3a0344087815d07f6201c20387cf0ba9056e16182df0e42415c40084f714ea1c5c16086ef11a223545688b41044a0b4c5c3949f219618c46e0923b0c3218b45b981b9016e094c649955116ce553c1ce84030f021e1c044879d0f661db43ec8203047a08ec06893b900e217842f4815a99272dcc5c488d70c1207b40a481a7034a14e433686c9083e2df494284b116b6309418f80751bed094e05b81b903b6094c437c06d00ea06c42de8b5a8ddf0b0c53a886f058629d416f87210dde324a755c5df03d9324e38b955c848f0b4c12346ef844a0b0c16f872120ae200427b8a750132551c3c287a51926432c318923b0c5a1bbc6e081bf03b602ac9a0800f0016001c0d894050b624d6c0814dc189ee432c316923b0c620b0c16f872120ae0ab4a80926d0c06557a377c2c314ea089404c95470f0a1e94649923b0d4e13dc865862d0c621d743c082c10e2e0b7c3908801014e029430495010372076caad868b2a361ecc11b93e92a221a7c755811b27b23b840d88dc1020a1bbaa88c0e301aa544212cc25917154fee24893faaabf13dc91d867922fd21be4379075a0ea4642aaed55903725224aadc2b916522f548c882d3046e0812aacc1e92a5b0ab409e82352a470ae4a91919090df0ae4594886f15c5546e15c92baaa03415c15681eb24da19e40a4853899270ae45e9886f192550e6160952ca7bf029c0f44a7585be53fa08cc1190255092e33d843504890466125811901fa28a416182db14ea1c7c5c682b9037a0ab411a93df18aa027c9bc87870f0a1f643d28249027a4e942ef9438a7bf0ae4307904d03de19fc04c951a94eb2e3464e82c3037a2cb4a978bd88497046453a824b13a20ae407e81bd2aae54049ef5557858e183ca84904caa031c7c17382c7037a0ab411a82b90f0e1e143ec87a5049a092433f813d209a07ac0f48a070bbe0264a8049ebaa121cca125ca750496274415c89eb05a253ba125ca75144e274408c87af01fa0b0c4e882b9037a46443c2878b0f4a210c39585df03d604f412594b513b5092e140824aaaab090413a555382ce0b84837485185a2214233ec4370cf9554604f8b66aa9f4e7c5c5554daa7203340678d96aa973b3caa4c0c51c11538ea7181acaa733a4c0648e08aa530a240d74a7594ea04aaa92c72304860ab293dc52d0a6618ea936c5350042091288ac019001602aa635cc6b2772313a61ec019015529d608c80fd05860b6c0de8a750e3e0ab493d8b2d222a30f45a08b67170e49b43c09496a4db40ccaa44c3da32203f408c8a7505860b6c0de871f055a4454596927b046a53fc61e511585860b6ca7f860724d930f63c287a50f0e1f643c0903305860ae4a9291152a7230f404f95290492177c09e93a4aa730b5427595210e861aac649552985aa30f463686ab077a12dc3a155258f0a1e943c387d905722ee404f8249027a4e942ef9524a4db4e94399814924d719d43504a7594ea2e2c9359539171149ae161952920662dcc275926b24da2d02aa4d52116e529d653a9190aa8f0ae408854b5846e0922936c2db02ce09fc93694b520dd29d63c287a505720b0c0de9539281e29d411b815782ae09343478c9894eb29d45ea553985865462a97c23702ad54ae158889caa3f1aa437655178b7a1992a87d19120c64aa2a77d4ab2321509e09a8137035d421628f8642944707bc0e08642823304ac08c9085144e509c51189daa9ab0b74a35c28b05e9288e4e8823713820ae407e82c326f64f7c3c287a5049a19fc3998607044a288aa13c119210a289c16e80fd05860944a0989d1144a0ae407e82c303924dec9ef87850ef61e943f494770c0e1ccc33f824d049e126ca6492ef0472042c087935900de1dce3c6877301e9504e14082f4a10b04644e8908513b6503611b9070a10b0464754c9d104960a043d7d4891449092e84280fc82330b7407e82c3023253fc3d78b2d17122e345a086ab05864dec5b3809f1d52181c96987330986039c984849b0496044c7938785095a12cc3bd85bd021603b4260866d06de11fa754cad1044a2e1a593c39d08060fda3d7c0fd0586411c16e811929fe0ae4a0987af17b2326c62a8237284e4de23d7c2c305721ebc5718b291626503411b951f0f0a2c9c3d28607049a19fc39947af85721c7c16187af0c0e)) (q (ReplayFast.packedGroup 6 0xdf47ea833d20050df618e83452b01058637e86fb1f6255f40b0833b0b3e3d7c3e98de71d763e7c1a28fa906fa39cca0b80c11d851f4e19d87d29ebf3ec400380371bce0d7c1a68fa921523e7a2cfc1612afa1bf437d8fb10b3e0104783459f8676167c6f387d3869a3e7c85f90f88b3f060c19d8ebb0352068c7cf8f5f1ee60d142bb8fa9062e0df47da8e7302861e3432091ad23123b0a0b0c6fd2afa560c6f38ebb1f3e1bec7d88385006e167c7b980550aee47d479f85d50fa61e64042807f0306015c0b081f91d8547d6abe86fd2b06379c01b91f4ab0755f437e80c91ce60df40678fa8a1f3041479f481d8aee43e23fac3b7005a20743fa557d8dea1bf4abe55819fa20cfc7f6448389064e0aabfc6f50dfa1544abec6fb1f623e5421e8fb68993132428a557b882e104c60f557988563ea2abbc0851c1955d6089907b09fd55ce03a8e0ca26f135c89b8514aae30b143994e8d9d2e144c74641ff846e07fa9c3c2b5270e4ed69da8802aadf127c282556d858a50baab5c2ed282555a62be8330aacf13842458500a56b4aa434892b4aacb018498f556385ae42f28dbc18d236d325e1638c96a4ff0b5c93f467d848619f2ab0c0271ecd4a2ea7e928a908b13a44224adb85aa2b6aaafc2b32aa1557616882d713794a6627292990a01556e16882cf059a2b92aaccded06a6382aaa8d4ab022d553e2ad831aaa7b418c39b552fa9262b0aa93c0c50182031c6c94d8b819e03346c5551b8022001c05454058b1614e26cacd951b42032471453d787b24f5a138c27108e93b36a028ecca97b52ec6f694bd1c15365606080c51b294a6694c87f8aa27088c1148a46aa23036407254c7826a531aa80c2d11069024604882aca9e70d6c7e24d2d9962065c69654bba9763f4c1a18feea98f04e40f554bd868237daa5dc34f06b63ef2a59c5590c2d37866f081971f55333e66780c9196952562a0932ca923154418c4c098d561acc60454779b1e03346ef486390aa08a443150bd89ca42f2997d491265e06346e8532fa922378a7acc521265d37562ff8605063537367ac8dd5030a37327acc19103163d62a3ac13528e921f6114822310f948fe2ac923ea64b14749925475826e06b2a31cfe11ffe0d3c6ff544f8aae0c4a9ebc55727ad1b2e17286cb2aa9512e02e91fc93fb127c24e89fca82713e409553f9843a2bb24d3c9a727f1501606280c71bfd4fe69fc821f043a26aa9fcca39044e26f29f4c5290a3a1a6a9f1d37d056a40f29efc18d24794a3e169928e934f08a4111822d134d4f5600893d48dbb14d429586dca7b314d429186a0a447488c0934eab85821e0c81a939f0e56026475553d38d1e094a12ec2ad04ba083a9e8c63d21954f2e2ae869ca6f71a243478b8aa66b09fc12252b38aba1a8a939c55902a9488e06d82ac98430bac9d992eb020528a608c8c6a84db09a414440db84da036a061c0c31d85081e018910281af035c09540fd801252f206bc0d714520b7c99a82c305ea03f40c1923b0166535412f820728364d1a06bca2905be4cd416182f501fa060c390828125d648ec05990570d7a1bfc37e927324464d1c0de9463055a083c9368c6b0176454c06b950b211e4f2c039842b184236da911c51f2836488c0a95273a66a0b0c51482df05ea48ec3909057050203f40c19495037a07ac0f49463055a083c9368c6b2abe002c3069102a0eb41149e884d4992f182c64ac6990e6517e639090570bf1036e06d8c6b8cf20912103c72104be09a415682072349261e27580b7130d303e2aa86a297a749cc3784a2997a6325c83a822f14512f4e5e98b8720ea08bc4e84bd397a641d460740c39ce6030c7d44bd397a608bc07e4bd3a0ea4acc99a8bd30f5e313c15c93790f0a1dec63594b297a73254a9e8c95266a0b0c9bd81bd21ca54bc5e9537ba0ea51da9adc2350cfe094a635c2b9266a0b0c9bd8c4f26f21e143d287870fb21e0404f871922fe2f4c11b82d50f6609240dc813d03d6177c6355335a0ea53ca95fc0e71c9145fe16290e585b2504a842c23704a541d60c180fca0cb08fc4684dc18d723702823c43309a93b8635c843308e93aa635c86c3255d370636193189927161c87249eb8a3a42124c3c629164d050615d8140930714742ac92b092fb14a489a48d185064e3a437d035255120de86c86a28f5f0b1c9bd471d828e4f7a377c2c726691a3616382ac8d0b05240f646378ab61a822f4c7b3027a0a5225ec1e90ba209662ac861084a70ae4a89919082bb024c1d5415b85d61c8482b82532101055e91881198032004c05e40fd8256046407e82c302b606f40ab937b02ba27445098a070572027c9bc87870fb24ee42ef89ea82bb06f416f82c30e422cb482b815d0559055e07e815b037a046416f82c30e420ab40ab8a271d5253544ed84f705be4bac8688a1b048a03cc06b80db1dc5055e16f82c30e4229d412c81bd02ae551c04c955882af0ae415682350f0a1e940ab415da4da06f431c80b3247618dc33c8539048a41ac0a48019001602ac0f4415b82b6046407e815d13a227048c882b90f021e143d587a50fd212f44ed82d3046e17a4a5d8a248bd308dc91d86a705be4baca9344bda76643545128a1b04771a3c977415d85860b7ca07880129fe02cc91d85810e42415c9bd815d15a22e245a095510936044c3c2877b27f6) (q (ReplayFast.packedGroup 6 0x35046728cc90116034c8938d0b00be387c8ab8d3681a7350439287211c363512044c049030639ec3ff8ce7019220443e4881915021eb42b5917905a604bc17b802926a610ec0678225043a0224403823d0cde1a1c2f780d307421d54077876507cd034e1de87dd0f16044a044c1831cf61ffc6738029019e20443e4843d00922a0421d935305ee1a0c06488230f5a07dc2b8916f0ad645e40978519073e173c3ac85e10f621a5411b825b224e042c3bb808901a61d5212dce7b0f5a060c69a81f70ad601248bc82d3005208dc11180cf05ee0324408857122de04bc38f825b01de39643aa87670fc20fd43a0828518051d0638f8c788d07012467380c910221f244078a810f5a07dc0c1857122de15ac8bc825105a604bc38f87210dc61b943758ccf05ee00a49a9868f0d121a0c3a9839f0eb2213c3a08b988eb31df43ac93430215173e1cf87db0b9d339e54081830ad6166411287ac999f1c8c3908d4520be3502663c7230e3e4aca661c55f0e461c7c35147ff8092060c2b887ff1986033c6ae4cc39cf6060c8b787ff1b2a16043d681f5199e449c06487210c7e34d40d38cc70236339c6614cc7998e339e9b8866c999f033c6b047ff830601242b88e7b22de36542b590c3101e032467885830b021ffc6738d55224e046c68647ff9b2a060c73d856b22de01242b890c3101e032467885810f9a1eb40fa8e1d05560a7c390863f0cba345c66787ff03de447a667d16f1ada333c6759127011648446874d178ad617548a08e231a2d33c63e6855f19e233543ff921d011635a46a891570baa017c68950c3830601242b88d950abe010c17f8e7b1a6a069c39284d30e461334263871f026a0adc8618581192635e46a893271ad21fdc6bf86f92795430e15b80490ae236548668583218543366ca858d26a235e215bc655056d430e6ca87ad03ea1c842c6863f0c8a197415b8d7c9d1b1c9415582a50e42160c91b820f0c853a163ff932703dd39ee69a81a71aed207639187210dae1b642238251103923c649a86ab11e12076866881c9ccf1c9439183012981398e39284d3099a131c6a28d371cbb0c046494e598ad601248d7880e9cab353469d8d690b063652715c4650dc138a630d8d829c4b35646a483431981387e39287211c3d388e08d8cf49c3f160c3214e1d834a34d270dc5810c8536563928723026a0bfc2af8538951335e48a78d3e9503150429f8d428e37118c20e9226825b108432f80af025a3a7222fc1a5010904b622f8421015e04b46cb450d831a01548c1412d884202bc32e84230c8a463c286812d00ae45b438d8a891d0a399c73d8569031a15045404a89815e1c6c29e8e891cd215a40c68a818b32203c0c6805722ae002403f471b80ae45b438d4a7f83a64382096c50d0846463c21080af0cba2a04096471b8e360d041a58a7e8e3739d41ab871a9503463c74483410696278c53fc5131ced278e01b8314825b1084057842307fa191453f81930a862a042b589e30b3238ac40881d30f1e04b2540c5430326399c72f81d30ad247e40964a7f8842108c3228a7f1cce38ac72c89e32156150473d4a7f8c8a14f453f8e5f1c4a278e02689e294ff14f421186450ad229fc70f8e1d031a00d42cc880f0f9a144c86f8e290baa386a53fc53d0c8a013c73489e3831a07e48c1450d8846463c21080af0cba191428689e31d12396c2b480af07fa064c2a1859910221e3c09681d31d3d04b653f8a81025a4d641ce82b924c60eea4f1c9e306963a224f1c5131d3522260e98e548e37144c740450d80b600d40cd808088bf222421080af0cbe197421183fd0c32191422f850d13c6144c0578197009601b438d933f1512388c11189ad1b2a06c48558e5c8e3703142b4819700960be47468e630a7a0adc8c1880f043a1f34540871b10392a260cb804b267e388c53f8a8114da0e741dd92db0fba2a24741c78b2925388e10e8d951cce39740e990ab1ca536568c1853d1d3d278e210865f015e3a72286c34f2b01117e21080af0cbe108c4f18d950b0646341988011000e430c7118cd108be3a541ac83151cf1117e286845e9c470d6c1b18e230a1a0c54664845e9c470c5473b4d959d06144c1b18e8093c7222421080af0cbe19742118645018a278c74292371c55278e06289e3246e38b24f1ce5f1d060634024853d23060874111812914d9222621080af0846426c74484230842197432f80af0c8a55f474e834f0ad2012c17c806d07fa1864062888913c614f42cc880f0f9a45dc193871b0452074c10e92750a26365470e933f2156388a93ac423041604a457349e380da38ac746883b267e49d40db48899d3e03141a7856900960be430c853d0b32203c3e69177064e1c6c1149583033204a44f1471b89ce1664407888914fe1c6c1ce8b270fc210bc3b855838452074c10e8e1d23ba082c41d827f15cd56061a685131d2955f60cb8e9ca82f15e42c281b0a70f15ac2cd51838ad6460a950d2a1022947d61689386a35b187441a50f98c1219a2846c2bf0bca42327dac2c320c13dce9c88f5fa0f6120a75dc2df0e991e4e0cd879e8b3f167c3c98dfc8fa71f4c75d8ff30692400a75dc34d06be3fb23e9ce0d1c120d146fe437d86fa3fb47e183511fe51e4e7e183591fe5167e2cf8e0d06863f522cfc33f069a37ca119c05503f615c43c9823286fb) (ReplayFast.packedGroup 6 0x3bc2b985cf02ca010c343827b07de15041b3873d197a13f440787cd0e1d13f6322816509fa1652387c5730e1d1cf62a086450ae61b942ca880f0f9a32ac387c327088e486a343c4cd0d4e134418e847f243518ae01a8d3b0a8215cc0b280871ad61b942ca880f0f9a0a8467f80d51a1d013e6778d3f009e1504899427b806a0e2413d412f825e173c0b287250e4235dc6c18d490a8218ac6be86550c7e18ec0fa85850a1a349a27ec4fd0ec918ae2a0816500861c9438f8721269215643088cdd075a00b418587c70c82030467b883b0c7e349c0fa93de825f04bc28e80431a12173601f815287df173c6bb412f825e0fba27ec0ef1a690fbe02181350e461c9429c800f02a504be2e78559025e35f43238d76825f173c2ae87650ab214ec2b98165025e35cc2ca880f0f9a0a841f78d11023633ba097c5cf0e1e15743b2853b0ae60be40b280430b9a13f469e8d430b2a19bc408880f100e1f34097892b10e60a8468d83891a1648bc69644fd8b9a173c387855d0eca14ec2b986a707fa0c7417c816500861334268862b08fe03b435387210d0e129c252870b186a27ec614922f0e7a13f46938d770ffa063ca6146878e3e263c64f8d771b0e1a1c8d447659aee1b946c3462b8aba14ec38785cf02ca010c6bb85cd0ae60be43908595101e1f3440f82a107de1d943a9866f1a2a33cc02f87990d5e30d43158a2f071207d465e817d031e34923cccc27064e0e2465e47658ae6165440887c90006263c495935309520eb4214470f8ae61a9c2e7831d05f2059402184cd09a2359469d84750a821d942ac855d1ace35ac32385cd0cde1b942ca8811101e201c3e6812f131e0a8468e870f245e343a3b2c54102ca010c39284d30e461334263871f0e42134409a85390eca359c9a4861126fe0eb4016864f061626644b887c90d52473a3b2c6470b9a214c4cc89710d521abc8d445cf8b9e0e1c3b28cff243234aa3b2c765087a34a490c8cfc8ecb173c3cc85530eca34cc90c8d068f33154c02187250e4604d42d38539001e47ba3b3c18b10391d96391871f0d351d566bf922d1a091d06681922d1af51a566a48d71087a361a2e7c6950eaa010c2a985cf02ca1c941558723054a04d403988690a7215fc10887411a4d1d660c58d268eab010c2a985cf1b051d060fd89be8d2b010ca468cc08b9f15e491a41658b9e059419d84631c491a0e02184d3098e0f7c9a483dc8b9f0cec021808484331b8c37280d31a8505960b2833b08c635220b2c3010e4a0aac2698723099a0a942638721055204d417b85ed0a820d6c2e7843b192614e42b185830d06011c033806300ba0cbc656827d043232a46578cbf1976095c100812f15c22b7c57281650c421abc8b846838bda0d6c19d8cc1008647f22e7c5ed06ae0d6c19d851b8aba156428e854105ee0a94154912323fe011c033806900ba32b46578cb5197232f4654856b1d1a32ec2e682010a3632fc04482730b9d146e097866f04ae146c3cc81648bdf010c04145ed9aee178609a85531ccd173e39187210b0e38aa2afc11b19e510ee3928723060250121f3c819275217b21cfc7250e3e53ec30881e5075a329c01693528087010c0cc8d348087010c6934367807e0352044c7230e421bfc04442b781ce33ea0fbc7230e4252fa069c7230e3e4f2a021ce1d00863302044c58708ca1b5a021ccc71cf60224320880f01a60d3c0c18043056e03242b587250e3e2a042cc864503ee4d9466b83671af507de73d80890c82203c0c180d3069e15ac2cc864522421b8c024804310160adc06481f7073e1604544937119a90e7e392871f205233641b3c1e529f507de39287210c7620746c040439cf60224320880f01a60d3c661818301920adc02187f70479010e73d818309a6133426384d10086359c9b8937e8087010c0fb92090a7e08f666b93711af507de6ad93711999034e0448641101e39ec2b581830e461c7c0698367073e157c3518d950abe0bfc39284d3099a131c09a823d0a7e07dc6a98d6b06c2196464985170dd236121b3c367073f331c540856b0e420e7c1d0835b225e453c15b849b0c8a35a46a693691acd0e866a186eb1a750e7e2b593870b2e0d8c1ad864f1ca90d9e1fe8367198607da1b3ccc30ad60d9c9a8934d1aa6353419d935c86cf118c19d8367056e353a069c0890c82203c73d856b1a6a060c09a80ef01a60bfc2af8d95073e010c11e439f8a7a14fc6a98d7b01920da43c48cd6847b08f41b0825b8cb2166211ec72509a613342638d4b1abe324c2c18d611aba1b94327859681a734d407780890c82203c3ca87c91cf6060c54080d3047a0d841ad8d38847b15ac2cc823d0cb234e211ec56b0b321914024872100524d4c20a8d4b10160adc6ae93691ab5034e69a80ef0112190440787950f9239ec2b587250e3e034c19d836f1a6e032415b802926a6332c6a783ad0ab2079430b40d39502060c6a4835b0b361b8c28984b28113012473d818301120cec1b0836306b60d3c069916f0ae208f40218d371d1a3502021c043223d08f66ae8d4b246e33a2021c04305560a7c74241f78a7a14fc6bd8d5f26a2354a077c7230e3e1c149e540d38ae23952044ccc70306012473d87ff0ae245bc3d681f519ce034c0448d7f19e6387c6a9811b1cb23452069c049030639ec3ff80c9101e15c48b787ad03ea))))) (q (q (q (ReplayFast.packedGroup 6 0x160c321863b03ea1914097819702ca0adc024918281df00a46b1826706de03bc698426780520c043928723026a099c6b485830a72157434a4267887a0fba014cd63010e00a410cc03500ba0dcc2f740299ac6021c2b2803f0c8e14f40b280291966065c2cc880f0c82086468d812f1a5108660fd87ac825f010c26684d10b16459c034907f04ce428c847836f08f100a66b18087007e14f40b280430fea00a46539507197a010c65585cd087a32d41b7851a8053059429e87f50602177c02182a909a204d40148197229e20443e49353075a086401d9507018a04bc6798063011644ac2af91d0825f05940149353075a10f40978cff0a260dbc212412f82ca010c38f812f06de44ac675421980860aac14f81ef24923312043c02d1ab100fe0168d590086178401f8d73269233440648087196d00fe18087250e4604d401f85830a7215646be40efa1363a3201fc135007e03bc21d855921360dcc22840ef808606340cb8caf010f0dcca25403f81de021c021803f1af24d2491f8cd5019232ea01fc165229e20443e482190086053401f8d028433059402192bd009e00949aa40ef805a059402182ab054a04d469f8d410ab210ec7318d1b042208640fd8809137e01241b98cb2810f0c040b2872509a613342638135010e2a248a785591926360466393651afd021e40786410602010c39284d3099a131c09a80871af2156421d8c931a4636048938d13066635a421e8754810f20443e4854102ca010c327808713f60dbc1b980ef0ab209641cf83ad00520c2a077c0431ace10f43a0408786020594021872509a61c8c26684c70e3e04d4043858719264abc2ae8d7b087a359c1b7812e810f203c32080870602010c1558723053e133415284d1026a482c2c5916700d210ec957814b2136423c0f7928b06de03ec23c408785560a9410881650086349c0fd87ad137e0dcc660404f8e4a1c7ca59404b80b601f2016c3a101de012c34180430e4a1c8c09a802d009e154c2bc90fd0a72003c8fd808705560a7c0f780c719ee20ec3ac879f1981021e392871f0cb61842027cd4900860d9c1d883b3009e35cc9a48cd0809f35241b383b3008615cc0168d4906ce15bc2b483b108aa1914077816508a20a840c683eb1a5e348402787bb010e40a43728d7a88ab012c34182590baa35ca1b3c02d00961a0c18e816500860d9c12c862b1ae6115432b8c1f0b9e0e4a315c367005a17562b784558e4a0aac15287210c7618fc2c2820e854315a40b2804319de11542c281971952338c3dd8087245e33d46798cdf0dca46fc150456f81de010c41d856f032e173c657456f831a03ba1b3c04b06ce19b227ec5850c850d9e02586830ab200b402183671a4e03bc021818d0b9a340222acced031a33821b3c72310764cac49f832587d633da016cd830096352434183e908aa00b431582591ae6193461f804b0d06352418e845507d200b40b2862b04b235cc3268c2307260ecc66985d500b61e4a12cc7250e3e0962016c04b0d06352422a84fd1a92010c2ac802d0b9a0d9a016cd4907d2010c9a4804b0d0615bc2a0831d02ca306c1c9802d06161f24192456f819a3342016c55900864d2401685cd19890c961f4856f02ca010c3e78325008e478a27ec04b0d063524331845587d21c9439181350aa6115429c893f07620ecc27e44558aa60fa4392871f0afe1154308862b0bab0aac15282110ba918ae1d88649187d1756690865103f62c5222ac57f0aa6059439282ab0e460a9409a86450b4617541d883b308aa348410881fb15f5175661f8c1b127e168c29c45cf80ae478a077c0ef1a91166e6b3934926fd13f66be8455808615ca077c0ef0743012c6b140ef8086342491683a107620ecc077845509fa15ce9a48cdc89fb154c0b280430e4a1c8c09a8d7b09fa14e42bf85791a42211c6bc44fd90d20e3421e8d6688ab010c22a9349019e32e222ac0cf194d03be1d88043245a012c18e81650e3e17342ac8d7b01de04ba1d0cd0900961a0c18e8165008627d41d0921901df03bc1c943a19a120e84025868300861c7c506816513ea0fbc3448a0b0952281c2058a0287df3424021922d1a650e86021804b0d061c7c5068721141e21ac0b289f5063a1c9439184cd054a0aa42688135071e154c90c85390afe169c2bd8275141611d44ec8689140a0b54422436780860ec41d983279a064d24662427b8b724f82025c1650086012c19383ef0ad209ec91680d30dc60d9c99f90d7101e32ac3e680350ad211521b3c27b008648b467e427b87de15a4193804b0902059454083670742166c40787cd0baa342c13d91e519650d9e02583ef064e4cfc1b344558baa082467c4367887a32f41b38d06864f173c6bb8327032e3302228c19719710d9e02180ee864f010c0778d0884f700d40218208831f00d4021807c809734d40258d891ae2342437f85cf02ca010c2e6851d0516099c8f4818f196e1d9c68f418f9982349c0c7881c825f27fc34889ca81df00d4a8580e88097173c18e812f0c8a34d413d804b1aca18ac1ca404b84f634d409786450ae6173c0b280ef071235240258cb7197a15043728595101e1f341508cab06ce32b2025c12f1a92173c6bb8029009615cc0b287150a8213f4408880f0f921f3418582a1064e45dc1ce845508a21ed43bb810a84f734d40978d711a92) (ReplayFast.packedGroup 6 0x14ac31d81650eaa08644d247558432259c20690c48e7b14c4295863b0a461cf4308841d1262249449d861b1b06173a39ec5cf0a6214ac31d873d083a24c44928e2912751cf63aa893f12c21cf44b347558a6214ac31d87550eb3065c4ca47559c5226944aa873d8bc635f20c7c2ff0602063c1c7873d0e831c7c2e7473d85fe0c040c7838f083a0e5400e9341025e254404f8cdd0b9d063e1808017001e1c3c1fe85cf031e35646b88d7700fe3304039933e8e1f15bc8e286b589b2059234ac6a30e2517962f2894b0bd6228a2f2c5e30bca2242343c4ed08ed1a0e16d90ea8ca704bc4c445498a9229fa324c4d909da1452315c1d326b1167e22b8e4e8adf15bc2cf45ef83a23a5a2f6d4bb069a0d8c1ac8fbe8bc30cfc1a58dee8b3f0bfc180859e8bab0d5c6fc45cf86060c142ca459b86060bfc08a8113057a026483e88a886fb106c4ca423d89ae4c3a097c12f047a0c2e185830106060c141be83270a12143c19e8d5909a90df61be830b060235c419f8d5886fb0c0418182ff060a0df42cac5110ae7142c26a430b86020bfc0c783fd06fa0bfc284850f1a92411211ec12f06020bfc185823d09020df211ec12f060215cc11e8355067a15bc6fe423d8ae608f4185812f0676005c2ca88330b3617361a18e088b370c2c1808fec8b330d6ca434595861604bc0108017001e0bfc00e8309128a0f842ef85188ae70c2c17f8fd106020bfc7e1812f06760bfc1a484931be515be19d84928ac754f49d0455f858629d2249c017001e01fa099c7fb0a0904c609881330ed10c2e1fe812f07ce124c11e412f825e0f9c0cbc30b032e0c9e28985090a1e358c8224197864e0c2c2af81970a22400a2afc327032e35c428dc4f120891466a33933c873f0c0400b800f05fe108c1c8838f0b7a01f2097c30b025e0964282850309c60e7c24f896288ab127c4c8439f89be0e7a21dc4b70a050ed604f9266864f0ed4193830b031e04bca8788d7073e0fba1dac30b09be0ed41f7c2590a050ed6185818f07cd0e7e180830509c2138c272895b12d6129c99c432786160c9c17f830b031e0f9c097839f09020e242828df30ff61e0c064939e873f0c2c0c783e7025e0e7c1da841f1322258c12c902e876b003c17f801d0156253404f8e7c873f0bfc7ea830b031e127c1f3418f864e14440c7432785fe3f4210cc41d04310c2e09782c1073e0ed418583270902129c25483ef12dd0c9e1cf830b064e1204160946f12e60fbe217811506671e143f4843e864f128c1f7430b873e120421d83ad064e1fec19984a728de0c2a21dc39f090211543fd8333094e10ea22ac3fd08a913ee0ea889088ab40d499e82ff0f064e7c04c85df07c21146205893e876b099c097839f0902543c9ca87fb076a10ec253833311ad10ee1da839f090251bc4c0850109c6258a199c3330a010ed61cf83fd09520864a37894c873f0e7c1fe830105fe0e3c1da85b9001e00741fe8219015614d439385230d360bfc21d894d0d123f7c0cb901c88770bfc04f82671cf90e7e1fe82ff06020e3c1da85b9073e0fbea378980876b0e7c1da83e7aa1e235a1dac3fd04320ed4a8788ca8433135c10c43b5a872100c4b0439f873e0e8612c82a0873f137c27d8333262e03b41b3c2c125410cce27184e112b50c9e1608783206a0ed49cf430b929a0ffc4b142b789c60a8624b850084cf0ecc1d8941e84c31c84277904484b34e543fd423d85824e64282421986060bfc98783df0bbe0264a0f4197887a50420c7c2ff1a92142c8224165927204bea8788c881df107c9f040d380624faa044c26121dd021e28e85270c2901a62a18598809f171ca3d883880870cf487d9214807f1364a70402d8d8611d2014c2c1207a4cf2000c001008647b2001c41318ad000600080cf0051000601680010bc23562000c08700520ff43418043026a000401f8003197232cc9a4855904b2034c653843b0c8a15940448cae8007013c034800301a6359c09a87230e4a0c046bc85830a72157421e8d7a81a70c0401483fd0d06010c3928723026a4d242ac8259087614e432285630b0633546918089831a45ea034c3010e4a1c8c09a8d3f1a8215642c18538809f00a4021804f1a7e4d240668cc8809f1594014864d02ca010c2a08003009e165440887c9216e01a421e823d245a0c9a034c04309a6133426384d10b35013e180802907fa1a0c39181350dc6034c03486eb0dd235ec6c28259009e161c957406986021c9426984cd098e04d46b38d6b0ab21b946498d6c8007017401a8043000500fe000830100520ff4341816500861c941558723054a04d46b98d3d196e4d242ac8cd1087614e41d98d1f0b0635d410881fb15f20ddc1958d6509122c2a000c043000200d48e4400386ee020a000c03f0bbe0c0401483fd0d06059402187250e4604d465b8cbb196614f4329858305ee0ec429c855d197a022407791bd1022203c3e48825238e10f40018001196a0f9c28c8069195e06348c181f51c3d01a62c1916700d20944847844708ca1ad465f40ef996e15ac2b38caf197e01a48458d2d0cda2822044c6e50dd632fc65a8089196100fe014803f19660ec432486190bbe0ff4341871f0cce31646638cbd0d222da201fc05d031d00a604385ed1a92358c014802d1ab208646604029810e00a46b1803f0a7a03bc6c187250e42)) (q (ReplayFast.packedGroup 6 0x4bc3a0427b8902125413d879284c3221c0ac94a110e60df413094a11192120444381590a0a1fec3c187cf10ee136c097902d1239221ea50893f119121de28287fb0f0640b444393a11209211e1a08e0e8bf314c429188b30c290df613094a1119214c4291884706fa4b6c43b861486fb52840ac837d1192098442382c505be14c429185f90c2a4f64ab8494789c613fa423c481127e056428287fb0f0604bc4234945825e26524a1c4e3260917962f289951152179c4a848779192144c45f4611825e21da130c8c9064e5284298852b0c7a098400e800f015604ac0de82e90e4214c42918021001e14d416181ef03d20ab430894d910e34cd40a9426192861ebca50826102b204bc4b3902f0ff61e0c438426189ae09824a1c8c9090214c4295894302b204bc4ca82c70c7a258427184ff0ff61f5c3d781bd001e0074055894b013e4a049dc4943864e232249fc50f0f9d24d69c390ed02bd24ae18082ff12233f447f68341201523e697b92f491ef525c4aa48c9831e04ac47b88c9031e0564298852b025e23e431e94a112ce4c0c45482c30f9e0f441e7905491f323dc26d87cf294123de0c78429119123ce09789a491af0004155829f03d523260c781590a56148c18082ff29420df44648391071e170c0d5839f1f5123260c7815929420df42b78931126a24942048495200522fe298852306060bfca8283df07c222ce26d861286fb013c27c8021002e0bac3e793b325d630841be84db0852007400780ab00420394459841b117e532c4a148bf89c2123476d80f311e622e604f9574916723e44b8894b01e6104c76d437d809e0baca0993b309ee432c9758021002e308475d86a7024e04bc47e897906fa02d430c84e1091a13fc07987f908ba259a44fc28325c921fe97f919090e7013c1cfc41b073d21c68c888e090d704bc45f4865883655ea429c30105fe214c97c834110b30d3c6f548578df648ea429c30105fe3eec2cc8fe2909f493408a440186761002423d2fb115121163d79306904b0b1c840482387fe140a027d56b009d1e4e097899e838f04bc4b340ef85d64baa027c0ef009e21949c0821f1165013e27b852b0a460c040108017001e0bfc00e90cb270248ec05e817d234a082461081c70586527c3c9856f009e0e5443488b5124a02dc6d141c7838e215c10f887e838f089c10e885881df504c2918017001e007407782c302aa071c41180bd108a4ecc41248458b7a48ec88e91a4904b03bc16288250ade0592412c4f9038e4354258482384fe18d40b3904e838f03bc00785230586055414e82df0a56071c14285bb25624b8c31a81230429071e00b852b0dba18d484b80ef0a460b0c007815505e6005c00781af035a16f403f40ef85be1c84010853514ea527ca079335055a1b7431a84f9038e005c00e80bd01dd1b7616f90cb0e9613cc36e481f816e2c9a077c7cf2476469436e84690ade059426e85bd01dd071e298801d2702071c40ed3d90f4d206627f880fa0f64642404c0f3254111462098450900f04fc3ffc2372a451fde2dc828a8f9f1c84a5747a7858e181c39947a1858e4a22182c4db0609194e8c89297088105660ac89110ca6035c298852b0a46003c29a801d044608a445c93f5037a1ebc1638607015607ba2c9c5b926511006259856e87cf0ad4177886f0f7d088620092b682b314c429585230a6a164c45c83e702b225ec3d0828504411e8629a85230a5614c40ac897b07ce164c45c88d70572260434787a704fe23dc11b82d3049a1e8481987ab2946539c4c6896f09e64f423d3c5350a4614ac298897b0443088443841598042003c07183e70b26235c3d388f7046e05623d3c8d70a56148c00b800f04fe0a04438815302fa260434793d91dea061477442498c0e4b4a0acc3e70b2622e446b82b90a56005c00787a7049a09243478981050a0a04438817d11ee05640c881931b5e3bcc2dc80828f4f1e9c3b0919111ad1dbe3b7824887cf0f9ca2a89888b27164c4c6938101ad164e16d85930042003c3e782f50586227ca82809d0fb7038c71a47cf8a56148c00b800f050a0a043cc807d10e2054c8a887c780e636bc0c28dac8b27194c38c82db11ae0ae401085350e3e0b142c98871281e23dc122823705aa0ab4a8a94b68b270b1446b85230042003c00e818302a6164cab689470f5a227c058813f0146038c71847ad8c0e4e923ccc021001e038a2c9c18313021cec298852b0a4614d44bd85c30b26257c31d90228f27008400b826922b11dde82481148ed33f441db8e928ecf0ad4a204133825e25442988523001e0bfc00e80b10c2e22a405193a11cfa3a7c3c183b102651d962dc866c8eb341ec28247559246028c44647418816259a387c021001e039468446b5964e209c3c0439f881625820cbc4130a05063e0c7839f032d0c1618182ff25d1063e35a8197031e15bc0078303060a0074387850b0cc2108449184d50e3e0a7c1558001127207ac44680ad0bd6028466946b58ade1ad239ec1a902a5146e26c871f0a35065e0cb8741032e13648e245cf89b208662778514832f003c10c801d0ade1d542e784ef0a2a135c0558021032e259c4a8840d013e039471d45cf8e42173a10cc755043215bc39e85310a5618ec0cb895112ce269420090c48eab15bc3ac42198ade1d54498821913291d562b7873d0a62) (ReplayFast.packedGroup 6 0x4cc21490108803005c0948159026610a4863845112c50f960948159083623cc180886a816304a40ac80170a6210041cf853501620f9422a40b182520564058849f103223321f2c12902b202c400b839f01020c0c17f85030ff21fec819878320b6127c47b860f09b60f9404c95748a6b04a40ac85310162005c1cf840111e6071c24f84ff0ff240cc66d84548a6304cc0594401880204cc35393c30252056422a841b2ade1fe48198523115e2394295c4e5254d148e24f891c88ab04a40ac8017133224fc46c44018d4e1b8c00b808102520564099910f037a4f0c1cf84010a46115448e88d8880302040de813305b60b0c09481592aa61004936871f0559148e04082c30a46003c0a981eb03d2440c307822f0c21124e20d830185ae46b20ffc2df29b1075e16d906e809f1254985401781020b0c180895f01020b0ca2d8017001e01f4295808105860c048728451212e04a40ac804f0a46054c0eb81ff04f71c1ca2141ff8ade164c10f88b483af005c007807d10f6218442e81ff10da124c13d81d710d1124e253859288a3020416190e5026614ac16d81bd2a324fb2180c12902b20c043c9849f038e102c097891d11c1065e272819688031e4c479849f261604bc47e4301903a0206094815908020c04ab6804f01020ff424b80b109fe1fec3c192fb263655d2180c4510ff61e0c3fc9033092613dc180449382520204200870f0852136c82244518252056404083fd092e1412200c12902b204bc454930312cd0f7e14792948603045414782bd1146225494a88ac84f71f3c43441d78e0e15ba0b2c28525710546a7487fa817f16740c981851ee102b616294fe810302b4040812902b20c0c17f950507be0f8405f84db0bbe013c058827b0a021fec3c19035267a166a056c081015a22fa05fc30305fe0f7c2fc83e08163139448740ad815a04a40ac841709260c0417f85cc815b0204ab68164810304a40ac80bf12d602fc1808017001e0bfc0a880b11fca3f240eb80810159075e17f815101623f241808fe503ae02fc099852b0a6a10040d5828504fe380c36e86d9068624ec4789028880305440588fa4815b380c1a180ac816304a429885230c2a075c22885bb017e10040584451817e075c29885230c2e02c42b782c50a56171c1c6c70728b502c6007801d01621d5474941d78a62148c0eb88710c29075e0a880bf06020bfc7f28fc9200a0d04056c923111a003c00e80ad2231054605f81330bbe075c331885302a1075e2ef81330cd202fc29585230bca17142e082c512bd054644689230bce24c205fc5310a460c0400782ff003a0cec22888770c2a02fc1c981d71ece05440cd80ad0b860e3429e8fc70fea3a2a1c6c1331d1e07541c6453d8a7a003c00e80ad0602191c4a588a3014239fc9968e608b8704cc18082ff1fca40347e49005292a3dfa0ebc5310a4621dc30a845103ad0e3609982ff1f96003c00e8891076e02b474740bf88a221dc05f82ff06020e449208f670a62148c30a81d7801e0bfc00e900f01621da40eb8e92817f14c429188770c2a11442958017001e00741c680ad11d60b14ab887010b8621cca3080bd1d26382405f8ece91d714c429186150bca403a43bc871001e114429185bd02a23d9c007801d01624c7474947f58a8e1fd2228c12908a20562438c1330cd51f5e16b8629016e49f227dc75b0e55075e0eb889086170d1c1b08de884c310bc95a417f86160562099c13302b205fc26b8261084208f430482ff060654141ef417f89f605fc39f43b1832206140c98dd682ff13ec0998159031e14c4291800f003a143c28480ab0fae185c822809f05fe05fc66983b119911f5e8228799853e0aac00081e88e7f04bc4a8450d9eaa062c6e444fb8266146c0ac43af885e0ebc3da430585a2557a0bfc18f0a26063c666850f0a124112099c305026618643eb896f09ca540441a8503120a23ac3fc873f2916209c05a8b27121104ce43b896f06021e647f682ff1fa2358c3eb84e5060a09843228619001e00740fa80ab106a140c749828f0ff640d44388133058a518427d900f0cb624ac80587550a8214341c9817f1f0113ee74982ff0ed213ea099c2ff1fa2007400780ab0a62148c30b8133201e10f43b4872912a121c616d85230042003c29a82c3037a51840f48871055925be182845092d7104c20b892292bf0a14a2d4955813e25522e6cfd10b9a3fb2429c49310a5256e7d18f8d06823e5a3ebc261009e0c144aa87d707fe25aa3ebc95b04c2013c18289550f32186428187f90ff6209c3eb896b073a0fdc4af866d0bbe03049d1495f8c320984027830512aa25ac1ce895b0a061fe441383f70f320bfc32d900f0ed2552400e934092b70984027890f89c625aa475c2d105aa23aa39fc7190c321fe43fd9033104e1d1439f82d1120a243c484839d26ea0fc24a6c1d31cb524fe272939a91973dbc0c68f5a9193125c48e4799860a098432e879907fa013c17f88c911ca232c27284972aea3c441db8f2c923b1d648c848c984c21e641fe804f1192125c79448c9890221144b588e509c62062459c09f110f125caba487784c2013c298852b0c8521ce14293d8908f13e4212484589ca20623e7c30105fe0df2182c261108a0c14130804f0c3223cc27288350e83140c147939886fb01d46f988471bf90c1613083fd060a))) (q (q (ReplayFast.packedGroup 6 0x40bc44947db8a4a14dc37188cd0d3a3eda041c7db0a4a14dc041869d11b23eda041c5bb0b72020a3edc137026a2252041c00d002a020a0b1c1630fb604d40ea894c8fb7003400d80a88997058c82b82f328ea1f6c26588548fb751d43ed8137026a074c28647db801a006c05488bf001a007c3ed47c78c26266c34788de8c271a4434488da8a670d4c83944cb85e604dc09a850d003e00340718137030a06446d741d1aa1a4cf20b1d057001a007c00d80a902c6038c0e884cb117e0bcc71a44cb82c604dc09a82f30359074600f800d01c604dc09a87c682c7003400a807d02c60bcca1341638356239409a8533019a3d9c0e88525001a007c29b816301c61a7426588cd1e3d14ce0d5800d003602a42998525002a01fc2de86131cdd2396006801505e6509c1c5807e918f04e409d82c30559222e30782c7298d219e16e82c520ad14d629a90ed224d2026161800d027204d400d9357298d1a4e1148231114114b6755953080d304a40344163826e003400a813529c6509a09fc42327c903a63df808080e301fc0d8406980d21494006801f0a6e1a8c074813f02c60b8c9d980cb0a5a23ac34880708a5b04dc09d88df12ea0ae424492a1109e03b40398273050621d219bc4891011058e034813f02c60cdc15a8691118254cc816433780d204fc46f88fb059a21720b1d41111be421447d413f918624648c886910f0a1fa4977890b0196503447340cb826e04ec17181010d8e09f2038c1371dea04d47748f0505060614430887880d3058c28984a9001a005403f852d094a0cdc2928319003e03a4034888f118d01a628984a9001a005403f852d094a0cdc2928319026e04d444780711b6a36cc6d68daf1b6e00bc2a59139125a4a7c445813f10ce01a42dd8dba80e312a42528525001a0c6400a852d066e01fc289888f124e10bc240807300e2239447886530cfe1a4c952888b0196027471d40cb826e04d40658e371c6238cc0348e350e0e38fa472c0cf1e25223e44788e51e260d5478448e586860d24785488f9b6a36cc19e8db682c7007c00680e311ca058c78343e3883a14520b1c3e311e204e409a8163013a027c44788ed858e07a20b1c525001a0f8c18d88f105721b8c09b8015026a38c47198e3d022238dc3c2854b0ef623b419d88f700da01f408381830b7e014471f843d210a058a47bc8f11c7a36340828e2f0236031470c48ed801a005403f8d8d00e601d44338283087a421447643e391e20ae426c800d002a1ebc1f184f10a2a04a420e807f11ee363403a905311fd23de04e888b11e701d424c884e91e3003400d80a90f5e536a1f1c4d92712108430283e291cb04a4461801f001a038c78388e5247623ae3bb88e291cb1be49528229110123862b5893491b32294466c8810d16229a45fc09d10a9132e04e88a4898b17cc262874f0982132c840829d0bb9131614c82a3210213142ee47518c6a1d4245bc57d22e522d6a938d8b1b3e032471348af842a185410748ad912253c2454d16703ad228e2f08de8913f14e43e78579071d227610a94fd0e7922560d780bf10a9224600880070155223604f955e8977044c18487870f0a1f643f483bb097610fa35ac6b526f121ee3c1902c90ef3b8c794844d1e310fce1ce84030eda1f643af80d107760fcc0368307063a0e52075c0eb0e9921ce347844090e310d407c847890db1b3c364853890d70b449499031010121a6a32800b21bd1d6e272875b25511dde159877701012186168885d856253ba402c4ef09b21d34075874e830f0acca558114804f009c0c38049100a45e20eec1dd03c60ab2429c18b0ae1207616386ef192e42042fd853881d7160484085d101d51b06360938a8feb018c85247cf8ba2160c29c47c1895216e438447938b7619aa2e9c03d27ae0c6c2ad8738811f174c04783aa801f003ca7c4769801e37023aac00f1d511cfe00793c08e7b003c9fb472d801e4752387c00f26e51b4600786d08dbb003c8a946cb801e4e3230ac00f2655184600792ae8bf3003c9b745e5801e4e9a2e2c00f2625170e007930c8b3b003c98c459b801e4a6a23ec00f08f9164e00791008adf003c87a453d801e1cb2075c00f01d514e600785388047003c01145358ace14fc867451b806a1cf2034c57700aa44e486e806889f7139427d44558072446a228cac9043a29320bcd1d704ee05e2208cc392a1e2d82200c57f034651721f2c4e327350c9e02c883286070804026918285ff16141058642847b00dc18c41c781ce34220c7c03721bd035602080d482ff003c0f781eb011640da0acc5c90af655fc2e2412f892e122450d401d801e1b2c9e0401785665102007c01702b2063c193801702b204bc28d83fd001e0c0c17f801d038e1034201873f210e08f40548609128904be00b815907ca05fc492812f080624e4491929f260d05fe00b817e87cb0f94498840712c10f96206841912490e7e3e08080802f13e400b812a82671b1c44f40b189de1d22040c2b311390086172874e802f04cc00b84f72195005e010801702520e7c0ac402181620204010800f003a02ac4aa80e51c91020604087af11e502c60588081080210443d7879308a20f92208c017010204bc3d78994880304a40ac84e5002e1004459894a880304a40ac84e50162100422a861d116e1044298c7fb0f06525a22ac0170252) (ReplayFast.packedGroup 6 0x14f2476c09f2a7e507a46ec777077114f646e88ed077214f44a983b5080625a229ec3b901de14f44a083b508062562476c4d7043213c49c483b90462265a475d2950fc61dc2474c231077123761dc82f705fa51bc81687850fd2110c34888dc8eff082c13e453d8912237a1dcc3b90a7a04a4175877f0b9e246c46f849b0912245c975890c91bf0bdc17e833327211dfe29e812905ee0bf424084a90946245c486843f0fda1dfc3c593fb27220454474891b055e237a472d297022914f6094853d1236247c48384eb11c91dc627582f905f6186ca7b453d8252241c094891f0e3213ac3b88915081a14f23b8c2fd05f64a7c44291b925f50ee61fe8423077204a429ec2f905f6247c48389150e3213ac30d83f10ee21f821dcc423083a0ff4094853d05ee0bec48d8903122a178c1dc8e830fb914f617b82fb09b214f4481891505d604dc4028885055e179c1dc87dd0f164de2473d56d132d0ed617b82fb076a50aa25fc4bf0775239638b82fd05f61ed43c0939091c70bdc17d809f292e1e1c3ec83bb080625921f1c4d707c5237e1728804804f095c01348db8e7a049a46cc1bd053608fc0f590550076008a469c80f032d233e0de85f928465422466c2c329fd231e8c8946920751dc617d82fd0ee1230e15895509183125c95492b5108212d43f882a0917f018c41048bda6f62e243488c98917700e461e80e491630f2ca2748ab85c209fc970483585ae102c31488348eb34e4424b875889b7182483b406985be0b1426d8068914f113c2258f36914b3cdc79e844b1e7521c62a181930b2d0036006887080d3003403440eb801a03aa3e7c00d0f9d21b6006886c913f003444f481d801a2072402c00d100905fe006817e803b003400e48a1801a41d244dc00d1cb9003e006800e8ed300343b44755801a1d5239fc00d0e7d1cf6006873c8e1f003438746d1801a1b4236ec00d0db91b2e00686ca8c23003430845f9801a17e22f2c00d0bc9171600685c48b8700342e1459d801a16722cdc00d0b3511f6006847c8fe700343f9453d801a14f229cc00d0a71008e0068022913301448a348958bbe5062449d2f511f2402c1ad8e08911713b4252938891070b9c3464271a2ce09c2440c66b0ba219b243cc6a9252612445e94871817602e4011800f20c9214e2dd8125836a00d40d74091847e4b5202fc05f017a049404846bb8d76090413b482f8d1620bc82548098a9e153439847ad8016001c08147519ebe4642396c1ed23da0f820eec00103b917861a685e08b330d4c2cc40498092214a309c4f510e1146e161946084bb0ba43a84135854604d2047c3c9011d07e62a9851a82c717f49db415b86e6463a09dc2e104b904e62a68982826f0b1c0ad413585561cb2075c4f310da1d32034c0eb2195007e16f92ea802b4ed4280400d802a003400f813b00d1032e0b18ed703f23e1a034c069117a2024112899280d304e409a82c303d20264a3f94c6803f005400f94c7058e032c034950f1231007e0068015026e007c111861311751a3638f868c803f181c00f41f1813e507a09bc5df026e026409d941f123104de2ef8015027204d40f482c712320744461400d8f5a005400681371232543c4614137826e075c0f888090e4249ea006c71f03e200323d6c7ad0029003609a800c8f5b0bb409a8069001b0b1c3d6800c803f007c095486785d20ab2014c2d10051218e27586b490b706140c98f848a1b14340c281911ba11f1e16387ac83e30b6c463413b8e3e0054163905702760b9c0f886131226088c45d41f1802a0b1c09c81350c0e23c40f8461384620894458408385a2223200ac0150106218c11682271105125626c851483fb1a84398401b88724942006c00d003612540fe888b0155125609c8135092a23b40fe4495827204d416281e9010504ee38f88668197230c034c01f056601a43e380cb11a6237c46d943f092a210442191f50fe21f0c47195672882233c09d88c0819701a4159887927a60a4ca774069856601a406588df23221e0c3fd848312ea2204a7740cbaa1e40b47b98783119e1efc3b380cb118101a600f89852a1e234a00fc0690c26007a177c2b310b60bba00fc01f030e220616882cd134204ec47d487da5a2145243cc99b2a1e236a00fc01f00d2184e3099410803f01a44ba801f11be1f1c43ac42f0ca521be03a8dc490bf03cc79e485ba72a1efa42ac4ef27111f6e27792e28e2b01dc6f343e787ce0a4c838413b85c604dc09d810126951a4e26d8898802b020c00a80690255149637f923a81c71084336401f933612444ba4015803e00540418288803f14940418883001a007c00d80a901c60274724452585c6149229bc40b128d14960418137027221f40fe82290422220430c863511260ac445584cb89d6214200ad475284e020c006801500fe16f40fec693122608ac441408385ba020a0b1c1fd03f63af2041c08302c6132c29285370e3e1a74006801b015202743e38cd68997149429b80830e3e058c34e88d91b0d058e04184cb050a1c540b188548e2b020c26582850502058c38a871f0e4204d442d887510f2217c15d823705aa34640e581d30f665372265c083053e0bd20b1c137026a349c0c28d18810704e409d8083058a0ab2041c083027204ec17982ac8107132c0b180831142229c44087db114a01a444d886f0ff6)) (q (ReplayFast.packedGroup 6 0x116e1188223163d10ee2f580a1107e21043ec87f108760ef2204c12b0812320c22d80d727022c741608b7d23221e043c287ab0f4a087455382c3293e1f8c640868b049a08dc5e5821f04fe286a3f1d23b0d4e4e0458e82dd276653fc5e58a1b046e4a3a22dc40901ae1024642845b19061c5c1608b7d23221e1c3c587d91086412c64087e3058606f48728c61179608dca91813d03d607a42ef860901324ee462247e396fa2a9c3f18aa716fa20bc5e587e5044e286a417d1910ec20b5411b94452a451f9614e829b219223423f1d51921ca286c4038bca88b71024641845b1639137e4c387e324fd116e16e8b7d23221e2c421904b1902087455388cd043e286a204c4df08121f949c0845b0eb11f9620484df0fca20bc205950f16e120be27285030ff61e0c98091911f6a294a3f2c7e5081631a2313c633279d102626f84090c4d205e643948916fd1fb683c956e8813102412c946f18c91af624f882e893b51bc5904409816613dc75d93b321a21c84204849d0f8a0b749a385d90d7a0b0c3f0d41b2446046412246bd9536096612c82b6893b2c7c10e8aa90abe087c50e440989ee3aec35e90d10e1e16b420483fd0816104c61d859d0cd910269d98409159e5034570440985ba4ecc40080b30e1e16b430c84f71d761af4868849d0586102414281b52562495c09c80350e2619b42f4c38929d5127616086bd0d4e1c5ca7f84090c2219b43f084e3016e1ad424e82d30fda464411b87810bd2548a3f6c21f139d12765db8b3f083e206424e8baa8fc32dc45e187ed1421189e26f87e10c4e21fa22dc40b08b51dc6624930b176d189e3138753a8de323a313c8950816104c3b88b11092e0bdc16b82c10392139432295630a024a6427d87fb0c4e188c81a87290a8a19bc2f8881712ae1d4a46fc49f26091dc6272877115351f863f0887e91ab106c2098c4690ff21fc20d950f16fd21fe43f87e5970a203c3f2487f89ca140c3fd878310fe0c0446a487fa3222dfa3f0c7e105ba233443f84e5112a0ff4209841711be2c2c25f8afc91bf0b5c46f85b90cda19ac2ef861920ba4cf246fc21f13ed23568c88ace912b13941f7487f964a087c51047e190fe22543f0841b155122563b884e50f8a322a43fc89509ca23541fe84170ee228fc16b887e91ab139428187fb0f064bec8c88a52912b2c9410e8aae90ff13941608a830b720a843fc87fb206640d43a288950e551f9615b850309ca31a23f0caaf147e0c0455444df8fc2137c644841b18ce138c3f244df89ee4b8c63384df09c6102c161887f191a127c40c8b8290ff0b7427b92e3164648ec35393b329fe2f3c50f8b830fdb08dc8c89469251d1f863f08c9109ca1f9643f8b828fc3102c63347d584524fe23b8c49726091d8e83087fa89bf2c8c10e8aac897f1824869445b8836318a204c21d043e26c2202c49b0d12494c93b43698c2223621b2c62907fe4a0a058c6bd01610bf6163880485f7102430d950085f3161c22d42f7897e1f8417b88df0ee10bde3b187e109be1d8c3f082f706ca0bf417c82fb23b210146b78d5706d212cc00f84aa89bf0bdc26f85050ff61f9c3f244df89be01a417b84e3082624f23b1c7e10ec60bdc3f287ed0fce1e2c3fd81130a0a027c20d88e712a51dc6176876305ee268c3ea849f091a1dc23eac2f70faa0bdc28087fb0f060bf417d91d9052204523b8c77113391f8624b82f68ec70bdc17e82fb0e32139424b91d88d7f17fcab8445ba11e0ce403191a487f71b0c35c853885ef0d9417b83fb131511660e1800e87f71c6417e82fb11aa46443c087e10f690bde1b282f712da12241b282f712da23548c8895d0f02139c17e82f905f6209c3f7845b01da469422c80b50d4e4f141fd42f7a4760d9436988f50d7e25fc46a82b9046e1a3c3b182f6898b08dc9e944438c5a131217bc2f705fa110a442d29729911fae27a85c5024d1da62dc87110ed2434a3f2c2f705fa10fa3f0c4eb12b91f562718964802b0b3400a477192ee007c48d44bf86ca04aa202c2f705fa0bec6a391d8877313dc03443b58c6a554a1b2c12906ca0ed448683b91202121417b82fd087e1f943f6878b080a247c9c892fb1236221426c8136880b0bf417d871909d21ed21b2c129076a0ee44808365080e241a1b2c40509020ed41dc890105ee0bf41b24405825210141da83b912020bdc17e849906cb10fc3f587d506c9101609483b5097e247c1dc89010ee2240c42a8915080a241a3b8c129076a0ee42078900897f0ed41dc812912021dc4481840f02520ed43b88903076a1c6425f84eb120d1dc61da812909da1dc49c489148ee30ed409489070ee223ac3f0828f272512fe17b82fd05f6027c25f48f18d1e1112477c6970bf10ed647b88f109e20ed41dc9389124212641da83b9124201d417b82f911dd23c611883b9125e126447848f980ce428a471c331250a238a477ce0d1faa3d747f943b5876a23c2474c3150626001c8ff43b591ee0ee44748499076a50ac24483fd0f0624a48e287bf0986136498a89370ece23ba474c499093624ca471c63101610d9617b82f900ea0d9229ec2e910090ee629e842311d20ee41fe841d076a252229ec4f111f2125427888f90a7a145426b88e3129d23e61dc88f7890223c2329c68f0ca523c617b82fd11bb0ccc816453d8a7a120446f453d91ba) (q (ReplayFast.packedGroup 6 0x4b520aec5d702b9000e20d8002927324e45a88691182d24e6347868916a524de17585f70c0603aa49ac2450a524542499c4c3240124c618d83928bfb18342fe8538920b2414011491f818e247a497c59303d124b635393bc92571a2422049298836102c2098c3e924f0c6c91385510aae4f72492c0850089248e2c9868c92433b3c48fc0c11d25216697c859910b23eea48cc2d11231246e24b900292330b5c56d4917870e06c248ac40b0826310a489c5b90cc9236e17388da921f3ec479f81051bcd2436219847892170914a0d49098a3a1a8a483c0ff02361714482c5932345240e20b840b0826306a480c47f08f2129c46ad09b246e41ba0b8c32f02e21632350c019086a4942305c60b0d41233e3039054912f01748f0481997f24aa45a447c7837a07a23b8cb33106a31e20f9cad5106a2dda0cec593055904be3de80830a5a06743d382c50e3e0b7409781bd0f8e0ab42ae926a825f06740f987bd01061ebc0978413189a2d9449f8c48825f14b40ce808303e60b143b8940f0f5e04ba3dcc073109d1dc60ce81f309f21ef404186f30f5e1dc420987b909fe13946478bd1098a2e123b8c771189907ce041852d058a0b7417a87a70c0e1ebc9c0923b016616040f9862d224a4694368855d28151ef6041819d0a5a325c38787a7119e181c3d782c505ba02b417a87030cda0ff4097c7bd09ca04bc10f88b3161504be27c812f1032273a131c2632129067604184f90f5e067407394a48f7b3134510809f092e01cca5347b98ff21fec81987832322225c5c2473181121d4c2fc821085e30bc4919419d833a235463f46f3892e126c64046258bf219a2296c0830256136429686f30c0a108494f84f10a2a1cc43de866d0c4a16f425747318842136427885150c0a1cc4380866c8de71bcc041812b0a5a4a7c1d687b904520c1455747b9a53e0eb426c8bf314e62ff415e93a10f0e1e143ec87a52772177c0e987310cfe093c5a646f38a5a020c095929f0fb61ee229ec68f0de514b629e80830f5e14b2310c29327a514f629e8083025613643108c4718c6027ca1587870fb24ee42ef9081058e14b2310c2310a7b301c041812b17e6188429e8c0d05ce2ff4275861b09e22ff45a682b923221ad43c280b5018a1dec9f7453d813e136429e8137055e29cc5fe940126f1233e16386070f4e325c34b88ce91d7325c36e48e7816e1ad2461d04d0f8e1574163860520aa00ec0de82e7215a1a349c286750bf2058c29c4897970249a459f4851847e09f235bcc97016648ec35b873e81bb19dc06e8438902f182c2fd85388e974e7431a82e90b764ec43a586b70c211f566068c0917411ef6116822714e518964d8822913d114b6312852c8f731f543dc4545a0d2091224ec49d155d0bde2a282f68f7328fc1118a728d57524c83d81968c4b08a41158c068a5b14b453946218c42240c57646218446089460345f189aa19ec21c45e38582178caa293ac85ef0bdc2f84005800a1ee2265c50320f21cda24ecaab0d56299222dcc4d18921aac5db43ad813e0274547419d883650ca041c409075a020c24e8c890842116c59187db192204a46058229155a0acc30482d105ce319c5c184eb1186214404c861907c207b48ef819d20dd116e111845a893b08c422dc1291815020e1d688e71816312c20482310446322459187db010632421d6c4090996127422d8841102e08a41d68897155e0b4404087bd0f7e40cc81a933d233a2a6c2a284eb252a1d1495686210c4a17c433782f6903701d420380d0902f08a43ed852d84622aa2265c49d08b6210420484cb0a5a0b44114888d151d14b61148aae89971f6c47587c528722a3a24ec4091082116c24e852d102e0ad440d8619046208b44808609120a21842658b70920b06f45c28a212912491c883800d191d240615a89049037554c40d8231045a287240bc9010c322104204845b0a5a205c15a885d16e2132c5c2490598c6132c64549019082102422d849d0a5a205c118881b10ba2dfa40dc42121f1205e16882cd17a11d4e39190b28a5b1f6c40b82e90fb613bc360923925ba1adc39f82b5046208b45e68a1d029214b224ec45b1082102424e87db1202206c1688752920306f411687db10360b441668a2117a2491c141816710a6003240dc85d111a2d9224ec4091082127440d88178462205a40dc6c10462311c5e68767859a223224ec231188e020c645445b9082116c1118229147d116e3b388410812116c111849d12010bde40d82f6893b088c24e88550c12108442b866c920708c458f47b78da248ea3b3c8410ece102217bc2f70f6d1ee617b87b8800b0bdc00247678ece240ca378c4892070ad4a15878b1086088c93c8b208ecf1d9c1118b0a8ecf50ac3c187bf04461d9c480cb2510c22b3a3b3c6c10ece2b8247fc423107d116e22d884091d708a4554484191ce210245fc8bf0cd5171e16186090a3606f447586690cda07ac31981a70aa6171a47ed51b106523ee2a682c30a3606f488781d70bee06842bf93e70a721c8c04448f78952533247ac2c321c90506348814091d70b6c1618609037a136c46695430cd9239e094840891a30b9c093489588461d9225dc09f081e126425d487f89ae107441f4841aa1e2d3241fc4a904311fc60668e2c8fcb0e3c2c393ce8fc7144c70647ab8a263f52345c23f0e79) (ReplayFast.packedGroup 6 0x25c2216d48b0859267632e87f0885b504c02f842d058653524b9c2c30c7e0b7ca35442d80be504c161945b12e6476c4b1842d0cba1744301899b12be25ac4be94130586516c21684f505ba1374093933501fe0da401881df00fe0ab412584750706358c6bb8cf71a4e46dc6a4499b85be03aa4b9d41309f20b0ca2d8971124225f416184f505ba1374093933501fe11cc00081470339248616f862d124203aa4b8c2c30c7e10a427982df0e9a22d488a893c92d7056c2c1898892c70b0c31f82df05ea085c0d2895892bf417c2c0913492b307049ff4921900209c248fc2d90ea51fc6aa580cf018e36a21b4c91f0fe2248210bc63f268e085a0b9c17306d20ab24a8c68b05590e360de82c30719253634192c912090da6120817506d1251e0b986828e8314143fd878312a213943a09298927f097c4b94933a4ee271a493d3911461242e2a695368c7b453431e490189e650f2454c09325e121be90594712621172e29085ca90cb522ca2387ea908b3afc0628dde8eab046c12587548eb7039c8ba475598d611fa31ec93f0c791cce89e916881f713d407c859301f51a363c1939e8ceb14143fd87830d1a464433a468d92a207cca8787708ceb25ac9858b3b167a137c56245438a0a1fec3c18951108a150a07dd223049611d2048c0fb012115162c9817e8a872e3c4a8830115a911ce0d89417212d10b60d2895903d90f3e0268543101509c60a481b0849307a41e7800109a9017ea0982c3003e017c0de82db0a36546487284f50496092437f8271221e1a0c2a28311824e18cc917427182362402124c2c3037a439416d824b09ea5464124827102360c4448084bf0eaa0e3683b894703d509c627a82db0d0609c40934311823622a423b4249858606f416d824b09ea007c4cd811b120211dc36193ed20ce4da44b881eb0016054a02fd4130586516c02f84a706221ebc38287a710ca13e42168248865f0b0c4af431180be504c161838d00be129c2409413003e0b0c27c831111ea516c14289270a521474197929d0cd6258c212432f810a039ca42886f0eb50c4602f84a709f210ac20b824981ce3c8202fd4130586516c1888c9728260b0c142867500be092430387a709861304a8486970e0611d40e085390b06199202fd41305860c4433a87af09f224a4214805f0e061cd426184c1126611d4239921680bf504c16183110cea325c38f90e50e121a5c399811901fa0b74918805f28361a3423d8539065e164a399c31128260b0c33a87090d2e007c31f87af09f210a449490e5050a4b6464b941305860b743099231283614e42c6832b010a125c76646758d721cca188d41305860c44a2d44dd8032002c08c87ea86230c444ce9413097e16e416190e5003e13e44a684dd09ea0b7433a88d70cca242c32185d729c919d62fb86030eaa18444ba87090e4619d426a82ad037e0eaa485c8d70cca190c485851f12e12676a0983110586439427c899d0b5a168437e82c309ea0b744ba899f08f1267614282c3003e2534493c989084a182433286430a3e07040f781eb014e054a483d54303dd0c46a0982c328b6504c16182dd09f20c44214801f0c7e058c215828521ca249c08c80fd230e046c48386fd06e211ea483c4f5129a205c4838395065a164c156824b18d611e2493d41305ba13d427c8311085610a416190e5024e03e407f8905014e249c37e85b30b4e42a44ba8474924f13e4188842b0852504c142894d13060dcc8f18ee10bfa07b2188d41305860b7400f863f0622058c4ce90e5050a263c493894d102e241c1cc838f230e0cb43cf8920931f102c20d8c75178e50345ba490789ea0c34187897507f60f5c309890708f10c46494899d28260b0c87282dd0622249e27a86fd0b66169c4ba847508f211ce1bc811b2a950c46a0982c305ba13d44ce82850622461c09380ff08e6467c8f1870903da15544c7431192520e648f68311124e552a40bc7230bfa235a399c6c30df2205c3994473841211cc879499fa42e11d24cec41709f210ac48d499ba91615124ccc06100ae06d24cbd1e303d10c4601e8311131d265628e91cc915348dc4544993a84a11d24c8c655200a193c80646558c961954803498fa49607b24c6c8911065262e02b9184931319ac4408642930b271c95489ba8d2b427434a475b939628043ad89fe9307260c6d480c91c59260e06280c11b2d2606706818b1f05151616d82c3221e1a0c2a2906920ce45242b7454585b606f4a78910f002615124bfc3fb0e2125eea18879e92f307bc2ac81e892ef3e040c58e088497134412582ac92eb10cc1258973a83614e24b8c3fb18d6506a4b7c237049925b61b183571bd525ae5b78b7b09c622ca4b4c0f90489259e1c78037072d259627992e292c718240b186650b4214e24b0c66b0cd21684308495d89864eba4acc0312209255e2c3857b072d25561188223045a270a167c2cd059e2b7a3f6c7ed24ed254e053890492a346445cb494fa3222d1a305c2c7098610cc39a860b2101220e0de8882929b14a428e86c312971a8c3844949813e2fda4a3c03b22051cb605391070e5925160d481ec920b2414052802292834d1c8a6893f838207ba433c721037a219a49ec6c90e4224f4122941b10d924f628e85210a3e091486d490b927a242c89444178836105c874493d8a5214bc894493b8486)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea09805f000602240b181990466075e30488d709b6029416d81bd058602ec15688d929a90666a09800302c6022428d82db037a017c16184f503320e3430181df0c2217e40eb81750515077e3a9828a83330b6c88783110d05058e04494130006146c16d81bd00be0b0c9c2816309b61c7407d81f3102e171c39e84f507860f44a724163a8260b0c001940f037a0b6c27c824b01124e1427a816301720e3430385f70c220eac391940682c70b0c28d910f0d06067c0cc899d27490226a09805f000607940b1823305860b6c28d81db0492077c044836f03ad02260de8175102e02221b7c3fd0586092486a811b0f5e146c16d883b20ce0f3c41c827d047e1cf4053907726d211ec24094850a0a1fec3c18927123a1fb44ea41dfa826017c00181e502c608cc12482c305b6076c3d781bd2a9a077c0538d6312a10926145851a8467146c16d910f0d06161491794ce82c70794a0980030a3606f402f82c320d6503c38e81f3058606f416d824b0f5e13d408d873d2a4a1a74119923b08fe11e446a832b06ea12041b78539131e058c30c9013202a402c3728740846711f40eb948f0b1107ce16181bd0e3a41ac16d910f0d0625342c281992a4a256429c41e5a826000c16182db03ca076c0f9892909f210a421641db837a50c40ed41f389f210a43f841e589f210a4a0980030a360b0c0f280b903e64d040d287c683e7000ca0984f908520794494842c83cb0b0ca0782db0a36443c3418585033e066445a89590c7613cc88a847483b706f44bd8996808b18b44cd4003808a017ca098003230e0b0ca4594d4808705ec94e857f0cc9000e02280030f5e017ca0982dd03b6182426e81e501fa07cc20f80e50cd219b441d858f046625dc205849713020dd41c083e12a82010a119cf210816285c2028a1883e7504c16e800309f2017c02284dd03ca046c43781f309f212cc24b898083e7504c16e800309f2017c02284dd03ca03f44fe80e509663ca2021c0cf1bb237f47088dcf008637ca0edd41305ba000c02287af00be13740f280fd03be0394a40849703b6141411287fb138a40d449941e589ea049c4c180ff12a5077e205841b18e651bc63a41db945651bc51640458006079402280fb8c1250ea022c0030f5e504c16182dd281e13d426e81e5008a03f44c7811b00be0bb407d824b03b607cc6b181df055a1d54635933683e70f041e9824883bf358ca9c83c92369076e46b8545055a018c3aa40fb8f5e11d44c7863f0d3e07cc1538593008e015c0318061092e150c0ed81df03ba54e448b80fa83b70aac0c181c904660dec0ed83c307a206c426a85ab12e90dee28287fd0eba0cec07d837b284a11fc35386f10dda14fc30580c91d42202c734460b9bfa384c9968dd8846740448078f811fda192c119404589ea049c07f8905014e051c03d830f01ce011223ac74d127a1d3a0f2d4130586503c001805f09f213d416e82f508ea079430488d70cca19a42d885a5034e25d482181ec83cb13e402f842b082e079223ac2c305ba1374a0784750c7e257c4be8609048a235c883941b055a190c0df85830b8a4c4223ac2c305ba137427a940f0e9a1b24367880118d624f42fe941b220e266ca7585b104e107ee03d830f072507ce186860d029216dc2b041e589f212cc48d415398ba524c65240fb9c1a032474d400383ca03eca09805f02a6000c08d82c305ba0bd4a6a84dd01fa440c0f9866523de44120f9c60325220f3c0f482a70b26018413e41e581f6000ca0982c305ba0bd40a981e503560694335884700ae01ec26e9103125d079600194130586503c0a992cd00be07942de95170cd652642ef83fd0cea127c0fd84e50ee207cc28182bb269d07ee65281f118b9079627c8903084a07ea07dd4130586017ca4594d528260b7427a812701fe522c00182c302a64b3402f860b0b7a545c335949903ca0dcc1c4807b01f6125c6b841e587fa16f40f243f387e61e1a0f2c2dd09ea049ca4582c3130607940ef81b1049642240c08475090219d2305d41309f20b0c16e82f502a6240c212866b035607ea1e7c6cd0daa24fa001d41305860b7417a8153259a017c27c8429125240440fd83cf01fa046c8c3910300050f3e27a812706d23b3c07f9459006206ac0cf81a500fe402c7c08f6706760f3a0fdc7f12a7203f488140038306503c0d5819f034a000c027d0111ea23a4c8058f811ece48142b281fb2665000e20d84130006316c0278bba885b54e48958f2082a7017ca0982c3085a03f430591031242054c2bc91cb1445054ea09805f085a03f430589210c7e13e4161811b2206461c31e89310cba07bc88281c102a61474321494189c64a32498c63f0cda262430185831261248616190d529a918f621292372622160431e8989126e19b2305d413085a0b7407e811905860bd4881860b00ae0694497460b885a03f4a09910309f20b0c16e940f0236477417a84f50232017c490923b12fa4cd4a0d86430af2160c988847f08f6258c305848107fa19d2490c2c3281e16044af89410d92248431689718b6214e24b1c393244e06c2194c577065110b6a0982c3085a452c2bc896321aa503c32181c1120d258e21685792296017ca0982c309f2258c32f89710c8607040f581ef2a82504c16181eb03521fc24b8c2c305be527c31680eb0b620a2a4b1c97312c6) (ReplayFast.packedGroup 6 0x1fec3c1919116d10e7e0cb80a10106120c3fd87831ee646445b641178142065c08b8657189a13941cf82a08caf120c43d87fa8cab13941d0460b8c161e02325c09d14c5045e32584830ff61e0c3fc9033022e065c0a8919116de49bc59d88f5042d045e0cb81170c950a3e0e18022822f195424187fb0f060afc26084830ff240cc949828f28da1fec3c1848d09c2464408b9305159602642a18a4e8cab120c3fc87fb20661e0c81a82bf23222dbc5b6946d05822d248c8811716da2b2c04c933d0bbe41dc10b464b832e0284626863d8142065c272863d23222d9231ec7830ff60a8210bd2fb042d13068c88b6e8827110c3d087a7192e23ac26084128c171fbc8204157816648ec2c084f7058a1c7c16e93b311d61adc8a681c1283655c40ab9222875f1e041d787848bb70b0ca4f43af8fd20eba27fc5e50e15110607988c688271a5c3a486310a710ede31a874b0d4a50820cbd413032e02842ed860b08820b14057841309f20edc05984290cba32543874441810613842468413088213fa30ec22b14f1182e2ed860b091a028427c80af095a0dea305c0a109f20eb40578497095a3a6a22cc22b14f910ee141816710a60034923845925ad065e0cb80a10bb610ec3c187fb056e120c63445db825e123420984e11171158ea6b93588a6312b40fc4469837a0b0c46b838d0276516a0cbc531032d0e0660486a91749054e388827704ea16ec2d0940881430284a094151a3222d22050c151003e054c0018381014211a462d8a990f8a317c1629519044e283a234c381014224a4234415181420e042b1800302a240bc3fd822b0f06085a2b1c003187e138c62b88df1525148e2918b628703158c0a98965122a054c001860b0c1a158c16d80a10c3a176c20580ad0702280c5b1880717691876205800301422a345b18bb5267608dc0e995228c17158c0a98965122a000c27285630142102c54688df1881176e38c8a97177e2db415e882e8ac7054c0508965000611a454c9303188511a600184e50a061fec3c18311a602085a15fd19116d502860508311057e24a2188c4f9062210a400185da8623028415fc96502a50286ab580a08267040409940a18826000c05783110142000c2348a7d013e125c15f44418ff61e0ca49844086cb057430583aa8143039c0508e488623000c1b28563013e0adc3fd878306210d9627285030ff61e0c9d083648c1b0a04872829b28990d9600183648ac72a942b18c7c82d718cc0b545a38c66168a305c1c5042117de0b3919b248d05ce0008172888346449d08a5a887746449d08a5c87e706f43e3897900021cc215fc887022612dc25a87870f0a1f643f483bd057e1102188d39f27422b0a15fc5df0621076615f85eb0e2e4e8405187810f0e51e43d9879b03b10e061628003149e0b7424b94ff135e0ae43dc4205a5f60af410241f981ce3ca20a9c153000607e451d930316110c4633f9570842f4644527415192522a3462081512add07e60018153282607e410b801f043a2a6210bc1530006085c271821d152a4e6c52742178006087454641f98006054c24b82d709ca4a643149305151906368c88aca82a7104c10b818d02a607e4050838104562cba0fcc153031a000c10b8a43287229120a9c18d042e504c0fc8153043a007c0018abd28722b0a0fcc003060208743558aba831b000c10b94130622063400f83f3166e07e421d8a46831b085c0018311031a0ffc24f8b3324aa2c5a1ffc1510a09063651e8a4509c6208c0c687fa87e7085c188800309ca4c043558a4486230c4410b81532826007c1ff8481000613e4057809f1d2610942dc821d154a54bc27180b707e50c4610b8197106a000c18843ff82a6000c27c80af013e3a6c74984a708490d960c688d314b506363c1949282a7000c10b9413015e13d41b2837b02a602dc0c6437b813e3a6a1b2c4810a621412188c7fb0f060874a498aa282a706340a984e31046432c3fc861906c9054e0c684e310460c443fd8783093e054a1b2c82707fd07e659b8737148d063624f837a83170d941d5418581ce3bdc0c2818d03163bac79581f91b89085e209821709f2000c21285db815e0eda2d1c5a30cd5085e209821687a326242c2866a842f085c253800307a113ce04f8e4887a302bc04f84971d35085e001821707a211a627288b287a30f4459a8b1b148e127c4a143d1843a2b042918a5c876f027c74943658bb60ab210bd4130006125c16f84dd015e13cc3a686c92196160486a82c50e3e085c31680450b8631ac35f82ad0fe64f248d284691d3640641db8fd4842f13cc16f874d2196160400f8217229a4884ab8431185ae0d92029c05307a108ce119831083cb079496c43ff87fe25022e3c6570ca916ae15c896e8b13000c3de4577893623c22a2c7271081098624482608a870b1c467412f800604ba2a0c36d1eb914ce02b879e899706f4923447d8ab620da23ac5410a6510b62e8889e87a315dc8d743cf85ce22721e0d3a114e10e0626587370bd612dc927437b9542158c63c436f844608a451d431186222bc41158a388623089410e8a7684cb18745ff424984522a92119c231044608a452141f3835e47c40da4173837a05ca0f2d20b22fa099423d41dfa59e02220cec9090e15066601b831a82c713d47704089a916526c432405f98d60672013c575004d)) (q (ReplayFast.packedGroup 6 0x2e5c5aa956d28de2e62098c2d702ee0b5c3228117091a55b42458131172905de2458b50815b010c056815594ba4c0c5bd40ad89ca20d4056414fa60a296a056ca5111be2dda021c043015a1ebc08b40ad815a162208fc11f060205363ac8b98823f1f0c5c840cb865e55da056cf730ea9018620d879a808755ac305804305ba02b40304043aad6182c021828500c1010e02180610196060c31f956b0c161b8c27c945b0536047c0db817d029e053438881790d4e44440bd944d091a10220a7c05b09f2105c215814f213601fc01b8910823f447c08f814d02a9047e31f811f033605da0bec04300c2032c0c1863f0dc606cc0bb814d0e221a9c0bc849702f7406c80190172ac619345c9417986fe0dcc24b8fd5202e3db40a28ff282ef13e420b842b1f024044100898b1d9d055638993311e0d053627c8481094e10240a688030f7905363fa8a5c823f13e42158893029d032e02184f90b7e105cabc4089817e479c9974061843e0222021d56b0c16018447a82dd119a045c3048043097e162416182f5010a18a40a7848d00ee2604383948280c355ac30580612ada045a050c1af024a49ca04bc4a712fd022610e89a880c355ac30582dd09f2018420484e1091a022428087fb206a032c3aa8007022e13e404b94ff0b760abc0928471014201ec394867f09561c4a050c5bb02ca447c1be814f083e0e4a04bc62903be1ac40be408980c2045cab5860b0196022405085bb1332025c03f841f21a6262433592730b0a06ba065c2850143087c3144089822e0184ab5860b011216ec04b80a100b601fc20f83d0814306bc06589eb02a9025e2dd8165036a447c939847106fa434c0a74089829a18a4044808500fa16e402d80be811318a40a68061022e55ac30582dd0a1a0224266811f012e028435d817b030a107c14d898902ee05e20c2c471022e05ec20f8393061a1a8c385826f0d9617942ec866282f71c540a7cb59106a2d82050c6b102f5025e2d685a1263e05eca8d86bb0a721674a0e865f21ca0a749094089824e1ac4a044061aad6182c16e84f5014213740c2848100c2002407e827b024e522c14282f3011218a4065897d048a025c0ce80850b72107c4b58966812f0004912814e80c30614240956b0c16025c08d8061050a0794a69814d0c52510c2dc86fd0b42448c23d409789ea55ac30582dd024e025c14282090112053431480cb033b510c2dc92170cbe1f4c2284185aad6182c16e819d01fa09ec1428089030a18a213dc0fd2916001cab5860b04f616ec357807b006a07cc95886b18a52147435194ac8d5f059401d898284f755ac30582dd011218a40efc1df23ce02142dc80be83bf1434922932e833b55ac30581df023601841408285259e534c13d4061814255ac30582dd00c253fc2dd899905365134358876900fd0186a69814d0c52143496794712aca01840be86bb0339077e27a956b0c160b74093948b012e0a1410481df04f70534314827b1b99025e050956b0c160b743f583a909ea049c07f948b0d5e53fc14e80970d6220cc3b4c4a70ed11ac62dd8165036a4bb4a5690968d5f13d409380ff2916077c0a6807d0a1a18a64e6883513ad182e5a5883516a914de305811487ef0fdc3ef853687ef102c05b83f68c47107c9f9445d881602dc22e42658c52099230fc3810fa9122e245877082630b5c85e92990d5e1ac4311813089f7187c60242f78d5a2f82098c4e50a021fec3c193052926139428087fb206a4a6438c82c109f61ca409882f69007139498247f589c2123498247ef832e2db212cc25916ed1f0e7b98b7e8f7b296c32a8a5c8f731b8c24e86ad14d51e8662686ad17811e6e2058b748ee31aa485e476f8062446a3aacb99106a2de23a6c23705a61dba39bc7490e6d1d2e14d91aa8e931d244b683208e930d441ae835f1bdd1d067009463069637d239bd5591bfd1c769f8954e8de722f47db448f891e309464046d58b0214e2367c4890de51afe28e906727d91aae9848299283a0f843f9874c8a7b126c29e46a5a9725482291c5230a71123e247849118551a761d480228ceb1a5c860465789124a822fbc2e10bed18f61ce852a8bcf551c94b823a8a8710bc24386528a6310bc495452b89ce4b9a291c2e102ce0a0c2f29554898316b4209c6030cd90eb627386b4873f1b449c5432388464dda188c311066102c631880b085e306f4161871f0c0e150c3d39461071a445409d82f08443179c05193a124b60882190cfc71ffe0d6470043118fea085a15fd4bd0bda228a10bc5832136084a0c6c4e70105055e2d68538802b0afc0cb80a102ae00542964157873e045c0cb80a1031a039c18884830ff61e0c10b841302ad0c4609783ad015e392200ac48d09c21d4459d8b490566005217dc22f13c90afe08b93b3031b028427c84970a61001619083230009045e08b81970142313424187fb0f0613020a8c48d05aa1acc85e4117857e063408b819709061fe43fd880320661e0c3e181512a560b445b4929516c50afe0c68117032e02846238bf305f630ea0c6c0a1032e045c0c682bf09061fe43fd90330f0649bc8c88b3a857f311c5db82d5092e4a6430d8c3a831b18f408b84e5032e195c15f828109061fe43fd90330f0614ac0c6851b08360c4215fc1970cae120c3fc90330ff61e0c15f86a90836416c29146578906) (ReplayFast.packedGroup 6 0x554c2658167037a022c448911522064d040bf814707bf456c2a681b0874306f425e9054864311dc8cb847885e715348ad42b7862a48ac01b8d9284cb1c8c392853882c3058491d426389b2207211fc2e92471076e14c91ea82f31824883415585d22404369877e822f045c30e8c1082a31cdc1d0815106420d547e9415186c253ca0a7c0030d3e1bca0a6c845018e033c6ce412f8d121a3c4ea4117846208a455c40f1800650d206bc4870a6102960018c708137000c06b401584ca0ada002d51f105620b481987a325761d0a001c0050caa000a002c00309ca0014a098117002a026c24b814e8007001400a800302a90016a0980f1029a0054a098117000a071409787ef02a218240528b44829b504c08b8005038a00540018b9901e304bc24680f0822f045c32a814c822f125c0a684e5002a000c28087f90ff640cc3c187e7022e08fc0bc814d09ca14043fd87830ff240cc00a930505e6076c528423f97222de40edc3df0229053600a80031726106c0a68003002a2e4c20d8117092e14141ff87fb14ba1f9c0bcc179025d005624b801481e3001409782c30ec64e0a052c8d7014900561318014814b0b840de82c320ee0ab405380a5047e1cf44a38022802b005400181db09c6230463e401584c600540018751025e46443c187fb0a0a504cab680f082eb0b9c007817520b21a2c13e43b9846228ba15fc1bd05c21d4c2fc8173837a0b843a9906f02ea05cc30881ea856f2bc430d8aea84c713940edc80f0a0100160ed826300090a86853866684c7139440782a083b7001446094130006045c0028751025e076cab68ac3260631f20edc00500061d4409780f1119101a65d1942b177501861148a56803f08ac5254003a8260adc0348003003e1adc131401f857e007c03482b700c213dc0de800305860b7c390808309c20ee42af8ebb0166146c91186fd0416076c28194850ff641844ea43b9856e007c03480030106138415f80610586140c3fd87fd0ef641845c88b9507724fec5a243b9965a08bc4ea42638586219c0de86390e4248ec131851a80d30ee400f82bf00c21d6403442f396ea4c0c52b406994b64c0c5bc401f89ee007c0348014803f0bcc00f875101050bce1798751025d0bce15f88c107ca0bcc55f43e5893e247420d83e4856f0adc1dcc3b900290f9664f83e518e90ade00288c1000a0afc25f812f0106007c8c887830ff60adc228841b2ade31e215fc09b057e4e0400f8083097f1d4400242bf81364e04002923b0d4e1d4409791910f061e2c3fd8843097e0adc15f8c78897f001435e939b09c62a8c10e8b1889270a0c27f448b813e29ba241ca2924451176214842b0bfa4eaa228cabb043a2cba0abc1eb03da15840df803d079a02aa09cd3812766200438785ad09ee4344059862d247616041428139256206d409281570bd21c44389855d0db9105e2d880ac82af19a4336862d02ad0e061c08c190d5a2ea2205c2f924751026260870e87ef099427d43ef92322bdc1698ba88113060c04443d18e76187a1e0c2e125bd0e9615395088703111c1c0413182624b3a1d1c6010c450e86240874886fb196c47d42f1892e540a0e2d56d05e1037e0028ad08087037c021404f838a013a180c2e10e610bce9818c7885af0b5c0ea888885af17bc7b542bfa5522dda147c3c117e109ee2c3917284df3d3c800844d1fd5096601e941c8403027c32541df8d5227820e2c85b119507061e183c90cc506dea5e82bf0bda17842ea41b3a14245ca0cec3491fdd066e11489b4826b084c10785790269065e20f85a30b3a188c3124185851e53c20bec1c5042905ee7a584571fc101ae0b4807900d505de35487b88263082c9fe93e6823f0e5c4b394d281e3106c55e930318ed032e290851d0dc102b6300866c813755b400a4005800a026c0cb8aca813700140568ad30836026c56c84e501962b5c8468a371ee604ba065c0ad000a2b4c04d8ad909ca106c3d79301146d026e00280ad15a6504c27b806915ae032c04d87c5146d032e00280ad15a6504c27b806915ae106c3f68ad4815b02b427b800528262b3400a84e3081601a41f78ad6815b00140568ad9022e1394ab683a115ad02b6002956b158d010e33d8244800b02b40219413000a026c00a87af019608945c840cba8de096204dc2c309ee4b048688ebb09ee0bac39093c703821f82002c043015a04bc00a94130f5e120c161848d000613dc865949f0c3248ec35382f90196047c00a8609091a13e43fc87fb0ffa1d7437886ed0b1e14fc336841f09623fcc0028b79063e2d7a002c48d043e1384340813107ee117418f83a3074a03c434688c501360012098c9cd16b23aac0d29572823f09645ca40cb8586527c865855f097e4b0437f86fd010a4a74065948500ea272a056c043002a13dc056941300d2047c52c946f14b5047e9818b7728de2de2056d56b0086047c27b84f9002a04c422384e1091a05dc9608ebb01661a9c30c80ac82ef4c14525413182620ee40778b4c8263102400f8a4b169e1f145a9411f808613dc175872109f203bc38780b32766147428f8619225204ac35380ad89f20054034840909c2123424187f9260a294452480f308b9010eab58043015a04bc001813102ee2e5c5c9841b022e55bc3fd87e7023e05e6a6f904c82ef0b5c249848b171d04c609781170262))) (q (q (ReplayFast.packedGroup 6 0xd146fc419d86c20d7c0ce45998e82518c1b1834d1fc509161bb91a6802b091400a8c148617229c7ce425b84b621642cc830a8c7f3d347a4833d1e8918be6d98db706a636ea0efc6ad03bd0fde38681590e25096e42c825b06aa0cf46fc425b9bde0d247df4245802a0fdc57b413382662fd4094825a8267096c31784ed0c96316438f84d90c7e315c1148223045a2a4c5878a0904c61bbc44181330a4e1a84122463f8c7e18bc86a8bbb098a0c12325d50f060918be317863f98b621841824639891221d2317c62f18ae311c159825b0d820cdc5dd462f988e18a62a183048c4b2c041118be88c4748348d28497a17e019c8c693c2826b068c09a43d187a20e0460642b18952107424a421582360852083caa90c46041c24b8a77060a0ac4073848904823bfc03982831369125e0948496820f125c083812914ed041e08387830f7e005c534410794d20b341598aa9060a1894079903b02221ec4064877d020d189635386b324762af2311c305092e12a454391910f0a1deca24461faa3a52d2308d48901bd182e13284d48bdf3df479a84571f11171e4f8950f139105fe0d3817f014a49540c9445d843e117226fc1e109be0bca272c2c32859123e2a885570cd90e162e389910ca219648104367853651ca11ec3850479012e0cf804a860b1394305806186ce2e441828b690f5e0182182c4e506ce2e4404f830517260bac17e806086cf13941b38b9302521ddc5a743678bde4ecc5a1848f16fe03cc24483668c1704a45a745efa8de2e3a247c4e502522d3c816878b10864df45c780ef0eee2e4a001c003091d17b600188bc8bd3000c57745e1800650a22ecc0030f5117560018a408b9b000c59545958006314a2c4c00318a115860018ae28abf000c5a0455d80062ee2298c0031759148e0018bd48a1b000c5eb450580062f62281c003190514060018be689ff000c52a44fb80062d9a27cc00316f913960018b8689c7000c5c444e180062e2a266c0031719132e0018a66897f000c55a44bd80062a7224fc0031521125e0018ab0891b000c55944878006274223ec0031381117600189b288a3000c4ed44298006289a20dc003140d0ffe00189f887cb000c51243df800631ba1dac00317890e860018a128713000c586437f80062c4a179c0031651096e0018c4e83c7000c5b941e1800631b20d6c0031859069e0018c548327000c64e41918006326a0bfc003156d057e0018c2e82ab000c60e4147800630aa092c00316b501c60018afe80a7000c542403b877e11f2015c06700b20e4a00ec193032232da006c1c90306059c2659553007605fc1d08071067604940158053003a00340f681b1132a456c2aa838906fe0dcc290845d028e456c29d8995213e174414d81f504a20554041815f034e06b487f88e10f1a12443d593591dcd06b62448f82834f069c4708eec834f12447f9415f9de63c5c87f878d02be113476f415f9fa64d647b4400d80e2014c265955302ce00ec0bf8125074200340a481470e9606b439e41478172003a00ed55302ce00ec0bf80710742003414d82e112160bcc0f681a7222e09d400e8101207d014e265955302ba00ec0bf83a1053e059c038812500561cf421480d90b2900ae0b39553007605fc03881250742003426580b90e7a003c3a5802b03c205241ef402baaa600ec0bf83a102ce01c409284cb0172003c3a5858105364e3c19d8183039207d412881ab034a07b42e8915b213e14ec2ab815505f2039c0a38f1d02be438c870878d0f221f2c0298f17005643fc73240539e8a3ddc0298fbe82bf033472b4147828e078c7b0825b076a057c3ca87c9216e396a1dac0cd1ca5096e7b185691ead078e87190e10f221e3c3e5881104b615ac2b48f79216e397a0a3cf672226438c870878d0c82057c7774125828e01ec0f0400d8996059c14185bf024a0032038c03b2aa605fc26583b500e215e4485800d0b8101c601d817f2aa60e841da84cb02ce0f940f1939700e10f9601d81ed029205fcaa983a1076a06f426582e107ca50c403f43e582ce06d414180b90e7a003c3a583df81ce06b21dac4cb2aa600ec0bf83a1055e0a6c0a381ed02ce456c2a681b100da265484f811b02aa020c120c489109d07861ef81ec835b16048ba80910e7e1b5a0bfc03b037a554c265816705c24e1431780ab0bf21d4c161817f03c6196c05c81b1272e07840ae81ac83c306c49cb824100f6008c007843701c3039c07041ad84ca48dc03f8033023604ac091874b11421b342878877010505fe26580b9007607b40a39553015617e4120816702fe069c007911682ff00ec0f6814705c206f4aa980ab0bf21d4c161938504ca132c336815d0e7a10dc2ca812a8157180c342403b899600ec16181e102ce081c0d881ad015605fc141858f055e02641da8231080a543c5c743b582221e143ae8231193e14f45c8417f8506440c01c893901d31a7c79840ab807607840b384cb040e06c42d895530c5e0b849c283b50076078416182af0996022c04c8619016a059c2919103268200f401c81b10cbe16f491b80ab02fe0f94074888f29122d1a1f2c88f17dd05fe4478bec81d32fdc4318c00815702ac0bf80e920c604420bfcb6116de103c2e640e9911e30dc8258c38815704443c180e88077132c04581bd02fe0afc0f5803b01550afe30182be82ff) (ReplayFast.packedGroup 6 0x9de12b8200842b02bc07385e10d7a38f200dd0a50022004c00d417d81ce3c1a0bac5c30cc905be2a3830282db16ec4d3415382da13640a985ff0be617943038605007e13c417180e7015e05bc2dc86610b4216ec85d85150b861a2c38087070cfa555435d873528120a741e7416f82a605b4094860702de0a0c4d3816f050605b40a986050c0e02bc07385ff0be6179401f866b027e22c434581750a261c220bac1530bfe17cc2f2803f0e3e1a5c39785c30602070c0ba416f82da054c30286070bfe17cc2f287110e1612a434b85c302fa05bc050417d810a02bc0738e351b6201d42f0416d82a6181c302816882a745fc095803f0cca13648e090810e061c0437a829b05320a7413b821502a505a607380af0376392201fc7270c8a00fc2ec819281131c749e7403f82da13648e2803f0cb61c048e0403f895205b4334929f01121a4c073803f234205a42f080af010a36340678e3a82d300fc25480890d264704a27816d0a0d00fe04484a90d264704a2785f30bfe039c01f816d0cd24a7c2498573062205a412d886902fa14b405780f305de256c37f86ad08ae080473f42ef85de3c5c19e8f0e85df0d1c177417d8c7e15ba0b4c4a9011247040b686690ae60c442ff85f90c6617cc24984d90e6a0a7414c8693289e039c01f929f0e3e0b4436e8169041e1a14103859482d347740b4861527aa040c278817d114219f230acedb018e3a8a2b9c089238217fc2f9849309b21cd414c829b09521a4ca2780e7007e05b4334929f0ae6192c12d86dd0d0a161430a86750c851a1612d81830362028493986ff0f5a1a140678eda8dbb0b44079852c8d0b36d46d58daf0fa2370a325c83121e206c400392728ae702248e085ff0be6124c2b945958a5a178443480f31c5d15ce254898b02da19a426c80890e6a0a6443484f1024d15be7a68f4306823d1a177c3531e1102260b6866909521a5c34c91a10e0a0bbc94f88810cda15bc302944f0142022428389bf043a26b2283c08504b505b6393864502da064c289865d0e4e19140b6819308424a7c211812d0bc2136484082990b2a1a64189865f0a0e468491b918d09da019c093450781ce1aba0b6c5950d2e1a64177865d0cbe1c7c8bf85d909b2108494f8423210204b4189829b053217843258507134e0a0c38892570d8e17940b685d7036e01fc00592c50ae5141e25285068c97468491b948a8bc3027499145078a0e1bdc382827504ee15bc2eb88148bb345fc09545958cba14c6ab891c102550bbe34c88ee85a30b445cd81290a610b4629882ef15ba0b443ed859485df17641778bb08bb314c40948b9b0a6208a4530929f0b2b08c45d7450d97d651bc5f644df823622d20bec3ab0bae05f2025c04b02361fc2168c2cd05a22eca025c19f010a426485c89670095136e03e808500ba0e3a25dcf9f1f2a0cf47d444b9897251bc0c944b98c8a026a241c06323750ec627388e686fb0c143478691193d00760de82db058604f40f587c709ca0df488a889129e2081c00e82ad126a0ec21efc4c10bf2258214bc58909be06420f7c095055906ee04f809d093d064e095809b0976143416e84e103261c849c084f7016648ec1ef85cd0c3207bc0dc81bb097e0b0c101c483055907be28685cd05a602dc11b82b92a4604f40f781110f021e1c3ce88270f661db410e82030972206c25f85e1103e06b407d859483df026404f809d0b2a50dc25f41938136138411b82b903261a1416a85d90b9a07bc14b87610222525c04c809d0b2a136c25f41ef813606e41ef864b013a07bc16184be8c9706e427082b90222187c3c3813d0fb2192c0e584be8c970b0c27281eb0b2a177c9dc45d983260b5434282370572026c32584bf05861b740dc81ef0222187c3c0813d104e13942ca898707bd07be25f8099013e07bc2ec85948dbb0ae411b868503260b5432584bf052e1d343b0813d0222525c04c94370b29192e04e81bb282912ee04d864b0dba1e9c33f81c52ada421427d80df013e12ec08981e3024a1e043c38785080602dc413876d0fd203444c392ef043e01b426684f9090e110c4cd86ed900216f413846dd8136192c16280e70f4e19fcab681c50c0e157c2b0919105721e143d2824f027a07b444883b5221a02dc756464b813655b4325855d0abe132c100919105721e1c3c287d90f4a0ed49dc85df2ae219fc979464b813655b432584ff093e464404f87870f0a1f643d285ab0cfe55c42ef93b90979194611384868c97026cab6809d0b3302bc95f449d85c209fc24e829b05e9127608d827f271d085e10b9194833b1664325819d0ca237da17bc6a905ed05de0bb849c825f04bc36e8a308dc34284851463f8c7e0d4c1a38f408dbb1c9c097869113a51b4e24494d68d9739b472581051b1d1af671781051b191ade2e893250c85122e04e848a8d5f1abc7848f1706ae3c52357c6af1e460cfc78746af86961aba358c10506c63b7a357c3411e1916962d289708d5b1ab43579009067a3f5a357c34706823f3a356cfeb1f820d4c7fa468d820225a214ac5bb0109057e0af805305aa0a52345d2c31249117610e845c852b1ecc16182948d0b1c6438b81928d034e443c58843058251bc9d68bf68cd313b425284948ccf3ce46ef81051f41196650889e7085e237232ac4a9072d194632583471c15192e2cc819d06ba)) (q (ReplayFast.packedGroup 6 0xcac27a84d70946184c069839911b60c341e3846d0c1506b60c280c300a600e427a841f06ea0dac4ae847901da19140d68129032612e4a9d83e4835b13d49c4812a830b00e44b284f526d64e2432282e481f346eca54908e81e313dc17c825c80730a4c01c80f10186014c20f80f90fb604a414694ed02ef1b6c0d683d1045a08a40bb89b681f30a4c01c828b27020552078c8c3037a0a2c04194530db603e40c280f109723cf40798522830b06f407c80a71186030c02984f111b6065c34f867c81f30b9c08d806480730a4c06180530412107c32280f9061e00e41c884a303261c9c14582d081f3191417382f1023603fc07c818485e3014c27a88db086a11dc25182e583261c9c145814e85a31a7c2f68f04841313d41738031041214cc0934293818650ec029426184ca411a0ced3d50f5a02a2061c19d018604a4144425b9be2033c7e6419d8c8a064c393833b0339094e926919083e71dac40d419d85e212cc34f80e70bda3c92061c253018602ec19d819d214e426c0f98084833b067412980c301760cec03f80370975096673880cd1f4d094e0ce80c304a6379c7d483491f3d094e05d833b246e429c3354247819e032473541ad9f4e033c6f2419d8c8a10840c98727029d030e061833b0c8a0674094956d2702064c041831101e21b6c0d681d5a8de07820d6c33b09620c7c0018ff0833b0a24061833b05ce04ac2788421024e21a40a640c385ce533c076819d084206b407f833b029a20cc06141b7818e0334710419d8c8a06720d6c2e7299e03b43228289025206760c9807524bd01de03b805282eb0e5c0ce805282bf019c8dd415581e23ee20a3c4d50126049a096c39304b6014a092c1b700a50186184805380a601840928bef028e2f9409680ef0a19051e0308053028e04b4286414780c2014c5f184e7025a2fb41608501024a2fbc36082d101e648ec3538536825b01840298501168e04b40ba8146825b0184029812517de13142a182d121aa2f92002c4910d5213a4002412580a601840aa805300c204945f2812d028e150c5a3415597da014c030812517ca09845a3412580c2014c2808447024a051c24d8155168e253c07382b9098a1a3c32987810f0a213ca3e84b50862094c81987a50fd21d74289806f00e603d414987450e86093ca64853d1e421dd42b6854b0c9a204a0aac49b03f10496092812d80a601840ba8500824b014c0308bed2a1e2d1a029c12900a502b69f4825880e3027c9dc40538136049405687172322522428c87810f0a051c2ef87a500a601c4168828103923c1c0ea880d1ce501c604d8125015a1c5c8c887812912051c28c85df0f0a1e9402982b903a652d2029c2b900a623d416182d1046e52d409e815f03d60edc0dc824700e102b632281ad03260b14ab6940f02aa0ffc042809f00e6365c45d8dc480c308c4056830300c2435456e8186815b04b4a2b8303079e02b42578854825b04b420882d1044602b4030877706022c1a096c41105a202b40a38061092650ac3c58843025a088c582904b159104b63bb9457025a4a7c2cd8c34825b027c03087772a260184a2b82ed09de0b942e7874f025a1892249c06104462be2208c223059a01844468af8815b0c0c05682ed00c203bc29680b30c320acc2088b5915920ec45ab44118606515c91d86a705da03bc29680610d822b7422082d0879f01841e740ad8606018405683cf84462c02056d45710aa1084387885701590c0e030877704462c1a180d0d5095d0186114830106060f3ca2b87db046201821e7d45705ce0bf43ed823118662174a4482cd028e1b0416843038eee0c0c1188c3486071ddca2b929f08210c06a2b877715161f6c82942ef911614b2071c60901c50966177902504b240aa177c2ef0dca1bac80f42efa04e1b9c80b42598dd2407210ac4a50036252a0a3c21517d6051c61b886116b9051e0a391b104b208c46184259828e1f6c581821504462faa10ac129028d05d600d8129042a2fa412c8ae702ea08ac5364175825205d45a34259803604a41128be8842b08c400d80610252414c3128175a54a4d6c44141158912531408a417186260c6412c938882a7130c264403f89da21f200dc7270c8a054c0c981290e4e19140a98193007e05f414385bb0036144c33540958c5e025478583611e1d02561ad83551e39006e393864502a6064c00d91c10be617fc349817d050e16ec38483fb012a0c4c6ea8199084605be4ab93f0812b1c9c32281530326006c8e085ff0be605f414385bb0e120fec073803f09b21cd4157813f0a5a4a1435786dd0cad006e0a987270c8a064c0be82870b76060c94f803f0e0a039c00d819f0cca1e4c09f86051162426c05781b70bc238dc71e8e3f1b1a4cfc71c401b82a605f434b82870b7600fc0ba87270c8a054c0c9803f02fa1be426c870501ce1a5c34c82870b76060c94f871f0dc6149c2c684f12712145405784230626006c0b8809500fe00241d584d508da05bc2f0820109323c9c76e82571de105be71b8e3d1c5e38fc7238e3306ae462a04ac7270c8a064c26c84f10a4e1c7c3509231253e16340738183042a046c08e846d09aa0eac04a82ad0e5e05bc18082ee82df02bc2f08e371c8638fc7198e1902de3902180c30106c60d64787421581ce085417786b1060336ec1ab8db285df3c8c6dc835b1e19) (q (ReplayFast.packedGroup 6 0x3e404a4171850e08ea07cd2612a6a41ba04ac319025900e604284210fe2025491b8039111622fa01cc085084203e44d3828d007208ea04ac0f905e6021421084d702e218043028095051a05dc11d84ed0f120f240c285290d3604bc12d4095810a03e421087f1050e025411d417188421154146866d0b5a1c1c0b8913688ab03e44d38085084208ec01c8085084208ec07c87f1012b222c4d3842101761154a68809481f3021421082870c121cb43f880f900ea377c23b8ddc81f3018c07c4477868a0cb46f194911bb511be00d84a90b7223dc44a909d181d0536173945f050e05321c9c5b9027e034c0ba81511102160c2478539072625f222ec0af037a22b2218d36d045a087c57944199be60cf46fe44119c1e0d5c6f9440f87f20ffc6f6833f1bed0fe61fc840f08210fe61a4833d07f110466f483571bf1103e0648053069639d2203c0c906b639da1ffce950192382a1fccdef019239e21e5c19b084e0f2c0f643f59c1a383c1a48dfc87e7279c1178bfe87df117423e82270ba9096e12d83ef019e0d047f443ef9bf60cb470343e5873e18b401043dd94f24a7c60842f383361f6c4d3412f825e08b449c41eb92aa07aa11ac23520e105ce0b982f286fb0df411889388337066c116822f044e29da0cdc19b045608c44d5419b833627b20efc1df13be1acc51943db82a61a1a1e7c89904ae20a21dbc00706310dbe3bb8a99093e08c41b787db02650c2e452830b1f32115c7d7430b889a0c2a1cbc423072d0ea626d8150874b051c05e407784c201dc427439989520f8a1cbc4a30c910e4e88582188147028c2f583bc86eb19c436a436b98fa1f6c58c4365889e39320f5c36503d608944de436583d627b21accfad1f260cf47cd433b8676145a029c35900a50d6e1ad805286af0d5c0294363881e014a1b0c40700a50d7e250805286bb1064029435586aa014a1a9c35300a50d461af8052869f1214029434d869e014a1a5c34d00a50d261a58052868f0d240294345868e014a1a1c34500a50d061a18052867f0d04029433d867e014a196c33d00a50c7e1b1805286230d84029430f86ba014a184c59100a5082604f8208838b42840e243038572187a180c2b929690be614d83a485e30dc431142e5aab60fba06ec46f01b908f62a8823c85b3024c1b242d184ca2282165d1a72ad2054215fc35100a50a86182950f18250a4e1fc84b707e9098624c805284bb14b4969808284a3466413a829b120d093635c890c849706f416182db0559091e02b8207083a20ca0c5c18b09a901d603a80528477091ca3b4209813a2a620f5c22d03d507de22b8dc683e707cc4d7822913c907ce113822d14dd07ae117821f15e1078e267846b08da09f20ebcf1b1db604146db415182a20e64029409580a60254410888e838b11c48b9820e835b0c7c0294123844e12fa074c0e9024505ce30885cc81d355b447a80e70bda03a2091c0df23221e143bd8173296223d409182f3035a09fc10f83e4835b23d42ed829682e70b0ca07807300de23d40e4825101be0ae41f291910f0a1e943f4868f049a093c11c82b9047615dca3e877326b1048e16182d901be06f448f81230277235ca9681ea824706f430182bf017222ba06fc12b02460b2c0b981e3013607cc06f81bd035a121c03981bd035a071427081bd11ea0b0c28d83f312f60264660941f0276177c0eb838c83e704ac0f181730586503c10f848683c7048c2af82d505a6133406f9381013505ce091809b02e6157c16a82d3099a4e0406f417389fe19440b9829d09fe04ac10e80df035b1274923417389fe04aca078650824704ac09184e1058a026c3228193281e121c11384ff038a087c06f412382e6048c0f181ad272a21220d6c0df24fe13320b9c4f70246037c160812b0136432c0f186190c5a02dc10e84ff02e613eca49809f08061ad43c381ad09ce1db410f805309f2034424390d5133601b437641738256048c06f809b09ee432c10e84ff0bb618b4160817311e6014a0d6c1f3273d05ce304841f2476102433685bd0b5e1b441454123813606b40959381099a078c27581bd05860b7483088490e8a1d0c30c86a724e2084405c81730972157c271926f119a13e408d812322ce092c23f41ad813606b49c084cc835b13fc32884ff01364bec3c588430f0240cc09582c10e56177c0f184eb0e8a1d0c30c86a7115612e4a1184e2833b23f43998e4882ab0b9c85086e10622448ca4e40f9a31a0a82078c48f0635030e8c094d3024d00e607c80f1007213c427b8154807303c407c803907b20f241ed86090c0217d40618053083e168c13288a104ba0b9ca8d819d211e049c3b7812d0b7a0a340bb40f180720f241ed86010186014c27a80f0830b1804130859c81f300e43028129035903c620f85a304c2065a033c5a3211d00e60618053083e00e40c2847100ce03e403186832a35019e01c81850186014c20f82e701e213c40338127090622dc331406785ce0674033811b2376424a078c039030a03c40aac28902a9061601c80c300a625940c2841f0b7a0a4c195832d0256135c25180d303ee15041ee83a900461714309875b0db107de06180530946135c20f8209073207dc1e3846a852704a4ab681ad8972148c27185ed21090616061805300720cb420f91670f3e06140d6820909720a2c99783e48413) (ReplayFast.packedGroup 6 0xe4039822f045a04ac01d806500ae01f460984d911060b1c040407da53e2d4c15c8077109e126c44a8c1680af01940958039045a01f494f8c0300ae0ae45a9407d8bbe019401c822f045a304c3078133060a46443c3940307e501969c8878b10861e1c3ec8039045a01f403285df0c1205045a48071169501f63938039045e08b415040658256039c01c8073045a543ca378b51112a02146e24039825600ec01c80650b8e136444182c7139246443c387d900fa020617c873880fb06f4aab807c80cb00e4095819b1356027497d87850ef601944f8801b13de126c4e485e7021e14b41cb807480fb27942ef807113cd019601c89ab28de27bc4e492fb0f0a1fa40cd812b24ca073c17781f2807304ac114803905e61ddc4dc4039825600ec118803900ca0c14a878a2d0b361ddc1dc40658fb601943bb89d680cb40b43c187bf253e1f6ca8780811469015e2ef860917f2010e9bc925b00e100ee01d822d0bd2269c0f5929f0446271c9c8878b1086261201dc5e9134e07ac94f805713e20b0401d852d27221e2c4218043094a0192021c039007614b408085e909e2269c0f5807d00861344269872511ae1a1c23c8603113501f62f48039134e07ac94f805713e200ec29693910f16210c16084c3262a019693c8430808717a401c89a703d64a7c02b89f1007614b49c887850eba0404a4584f1023203f40728f0703ca010c8b2847b125a10c2021d48b02020b8c03180bd028e078c11a89c8807717a44d381eb253e015c4f88065086200ec064939f0f0a1fa406b403b80ca17a401c89a703d64a7c02b89f1058213c417180430076049a021c5e9134e07ac94f805713e202d402189e5013e524c3c3876d01a2100c4f34043886217a401c89a703d6015c2788421088e038c87c858f090601f41f289e7230e16bc021407d93e6557443c406580ae17a401c89a709e207ac17192c113e60194093807d13ca18249c480e30e0e559437d825080fb17a44d381eb253e27c44de94930f02209c4c389e680cb17a40f5844700fa03b4032407d80da032406780c500ea108c25481610726389a032c5e9134e07ac94f805713e20b0408a40578bd200e44d381eb253e087c0398af500ca2ba404f94930f0e1db403e80570a5901f6a4580b501a2100c57540658bd2269c0f5929f043e2bd4160807300ca14b444584310936213a032c9a703d617a494f821f15ea01cc02bc2c10481010e0d683611be900ee0768114807300e401d812b084607ac0cd81bd008613c40324043850e00e401d812b0846066c0f5841d09e202e428880570e3e220c16390810bf6010c9284057807200ec095842303d602ec05c811b083a015c118822d02661d9c4ee4057825600ec28980390846066c20e80a700ae3c1c8aa809f0d95015e211841d0716091c8f181ed132a517405f89ed287227c201dc12b00720364098950b007614b4a32805700fa1e7c01b8177095203e48c382e7027e066c0de81b3050e259c1858401238641ba09fc4a90b72189c09f40f9807604c402b879f23c6542ca3284f1024e0a6415182e703d2269a02bc1312a1600eca32852d01b200e4003805700ba03e414684a9025e032c37e87e522164712097c12f018e0516137817b089e112c7a3412f82b204bc22784571d9104be7588eae81f304c402b8039028a12a407c812f03d606f40a64145807614b406c814480770a1c276803909460f8c01d8fa8826300e409884a3050e077c3f84161895216e409f848302e904c614387f101b200e40988161095206da0b0c1850a59036601c82f302e20ba40de80d9043207140b0828d04b105860b0865484b303640988fa8843303643f88039094603bc14681df826206de08d866681b30a1c06c8fa882e30bcc0f58171230e4f6c8d28031006a460449b81ec82e307ac17987f101fa0464204828d02e2039477e41458db6051476080c71f4d061636d81451f4d05de146852d0db6051412c4171851a036409841599d963b442268eb2828b077c11683808263033c6f3412f8b7204fc47b8711098222041ba40f9807211bc0cd403b8076036606680d9036e534c0198e3481b3031c299879f227a3a9201dc0cf07fa1fc411d912b1b6100e6042803900ea00ec3f882870476377c9158ddb06a60cb46f1920f1bb900ee01d8075010a09843f140a785f604ca04ad20d0cbe084a01dc425007304ac04284d70072066c0f581bd007617240e3828d012a1fc411d80a709e2055439e8175025a0f1ca7284ae812b144c01d80390b9207ac0cd8085012a03641e982f911061a7a06cc19b03d606f40aa80d8812b00ec14680390b92066c0f581bd010a055404a80d9826247b41e54095a09a0f3409783588077025401c819b0f5e07ac0de84d7010a13c4173815500ca036405382870a260fdc01d813102b208fc07c406585ce019409340d9807207ac04a819b037a055427887af09ae021439e80d9050e144c08d83f70eae00ec296813102b20c2a098c3f907fe101c20740d9807207ac39e8095033606f40aa84f10dc6135c04283cd07860f4c46b94e509aa0a1c289811b0a5a036418583f702b219fc856834f1dca37847d588751f3205147c740958072066c0f581bd09ae02143f882e702aa05c40538287012a086407781310902215c296812d265e0c1c32c8361035a3e5a04ac1bd0d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x17c2b040819f663e5419f8f9e80bf026c02f94110d22037a02fc12b00be020407484be810304acab6808080bf04ac0e4805f2ada05a202fc12b0176183402f827f029d02ee04e82bd02221e143bd850301761b4c214821d003610ec2e6404982723f540248e0c817717b425686cf017502e6072818a81330d74067404781723f42013c047004e02647d44055827201520a0c5131f6104e620c834b00a63f0a02ac7e30f5601261a08ff2808f16c42db80270a9a153c2da8047085647041be8fb6808f04a4215402f8aea0f3a013c0490b62009c289809a804f009c09c81ab0a9e385421e8e0c804f031409c8049005e48342db804700a63b4c2da85b7009200bc02a80470342119c90685530a76144c2588eb91d7a3ad423281d3004e3b6202ad20d0a9a3b52023c139009200bc90681a10356154c2a6854f0b6216dc28f851d0306366c6cc8da51b4e18ac3c686412146011c2b8843d00aa051c6d04139809200bc9068551035637cc0628ec4805f16c404d802f035615446f98fc30b6e0d2c2a880490f5600be0a081390b6e00bc1a080531fe505060a48048805f039c0174055835616c48af8e12805f06840d585530a9a16c40c18db51b5e36b46de8055005e15243c68641247a15c40fa915f1b7d04e62898048822b01541944049809216dc03a4049809202640d58db681c7038c7e28deb06963eea071c0e300a60d047f040e39bea0cf46ff40498296154c04c8f67030606ac2a880e30b6e153408a85490f1a1904024411582723f22024c1a1035602642a885b10b6e060c0a085b70b6202642a881a1030601247ba83411ef50126024811522be07d491e8fec822b04547e541419bd637d46e98141247a07d48af414b8b6e147489e90a2828f48340d08147085505262d894f4828f084c9b390b5047d05060a08df51ba647dc7024141868204540248f7a82733f941a08e02813304e42d885b70132033e1b18132813305042db81390b620d842a6855107fa0f842a980c7019e3f6c04c8a9f03a6372c8f98eb6813304e42d885b50a9a15441fe85b706c231cc1f080990a9e051a0a0c5b50a9a15441fe85b1027216dc1b08c7307c2154c2a7851d06aa0cb4063814b029205048ca8ff882973d948ca91231b31052604c81d3153e051e82692ab18e905061aa8e10827f0dbc537413b8d521e8209cc5b706b904c633584830259048e098812306aa0d4c6f141319f1a377c1ad8fa28247376c1888f90822b0d041aa8fe6821b50bc349860508861aaa07cc0f9065a0d1c6f940f99bfa0d547e140e583de1352043c5290a3a021c0fe40e39ece55840178dea81b3039c49c8f0481af3e9c6f283471f39032680b8311200502fe05f8fd520060d5470640bf817e3f441a88df2817f0afc0298e08815b429c05690a2815701d40864045803a19b2018c4f7219618b491d88010e420b0c16e804501de137436494d518d6169405582ad04e200c49e68592817b00749f240bb8d3e039c79240a587ea02941a5834d202d02e670483411fd9029e3388636814b37f47f68ff70a260c7c7f940a38592080a03ec4a9271101ce14c915c80cb0a142dd911f02ca06bc01b920280bf19140c9842901d2048a02bc0df2322075425c87870fb204ec2ef80710b1100ee31687b6803b007420f8423010204aa00ec4230256107c21180df007612e416e83fd00be0b0c17a807d0bbe015c00e809f0b11007616182f5050a027c2ae8073083608dc00e952280af0b0c17a84b900ae0194142855d00e6028c20d407d8cca545c3fb406585860bd425c8057050a01f43ee93b9076a01941d080a3803a0c0a03ec645014a064a02fc41f0846037c01d80b3097219140c987170376017c03e80a30fba02963c5939e81470e7401d842307fa0ef49dd85df1226123203ec3b5014a12f416a83030396076202fc1bb0aba069c24f823705aa0c0c0e5820480af16240f0839d24ba464201dc4230cba197c01d80570c6a0b7c02f83ef0586176c03e828b01de48ec27b870f0816149437c815723da052c061839480fb03a41f7405f80ae00ec211864500be1c9c0ff827f0325017e01d842300ae04e431a8619083e05cc10e805f281e435407482af010612f41d8849e80bf00ec21180570272107c06f86450326028c03e805f0ab9028e1da8d9103c1017e211803b00ae186431a80df0c8a064c15d813902e60874316865f016e01f426586b500be063203ec4230076015c31a813902e6087491d86a701be18b432f82d300fa1234220805f010501f621186450326364406f405f8586200491d82df0e42107c4cd84dd0156052444881b100f6017a02bc03b0cba107c211807d0146015c2348281015e06ec73940578846107c01d82dd0cba05a4466805681470b7432280a70326037c05182c3037a04ea053c46902d1028ea4481d50b124954246407d8076107c211807d052e12e4040c0e902d101f601d8619083e108c1fe864501be01f4a87819280fb0194039839d003603a40bf87d70b9a037c15d87270c1a23d4032807301060e7427393910d6a1e1c05b87d901461752039c389043e087420d832f093d01961bf821f043a0e8419784bc80af41dc1c6845c8077108c0954039825600e4116822f044e01cc01d819b00ae29ec00d83dd0936535c4278779055e1e0ca17949703e5015ea878a4a8077) (ReplayFast.packedGroup 6 0x3fcc12a8fc2843b091c10e422d82ee0c8210ec23f1fa907de0fb836102e506de7fe9015068e385a0b9c777036e04a40b08bf106c63004a378173180506de09483fd0eee005c5f883630036300c2dc88ec82e71c6400b83fd003605ec0f981c50a5a1204274817317e20ebc147417389d21c644358c41075e50aa00bc24502e60ff404c8017028e06dc16b8c62836f09140b983fd0132005c0db8c7702c204a4113821d10d631ca0dbc147031a06dc0b88c730c52318a113c03d038905ce2018226802f0914094821d046e100ca1587830f7e088c114822d002e2c5454f8173001a2f1a122c415046f08dc094821c846f0bb40998231043905ce11b8403082a28520b4c5670b2e43b444c412b81a2402a091c161024d011e2178333022500f6068803d0e0e05a40b9804705d2048c8058e0906b60aec7e8412382560aec091412b86aa0d4c70741239be60c447ec4047807a05a40688707053a071c0b9812b0586011c15880370a4201fc8c4801305be0da2023c29d21ce0b0a01ec0d102e605a40919569007a011c39982d2808f05cc0b481232ad200f40234123807a05a40918173048a05a401e82c285d305cc12242dd81a23fb2169cefd1df20cb477d41f786c20d8c621403d807a05a406882dd01af3ea47d983451f3d00f60b49491007a08f406884df025205cc296914302d208f437d80d105ba0b4c06b81f71df50b7e21c83d685bb05cc0b482ba85b7053426a42d782ee05c40aa42d39dfa0d1c77d42c385860b4c19683531fed0b0e7e882c320150a7616d829d05ae0d1c70742dba0163fb41a68e0885af0d1414e42d39fa23f0c1a28fd885870cfc7f642bf828e2022082c2f7020900be372802e85774294198851d076d0ac61c189e2854304a4296429d9fee0c446fe42978e960a2213cd2d71c364b5c27e8278851b0a348018e0d068e3fca146c28d06a20d2c7f6428d9bfa0d0c704402f8cde00ba145cf0b06ae3c720ebd13d03ad0a062bc809684ff034402942719e420c44795426f8f8e0a64837425b85ae096a131c0e3040a04f604281ab0279096e0f6813e846b42ec18989e3062a14749b08174840b08d41024259828203e60b0815481c7038c07c80e304b237b41968df684b3038c1a383551f7908de099840d1405026e04d8fa0846b08dc1878234846f08dc1a182bf1f7d08de11b8fc684830904123825586ae3fda128c09d14ed091e19f833d202d09067e181b3047f0d247ec4237867a3f8a11ac20506920d5c7dd4227881a04ca10fc14120a1087610e8133081a2fc210ec41508062ffa10ac5552105010602090ae827b085410e8343027908767c6833d1f2d08662a7957f0e1908567cc8fa1065a3e3a102c08b1f8a3ef41a28fd28117022c7f0833f1ffd022e19683531fdd000e045800282230444001405580aa000a101c399000507fe1ed800283eb0f94001407d80fa000a0f9c397000507be3438002814b029400141eb8fc6000a0f2c46f000507861b5800283bf085400141d99116000a0ead1b30005074e951800283a30f8c001415382a6000a0e7c649000500fe01f800283970ac400141c5892a000a0dec263000506ee1918002816302c400141b985fa000a0dbc83f000506ce3d58002834f23dc00141a191fe000a0cec87f0005066e471800283271f040014191900a000a0c6c5cf0005062e38d8002830b4e24001417fa54a000a0bdd29f000505e6885800282ef13b40014173894a000a0b8c4a3000505a6254800282cb13bc001416189e2000a094c12900050566210800282af107400141558a2a000a0a7c5110005053628780028297142c001414789b2000a0a0c4d7000504f615f8f8a80a7014c0014021800600842e8839e825714240014125a23e06c2082cca50d662f7a072cf291b8a041477140df81ca000a068c513000502ee1ca8124816f000c0ba83fd0149026e0a08002812f172401385c08127129c8e9809680cb16c4209405f8aae054202bc6c726c5000e001805f0176015c04984ca80af037c02b809b2702051c05d91910f0a1e943c087170582019411b82550601019609580b700ea017c02b809b01be46443c3876d027a089c04e87850ef60b6c00183b508a20d842dd94ff00ca03440ce829d016a05540928481021203b4a6784aa816f026c06f80bb027a02dc018413d81be02ec8c887850f4a1c9c02f84b90a4617b42d540bb8136191402f819280af000c04d864500be064c04984cb043a02ea001c05f0256000c09e828b0bb6015a09ec09b01be46443c2877b027a00c40a4c07504c2043a09ec0df013619140c980b78bbe0742018c01d0ec9000e001832f0255000e04d80570006026c32281930e4e04ac02b938102e604f41da80b70abe0aec176855d016600c430c83ad0a89000e0bc80fb025601d404d9381006253ac25880031c1904f609580df013619140c9872700ae4e040b982d305da48ec01886a70882151202bc12b013619140c9871705860b7406f84b9057246440c885230f021ffc16a8237027a1ecc0dc84e500ad051e04d864500be064c2828093a81a037a045c0930116421a026c04d227d04e6217848911b9044621a868680a7044402987ab06b6405a029c31f00a63f62088c4111c1903e61a88343057e37a2074c5c9004e41b2023c0f9008d0396289812c819f027c04e8a8c8177)) (q (ReplayFast.packedGroup 6 0x1b8c25790d5059e088c06d40cf815a00ec067946f18f9033e05680d2811700eca37808b015a033c63e80d382f60922067c08b015a033c11181e0819f4e04045817b0452088c51e408b815a00246028bf10082022c601817b14e202bc04e83631d25022e0568c050082011c240803b00121c9c04540ad8012034c0bd80ad02e6033c12240ad81a650bc1578047015a05c42408075109d034e094803b0eee034a056c129007614b40568543169502b6435803a81171b8c3449277080a20f43f4844506a61a7c8094047808e126c01d4047807600240458041015a0c1c0758047039e03e463e8689110a4e42023c0eb0076002402380fd02e6020c248900281fb00240b081c4808f022c0208c69007603ac248808b0082310c0568307013e011a07cc00902e6400a056c08b0082002401d8161030a071424d90031faa05cc63e82671885022e004808b02ee061411a82630012022c0bb8185046a073c01d80bf0dc6017492c80ac81170024045956901f204f407140f9811605840c290ba811705840048185018608d48d38204807700ec03bc077011600c401e8009046a03ae0b08184811700c401e8009011501de018803d001205dc07781d9046a07dc03b80bd01d6030c8ca92590a3a077a075c009214e0cd490b81d680ef00c401e800900ed022e1658077840a0a54071403b807604a4600403b80120acc3bb8c7b016601041308077142e03ac86a803b033631942578027011604e2075c0090eee31ec02082b300ee285c059862d05d64e0458b8bc9066e086c6328aa100ca03aa06dd3e31631034ea378c02812b01043214055921e015401b8095063215048c4912d08f608f48d2948b0e26172a04ac34f0541015602a833d06ae3e7c02e9169066a3c0202ac7331df100762138009803a002404a80d1047e007404a800901a201540ac801d2175025600480d102b20074042898d012a034c06d86611289036e00e815913c60902069c01d02b2263400e808502b2036c0f6866101a5036e85581a90439025600e81590012034406d92412156025410e40db801203440ac801d01b6197c04a89e30439036e09480d1001200740ac898d012a036c330837b04b5036e00e866501a70c5c10e4095803a0982004c14f01a205840ac801d213602544c68335232a469c92c889702b6149c00480350cca0eac06984d508da03e414c82a305c607a406d40f9803a469c0b08159112e00248ca85270756263401a833502b6199406984d508da496484d8127131609bc10882a703c6036e0ac801d04c23a6c7c18f5304ee407a069c1590e3e0a7c15581e92649025600e815911d2053c068812902c2056400e80d32642198417880952152485c90695690afa004444881272916076c15182a501b611ac1d5852f02da1b6206dd2fd08f2177421985a5134d034e00e827e812b007484d8094819705ec0068288818708d40a840bd8a5223e412640b9850e046ca4540a3887a3c4203ed3251eb21b5a020c0450166196c175923b02520594390801d01460ce406e80db00fa0e8c2ff85570c060b24020838e80fb059491d80a301ba0ce49c08181006204a413680450166196c31682eb0e4200740fa886d27aa1eb405c87e5025a01f406186090141028e02280b30cb618c431682eb247604a40b293810e42007409380fd014614e4436867701721f94098814d279a0e92051c0b30cb60bac91d938102ca1c842ff85570c060b240e682ad0146097c13590d50142461c09840b987aa0c6a022c045016316f4044c129007101f60b2872107560b6a020c14d017100c600e803d0b72010407780b1034200c4025d3f1215e4f3a020c041003a00f40a982e3262a012c0d38193050609a403e404b811216e401e804100361a54141804a811316e401e801d008205840c28153262a1474044407d8b7200f400e8161024e09ec08f404b803a00f40a985b90036058498a815500964fc429486c50d46064a025c179075100a65ce8bc100522efa020c5b9007a0074025807d017a0544072801d05ae010401840bd803a00f40b7804b00fa076401f81ff02ee09341ef80bd0c32079418e86a70196033c104820109d60b543a3884d0ebe03040668292819700f400e81ff06da00f400e803f0df207640bb824d07be02bc0738e371c7a10f4722407d82de012c03e80cb0b7200f400e87e50b464fc407c407d8b7200f400e819301a601f49f8954f007a006c041801d00620f6405e812f09060514066816b037e167c74041bf88960d920b5ce511d321134743412f916a0db4097407d8b72006c00e85290c660f7c331932502c201f2069c5b9007a00742d193ce809705bc2dc803d003a046c02587ad02c2061406981932a9e02240b583a881a7032c15887e48097046c2dc803d003a0b5c025833912ce0e3c24781788097007401e85b926c6064c069815100961554018404b807a007402581d9003604a417382870d4601ec2978031041e17140df861681a700f400e81930b7207642ad81992a9e034c45a416f8b7200f400e816f04aa0a3c123817485631eb407c428f8326156c00e803d006e03e60bc80f884ab16e401e801d071e091e12385830179091e2dc801d131105be2dc801d02de1b0c4c4416f8b7200f400e80cb0fca05840c2819902de0c6a122c0af1d25087610e8ff2847f0ff40524237843a) (ReplayFast.packedGroup 6 0x3361e480cd1d11056e0b0814502aa065c0588089026a19f446d4155828a02c47fb816f008a1814012813b01120434020818300ee19140a98ffd028616149f485ef0a6a3fea0a9c145008201dc07e414f85c6048a07ec97d250d03ae0b082a90be100de0b0803700120554012814501620114086804b01fa160c9e7404b828a02c4004838f12ce42ba01bc1610a5200240aa8145004a02c40258044804b0584004814502e2054c23c80250cf21b3416b84c701d60cac0f981390162010403b8089008a04340a18f5904960b9c09181dd23ba54a2012c14f028a0024075832b027205c40f980b1011214e4022810d00ca009401b414f828a02c406b414b80120da20a2c009005e046c1b483270fe1036614480d8826300240984087828e021a0a1c009131104f60a381fc80cb002403241378012105a09ac15703f504be00485a2822b051c2e940a582520292083c03d043103ee03b810681e303ec04440d780122202069c1470ddd033e0a38136819300ec5e340c3828e209205fc03d0e21009e01381348133034c04c402d82c200f4268802d04c902f60e8802e803700ec63b4005857246443c588431032006c296816b0cfe0014298401ba3221e143d2801b17ee051c00285312102209433f829b14de42149658b9d13ca0a0ca26401b8572150c05f40058bbe02f405c872f000a0bac0c8400597f6177c05e80b90cfe006c5fb82b9000a02fe29680e7093651f479480ed02e200ba00dc161057200f400d822702660ff48c8816b210a1e042968b9d104e03bca45810117f602d48b28bf1063a186c14940bd8a322fe205cc1d3058e02bc24592be80ff21cc1824067811206640299227000e11ca023c04708b5018e6ac83251ac5017e30281d305b2436202dd217214e018c091405580120b5c0334053801203c201bc0090dbe196c02f4035807a0154029805b02ea081401b807f00b200d2052c0ef0279016e01e805500a6016c02ec237031e00ba02dc3fd00a6015401e80a480a7014c921802e80a7014c02d805d106600d408d836880a705dc0048427007a02f405c828500aa014c92c91950e12147435187af005e002408d82170465014e02a803d0012014c21340b9810a016e02a803d00b60204029c177028205540e3802f00a611b490f4081884e030a03cc0b908f5016e01e8009017d01568b1803d02e5008e03d8079004501462178489087d013e1708850809b02348c9403faa2207ba018c03b17fd0096017837300ba0db41bc8139007e00c48b083a923c61e7c79580251e0e1eec7908f111dd6392477b8017076615ac0c4864508e900c60178373007e04e41bc804d00623ec41b68fd506e6400c3dd8f83019a46dc74d82071da500c624d8030809b402c79588bb00b500c601783790062039c7954031830600bc1b982d7028e00fc09c836d0062400c7ea80170c8a0cec40887c90f1e42dc74d80af03923ec49ac81a51ed900c601780e71e423c4400b81bb0062085421e8f30805f013c01a804d005e05bc042818300aa117c0cf808101a208dc0ad805d10663cac72480c9240a1e343c78641102201447ee8357203501462b2864f10e20d7c7c180510ae103267b083571ed90206019889702c901560278035009a00bc7838033112e0202027c03501a200bc04281ab00aa3ec201ac02f010a00d40d5804d1f520cd47cf832d1f2900d60178085009a0b0c02e807f106600d40648fa9231e067c02740c9809a00bc161805d106603241a980cd1cf90326026802f05860174419805b819a3a72026c02f009a02142a080c90356016c78c8f2b068a3c82064c02f0a82013411e80d680b700dc89d807e809b00bc4f1802f006e01fc02d8085030646242a080d1062e0f3406480cf088e062c13090191fe63b4c7c190171d363db42b481430f1a19043e6804d0229033e0a7814b005e1504068831702de09740e3834f1fe6115c80f80cf1e51032611e802f82e603440b9816f0192163c14e812f028a38241a98df30b1e0a7401e84af08c6111c2328e172136428ca218dd9207200bc70a414582de0d6c1888fd1216a40540a2935f20250516188835b1fa2118c7b38195007a12bc223909b005e3e02097c0c90b1e0a740b9816f0a3a04bc1ad83111fa248a4138412f8b1e0a742c3858b0b0638247098dd91c2e19340a28e150a7e1b940978168828b00f498440c982de01d470780c902e600f403a8e0f012e034c70440c99c1215fc2bc857d0af604bc6ec8e131bfa06dc12b83e908ae051205fc28d017e05e4064818120160d447074181863e0c3c70440c9851a02fc0bc80c91c1905e6ab4817702aa050485d417384c201d4706416f81ce3b8a0b6cabd045230520b5c8e525dd0596068823682b3094c1824145a28a1e5c08a413d869e14b209cc157027104ee296956d010504e60a082d6825f04a40c18038824f055c042411f82c21352086c0090cd503f62ab87ce81570d7c05540f984c23c6a071c39101c503ae0b881fe81b738ec0608ea681a70d8401d40a7814e14c2067c3bf258e1352056c0e905024f0a045c57d012d011e09d8bbd0d66317201dc129007602b460280470082022c03a8481109e0abc160942f180500ee04580cf0082011c01d86e3001202cc91d85810c5a42d4069869302f604341ba87f30a9e23f409640d3808e033c020803b2702))) (q (q (ReplayFast.packedGroup 6 0x218402040558ece0172027c0ef046201041f3877700a901360778017007a3c847988f2d003a013479786471e5616cc1b881630d450136030805f0d45006e01e8129028e1c7c04a801b003a013c0bf81bd01a6030c33f85270b4e01ac29686c30656024c032807908f6046c08e80ff0d1a248c441804d00f6260a035c2310c720102027c01b01ce02bc11884f3006d006e039803502f9001e02587770462006c9d9800701921d9c01b4007a76603bc01e819d000e01d443480a51c19012e118804b0eee013a025c23100d6012c1f3804080d70bac09481b900d5003e0688157001d01fe18381d4801300bc2969243035a0b74004400f811e003a016c03d221200b41fd83a7023d002e01a803d001642fc05f4001800201fa056c00102d902060008080815300040ac408b8002022a050c00104a1025e0008280802f000400b409582c2089a047c0010159023600080968043058401040878002021a041c161040501f600080e880ef05844c9407382c2072a00ac001002901ae000811680d30004034406782c2236a032c1610d41018e0b082d080c30004834405f8002419a02ec00117b901560008ca280a70004598404f80023282025c001193d011e0008bda808b0004608404180020c1201dc001157900de000813280570004609400f801e002a014c0010266089457440258002175c31d40238bbe030a009c06103663f42008c0010465003e24b80068017017405b4009835a0d3c7f9400782c202f2001c139005d0006094807700060a24000811b00123b0c0638fa88007000c0a280b1021a0004044800902ce046c08080f7248e057c0e1800f004604d44b1400382c2001c0018001023a046c0a280b101120024005802b002202bc88a806502060114086808d03ce1d4c3e7842d087200ec047814d00c61352008c009000205140588007001600ac001811b002205840c281410002051405880090076057c84781c10a52118426a8d8319ee0fb46b1401182c200040a280f1030a046c05880410112002409a80a90076018c10f84610a52050a005c14527ae0112003c0010236052a001c009028a0b5c0b880b100820114025832b028500060018011023200040948077029e0a22001c011028a02c400480030016014c0098025021a46ec09680890002067c03b8041008a04bc02a8129019a032c03e804f016a020c01d91150c32177c003816f01e6080401484031d21001e04184e7028a010403b8047020a0b0435a4001802200640a280b101ae000c1d5810d008a00dc0a68007025e01540b081450162022417380cd041606bc00085592966135429c867b03b9001e008811900be05ec003405f8022051405880d70112043402081430b02046413c8009002600948dd803b0182020a02ac0950b85004602a801100060514058810d006e0534012804100ee022402f814f02ba03ac033819f05c603f413e4067828a009401b814d000602c40868055029e057407580d700820b8c17f827280bf000c02f80af0012553202fc16100aa004400181450162043401b814d004a01040a7815d00be1e640aa84d480bf000c0a28045004a02c49eb820702610156008805502f604a40128083028a010400180450bbe05bc079802900be051402082e5111a2e9a02fc0250106000c0a2804102de03cc02285df03e200a202ac0110006051402280b1021a010435b801100060514058810d008a00242ff806700aa42248ed812c80ab0154090800680ab048c00181450162043400880450bfe019c38f80d7006e0534012807701124f240ae813101d601ec15690b1058a54a2008c1610006051402280b101ae043401b814d008201dc044812f0022083445482ff00aa05ec2ff85c300be028416882c5052d01560a28025006e05340228003002222a407580410162043406b82ff041a01dc044805504fa003403e405582c200940a28037029a01140018011115203ac02080b1021a035c17f808900aa52cc03581b080ab051402080b1021a035c17f820d025e011403b808900ca077413281af04960a22008c161028a04bc00180450162035c0868037029a009403b808901c20ddc02a8471002201cc0da81b1075600042ac82d109aa17e42fb867303a63d64341828881c3051401d8003004a010403b80890012001c0bd800d01061b6c060c0e1018103360b088d0818305140208077004a1b6c00180450bbe3ff404184e7028a010403b8009008e04141ce84030e2e3b1c7a380c108a644c2035c07b11b5001e0018009015e0da2001c161028a02c406b810d006e05340128089001203c409b813b000e0c7409a80cd0076054c097800301c201ac34e82d080070514058804101120bfc00183830249054e0b08145019a009402080b1021a25f421c804502a600ec003831d027600240b780e108ae000c6c483d4800705140588089001204b40018022819b001c0a28025027602c40868009007603342c08633023203860b78457202a0fac76c40cd828a022409b80b101ae14e404ac43704860382003c1450162043401280cd0b06001c009908e800f05840a280cd006e053404a8055000e236a04ac145016204342c180d7012905564be8438819b05840448137028a011405880d7006e05340048fed02aa04bc0ad80cd05a1056e0b0814502aa065c0048fed008a00dc0a6815b21b2) (ReplayFast.packedGroup 5 0xc40b88027044a00e457a8035001a2e9c2628b52806b055c01b4031800a14b4016854316a500be002802700020d7c03a800706ba008c017808d005604049f480d8805b51bc002402b800e02342bf807d011200bc005886900b2458c0d482e304ea20cc1b34027800208ac002800328de29ea001c231000300043bc8783000500060008785000746440204001800a1fa43d2849b00020724020810f02160ae49e98543098a1a3c2bb806f0472093c07a92070ac500060008041000a18840c34001800a126c05081130f0a1dec3f48001085e14b40a4800302e202bc74d4023800a0d74184812b202d002e0f58e088007001409c800b0005006e002835f0132004e74d801181a23a4a007c0ad04621162005c0ed0155001e37180058252001c0028c010016003c5fb800900221e143f487810a5a4bbc009867f209a305c28c85df003500260ab80088027001c09480050c3a0112008c129000e00140078bf727224bec60b87af14f1003e0028129000e011460085e3001d002e0948007000a3004022800b17ee1a04007c221292e305c53c87870fb2008c038400b8272002c00280070252252400e8bf700ea3004022840d04c20adc009400b800e04a4002807518020114206800b0006382479080ff22d1002e0948007000a3004022800f000630640768101174a5484425877b00ea09840844005800e04a401e8005001601d4008802704c23ca439981ea804f00c41ae803d005603e2008c00b025214b41a7803a801704a4023803102722fc404f943918062d2c0738e49045e02bc4f3817f008619fc8428b9e800b001c0258005027200d40028141007a04a402680030236047407f800b00b6041c0b1802d01ba013c0248127106616a401380770bfa0042027c03501aa3c1a026c005007a0962015c733227a00ac06a90f7086a08b2015c0e3214e0542002c03d002e001401a801d046a098c0158733227a429c040402b80ea377c78d83350515001609480390252010c07780e7000a00aa021c5bf0506015a002d50f000900ae5a4804116722d543529496800b00f47948017057200148c8839d013e010c3c38e490bbe1f6405783bb01860c1c01580a30099012e09480478a5a122401dc03d03f100de0738f1a80371c5c295839b00fe0142004c3610011001e02580070036020c1b08035007a098404d401b8096006c118822901f603bc3bb803a8037012c003801b0252013c2968053276608c401b80550ece011a02ac037276602cc00b8129111a00dc15a8717073a186427382cd00d21ad43c080c5104e1ed41f884490151014e118804b003600dc02e80550446014c006808880bb)) (q (ReplayFast.packedGroup 4 0x1c004800f0a5a1244006814700160afc00a80cf016648ec2c08019004217448b5828900c60f2411d4019800e14c4338813c802b055c1c380cf015e00b474d400b800a003c29680010462150c5aa8005001e14b42a1858f00022d2c00286a909222f4c82d4009800a003c296849100020d7403a800b000a0004007852d0922008c0038005001e023c000852d092201d400c80850346458c03e809701160d7411882250456006c5758015035a00247f3401b800e14b41738213078241bc08d8a5f07a2217a00cc98d00460d7400d802b0059003e002800100320d7c0118007000200640128733001e2634042835d001a02340d48087003a0b1c3e3898b01b500960028001003201d41af835d00150066003802f00320404144401982e2006407380e4803300641bc80308033003c0b8800d0e3e051c0008029006600fca88832b06e6047c0c68025070a4bc400c93448053001c0b8800f001a00c41958373031a00a4309893b01221b62018c171001e0444014c00500da0004118803900f6019c9df8028805f00140b89450805b027c04e836f0915003e09c800500020d741af80750016001c00080270e6600b404b808f22c608c4115800f14e2186c781402d800a0d7c0118000804f1ebc006c001046200b4601800500021034016849b005e) (q (ReplayFast.packedGroup 3 0x10540094003801204fc15e8003001e14b4006816b0cfe02e2004c00104620034163800f0a5a0024a4b87850fd2002c9774009800a003c29685431691001e00082310012001c00682c7001e14b40b5800b8cfe074a004c005001e14b40008543003d001e00680070f5e0af415982b91495001e15982b916920014007852d0922005c04f801305660abc14880070016003400a8011292e1aa400440159122045484880df01750046002800f0a5a124400888bb1e6500460088e9880131e0431e8c04800f003400780090016001c067802d0b31001e003814702ae02cc91d8581081604b405383c5061a1744031400b800a) (ReplayFast.packedGroup 1 0x129000208c4002800f0a5a150c0018007013a009c5254007800a001c036800f0a5a1244a534003800a003c296849100020024057802d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30963 : (runProg 6 (evenMask 217) (s30963,get4 s30963 0) p30963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h24 h28 h42 h64 h72 h76 h78 h79 h80 h90 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,Z7801,(R u1 Z3 1)⟩,⟨Z1167,Z5381,Z1167,Z1167⟩,⟨Z2033,(R Z5729 u103 103),Z2033,Z2033⟩,⟨Z2772,Z6857,Z2772,Z2772⟩⟩,⟨⟨(R Z190 u72 72),(R Z4318 u90 90),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1446,(R Z5465 u103 103),Z1446,Z1446⟩,⟨Z2242,Z5854,Z2242,Z2242⟩,⟨Z2947,Z7002,Z2947,Z2947⟩⟩,⟨⟨(R u79 Z557 79),Z4515,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5547,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6212 u10 10),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3092,(R (R Z7242 u10 10) u28 28),Z3092,Z3092⟩⟩,⟨⟨Z988,Z4700,Z988,Z988⟩,⟨Z1858,(R Z5640 u90 90),Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z6696,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3451,(R (R Z7611 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7833,(R u65 Z32 65)⟩,⟨(R u24 Z1208 24),Z5407,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2070,(R Z5763 u103 103),Z2070,Z2070⟩,⟨Z2801,(R Z6890 u28 28),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z263 8),Z4354,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1489 93),(R Z5485 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2262 12),Z5870,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R Z2996 u90 90) u106 106),(R (R Z7033 u64 64) u128 128),(R (R Z2996 u90 90) u106 106),(R (R Z2996 u90 90) u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4555,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1782,Z5574,Z1782,Z1782⟩,⟨(R u113 Z2508 113),Z6432,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7271 u10 10) u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1024,Z4730,Z1024,Z1024⟩,⟨(R u45 Z1880 45),Z5657,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2659,Z6741,Z2659,Z2659⟩,⟨Z3563,(R Z7705 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1293 93),Z5426,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u46 46),(R Z5793 u103 103),(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R u42 (R Z2159 u10 10) 42) u46 46)⟩,⟨(R Z2838 u103 103),(R Z6912 u10 10),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4422 u90 90),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5507,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2313 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3032,(R Z7126 u28 28),Z3032,Z3032⟩⟩,⟨⟨Z905,Z4599,Z905,Z905⟩,⟨Z1821,(R Z5593 u90 90),Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z6556,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3233 u64 64),Z7353,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z5335,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1953,Z5679,Z1953,Z1953⟩,⟨Z2675,(R Z6761 u10 10),Z2675,Z2675⟩,⟨Z3618,Z7739,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4268,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1391,Z5444,Z1391,Z1391⟩,⟨Z2219,(R Z5823 u103 103),Z2219,Z2219⟩,⟨Z2878,Z6963,Z2878,Z2878⟩⟩,⟨⟨(R Z455 u77 77),(R Z4464 u90 90),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1590 93),Z5526,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),Z6120,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3051,(R Z7185 u10 10),Z3051,Z3051⟩⟩,⟨⟨Z959,(R Z4636 u103 103),Z959,Z959⟩,⟨Z1837,(R Z5616 u90 90),Z1837,Z1837⟩,⟨Z2574,Z6624,Z2574,Z2574⟩,⟨Z3337,(R (R Z7530 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z1138,Z5362,Z1138,Z1138⟩,⟨Z1973,Z5707,Z1973,Z1973⟩,⟨Z2742,(R Z6832 u28 28),Z2742,Z2742⟩,⟨Z3682,Z7769,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3769,Z7806,(R u65 Z20 65)⟩,⟨Z1192,Z5386,Z1192,Z1192⟩,⟨Z2038,Z5740,Z2038,Z2038⟩,⟨Z2776,(R (R Z6862 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z218 u13 13),Z4329,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R (R Z1462 u76 76) u90 90),Z5471,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z5858,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u42 Z2958 42),(R (R Z7008 u64 64) u128 128),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),(R Z4524 u103 103),(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R u42 Z1723 42),(R Z5551 u103 103),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u80 Z2468 80),(R (R (R Z6232 u10 10) u64 64) u128 128),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3099 u128 128),(R Z7248 u10 10),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z993,Z4704,Z993,Z993⟩,⟨Z1862,(R Z5644 u90 90),Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3456,(R (R Z7632 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3857,(R (R Z7848 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5411,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5779,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2807,Z6894,Z2807,Z2807⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4364,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1495 93),Z5495,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2285,Z5960,Z2285,Z2285⟩,⟨Z3005,(R Z7049 u10 10),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4567,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1791,Z5578,Z1791,Z1791⟩,⟨(R u113 Z2512 113),(R Z6496 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z7277 u10 10) u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z1031,(R Z5314 u90 90),Z1031,Z1031⟩,⟨(R u109 Z1906 109),Z5662,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2663,(R (R Z6747 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3570,(R (R (R Z7711 u28 28) u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1328 u10 10) u28 28),(R Z5431 u90 90),(R (R Z1328 u10 10) u28 28),(R (R Z1328 u10 10) u28 28)⟩,⟨Z2191,Z5804,Z2191,Z2191⟩,⟨Z2843,(R (R (R Z6916 u10 10) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4432 u90 90),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R (R Z1552 u78 78) u90 90),(R Z5511 u90 90),(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩,⟨(R u109 Z2318 109),Z6064,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3037,Z7138,Z3037,Z3037⟩⟩,⟨⟨Z922,Z4607,Z922,Z922⟩,⟨Z1825,(R Z5599 u90 90),Z1825,Z1825⟩,⟨(R u49 Z2529 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3258 u128 128),Z7364,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1095,(R Z5341 u90 90),Z1095,Z1095⟩,⟨Z1960,(R Z5684 u103 103),Z1960,Z1960⟩,⟨Z2679,(R Z6795 u28 28),Z2679,Z2679⟩,⟨Z3633,Z7743,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4276,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1396,Z5450,Z1396,Z1396⟩,⟨Z2225,(R Z5827 u103 103),Z2225,Z2225⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z6970 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4471,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u93 Z1594 93),Z5533,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),Z6140,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3060,(R Z7212 u10 10),Z3060,Z3060⟩⟩,⟨⟨Z968,(R Z4647 u103 103),Z968,Z968⟩,⟨Z1846,(R Z5621 u90 90),Z1846,Z1846⟩,⟨(R u49 Z2578 49),Z6640,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3368,Z7546,Z3368,Z3368⟩⟩,⟨⟨(R Z1142 u88 88),Z5367,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1983,Z5713,Z1983,Z1983⟩,⟨Z2751,Z6839,Z2751,Z2751⟩,⟨Z3710,Z7773,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R (R Z7814 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1196 u88 88),(R Z5391 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2044,Z5747,Z2044,Z2044⟩,⟨Z2781,(R (R Z6877 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z4336,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1472 29),Z5476,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2252 12),Z5862,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u42 Z2965 42),Z7014,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),Z4536,(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16)⟩,⟨Z1754,(R Z5560 u103 103),Z1754,Z1754⟩,⟨(R u80 Z2476 80),Z6276,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3103 u128 128),(R (R (R Z7256 u10 10) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u24 Z1001 24),Z4712,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1866,(R Z5648 u90 90),Z1866,Z1866⟩,⟨Z2645,Z6722,Z2645,Z2645⟩,⟨Z3495,(R Z7691 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5415,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u45 (R u42 Z2090 42) 45),Z5783,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2818,(R Z6903 u10 10),Z2818,Z2818⟩⟩,⟨⟨(R Z298 u78 78),Z4378,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1501 29),Z5499,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2293 u76 76),(R Z5988 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3016,Z7061,Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4576,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1812 u103 103),Z5583,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),(R Z6520 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3205 u128 128),(R (R (R Z7291 u10 10) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z1038 u88 88),Z5321,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1936,Z5670,Z1936,Z1936⟩,⟨Z2667,(R (R Z6753 u10 10) u28 28),Z2667,Z2667⟩,⟨Z3578,(R (R (R Z7717 u28 28) u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1360,(R (R Z5435 u90 90) u103 103),Z1360,Z1360⟩,⟨Z2203,Z5808,Z2203,Z2203⟩,⟨(R u24 Z2850 24),Z6930,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4449 u90 90),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1557 29),(R Z5516 u90 90),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2323 109),Z6080,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3043,Z7156,Z3043,Z3043⟩⟩,⟨⟨Z932,Z4616,Z932,Z932⟩,⟨Z1829,(R Z5605 u90 90),Z1829,Z1829⟩,⟨(R u113 Z2551 113),Z6588,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3263,(R (R Z7376 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u24 Z1107 24),(R Z5347 u90 90),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1965,Z5697,Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R Z6807 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3649,(R (R Z7747 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4296,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1406,(R Z5456 u103 103),Z1406,Z1406⟩,⟨Z2232,(R Z5831 u103 103),Z2232,Z2232⟩,⟨(R u113 Z2921 113),(R Z6990 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z516 12),Z4476,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u80 Z1638 80),Z5538,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6156,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7220 u10 10),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z972,Z4680,Z972,Z972⟩,⟨Z1850,(R (R Z5626 u90 90) u103 103),Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R (R Z6652 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3403,(R Z7582 u28 28),Z3403,Z3403⟩⟩,⟨⟨Z1146,Z5371,Z1146,Z1146⟩,⟨Z1998,(R Z5717 u103 103),Z1998,Z1998⟩,⟨Z2757,Z6845,Z2757,Z2757⟩,⟨Z3733,Z7780,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3811,(R (R Z7826 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1200,(R Z5395 u103 103),Z1200,Z1200⟩,⟨(R u8 Z2049 8),Z5751,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2787,(R Z6884 u10 10),Z2787,Z2787⟩⟩,⟨⟨Z247,Z4349,Z247,Z247⟩,⟨(R u93 Z1484 93),Z5480,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u42 (R u12 Z2257 12) 42),Z5866,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z2983,Z7020,Z2983,Z2983⟩⟩,⟨⟨(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),Z4546,(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46)⟩,⟨(R Z1762 u106 106),(R Z5564 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2499 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7264 u10 10) u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1017,Z4720,Z1017,Z1017⟩,⟨Z1870,(R Z5652 u90 90),Z1870,Z1870⟩,⟨Z2651,Z6734,Z2651,Z2651⟩,⟨Z3506,(R Z7698 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1260 29),Z5420,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2133 u106 106),Z5788,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2831,(R Z6908 u10 10),Z2831,Z2831⟩⟩,⟨⟨(R u79 Z340 79),Z4404,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5503,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2304 45),Z6012,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3028,(R (R Z7094 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4584,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),(R Z5587 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),Z6540,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3209,(R Z7345 u28 28),Z3209,Z3209⟩⟩,⟨⟨Z1042,Z5326,Z1042,Z1042⟩,⟨(R Z1945 u46 46),Z5675,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2671,(R Z6757 u10 10),Z2671,Z2671⟩,⟨Z3595,(R (R (R Z7732 u28 28) u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4260,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1382 u28 28),(R Z5440 u90 90),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2210,Z5812,Z2210,Z2210⟩,⟨(R u24 Z2859 24),Z6954,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4456 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1580 93),(R Z5520 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),Z6096,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3047,(R (R Z7172 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z941,(R Z4627 u103 103),Z941,Z941⟩,⟨Z1833,(R (R Z5609 u90 90) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3325,Z7494,Z3325,Z3325⟩⟩,⟨⟨Z1120,Z5354,Z1120,Z1120⟩,⟨Z1969,Z5701,Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3675,(R (R Z7758 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z177,Z4310,Z177,Z177⟩,⟨Z1410,Z5461,Z1410,Z1410⟩,⟨Z2238,(R Z5835 u103 103),Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z6995,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4500,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5542,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,(R Z6172 u10 10),Z2435,Z2435⟩,⟨Z3082,(R (R Z7238 u10 10) u28 28),Z3082,Z3082⟩⟩,⟨⟨Z983,Z4688,Z983,Z983⟩,⟨Z1854,(R (R Z5630 u90 90) u103 103),Z1854,Z1854⟩,⟨(R u113 Z2602 113),Z6676,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3433,(R (R Z7596 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨(R u24 Z1154 24),Z5377,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2002,Z5723,Z2002,Z2002⟩,⟨Z2768,Z6850,Z2768,Z2768⟩,⟨Z3758,(R (R Z7790 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R (R Z7802 u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z1174,(R Z5382 u103 103),Z1174,Z1174⟩,⟨(R u8 Z2034 8),(R Z5730 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2773,Z6858,Z2773,Z2773⟩⟩,⟨⟨(R Z191 u76 76),Z4326,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1448,Z5467,Z1448,Z1448⟩,⟨(R u42 Z2243 42),Z5855,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u42 Z2949 42),Z7003,(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨(R Z562 u76 76),Z4519,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5548,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6216 u10 10),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3093,(R (R Z7244 u10 10) u28 28),Z3093,Z3093⟩⟩,⟨⟨Z989,Z4701,Z989,Z989⟩,⟨Z1859,(R Z5641 u90 90),Z1859,Z1859⟩,⟨(R u113 Z2613 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,(R (R Z7617 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3843,(R (R Z7839 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5408,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2073,(R Z5764 u103 103),Z2073,Z2073⟩,⟨Z2802,Z6891,Z2802,Z2802⟩⟩,⟨⟨(R u14 Z267 14),Z4356,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1490 93),(R Z5486 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2273,Z5871,Z2273,Z2273⟩,⟨(R (R Z2997 u90 90) u106 106),(R Z7037 u10 10),(R (R Z2997 u90 90) u106 106),(R (R Z2997 u90 90) u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4556,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1783,Z5575,Z1783,Z1783⟩,⟨(R u113 Z2509 113),Z6436,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7272 u10 10),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1025,Z4731,Z1025,Z1025⟩,⟨(R u45 Z1885 45),Z5659,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2660,Z6742,Z2660,Z2660⟩,⟨Z3564,(R Z7706 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1299 93),Z5427,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u46 46),(R Z5795 u103 103),(R (R u42 (R Z2161 u10 10) 42) u46 46),(R (R u42 (R Z2161 u10 10) 42) u46 46)⟩,⟨(R Z2839 u103 103),(R Z6913 u10 10),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4426 u90 90),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1528 93),Z5508,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2314 109),Z6032,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3033,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z906,Z4600,Z906,Z906⟩,⟨Z1822,(R Z5594 u90 90),Z1822,Z1822⟩,⟨(R u49 Z2526 49),Z6560,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3234 u64 64),Z7354,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z5336,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1954,(R Z5681 u103 103),Z1954,Z1954⟩,⟨Z2676,(R Z6762 u10 10),Z2676,Z2676⟩,⟨Z3619,(R (R Z7740 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4270,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1393,Z5445,Z1393,Z1393⟩,⟨Z2220,(R Z5824 u103 103),Z2220,Z2220⟩,⟨(R Z2887 u128 128),Z6964,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4466 u90 90),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5527,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2384 45),(R Z6128 u28 28),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3052,(R (R (R Z7187 u10 10) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z960,(R Z4640 u103 103),Z960,Z960⟩,⟨Z1838,(R (R Z5617 u90 90) u103 103),Z1838,Z1838⟩,⟨Z2575,(R (R Z6628 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3339,Z7533,Z3339,Z3339⟩⟩,⟨⟨Z1139,Z5363,Z1139,Z1139⟩,⟨Z1974,(R Z5709 u103 103),Z1974,Z1974⟩,⟨Z2748,(R Z6833 u28 28),Z2748,Z2748⟩,⟨Z3684,Z7770,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R (R Z7807 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1193,Z5387,Z1193,Z1193⟩,⟨(R u8 Z2039 8),Z5741,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2778,Z6863,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z221 65),Z4330,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1463 u76 76) u90 90),Z5472,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨Z2248,Z5859,Z2248,Z2248⟩,⟨Z2959,Z7010,Z2959,Z2959⟩⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),Z4530,(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28)⟩,⟨Z1735,Z5553,Z1735,Z1735⟩,⟨(R u80 Z2470 80),Z6256,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3100 u128 128),(R Z7249 u10 10),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u24 Z995 24),Z4707,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1863,(R Z5645 u90 90),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z6713,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3458,(R Z7688 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R (R Z7852 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5412,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5780,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2809,Z6896,Z2809,Z2809⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4366,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1497 93),Z5496,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5964 u10 10),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3006,(R Z7050 u10 10),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4573,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1799,Z5579,Z1799,Z1799⟩,⟨(R u113 Z2513 113),(R Z6508 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R (R Z7282 u10 10) u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z1035,Z5316,Z1035,Z1035⟩,⟨(R Z1920 u103 103),Z5666,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2664,(R Z6748 u10 10),Z2664,Z2664⟩,⟨Z3572,(R Z7712 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1329 u28 28),(R Z5432 u90 90),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2197,Z5805,Z2197,Z2197⟩,⟨(R u24 Z2844 24),(R Z6921 u28 28),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4436 u90 90),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1553,(R Z5512 u90 90),Z1553,Z1553⟩,⟨(R u109 Z2319 109),Z6068,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3038,Z7143,Z3038,Z3038⟩⟩,⟨⟨Z928,Z4608,Z928,Z928⟩,⟨Z1826,(R (R Z5600 u90 90) u103 103),Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z6572,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3259 u128 128),Z7370,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u24 Z1096 24),(R Z5342 u90 90),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1962,Z5693,Z1962,Z1962⟩,⟨Z2680,Z6796,Z2680,Z2680⟩,⟨Z3639,Z7744,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,Z4280,Z139,Z139⟩,⟨Z1401,Z5453,Z1401,Z1401⟩,⟨Z2229,(R Z5828 u103 103),Z2229,Z2229⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6984 u28 28),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),Z4472,(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5534 u103 103),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2396 45),Z6144,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3066,(R (R (R Z7214 u10 10) u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨Z969,(R Z4648 u103 103),Z969,Z969⟩,⟨Z1847,(R Z5622 u90 90),Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z6644,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3393,Z7547,Z3393,Z3393⟩⟩,⟨⟨(R Z1143 u88 88),Z5368,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1984,Z5714,Z1984,Z1984⟩,⟨Z2754,Z6840,Z2754,Z2754⟩,⟨Z3712,Z7774,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R (R Z7816 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1197 u88 88),(R Z5392 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u8 Z2045 8),Z5748,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2782,(R (R Z6880 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z233 65),(R Z4338 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1473 29),Z5477,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u42 Z2253 42),Z5863,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u42 Z2966 42),(R (R Z7015 u64 64) u128 128),(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),Z4538,(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1759 u106 106),(R Z5561 u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u80 Z2479 80),Z6280,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3104 u128 128),(R Z7257 u10 10),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u24 Z1002 24),Z4714,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1867,(R Z5649 u90 90),Z1867,Z1867⟩,⟨Z2646,Z6723,Z2646,Z2646⟩,⟨Z3498,(R Z7694 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1223 24),Z5416,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u109 Z2121 109),Z5784,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2820,(R Z6904 u10 10),Z2820,Z2820⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4380,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5500,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5992,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3018,Z7066,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4579,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1813 u103 103),Z5584,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),(R Z6524 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3206 u128 128),(R (R (R Z7292 u10 10) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1039,Z5322,Z1039,Z1039⟩,⟨Z1937,Z5671,Z1937,Z1937⟩,⟨Z2668,(R Z6754 u10 10),Z2668,Z2668⟩,⟨Z3589,(R (R (R Z7722 u28 28) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3958,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1374,(R Z5437 u90 90),Z1374,Z1374⟩,⟨Z2205,Z5809,Z2205,Z2205⟩,⟨Z2852,Z6946,Z2852,Z2852⟩⟩,⟨⟨(R (R Z429 u10 10) u13 13),(R Z4450 u90 90),(R (R Z429 u10 10) u13 13),(R (R Z429 u10 10) u13 13)⟩,⟨(R u29 Z1564 29),(R Z5517 u90 90),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2325 109),Z6084,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3044,(R (R Z7157 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R Z933 u90 90),Z4619,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1830,(R Z5606 u90 90),Z1830,Z1830⟩,⟨(R u113 Z2552 113),Z6592,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3318,(R (R Z7382 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R u24 Z1108 24),(R Z5349 u90 90),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1966,Z5698,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z6810,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3651,Z7748,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4297,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1407,Z5458,Z1407,Z1407⟩,⟨Z2235,(R Z5832 u103 103),Z2235,Z2235⟩,⟨(R u113 Z2927 113),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4480,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u80 Z1644 80),Z5539,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2420 109),Z6160,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7221 u10 10),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z979,Z4684,Z979,Z979⟩,⟨Z1851,(R (R Z5627 u90 90) u103 103),Z1851,Z1851⟩,⟨(R u49 Z2589 49),Z6656,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3422,(R (R (R Z7587 u28 28) u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R Z1147 u88 88),Z5372,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1999,Z5719,Z1999,Z1999⟩,⟨Z2762,(R (R Z6847 u64 64) u128 128),Z2762,Z2762⟩,⟨Z3735,(R (R Z7781 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R (R Z7829 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u24 Z1203 24),Z5403,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u8 Z2050 8),(R Z5753 u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2795,Z6885,Z2795,Z2795⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z4350,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨(R u93 Z1485 93),(R Z5482 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z5867,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨(R Z2993 u106 106),(R (R Z7021 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4547,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1763 u106 106),(R Z5565 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2505 49),Z6412,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7265 u10 10),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1018,Z4722,Z1018,Z1018⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨Z2652,Z6735,Z2652,Z2652⟩,⟨Z3531,(R Z7702 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1266 29),Z5422,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u42 Z2144 42),(R Z5790 u103 103),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z2834 u103 103),(R Z6909 u10 10),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u79 Z343 79),Z4406,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1507 29),Z5504,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2306 45),Z6016,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3029,Z7101,Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4588,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R Z5589 u90 90),Z1818,Z1818⟩,⟨Z2522,Z6544,Z2522,Z2522⟩,⟨Z3211,(R Z7346 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5327 u90 90),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1946 u46 46),Z5676,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2672,(R Z6758 u10 10),Z2672,Z2672⟩,⟨Z3613,Z7733,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4262 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1383 u28 28),(R Z5441 u90 90),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2211,Z5813,Z2211,Z2211⟩,⟨Z2867,(R (R Z6958 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),(R Z4458 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1581 93),Z5521,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),(R (R Z6099 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3048,(R Z7180 u10 10),Z3048,Z3048⟩⟩,⟨⟨Z953,(R Z4628 u103 103),Z953,Z953⟩,⟨Z1834,(R Z5612 u90 90),Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6612,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3331,(R (R Z7500 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z1127,Z5358,Z1127,Z1127⟩,⟨Z1970,Z5703,Z1970,Z1970⟩,⟨(R u113 Z2726 113),(R Z6829 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3677,(R (R Z7762 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z183,Z4312,Z183,Z183⟩,⟨Z1411,Z5462,Z1411,Z1411⟩,⟨Z2239,(R Z5836 u103 103),Z2239,Z2239⟩,⟨(R u113 Z2939 113),Z6996,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z554,Z4506,Z554,Z554⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5543 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2440,(R Z6184 u10 10),Z2440,Z2440⟩,⟨Z3086,(R (R Z7239 u10 10) u28 28),Z3086,Z3086⟩⟩,⟨⟨Z984,Z4694,Z984,Z984⟩,⟨Z1855,(R (R Z5631 u90 90) u103 103),Z1855,Z1855⟩,⟨(R u113 Z2603 113),Z6680,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3434,Z7597,Z3434,Z3434⟩⟩,⟨⟨(R u24 Z1155 24),Z5378,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2003,Z5724,Z2003,Z2003⟩,⟨Z2769,Z6853,Z2769,Z2769⟩,⟨Z3759,(R (R Z7795 u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,Z7803,(R u1 Z18 1)⟩,⟨Z1187,Z5384,Z1187,Z1187⟩,⟨Z2036,(R Z5731 u103 103),Z2036,Z2036⟩,⟨Z2774,Z6859,Z2774,Z2774⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4327,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1457,Z5468,Z1457,Z1457⟩,⟨(R u42 Z2244 42),Z5856,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z2950,Z7004,Z2950,Z2950⟩⟩,⟨⟨(R u12 Z574 12),Z4520,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5549,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6220 u10 10),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3094,(R (R Z7245 u10 10) u28 28),Z3094,Z3094⟩⟩,⟨⟨(R u24 Z990 24),Z4702,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1860,(R Z5642 u90 90),Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z6704,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3454,(R (R Z7622 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3850,(R (R Z7841 u64 64) u128 128),Z35⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5409,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5774,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2804,Z6892,Z2804,Z2804⟩⟩,⟨⟨Z283,Z4358,Z283,Z283⟩,⟨(R u93 Z1492 93),(R Z5487 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2274,Z5872,Z2274,Z2274⟩,⟨(R (R Z2998 u90 90) u106 106),(R (R Z7042 u10 10) u28 28),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4560 u103 103),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1788,Z5576,Z1788,Z1788⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7275 u10 10),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1029,Z4732,Z1029,Z1029⟩,⟨(R u45 Z1886 45),Z5660,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2661,Z6743,Z2661,Z2661⟩,⟨Z3566,(R Z7707 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨(R Z1304 u90 90),Z5429,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u46 46),Z5802,(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R u42 (R Z2162 u10 10) 42) u46 46)⟩,⟨Z2840,(R Z6914 u10 10),Z2840,Z2840⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4429 u90 90),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 Z1530 93),(R Z5509 u90 90),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2315 109),(R Z6036 u10 10),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3034,(R (R Z7136 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z907,Z4602,Z907,Z907⟩,⟨Z1823,(R Z5596 u90 90),Z1823,Z1823⟩,⟨(R u49 Z2527 49),Z6564,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3235 u64 64),Z7356,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z5337,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,(R Z5682 u103 103),Z1956,Z1956⟩,⟨Z2677,(R (R (R Z6763 u10 10) u64 64) u128 128),Z2677,Z2677⟩,⟨Z3620,Z7741,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4272,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1394,Z5448,Z1394,Z1394⟩,⟨Z2223,(R Z5825 u103 103),Z2223,Z2223⟩,⟨(R (R Z2888 u88 88) u128 128),Z6965,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4468 u90 90),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1592 93),Z5531,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2385 45),Z6132,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3054,(R (R Z7204 u10 10) u28 28),Z3054,Z3054⟩⟩,⟨⟨Z962,(R Z4643 u103 103),Z962,Z962⟩,⟨Z1840,(R Z5619 u90 90),Z1840,Z1840⟩,⟨(R u49 Z2576 49),Z6632,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3361,(R (R Z7538 u64 64) u128 128),Z3361,Z3361⟩⟩,⟨⟨Z1140,Z5364,Z1140,Z1140⟩,⟨Z1975,Z5711,Z1975,Z1975⟩,⟨Z2749,(R Z6837 u28 28),Z2749,Z2749⟩,⟨Z3707,Z7771,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,Z7808,(R u65 Z22 65)⟩,⟨Z1194,Z5388,Z1194,Z1194⟩,⟨(R u8 Z2040 8),Z5742,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2779,(R (R Z6868 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z226 65),Z4332,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1464 u76 76),(R Z5473 u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u12 Z2249 12),Z5860,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2961,Z7011,Z2961,Z2961⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4531,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1750,Z5554,Z1750,Z1750⟩,⟨Z2472,Z6260,Z2472,Z2472⟩,⟨(R Z3101 u128 128),(R Z7250 u10 10),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u24 Z996 24),Z4708,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1864,(R Z5646 u90 90),Z1864,Z1864⟩,⟨Z2626,(R Z6714 u10 10),Z2626,Z2626⟩,⟨Z3488,(R Z7689 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5413,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z2082 u72 72),Z5781,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2815,(R (R Z6900 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z296 u72 72),Z4368,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5497,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5968,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3009,(R (R (R Z7052 u10 10) u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4574,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z5580,Z1800,Z1800⟩,⟨(R u113 Z2514 113),(R Z6512 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3183 u46 46),(R (R (R Z7286 u10 10) u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z1036 u88 88),Z5317,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨Z2665,(R Z6750 u10 10),Z2665,Z2665⟩,⟨Z3574,(R Z7715 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1330 u10 10) u28 28),(R Z5433 u90 90),(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,⟨Z2198,Z5806,Z2198,Z2198⟩,⟨Z2846,Z6923,Z2846,Z2846⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4440 u90 90) u103 103),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u29 Z1554 29),(R (R Z5513 u90 90) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2320 109),Z6072,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3041,Z7145,Z3041,Z3041⟩⟩,⟨⟨(R Z930 u90 90),Z4612,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1827,(R Z5602 u90 90),Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z6576,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3260 u128 128),Z7371,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u24 Z1099 24),(R (R Z5344 u90 90) u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1963,Z5694,Z1963,Z1963⟩,⟨(R u49 Z2682 49),Z6799,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3642,Z7745,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z4292,Z141,Z141⟩,⟨Z1402,Z5454,Z1402,Z1402⟩,⟨Z2230,(R Z5829 u103 103),Z2230,Z2230⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z6985 u28 28),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z512,Z4474,Z512,Z512⟩,⟨Z1606,Z5536,Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z6148,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7218 u10 10),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z970,Z4675,Z970,Z970⟩,⟨Z1848,(R Z5623 u90 90),Z1848,Z1848⟩,⟨(R u49 Z2586 49),Z6648,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3395,(R (R Z7551 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R Z1144 u88 88),Z5369,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1987,Z5715,Z1987,Z1987⟩,⟨Z2755,Z6841,Z2755,Z2755⟩,⟨Z3715,(R (R Z7775 u64 64) u128 128),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3808,(R (R Z7817 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z1198 u88 88),(R Z5393 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u8 Z2046 8),Z5749,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2783,(R (R Z6882 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z239 65),(R Z4340 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1477 29),Z5478,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u42 Z2254 42),Z5864,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z2968,Z7016,Z2968,Z2968⟩⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),Z4539,(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1760 u106 106),(R Z5562 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2482 u128 128),Z6284,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3105,(R Z7258 u10 10),Z3105,Z3105⟩⟩,⟨⟨Z1005,Z4716,Z1005,Z1005⟩,⟨Z1868,(R Z5650 u90 90),Z1868,Z1868⟩,⟨Z2649,Z6724,Z2649,Z2649⟩,⟨Z3500,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,Z5417,Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z5785,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2822,(R (R Z6906 u10 10) u28 28),Z2822,Z2822⟩⟩,⟨⟨Z300,Z4384,Z300,Z300⟩,⟨(R u29 Z1504 29),Z5501,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2302 45),Z6004,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3023,(R (R Z7067 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4580,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u103 103),Z5585,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3207 u128 128),(R (R Z7331 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z1040 u88 88),Z5323,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1940,(R Z5672 u103 103),Z1940,Z1940⟩,⟨Z2669,(R Z6755 u10 10),Z2669,Z2669⟩,⟨Z3591,(R (R (R Z7726 u28 28) u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4254,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1376,(R Z5438 u90 90),Z1376,Z1376⟩,⟨Z2206,Z5810,Z2206,Z2206⟩,⟨(R u24 Z2853 24),Z6952,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4451 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1566 29),(R Z5518 u90 90),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6088,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3045,(R (R Z7166 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R Z934 u90 90),Z4620,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1831,(R Z5607 u90 90),Z1831,Z1831⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3319,(R Z7490 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u24 Z1111 24),(R Z5350 u90 90),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1967,Z5699,Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z6811,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3656,(R (R Z7753 u64 64) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4306,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1408,Z5459,Z1408,Z1408⟩,⟨Z2236,(R Z5833 u103 103),Z2236,Z2236⟩,⟨(R u113 Z2928 113),Z6992,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z538 u15 15),Z4495,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5540,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6164,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3080,(R Z7224 u10 10),Z3080,Z3080⟩⟩,⟨⟨Z980,Z4686,Z980,Z980⟩,⟨Z1852,(R (R Z5628 u90 90) u103 103),Z1852,Z1852⟩,⟨(R u49 Z2590 49),Z6660,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3428,Z7589,Z3428,Z3428⟩⟩,⟨⟨Z1148,Z5373,Z1148,Z1148⟩,⟨Z2000,Z5721,Z2000,Z2000⟩,⟨Z2763,Z6848,Z2763,Z2763⟩,⟨Z3738,Z7785,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3816,(R (R Z7831 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5404,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2067,Z5756,Z2067,Z2067⟩,⟨Z2796,Z6887,Z2796,Z2796⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z4351,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u93 Z1486 93),(R Z5483 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2260 12),Z5868,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2994 u90 90),(R (R Z7026 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4548,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨(R u113 Z2506 113),Z6424,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7266 u10 10),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1019,Z4723,Z1019,Z1019⟩,⟨(R u45 Z1873 45),Z5654,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2653,(R Z6737 u28 28),Z2653,Z2653⟩,⟨Z3536,(R Z7703 u28 28),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1267 29),(R Z5423 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u42 Z2150 42),(R Z5791 u103 103),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R Z2836 u103 103),(R Z6910 u10 10),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4414,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5505,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2309 45),Z6020,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3030,(R (R Z7106 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z883,(R Z4591 u103 103),Z883,Z883⟩,⟨Z1819,(R (R Z5590 u90 90) u103 103),Z1819,Z1819⟩,⟨(R u49 Z2523 49),Z6548,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3228,(R Z7351 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u93 Z1070 93),Z5329,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1948 u46 46),Z5677,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2673,(R Z6759 u10 10),Z2673,Z2673⟩,⟨Z3614,Z7734,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4264 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1388,(R Z5442 u90 90),Z1388,Z1388⟩,⟨Z2212,Z5815,Z2212,Z2212⟩,⟨Z2869,Z6961,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z447 65),(R Z4459 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5522,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z6100 u64 64) u128 128),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3049,(R Z7181 u10 10),Z3049,Z3049⟩⟩,⟨⟨Z954,(R Z4631 u103 103),Z954,Z954⟩,⟨Z1835,(R Z5614 u90 90),Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z6616,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3333,(R Z7516 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z1128,Z5359,Z1128,Z1128⟩,⟨Z1971,Z5704,Z1971,Z1971⟩,⟨Z2731,(R Z6830 u28 28),Z2731,Z2731⟩,⟨Z3679,(R (R Z7765 u64 64) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4314,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1412,Z5463,Z1412,Z1412⟩,⟨Z2240,(R Z5837 u103 103),Z2240,Z2240⟩,⟨Z2942,(R (R Z7000 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u79 Z555 79),Z4508,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5545,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6196 u10 10),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3087,(R (R Z7240 u10 10) u28 28),Z3087,Z3087⟩⟩,⟨⟨Z985,Z4696,Z985,Z985⟩,⟨Z1856,(R Z5638 u90 90),Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3437,(R (R Z7604 u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨(R u24 Z1158 24),Z5379,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2030,(R Z5726 u103 103),Z2030,Z2030⟩,⟨Z2770,(R (R Z6855 u64 64) u128 128),Z2770,Z2770⟩,⟨Z3760,(R (R Z7796 u64 64) u128 128),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3767,Z7804,(R u65 Z19 65)⟩,⟨Z1190,Z5385,Z1190,Z1190⟩,⟨(R u8 Z2037 8),Z5739,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2775,Z6860,Z2775,Z2775⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4328,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5469,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u42 Z2245 42),Z5857,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u42 Z2952 42),Z7007,(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R Z4523 u103 103),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,⟨Z1712,Z5550,Z1712,Z1712⟩,⟨Z2466,(R Z6224 u10 10),Z2466,Z2466⟩,⟨Z3098,(R (R (R (R Z7247 u10 10) u28 28) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z992,Z4703,Z992,Z992⟩,⟨Z1861,(R Z5643 u90 90),Z1861,Z1861⟩,⟨(R u113 Z2615 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3455,(R (R Z7629 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R (R Z7842 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5410,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5775,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2805,Z6893,Z2805,Z2805⟩⟩,⟨⟨Z292,Z4362,Z292,Z292⟩,⟨(R u93 Z1493 93),Z5494,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2276,Z5956,Z2276,Z2276⟩,⟨Z2999,(R Z7045 u10 10),Z2999,Z2999⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4566,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1789,Z5577,Z1789,Z1789⟩,⟨(R u113 Z2511 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3158,(R Z7276 u10 10),Z3158,Z3158⟩⟩,⟨⟨Z1030,Z5313,Z1030,Z1030⟩,⟨(R u109 Z1905 109),Z5661,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2662,Z6745,Z2662,Z2662⟩,⟨Z3569,(R Z7710 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1316,Z5430,Z1316,Z1316⟩,⟨Z2189,Z5803,Z2189,Z2189⟩,⟨Z2841,(R Z6915 u10 10),Z2841,Z2841⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4430 u90 90),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1535 93),(R Z5510 u90 90),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2316 109),Z6040,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3035,Z7137,Z3035,Z3035⟩⟩,⟨⟨Z921,Z4604,Z921,Z921⟩,⟨Z1824,(R Z5598 u90 90),Z1824,Z1824⟩,⟨(R u49 Z2528 49),(R (R Z6567 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3237,Z7362,Z3237,Z3237⟩⟩,⟨⟨Z1091,Z5338,Z1091,Z1091⟩,⟨Z1957,(R Z5683 u103 103),Z1957,Z1957⟩,⟨Z2678,(R Z6768 u28 28),Z2678,Z2678⟩,⟨Z3632,Z7742,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4274,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1395,Z5449,Z1395,Z1395⟩,⟨Z2224,(R Z5826 u103 103),Z2224,Z2224⟩,⟨(R Z2889 u88 88),Z6966,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),Z4470,(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5532,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2393 45),Z6136,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3055,(R Z7208 u10 10),Z3055,Z3055⟩⟩,⟨⟨Z967,(R Z4644 u103 103),Z967,Z967⟩,⟨Z1845,(R Z5620 u90 90),Z1845,Z1845⟩,⟨(R u49 Z2577 49),Z6636,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3363,(R (R Z7545 u64 64) u128 128),Z3363,Z3363⟩⟩,⟨⟨Z1141,(R Z5365 u103 103),Z1141,Z1141⟩,⟨Z1976,Z5712,Z1976,Z1976⟩,⟨Z2750,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2750,Z2750⟩,⟨Z3708,Z7772,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R (R Z7811 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z1195 u88 88),Z5389,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u8 Z2043 8),Z5743,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2780,(R (R Z6873 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z227 65),Z4334,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1468 29),Z5475,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2251 12),Z5861,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u42 Z2962 42),Z7012,(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),Z4532,(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28)⟩,⟨Z1751,Z5555,Z1751,Z1751⟩,⟨(R u80 Z2474 80),Z6268,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3102,(R Z7251 u10 10),Z3102,Z3102⟩⟩,⟨⟨Z999,Z4709,Z999,Z999⟩,⟨Z1865,(R Z5647 u90 90),Z1865,Z1865⟩,⟨Z2628,(R Z6720 u28 28),Z2628,Z2628⟩,⟨Z3489,(R Z7690 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5414,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5782,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2817,(R Z6901 u10 10),Z2817,Z2817⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4372 u90 90),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1500,Z5498,Z1500,Z1500⟩,⟨(R (R Z2292 u76 76) u106 106),Z5980,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3011,Z7059,Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4575,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1811,Z5582,Z1811,Z1811⟩,⟨(R u113 Z2515 113),(R Z6516 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3202,(R (R (R Z7289 u10 10) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R Z1037 u88 88),Z5318,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1925,Z5668,Z1925,Z1925⟩,⟨Z2666,(R Z6751 u10 10),Z2666,Z2666⟩,⟨Z3575,(R Z7716 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1333 u10 10) u28 28),(R Z5434 u90 90),(R (R Z1333 u10 10) u28 28),(R (R Z1333 u10 10) u28 28)⟩,⟨Z2199,Z5807,Z2199,Z2199⟩,⟨(R u24 Z2847 24),Z6925,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4446 u90 90),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u29 Z1555 29),(R Z5515 u90 90),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),Z6076,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3042,(R (R Z7151 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R Z931 u90 90),Z4615,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1828,(R Z5604 u90 90),Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6584,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3261 u128 128),Z7375,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1102,(R Z5346 u90 90),Z1102,Z1102⟩,⟨Z1964,Z5696,Z1964,Z1964⟩,⟨Z2705,(R (R Z6805 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3644,Z7746,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4294,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1404,Z5455,Z1404,Z1404⟩,⟨Z2231,(R Z5830 u103 103),Z2231,Z2231⟩,⟨(R u49 Z2895 49),(R Z6987 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z515 12),Z4475,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5537,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2411 109),Z6152,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3076 u28 28),(R Z7219 u10 10),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z971,Z4676,Z971,Z971⟩,⟨Z1849,(R Z5624 u90 90),Z1849,Z1849⟩,⟨(R u49 Z2587 49),(R (R Z6651 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3401,(R (R Z7556 u64 64) u128 128),Z3401,Z3401⟩⟩,⟨⟨(R Z1145 u88 88),Z5370,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,Z5716,Z1996,Z1996⟩,⟨Z2756,Z6842,Z2756,Z2756⟩,⟨Z3716,Z7776,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R (R Z7822 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1199 u88 88),(R Z5394 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u8 Z2048 8),Z5750,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2785,(R (R Z6883 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R Z244 u77 77),Z4345,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5479,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z5865,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z2973,Z7017,Z2973,Z2973⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4543,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1761,(R Z5563 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2490 49),Z6288,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7259 u10 10),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u24 Z1008 24),Z4719,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1869,(R Z5651 u90 90),Z1869,Z1869⟩,⟨Z2650,(R (R Z6730 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3505,(R Z7697 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),(R Z5418 u90 90),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z5787,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2828,(R Z6907 u10 10),Z2828,Z2828⟩⟩,⟨⟨(R u8 Z310 8),Z4388,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1505 29),Z5502,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),Z6008,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3026,Z7085,Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4583,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,Z5586,Z1815,Z1815⟩,⟨(R u113 Z2519 113),Z6536,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3208 u128 128),(R Z7344 u28 28),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z1041 u88 88),Z5324,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1943,Z5674,Z1943,Z1943⟩,⟨Z2670,(R Z6756 u10 10),Z2670,Z2670⟩,⟨Z3593,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4256,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1380,(R Z5439 u90 90),Z1380,Z1380⟩,⟨Z2209,Z5811,Z2209,Z2209⟩,⟨(R u24 Z2856 24),Z6953,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4452 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1568 29),(R Z5519 u90 90),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z6092,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3046,(R (R Z7169 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z936,(R Z4625 u103 103),Z936,Z936⟩,⟨Z1832,(R Z5608 u90 90),Z1832,Z1832⟩,⟨(R u113 Z2554 113),(R (R Z6599 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3320,Z7492,Z3320,Z3320⟩⟩,⟨⟨Z1114,(R Z5351 u90 90),Z1114,Z1114⟩,⟨Z1968,Z5700,Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z6812,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3672,Z7757,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4308,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1409,Z5460,Z1409,Z1409⟩,⟨Z2237,(R Z5834 u103 103),Z2237,Z2237⟩,⟨(R u113 Z2933 113),Z6994,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4496,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5541,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z6168 u64 64) u128 128),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3081,(R (R (R Z7226 u10 10) u64 64) u128 128),Z3081,Z3081⟩⟩,⟨⟨Z982,Z4687,Z982,Z982⟩,⟨Z1853,(R (R Z5629 u90 90) u103 103),Z1853,Z1853⟩,⟨(R u49 Z2591 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3432,Z7591,Z3432,Z3432⟩⟩,⟨⟨(R u24 Z1149 24),Z5376,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2001,Z5722,Z2001,Z2001⟩,⟨Z2764,Z6849,Z2764,Z2764⟩,⟨Z3756,(R (R Z7786 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3818,(R (R Z7832 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5406,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2068,Z5757,Z2068,Z2068⟩,⟨Z2797,Z6888,Z2797,Z2797⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z4352,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u93 Z1488 93),(R Z5484 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2261 12),Z5869,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z2995 u90 90) u106 106),(R (R Z7030 u64 64) u128 128),(R (R Z2995 u90 90) u106 106),(R (R Z2995 u90 90) u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4551,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1770,Z5573,Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z6428,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7269 u10 10),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1023,Z4724,Z1023,Z1023⟩,⟨(R u45 Z1879 45),(R Z5655 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2654,Z6740,Z2654,Z2654⟩,⟨Z3545,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1292 93),Z5425,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u42 (R Z2158 u10 10) 42) u46 46),(R Z5792 u103 103),(R (R u42 (R Z2158 u10 10) 42) u46 46),(R (R u42 (R Z2158 u10 10) 42) u46 46)⟩,⟨(R Z2837 u103 103),(R Z6911 u10 10),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u8 Z354 8),Z4416,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1509 29),Z5506,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6024,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3031,(R Z7120 u28 28),Z3031,Z3031⟩⟩,⟨⟨Z894,(R Z4592 u103 103),Z894,Z894⟩,⟨Z1820,(R Z5592 u90 90),Z1820,Z1820⟩,⟨(R u49 Z2524 49),Z6552,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3232 u64 64),(R (R (R Z7352 u28 28) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z5330,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1951,Z5678,Z1951,Z1951⟩,⟨Z2674,(R Z6760 u10 10),Z2674,Z2674⟩,⟨Z3615,Z7735,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4266,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1390,Z5443,Z1390,Z1390⟩,⟨Z2217,Z5816,Z2217,Z2217⟩,⟨Z2872,Z6962,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z452 65),(R Z4462 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1583 93),(R Z5524 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2382,Z6108,Z2382,Z2382⟩,⟨Z3050,(R Z7182 u10 10),Z3050,Z3050⟩⟩,⟨⟨Z958,(R Z4632 u103 103),Z958,Z958⟩,⟨Z1836,(R Z5615 u90 90),Z1836,Z1836⟩,⟨(R u113 Z2558 113),Z6620,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3335,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z1131,Z5360,Z1131,Z1131⟩,⟨Z1972,Z5705,Z1972,Z1972⟩,⟨Z2734,(R Z6831 u28 28),Z2734,Z2734⟩,⟨Z3680,(R (R Z7767 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4316,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1444,Z5464,Z1444,Z1444⟩,⟨Z2241,Z5853,Z2241,Z2241⟩,⟨Z2946,Z7001,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z556 79),Z4514,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5546,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6208 u10 10),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3088,(R (R Z7241 u10 10) u28 28),Z3088,Z3088⟩⟩,⟨⟨Z986,Z4699,Z986,Z986⟩,⟨Z1857,(R Z5639 u90 90),Z1857,Z1857⟩,⟨(R u113 Z2605 113),Z6692,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3439,Z7607,Z3439,Z3439⟩⟩,⟨⟨Z1161,Z5380,Z1161,Z1161⟩,⟨Z2032,(R Z5728 u103 103),Z2032,Z2032⟩,⟨Z2771,Z6856,Z2771,Z2771⟩,⟨Z3762,Z7797,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30963 ok30963)
