import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 97318524477583) (lf 1080963973643681832) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750395977) (lf 1130538755930636302) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792527921232) (lf 114361557975096) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 40134926016521) (lf 6442778659) (lf 40134926016521) (lf 40134926016521)) (node (lf 93696104730989123407855654) (lf 9150548925446248644652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769417) (lf 1130537660177088582) (lf 66526963769417) (lf 66526963769417)) (lf 136905775538391)) (node (node (lf 98966046916740) (lf 1144031966183538774) (lf 98966046916740) (lf 98966046916740)) (node (lf 12685090993) (lf 9150503893848021368884) (lf 12685090993) (lf 12685090993)) (node (lf 16443613413) (lf 118756383326216) (lf 16443613413) (lf 16443613413)) (lf 1139548161054572732)) (node (node (lf 1035923583015338118) (lf 900819985864507408) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 1117004865827766348) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930637) (lf 1071957876316946488) (lf 68727060930637) (lf 68727060930637)) (lf 3359031))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 117654187327528) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 138000521674774) (lf 1728595) (lf 1728595)) (node (lf 1085497268139327664) (lf 114362497499206) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1155085) (lf 1135001675037114412) (lf 1155085) (lf 1155085)) (node (lf 1107986675685179542) (lf 8855247898978539700270) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810635) (lf 1130534364192292972) (lf 1810635) (lf 1810635)) (lf 9372063017957968363702)) (node (node (lf 5972877321) (lf 1144046259834699888) (lf 5972877321) (lf 5972877321)) (node (lf 125907840344261) (lf 9372062981116543303732) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 6789149493632830849036) (lf 6912794663) (lf 6912794663)) (lf 3195139)) (node (node (lf 1400875) (lf 1080976068271767568) (lf 1400875) (lf 1400875)) (node (lf 12175328511995280900106) (lf 9298276023513268551766) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104396091597) (lf 114359276273686) (lf 139104396091597) (lf 139104396091597)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 13086556176) (lf 13221601413) (lf 13221601413)) (node (lf 11363716799950966136882) (lf 6715398563727063498796) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426915254295) (lf 1130537658029604902) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121131109) (lf 135256305746036) (lf 8121131109) (lf 8121131109))) (node (node (lf 112161729912964) (lf 1080971125033140276) (lf 112161729912964) (lf 112161729912964)) (node (lf 16711622837) (lf 8855355985369596788782) (lf 16711622837) (lf 16711622837)) (node (lf 843877) (lf 96766956470280) (lf 843877) (lf 843877)) (lf 13872496542763149099064)) (node (node (lf 303139) (lf 138546786926608) (lf 303139) (lf 303139)) (node (lf 14430036103) (lf 8855401025763917086774) (lf 14430036103) (lf 14430036103)) (node (lf 66527500509225) (lf 82472901722126) (lf 66527500509225) (lf 66527500509225)) (lf 3408145)) (node (node (lf 90673421238057828838834188) (lf 1135043453861691408) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531386380) (lf 1130485978969063432) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856897071) (lf 118758262374436) (lf 62129856897071) (lf 62129856897071)) (lf 3391829))) (node (node (node (lf 9597689991) (lf 138546787147792) (lf 9597689991) (lf 9597689991)) (node (lf 6936804533563976614036) (lf 819749696624312364) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108004270018969750) (lf 1130531062167699512) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1117027414004498612)) (node (node (lf 44531361882121) (lf 1144024269602144328) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548349) (lf 9298276001523035996206) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 972874285662797832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1121530463204868280)) (node (node (lf 125906229502117) (lf 918829986595848208) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 8855401035659521736776) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117020816129425608) (lf 10067542038) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3227941)) (node (node (lf 8707709976289488486564) (lf 95663954444328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027415751) (lf 1130494775330652172) (lf 14027415751) (lf 14027415751)) (node (lf 16040943791) (lf 1062950678941237304) (lf 16040943791) (lf 16040943791)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 918844280247222312) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 16845766804) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074449) (lf 130854232637496) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 109960357789828) (lf 131954482479144) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730988573316399126) (lf 1116987273641721900) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564376776) (lf 16846028880) (lf 14564376776) (lf 14564376776)) (lf 140204444672183)) (node (node (lf 3691175955) (lf 136352529055840) (lf 3691175955) (lf 3691175955)) (node (lf 12617973936) (lf 8855401024664405458996) (lf 12617973936) (lf 12617973936)) (node (lf 16443547813) (lf 792711609138135052) (lf 16443547813) (lf 16443547813)) (lf 69826975227999)) (node (node (lf 22542605918217) (lf 1080963973643681808) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 9298239989218691383372) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016824881924623630630988) (lf 13154549828) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3506487))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 12282405043) (lf 1144031961552699432) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1130531059885998102) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 127557308317776) (lf 16443662515) (lf 16443662515))) (node (node (lf 5167521805) (lf 878300895061114926) (lf 5167521805) (lf 5167521805)) (node (lf 3825655861) (lf 7379517380278345973806) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 16846274670) (lf 2056395) (lf 2056395)) (lf 9372058511608756486326)) (node (node (lf 153937533648904) (lf 1144052852273938467) (lf 153937533648904) (lf 153937533648904)) (node (lf 918844288368394372) (lf 900819987475267638) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257831) (lf 972874285931233292) (lf 15638257831) (lf 15638257831)) (lf 3416479)) (node (node (lf 7181033515) (lf 117654187327504) (lf 7181033515) (lf 7181033515)) (node (lf 1925323) (lf 1135039055815114848) (lf 1925323) (lf 1925323)) (node (lf 139104127590573) (lf 135249997512726) (lf 139104127590573) (lf 139104127590573)) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 107214597963792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973740181) (lf 8855220876281263800364) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 138001998282822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389566517)) (node (node (lf 9961448974183116652550) (lf 900827140072210486) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1007677) (lf 963865984212058158) (lf 1007677) (lf 1007677)) (node (lf 1925349) (lf 82472499068936) (lf 1925349) (lf 1925349)) (lf 136905775456473)) (node (node (lf 1351843) (lf 819749693805658128) (lf 1351843) (lf 1351843)) (node (lf 48933166964805) (lf 1080963973644025910) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751456828358694338600) (lf 972874286065451022) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408153)) (node (node (lf 130304007577771) (lf 900814488306286632) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 1130511267736879112) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361578709332567834670) (lf 972874287676063782) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3408215))) (node (node (node (lf 10134610055) (lf 94560953106467) (lf 10134610055) (lf 10134610055)) (node (lf 9002857884217955877012) (lf 7896107278036934131756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901719) (lf 1130538758749208632) (lf 8120901719) (lf 8120901719)) (lf 66528440377431)) (node (node (lf 1225023080250851336) (lf 1080976068271767619) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 499757) (lf 7896026217641687826484) (lf 499757) (lf 499757)) (node (lf 7047258181) (lf 11812274184) (lf 7047258181) (lf 7047258181)) (lf 2072827)) (node (node (lf 1026915284114751620) (lf 1116988373152940048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1135017065582428232) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 96768164528166) (lf 16040960235) (lf 16040960235)) (lf 3227943)) (node (node (lf 8707709976289488437388) (lf 819754091852234792) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027382927) (lf 1130512367516958732) (lf 14027382927) (lf 14027382927)) (node (lf 17114718383) (lf 1044949474571255888) (lf 17114718383) (lf 17114718383)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 1071953480082833550) (lf 1117002666804314152) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62127843385361) (lf 138003206013016) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057856689) (lf 108864805060676) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13422895236) (lf 139651063988264) (lf 13422895236) (lf 13422895236)) (node (lf 135802102669479) (lf 9298239971626505338924) (lf 135802102669479) (lf 135802102669479)) (node (lf 16644776136) (lf 1130537661385048152) (lf 16644776136) (lf 16644776136)) (lf 140204310421719)) (node (node (lf 14429642899) (lf 138551552344160) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 1080962874132398132) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 828743704692326412) (lf 7449944167) (lf 7449944167)) (lf 14093884496544365527102)) (node (node (lf 57727112241161) (lf 963880277192015888) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 9372081008709192351820) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873101) (lf 1108004265522020440) (lf 132507057873101) (lf 132507057873101)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 16308953267) (lf 139646433230888) (lf 16308953267) (lf 16308953267)) (node (lf 7852466245) (lf 16845668388) (lf 7852466245) (lf 7852466245)) (node (lf 9224480056519836713138) (lf 129756868477016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81000834017446539126980612) (lf 107214061436974) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8120639543) (lf 9297978763947629002798) (lf 8120639543) (lf 8120639543)) (node (lf 6510338135) (lf 6051162634893771505672) (lf 6510338135) (lf 6510338135)) (lf 66528440295513)) (node (node (lf 153937533927432) (lf 95660598951952) (lf 153937533927432) (lf 153937533927432)) (node (lf 1630279) (lf 9371846809433940754486) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 107761535320076) (lf 16577781959) (lf 16577781959)) (lf 3178761)) (node (node (lf 11745452171) (lf 1144031961552699408) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162635) (lf 1144052852273938528) (lf 59928820162635) (lf 59928820162635)) (node (lf 9298240007368016167084) (lf 828759099465728036) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260747))) (node (node (node (lf 2617319431) (lf 117660831105040) (lf 2617319431) (lf 2617319431)) (node (lf 134702322573461) (lf 7527082324569524437036) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 138004548419692) (lf 119311441649815) (lf 119311441649815)) (lf 139104664576181)) (node (node (lf 1171595) (lf 1135014320695902262) (lf 1171595) (lf 1171595)) (node (lf 11585104751533025017898) (lf 9371909855430677545006) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1925351) (lf 90169080578056) (lf 1925351) (lf 1925351)) (lf 136905641238713)) (node (node (lf 1351717) (lf 94564442800144) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 9150666024534118629430) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 7969930266636251168782) (lf 132506789404873) (lf 132506789404873)) (lf 3375389)) (node (node (lf 103915728511141) (lf 1080958476085461032) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 1130531058946473992) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192090799) (lf 7674674288259443916838) (lf 132507192090799) (lf 132507192090799)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 107214597963816) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508531) (lf 7896125292435443646508) (lf 65424767508531) (lf 65424767508531)) (node (lf 66526426882121) (lf 1130522266879852612) (lf 66526426882121) (lf 66526426882121)) (lf 66528440148023)) (node (node (lf 12013707411) (lf 1144026463994478659) (lf 12013707411) (lf 12013707411)) (node (lf 1548461) (lf 7527172400960118521908) (lf 1548461) (lf 1548461)) (node (lf 7315693605) (lf 101164197019656) (lf 7315693605) (lf 7315693605)) (lf 2072701)) (node (node (lf 56628540203047) (lf 900818886352863248) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147973) (lf 9372062992111659581512) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 101166882127928) (lf 16040943787) (lf 16040943787)) (lf 3457325)) (node (node (lf 61026049777679) (lf 98962489376808) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681615) (lf 1130537656284774412) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946257) (lf 15570698344) (lf 62129856946257) (lf 62129856946257)) (lf 3178857)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 16174686383) (lf 1080976068271767592) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 138005085061236) (lf 16174948557) (lf 16174948557)) (node (lf 1085498367919587504) (lf 127556503011396) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9597722763) (lf 94568939520044) (lf 9597722763) (lf 9597722763)) (node (lf 135801968320663) (lf 9372080991117006307372) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 1130534363923857512) (lf 680011) (lf 680011)) (lf 140204310323383)) (node (node (lf 14429905047) (lf 1117024662070427760) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 9150666023434607001652) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 82472767504396) (lf 7449927751) (lf 7449927751)) (lf 17114808558)) (node (node (lf 57728185999369) (lf 1135017065582231568) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262138234951729288) (lf 1144031961552781398) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307900154029) (lf 16375775348) (lf 130307900154029) (lf 130307900154029)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (node (lf 31339638579237) (lf 1135043453861691432) (lf 31339638579237) (lf 31339638579237)) (node (lf 186924762071108) (lf 1130512369261789222) (lf 186924762071108) (lf 186924762071108)) (node (lf 8389566579) (lf 134155988795496) (lf 8389566579) (lf 8389566579))) (node (node (lf 112159649513604) (lf 900827139937992756) (lf 112159649513604) (lf 112159649513604)) (node (lf 8120639529) (lf 8855337970971087274030) (lf 8120639529) (lf 8120639529)) (node (lf 1585320401457315920) (lf 792711608869699592) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 66527500640313)) (node (node (lf 19059408908) (lf 117653515862032) (lf 19059408908) (lf 19059408908)) (node (lf 14430052551) (lf 9150503894947532996662) (lf 14430052551) (lf 14430052551)) (node (lf 1908841) (lf 118756651761676) (lf 1908841) (lf 1908841)) (lf 3326221)) (node (node (lf 59926403915789) (lf 139646433230864) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 9372081032898448162936) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007367613317292) (lf 9076626836764408348708) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490125))) (node (node (node (lf 4764852231) (lf 131948912074768) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025301) (lf 9150395803058917769260) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 2056368) (lf 135804116066455) (lf 135804116066455)) (lf 139104664461493)) (node (node (lf 1433743) (lf 109964249792584) (lf 1433743) (lf 1433743)) (node (lf 1466539) (lf 1144009971320225838) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 8560036922513145774088) (lf 1925315) (lf 1925315)) (lf 1121531563521933496)) (node (node (lf 55528894341157) (lf 1144008871808172048) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 918844281589432392) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835899593) (lf 96767090786326) (lf 136904835899593) (lf 136904835899593)) (lf 3490077)) (node (node (lf 130304007577741) (lf 819750793317302312) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 1130538755527983112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734831) (lf 118758396592166) (lf 17114734831) (lf 17114734831)) (lf 3375457))) (node (node (node (lf 1140924421) (lf 109964249595944) (lf 1140924421) (lf 1140924421)) (node (lf 30239992635415) (lf 9298077842039919706156) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967257) (lf 1130537660042870852) (lf 8120967257) (lf 8120967257)) (lf 69826975162423)) (node (node (lf 945853788350218387) (lf 1080981571400237142) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16980091053) (lf 9371846808334429126708) (lf 16980091053) (lf 16980091053)) (node (lf 15906709733) (lf 108860778528776) (lf 15906709733) (lf 15906709733)) (lf 139104664527069)) (node (node (lf 100617059360903) (lf 1080962874132037648) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 9150548943038434689100) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478797) (lf 134152230961268) (lf 68726792478797) (lf 68726792478797)) (lf 3457327)) (node (node (lf 11142328850567594819598) (lf 900819985864507432) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130855844003982) (lf 1130522263255973902) (lf 130855844003982) (lf 130855844003982)) (node (lf 1657386792662171752) (lf 16510222454) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195245))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 131403519221927) (lf 1116992771199516712) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418185) (lf 16845488142) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 118759604551736) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 4899282953) (lf 10939531304) (lf 4899282953) (lf 4899282953)) (node (lf 93696104730989123407855638) (lf 9298122878036193493036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 1130538759688732742) (lf 6510288969) (lf 6510288969)) (lf 136905775538359)) (node (node (lf 98966046916740) (lf 131952334995552) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548473) (lf 9298077846437966217268) (lf 1548473) (lf 1548473)) (node (lf 15906676933) (lf 127552476479496) (lf 15906676933) (lf 15906676933)) (lf 1139548160517701820)) (node (node (lf 1035927981061849222) (lf 918834384642424848) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 1135019264605683788) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930605) (lf 12349243448) (lf 68727060930605) (lf 68727060930605)) (lf 3408183))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 3557187603) (lf 1080981565829988392) (lf 3557187603) (lf 3557187603)) (node (lf 712787) (lf 1130504671606538262) (lf 712787) (lf 712787)) (node (lf 7986913395) (lf 118760544075846) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140957195) (lf 1135014320024813612) (lf 1140957195) (lf 1140957195)) (node (lf 1107986125593821334) (lf 9150395804158429397038) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056413) (lf 1130537662727225452) (lf 2056413) (lf 2056413)) (lf 9372063017957968232630)) (node (node (lf 5973155863) (lf 1135043453861691459) (lf 5973155863) (lf 5973155863)) (node (lf 112713432342661) (lf 9372080995515052818484) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 91268860657676) (lf 16040927463) (lf 16040927463)) (lf 3219847)) (node (node (lf 3154485291) (lf 1117004865827602448) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 9372062999808240975958) (lf 1679563) (lf 1679563)) (node (lf 139104396091565) (lf 118757322850326) (lf 139104396091565) (lf 139104396091565)) (lf 3211591))) (node (node (node (lf 11074183301) (lf 107213926793232) (lf 11074183301) (lf 11074183301)) (node (lf 11363716799950764785700) (lf 7527055302971760164908) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 65426780905495) (lf 16845684774) (lf 65426780905495) (lf 65426780905495)) (lf 8121131061)) (node (node (lf 1171471) (lf 1116991674574110772) (lf 1171471) (lf 1171471)) (node (lf 136351858475188) (lf 9150503890549486485550) (lf 136351858475188) (lf 136351858475188)) (node (lf 942187) (lf 828743704423890952) (lf 942187) (lf 942187)) (lf 136905775554793)) (node (node (lf 319523) (lf 139646432772112) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 9150548930943806783542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820872) (lf 792724803412082702) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3457297)) (node (node (lf 11068532865973856010252) (lf 1144050653250650128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306155323595) (lf 1130494775062216712) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574767) (lf 127554355527716) (lf 69826572574767) (lf 69826572574767)) (lf 3424597))) (node (node (node (lf 10134560903) (lf 138551552344080) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759972) (lf 9297978762848117375020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 1130533261190987832) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1135041812513980596)) (node (node (lf 1224988445433233416) (lf 963882483530252364) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4094074925) (lf 9372062977818008420398) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 1044931879700856840) (lf 1876069) (lf 1876069)) (lf 2056315)) (node (node (lf 125905692565637) (lf 963865983540641808) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 9371909869724328706120) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621465800) (lf 96768030310436) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3309861)) (node (node (lf 8707655931444491223180) (lf 1116988373152940072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730827) (lf 96766419492876) (lf 16040730827) (lf 16040730827)) (node (lf 17114718439) (lf 12349472824) (lf 17114718439) (lf 17114718439)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 792729753094504590) (lf 963880277192015912) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 62127843418129) (lf 138001058529336) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074417) (lf 134152767569976) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 109960357789828) (lf 136347495456808) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957911) (lf 1135001672419639340) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644776150) (lf 1130531064315183192) (lf 16644776150) (lf 16644776150)) (lf 136905775440087)) (node (node (lf 3691175943) (lf 138546787385379) (lf 3691175943) (lf 3691175943)) (node (lf 565315) (lf 9150548929844295155764) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 738671712144752652) (lf 15369543845) (lf 15369543845)) (lf 14093884496544902529118)) (node (node (lf 57727112241189) (lf 1135007169977434128) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 9372026965513663807564) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016382146554406048989228) (lf 13288767558) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359035))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 131948912312360) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 1130533258909286422) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 134154378182736) (lf 16577880275) (lf 16577880275))) (node (node (lf 42334217707533) (lf 878301994572759086) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524279136309) (lf 7527091332868290822190) (lf 66524279136309) (lf 66524279136309)) (node (lf 137453719142602) (lf 1130538762775740532) (lf 137453719142602) (lf 137453719142602)) (lf 2039929)) (node (node (lf 153937533927446) (lf 1144052852273938499) (lf 153937533927446) (lf 153937533927446)) (node (lf 8412634141899923931268) (lf 8855337975369133785142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 11812306956) (lf 16577847527) (lf 16577847527)) (lf 3449251)) (node (node (lf 11745468587) (lf 1080981565829988368) (lf 11745468587) (lf 11745468587)) (node (lf 1663115) (lf 1144046255204073568) (lf 1663115) (lf 1663115)) (node (lf 130307497500845) (lf 792724804888477732) (lf 130307497500845) (lf 130307497500845)) (lf 3342663))) (node (node (node (lf 1105927) (lf 109964249595920) (lf 1105927) (lf 1105927)) (node (lf 134702591025331) (lf 9150368781461153497132) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415315) (lf 138002669371472) (lf 135804250415315) (lf 135804250415315)) (lf 112434676557187077582389300)) (node (node (lf 1215980696489771014) (lf 918841538581725238) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 516147) (lf 8855401021365870575662) (lf 516147) (lf 516147)) (node (lf 1990885) (lf 6125057697579801018376) (lf 1990885) (lf 1990885)) (lf 136905775456441)) (node (node (lf 1368227) (lf 900814488306286608) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 1116992771199860790) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487591464) (lf 11812323342) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424537)) (node (node (lf 95119232770189) (lf 918828887084204072) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1130512367248523272) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666995246) (lf 1044931881714122790) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 94568939094056) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424645268) (lf 900814489917128748) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 729175) (lf 12349038648) (lf 729175) (lf 729175)) (lf 66528440377399)) (node (node (lf 1225023080250834952) (lf 1080976073842098252) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8389107757) (lf 819754094670823476) (lf 8389107757) (lf 8389107757)) (node (lf 7047258149) (lf 7674674271766769500168) (lf 7047258149) (lf 7047258149)) (lf 2089211)) (node (node (lf 1026919682161262724) (lf 1135002771930857488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745161) (lf 1144024264971386952) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 828753600833847334) (lf 15906726091) (lf 15906726091)) (lf 3309863)) (node (node (lf 1433647) (lf 900818886352863272) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 1130522263121756172) (lf 16040730767) (lf 16040730767)) (node (lf 9372026984762366017710) (lf 13960085584) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3277175) (lf 1138823) (lf 1138823)) (node (lf 1071952929991475342) (lf 1135017065582231592) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192721) (lf 138004279754856) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 8560226106682844512324) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1006739467) (lf 878297596391964716) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669463) (lf 9372026947921477763116) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 1130538760896692312) (lf 778323) (lf 778323)) (lf 140204310421687)) (node (node (lf 118209782145171) (lf 139646433230915) (lf 118209782145171) (lf 118209782145171)) (node (lf 1614019) (lf 1116991671688233012) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 936830095749414924) (lf 7986815079) (lf 7986815079)) (lf 115457101795695841518534718)) (node (node (lf 31338833158153) (lf 109957605818384) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769540) (lf 1080981565830070358) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057873069) (lf 14496727128) (lf 132507057873069) (lf 132507057873069)) (lf 3522875))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 16308920467) (lf 1117024657037197352) (lf 16308920467) (lf 16308920467)) (node (lf 186922882973764) (lf 138000521805862) (lf 186922882973764) (lf 186922882973764)) (node (lf 2007157) (lf 130856380121176) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835723) (lf 1116999921649516590) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825639465) (lf 7527172397661583638574) (lf 3825639465) (lf 3825639465)) (node (lf 8523620447) (lf 792710509358055432) (lf 8523620447) (lf 8523620447)) (lf 66528440295481)) (node (node (lf 19059408908) (lf 100059182333968) (lf 19059408908) (lf 19059408908)) (node (lf 12027736550504451858498) (lf 7896125297933001785398) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781927) (lf 108861046964236) (lf 16577781927) (lf 16577781927)) (lf 3211529)) (node (node (lf 15772016811) (lf 131948912312336) (lf 15772016811) (lf 15772016811)) (node (lf 42336231399437) (lf 9298276037806919712880) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855504637150434525356) (lf 972874287541846052) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3293515))) (node (node (node (lf 4764803079) (lf 10939531280) (lf 4764803079) (lf 4764803079)) (node (lf 103916265447589) (lf 7896017206044386557996) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 138004682637422) (lf 135804250415255) (lf 135804250415255)) (lf 139104933028069)) (node (node (lf 11745222795) (lf 918844288233209928) (lf 11745222795) (lf 11745222795)) (node (lf 1548467) (lf 1080959575597514798) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 792724803009429512) (lf 1990887) (lf 1990887)) (lf 136905641107641)) (node (node (lf 29140078370853) (lf 1080958476085461008) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745223) (lf 9298239977124063477814) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835915977) (lf 114358739402766) (lf 136904835915977) (lf 136904835915977)) (lf 3391773)) (node (node (lf 97318390243469) (lf 1116987273641295912) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 1130533257969762312) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735783) (lf 101166210285606) (lf 140203907735783) (lf 140203907735783)) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 109955994943523) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772698647) (lf 918828888426643500) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 1130531062973005892) (lf 5973401673) (lf 5973401673)) (lf 69826975260759)) (node (node (lf 12013723795) (lf 1144026468625399884) (lf 12013723795) (lf 12013723795)) (node (lf 2072765) (lf 900818887963639860) (lf 2072765) (lf 2072765)) (node (lf 7852564549) (lf 7674728314962298044424) (lf 7852564549) (lf 7852564549)) (lf 1711436586065756220)) (node (node (lf 88859811084653856798556166) (lf 918833285130780688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 9372081006510169096264) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 114361021661264) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506477)) (node (node (lf 11142112669538808283150) (lf 1116991671687872552) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040648847) (lf 9396248588) (lf 16040648847) (lf 16040648847)) (node (lf 62129856913489) (lf 15839133804) (lf 62129856913489) (lf 62129856913489)) (lf 3211625)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 16174686381) (lf 1117004865827602472) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 138005219278966) (lf 16174948553) (lf 16174948553)) (node (lf 8892402629997261095088) (lf 129755526299716) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11476770955) (lf 107213927219244) (lf 11476770955) (lf 11476770955)) (node (lf 828762948696850582) (lf 7527082325669036064814) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1007699) (lf 1130537662458789992) (lf 1007699) (lf 1007699)) (lf 140204310192311)) (node (node (lf 118209782145159) (lf 1135039055815114819) (lf 118209782145159) (lf 118209782145159)) (node (lf 1613893) (lf 9298239976024551850036) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 792723703766220812) (lf 7449927719) (lf 7449927719)) (lf 140204511772910)) (node (node (lf 10920724715757726105608) (lf 1144024264971190288) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8560262142083443769480) (lf 9150666042126304673878) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104396091621) (lf 91269531746326) (lf 139104396091621) (lf 139104396091621)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 1144050653250650152) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 1130522264866586662) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 135255500439656) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 918828891447050372) (lf 918841538447507508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416639157) (lf 9371846805035894243374) (lf 12416639157) (lf 12416639157)) (node (lf 193520556818520) (lf 78074452492296) (lf 193520556818520) (lf 193520556818520)) (lf 13872496543863466033208)) (node (node (lf 19059408908) (lf 6442778640) (lf 19059408908) (lf 19059408908)) (node (lf 15503794375) (lf 9298077847537477845046) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 127552744914956) (lf 66528037642313) (lf 66528037642313)) (lf 3162383)) (node (node (lf 11068316684945203691532) (lf 1117024657037197328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551661581) (lf 1130480481410842632) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 101166076067876) (lf 1957999) (lf 1957999)) (lf 3178833))) (node (node (node (lf 2617434119) (lf 131954482479120) (lf 2617434119) (lf 2617434119)) (node (lf 103915996881045) (lf 9297969755648862617644) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068102) (lf 1130511270958104632) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1135043461982863588)) (node (node (lf 9346855575561) (lf 1080973874818842696) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056371) (lf 9150666020136072118318) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 91268592222216) (lf 1925283) (lf 1925283)) (lf 1121531563521802424)) (node (node (lf 88255274378863047984037892) (lf 810743593928343568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 8855355999663247949896) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803273) (lf 828744804740825110) (lf 136905372803273) (lf 136905372803273)) (lf 3522845)) (node (node (lf 130304812884133) (lf 900815587817930792) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 16845438984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735727) (lf 127554489745446) (lf 140203907735727) (lf 140203907735727)) (lf 3408225))) (node (node (node (lf 22541129293829) (lf 112155286634531) (lf 22541129293829) (lf 22541129293829)) (node (lf 65424633258023) (lf 9371864818334892130348) (lf 65424633258023) (lf 65424633258023)) (node (lf 794713) (lf 1130538759554515012) (lf 794713) (lf 794713)) (lf 69826975031351)) (node (node (lf 98966046916740) (lf 1135024762163740739) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228309039) (lf 7896125296833490157620) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 7969930263337716285448) (lf 16443580645) (lf 16443580645)) (lf 139104664527037)) (node (node (lf 127005875364007) (lf 1116991671687872528) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125705) (lf 9298122895628379537484) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478765) (lf 1441940) (lf 68726792478765) (lf 68726792478765)) (lf 3375413)) (node (node (lf 97318524510375) (lf 918834384642424872) (lf 97318524510375) (lf 97318524510375)) (node (lf 130855843971214) (lf 1130531059349127182) (lf 130855843971214) (lf 130855843971214)) (node (lf 13577312605488510992464) (lf 107764488110136) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3244397))))) (node (node (node (node (node (lf 286727) (lf 3375473) (lf 286727) (lf 286727)) (node (lf 96218744414351) (lf 1135007169977434152) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388905489) (lf 137998776827926) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107217) (lf 127555697705016) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 79791760605864921497911300) (lf 6442999848) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93696104703966975552176150) (lf 9371909854331165917228) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120967257) (lf 16845946950) (lf 8120967257) (lf 8120967257)) (lf 140204444672231)) (node (node (lf 12080816260) (lf 131954482479200) (lf 12080816260) (lf 12080816260)) (node (lf 1548465) (lf 9371864822732938641460) (lf 1548465) (lf 1548465)) (node (lf 15906676901) (lf 130851011411976) (lf 15906676901) (lf 15906676901)) (lf 9335178535360133824700)) (node (node (lf 8486322024707295297670) (lf 963870381587218448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906181) (lf 1144026463994642508) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 891820488291565636) (lf 62129722466349) (lf 62129722466349)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7717953587) (lf 1117010363385823272) (lf 7717953587) (lf 7717953587)) (node (lf 679955) (lf 1130511268676403222) (lf 679955) (lf 679955)) (node (lf 16577896691) (lf 127556637229126) (lf 16577896691) (lf 16577896691))) (node (node (lf 3020005387) (lf 1144008871808172067) (lf 3020005387) (lf 3020005387)) (node (lf 1515577) (lf 9297969756748374245422) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 16846258284) (lf 1728715) (lf 1728715)) (lf 9150697582724241866934)) (node (node (lf 5973155849) (lf 1135043458626453624) (lf 5973155849) (lf 5973155849)) (node (lf 125907840311429) (lf 7527172402059630149686) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577798375) (lf 828759097855115276) (lf 16577798375) (lf 16577798375)) (lf 3293443)) (node (node (lf 3020251147) (lf 1135019264605519888) (lf 3020251147) (lf 3020251147)) (node (lf 15772262603) (lf 9372081014206750490710) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 127553416003606) (lf 132507057627309) (lf 132507057627309)) (lf 3227975))) (node (node (node (lf 13221666949) (lf 107214061027344) (lf 13221666949) (lf 13221666949)) (node (lf 11363716799950966136868) (lf 7895990184446622285868) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 103367511432038939215151174) (lf 138001058758712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8389566565)) (node (node (lf 25839664226315) (lf 1135014320561684532) (lf 25839664226315) (lf 25839664226315)) (node (lf 516157) (lf 9298077843139431333934) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 972858892500008968) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 136905775554777)) (node (node (lf 352291) (lf 783720896249823248) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 9298122883533751631926) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 91268994875406) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522833)) (node (node (lf 97318390292645) (lf 1144052852273938448) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 138000521560072) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324271) (lf 134151425392676) (lf 69826438324271) (lf 69826438324271)) (lf 3539285))) (node (node (node (lf 11208302727) (lf 139646432993296) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759956) (lf 9371765739143089799212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1130534360702631992) (lf 1777753) (lf 1777753)) (lf 1135043461982748852)) (node (node (lf 10035389073414974177288) (lf 112161125564492) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 499765) (lf 9372080992216517935150) (lf 499765) (lf 499765)) (node (lf 7315726437) (lf 1071953477465128968) (lf 7315726437) (lf 7315726437)) (lf 1024123)) (node (node (lf 810742502000967812) (lf 95663954444304) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333810761) (lf 1080973869248675912) (lf 57730333810761) (lf 57730333810761)) (node (lf 1117024664621449416) (lf 828752501322219556) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3162407)) (node (node (lf 8707709976289488486540) (lf 1135002771930857512) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027415695) (lf 138000521592844) (lf 14027415695) (lf 14027415695)) (node (lf 140203773452463) (lf 13154779204) (lf 140203773452463) (lf 140203773452463)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3195253) (lf 1204357) (lf 1204357)) (node (lf 1071953480082866342) (lf 109957605818408) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62128917192777) (lf 138001863835716) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 135252279214136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 109960357789828) (lf 138549404860456) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669491) (lf 1144008871808598060) (lf 135802102669491) (lf 135802102669491)) (node (lf 136354006221000) (lf 1130533263338471512) (lf 136354006221000) (lf 136354006221000)) (lf 136905775440055)) (node (node (lf 5838921751) (lf 138549404860512) (lf 5838921751) (lf 5838921751)) (node (lf 581699) (lf 9298122882434240004148) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 747678911399510028) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 14093884496544902529086)) (node (node (lf 31338833174537) (lf 1144014369366392848) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311039013001) (lf 9298276018015710412876) (lf 119311039013001) (lf 119311039013001)) (node (lf 110016824868412175078228012) (lf 13959856208) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 16308936883) (lf 136347495694376) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771729391762) (lf 1130537656955863062) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880243) (lf 135253889826896) (lf 16577880243) (lf 16577880243))) (node (node (lf 3020005381) (lf 900827139535339566) (lf 3020005381) (lf 3020005381)) (node (lf 3825655849) (lf 819750796135940142) (lf 3825655849) (lf 3825655849)) (node (lf 16980353229) (lf 16846323828) (lf 16980353229) (lf 16980353229)) (lf 66528440393833)) (node (node (lf 1261056277933637640) (lf 1144052856904466556) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1026930679425286276) (lf 9150485880549023481910) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 8560117989505461846028) (lf 16040911047) (lf 16040911047)) (lf 3482023)) (node (node (lf 11611234443) (lf 1117010363385823248) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1135043453861691488) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 6789149506826970382372) (lf 139104127393965) (lf 139104127393965)) (lf 3457353))) (node (node (node (lf 1006706695) (lf 112155286855696) (lf 1006706695) (lf 1006706695)) (node (lf 99517816152213) (lf 9297942734051098345516) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 138003206242392) (lf 119311441748119) (lf 119311441748119)) (lf 139104933028083)) (node (node (lf 9961448974183116652550) (lf 107214598307894) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 516139) (lf 9150548926545760272430) (lf 516139) (lf 516139)) (node (lf 1876163) (lf 792723703497785352) (lf 1876163) (lf 1876163)) (lf 136905775325369)) (node (node (lf 1400995) (lf 918828887084204048) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 1135007169977778230) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205353373736) (lf 101164599672846) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3473689)) (node (node (lf 130303739125925) (lf 963864884028997672) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960662733) (lf 1130517864806744072) (lf 130306960662733) (lf 130306960662733)) (node (lf 140203907735787) (lf 1098975077242667046) (lf 140203907735787) (lf 140203907735787)) (lf 3490135))) (node (node (node (lf 11208417415) (lf 98966985670696) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 9298059827641410191404) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 16845832248) (lf 66526963769431) (lf 66526963769431)) (lf 69827109511255)) (node (node (lf 1234031381231878163) (lf 1117004870861127756) (lf 1234031381231878163) (lf 1234031381231878163)) (node (lf 1024061) (lf 9150404814656219037748) (lf 1024061) (lf 1024061)) (node (lf 7852630117) (lf 7969822176946659196936) (lf 7852630117) (lf 7852630117)) (lf 2056435)) (node (node (lf 1368103) (lf 1144009971319816208) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 9150666034429723279432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 1107976777731325990) (lf 15906726059) (lf 15906726059)) (lf 3326247)) (node (node (lf 25841409253391) (lf 918833285130780712) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681671) (lf 1130531059214909452) (lf 16040681671) (lf 16040681671)) (node (lf 1974385) (lf 1044953872617767000) (lf 1974385) (lf 1974385)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3342711) (lf 1204359) (lf 1204359)) (node (lf 11879702701) (lf 1144024264971190312) (lf 11879702701) (lf 11879702701)) (node (lf 12396716465226405969936) (lf 138004548190316) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132506789224625) (lf 114362363281476) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5033271307) (lf 810742501865848876) (lf 5033271307) (lf 5033271307)) (node (lf 100617327796375) (lf 9298276000423524368428) (lf 100617327796375) (lf 100617327796375)) (node (lf 778315) (lf 16846094424) (lf 778315) (lf 778315)) (lf 135805995245751)) (node (node (lf 12282159239) (lf 139651063988320) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 1135006070466150452) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1062930885316018188) (lf 7047274567) (lf 7047274567)) (lf 140204511772910)) (node (node (lf 57728185999397) (lf 1080973869248479248) (lf 57728185999397) (lf 57728185999397)) (node (lf 7969930299079227113608) (lf 1117010363385905238) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104127639757) (lf 15570468968) (lf 139104127639757) (lf 139104127639757)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 8929043885775664726162) (lf 1135039055815114792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 186924762071122) (lf 1130504672680280102) (lf 186924762071122) (lf 186924762071122)) (node (lf 68727597867123) (lf 134154915053656) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 112711552835717) (lf 1135014320159031342) (lf 112711552835717) (lf 112711552835717)) (node (lf 66524279119913) (lf 7896107279136445759534) (lf 66524279119913) (lf 66524279119913)) (node (lf 8523604055) (lf 6789032397843495747592) (lf 8523604055) (lf 8523604055)) (lf 66528306077785)) (node (node (lf 2326540) (lf 109955994943504) (lf 2326540) (lf 2326540)) (node (lf 12027736542807803314182) (lf 918834385984782390) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 7969930265536739541004) (lf 15503777959) (lf 15503777959)) (lf 3293449)) (node (node (lf 8633859947400709554314) (lf 136347495694352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 9372063014101892137072) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368015970476) (lf 1044931881579905060) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3391821))) (node (node (node (lf 1543626759) (lf 6442999824) (lf 1543626759) (lf 1543626759)) (node (lf 101716973625493) (lf 810742497369554988) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 138005085290612) (lf 118211661586583) (lf 118211661586583)) (lf 139104933028021)) (node (node (lf 11745222791) (lf 963880284506996808) (lf 11745222791) (lf 11745222791)) (node (lf 1548459) (lf 1116988373153349678) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 6789149491433807593480) (lf 1892547) (lf 1892547)) (lf 136904835801273)) (node (node (lf 29139809902597) (lf 1116987273641295888) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933166964745) (lf 9298276005921082507318) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803301) (lf 118756785979406) (lf 136905372803301) (lf 136905372803301)) (lf 3440925)) (node (node (lf 130304007577765) (lf 1144008871808172072) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 1130534357481406472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194343) (lf 8560226090190170095654) (lf 16175194343) (lf 16175194343)) (lf 3490139))) (node (node (node (lf 1122313) (lf 109962102112296) (lf 1122313) (lf 1122313)) (node (lf 65424767508519) (lf 8855355984270085161004) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901719) (lf 1130533261996294212) (lf 8120901719) (lf 8120901719)) (lf 69826975260727)) (node (node (lf 14161207443) (lf 117654187327555) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 8855337974269622157364) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 107761266884616) (lf 7852564517) (lf 7852564517)) (lf 1711436586065690684)) (node (node (lf 88859811120682653817520134) (lf 963869282075574288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311039013063) (lf 963882476886474828) (lf 119311039013063) (lf 119311039013063)) (node (lf 1941613) (lf 127555161194600) (lf 1941613) (lf 1941613)) (lf 3359023)) (node (node (lf 11142328850567594852390) (lf 1135006070465789992) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130855844004038) (lf 16845471756) (lf 130855844004038) (lf 130855844004038)) (node (lf 62129722695761) (lf 15973351534) (lf 62129722695761) (lf 62129722695761)) (lf 3309929)))) (node (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 131953275027628) (lf 1135019264605519912) (lf 131953275027628) (lf 131953275027628)) (node (lf 132505178579145) (lf 2056340) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919390896) (lf 130855037943876) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11476787339) (lf 1080958476085461027) (lf 11476787339) (lf 11476787339)) (node (lf 1107986675685277862) (lf 7896017207143898185774) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1558312547588390986) (lf 1130538761970434152) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 135805189939383)) (node (node (lf 963870385950048390) (lf 1135039060579942512) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5167980613) (lf 9372026952319524274228) (lf 5167980613) (lf 5167980613)) (node (lf 7986798663) (lf 90169349013516) (lf 7986798663) (lf 7986798663)) (lf 3162371)) (node (node (lf 10920940896786378440712) (lf 963882476215304208) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8560262142083443753096) (lf 9298239994716249522262) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057823949) (lf 1098975076168925206) (lf 132507057823949) (lf 132507057823949)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864357) (lf 1144052852273938472) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 1130531060959739942) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389599349) (lf 134156257230956) (lf 8389599349) (lf 8389599349))) (node (node (lf 112161729912970) (lf 98962489499700) (lf 112161729912970) (lf 112161729912970)) (node (lf 136901614297269) (lf 7896125293534955274286) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556818512) (lf 675621317093015560) (lf 193520556818512) (lf 193520556818512)) (lf 113643491687329514818043960)) (node (node (lf 1237135) (lf 131948911853584) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 9371864823832450269238) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 129751768203276) (lf 66528037642281) (lf 66528037642281)) (lf 3211535)) (node (node (lf 11068532857727317475340) (lf 1135039055815114768) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124497688531386436) (lf 1130481580922486792) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856929839) (lf 107763145932836) (lf 62129856929839) (lf 62129856929839)) (lf 3211601))) (node (node (node (lf 4764917767) (lf 136352529055760) (lf 4764917767) (lf 4764917767)) (node (lf 134702859460757) (lf 9371756731943835041836) (lf 134702859460757) (lf 134702859460757)) (node (lf 972895731106496662) (lf 1130512370469748792) (lf 972895731106496662) (lf 972895731106496662)) (lf 9298276040563618513076)) (node (node (lf 44531361898509) (lf 1117002671837872200) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056363) (lf 9298239972726016966702) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 828759097586679816) (lf 1990851) (lf 1990851)) (lf 9187586568371679461560)) (node (node (lf 88255274414891845003001860) (lf 819750793317302288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 9150503904843137646664) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664621465828) (lf 936831195797913622) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178789)) (node (node (lf 130303739076749) (lf 918829986595848232) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1130481581190922252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 936849889374634040) (lf 16175194287) (lf 16175194287)) (lf 3440993))) (node (node (node (lf 2751602697) (lf 112163272884264) (lf 2751602697) (lf 2751602697)) (node (lf 65424633159703) (lf 963864884700430380) (lf 65424633159703) (lf 65424633159703)) (node (lf 729161) (lf 16845930564) (lf 729161) (lf 729161)) (lf 113038991888536552793096246)) (node (node (lf 10000416900) (lf 1135024766928781398) (lf 10000416900) (lf 10000416900)) (node (lf 8523341879) (lf 918833286473154612) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 8560226073697495678984) (lf 15638241477) (lf 15638241477)) (lf 1139548161054703836)) (node (node (lf 819750800901554310) (lf 1135006070465789968) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147913) (lf 9371909871923351961676) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930564993069) (lf 972878684514615352) (lf 59930564993069) (lf 59930564993069)) (lf 3424565)) (node (node (lf 97318524510351) (lf 963870381587218472) (lf 97318524510351) (lf 97318524510351)) (node (lf 130855441318030) (lf 1130533258372415502) (lf 130855441318030) (lf 130855441318030)) (node (lf 1657386792662171728) (lf 108863999754296) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3162479))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384971407) (lf 1144014369366392872) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192781) (lf 137999850569766) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 129754720993336) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9195012228) (lf 13087014952) (lf 9195012228) (lf 9195012228)) (node (lf 93696104730989123407757334) (lf 1080958476085887020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903762043081) (lf 1130531063778312272) (lf 136903762043081) (lf 136903762043081)) (lf 140204444672215)) (node (node (lf 1237015) (lf 136347495694403) (lf 1237015) (lf 1237015)) (node (lf 1515697) (lf 963869282746941492) (lf 1515697) (lf 1515697)) (node (lf 16443547845) (lf 134149546344456) (lf 16443547845) (lf 16443547845)) (lf 2089087)) (node (node (lf 31338833174565) (lf 100062001020944) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 9150666036628746534988) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792233005) (lf 972885281584382020) (lf 68726792233005) (lf 68726792233005)) (lf 3473719))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 3691405331) (lf 1135024762163740712) (lf 3691405331) (lf 3691405331)) (node (lf 16309215443) (lf 1130522263792844822) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 118761215164496) (lf 16443662547) (lf 16443662547))) (node (node (lf 3020038157) (lf 1144021519279570988) (lf 3020038157) (lf 3020038157)) (node (lf 31339772813353) (lf 9371756733043346669614) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 1130537662861443182) (lf 2056403) (lf 2056403)) (lf 9372063017957162926262)) (node (node (lf 153935386165256) (lf 1144050657881211000) (lf 153935386165256) (lf 153935386165256)) (node (lf 1026932878649893058) (lf 7896107283534492270646) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257863) (lf 936845488912203788) (lf 15638257863) (lf 15638257863)) (lf 3326211)) (node (node (lf 3154468875) (lf 1144026463994478608) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 1117024657037197408) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 134150485868566) (lf 139104127590605) (lf 139104127590605)) (lf 3260743))) (node (node (node (lf 13221798021) (lf 98966985670672) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740197) (lf 783720899605282860) (lf 101716973740197) (lf 101716973740197)) (node (lf 103366625961301253300994070) (lf 138001864065092) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 68727329300533)) (node (node (lf 25839664226311) (lf 1144021519816441908) (lf 25839664226311) (lf 25839664226311)) (node (lf 499755) (lf 9371864819434403758126) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 9933225992) (lf 1892581) (lf 1892581)) (lf 136905775554745)) (node (node (lf 417827) (lf 810742494416699408) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 9371909859828724056118) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 936845489046421518) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3358995)) (node (node (lf 97318390292621) (lf 819749693805658152) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 1130504670667014152) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438291503) (lf 936845490657034278) (lf 69826438291503) (lf 69826438291503)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 139651063988240) (lf 13355786375) (lf 13355786375)) (node (lf 9002839869819446395028) (lf 7527172396562072010796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 1130537659237564472) (lf 6510288983) (lf 6510288983)) (lf 2023543)) (node (node (lf 1225023080250851340) (lf 112163273048140) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8389107765) (lf 7527091336166825705524) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 1107982274484158472) (lf 7852597349) (lf 7852597349)) (lf 1040507)) (node (node (lf 1026919682631049378) (lf 1080959575597105168) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852041) (lf 1117002666804510792) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 11007066148) (lf 7449976939) (lf 7449976939)) (lf 3211559)) (node (node (lf 8707709974640019669132) (lf 1144009971319816232) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730823) (lf 1130504670935449612) (lf 16040730823) (lf 16040730823)) (node (lf 16040911023) (lf 13288996934) (lf 16040911023) (lf 16040911023)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 1071953480082866318) (lf 1080973869248479272) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 53331750363153) (lf 138001998053446) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057856721) (lf 7674737355146901635140) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13422895238) (lf 138551552344104) (lf 13422895238) (lf 13422895238)) (node (lf 101717107859607) (lf 9150666019036560490540) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006221000) (lf 1130534362850115672) (lf 136354006221000) (lf 136354006221000)) (lf 136905775308983)) (node (node (lf 12282159251) (lf 138546787385411) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 9371909858729212428340) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 96766956503052) (lf 1892455) (lf 1892455)) (lf 14093884496544902398014)) (node (node (lf 57728185999399) (lf 918844280247222288) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 9372062994310682837068) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104396091627) (lf 1044953870738718808) (lf 139104396091627) (lf 139104396091627)) (lf 3473723))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 138546787385384) (lf 12282388627) (lf 12282388627)) (node (lf 7852417093) (lf 16845553686) (lf 7852417093) (lf 7852417093)) (node (lf 16309182643) (lf 127557845188696) (lf 16309182643) (lf 16309182643))) (node (node (lf 5167751181) (lf 918841538044854318) (lf 5167751181) (lf 5167751181)) (node (lf 66524279136297) (lf 9150404811357684154414) (lf 66524279136297) (lf 66524279136297)) (node (lf 16913244364) (lf 16846340214) (lf 16913244364) (lf 16913244364)) (lf 66528440393785)) (node (node (lf 1261056277933637640) (lf 94560953106448) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1026932878448541828) (lf 9298059833138968330294) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 101164465455116) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 15772000427) (lf 1135024762163740688) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921925) (lf 1144050653250650208) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007368016167116) (lf 91270471270436) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162443))) (node (node (node (lf 1543577607) (lf 112163272884240) (lf 1543577607) (lf 1543577607)) (node (lf 134702322573477) (lf 9371729710346070769708) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415303) (lf 138004279984232) (lf 135804250415303) (lf 135804250415303)) (lf 136905641320629)) (node (node (lf 1215997189164187654) (lf 1080971125167358006) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 417835) (lf 9298122879135705120814) (lf 417835) (lf 417835)) (node (lf 1876131) (lf 6789140484234552836104) (lf 1876131) (lf 1876131)) (lf 136905641238745)) (node (node (lf 1466531) (lf 963864884028997648) (lf 1466531) (lf 1466531)) (node (lf 48933703852103) (lf 1144014369366736950) (lf 48933703852103) (lf 48933703852103)) (node (lf 136905372803303) (lf 107761669537806) (lf 136905372803303) (lf 136905372803303)) (lf 3522841)) (node (node (lf 130303739125901) (lf 94564442800168) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301325) (lf 1130522262853320712) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194347) (lf 11812519974) (lf 16175194347) (lf 16175194347)) (lf 3539287))) (node (node (node (lf 13355901063) (lf 107214463729704) (lf 13355901063) (lf 13355901063)) (node (lf 31339772796967) (lf 9371846803936382615596) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288983) (lf 1130512371275055172) (lf 6510288983) (lf 6510288983)) (lf 69827109511223)) (node (node (lf 10134659219) (lf 1135019269370642508) (lf 10134659219) (lf 10134659219)) (node (lf 1548469) (lf 9297978767246163886132) (lf 1548469) (lf 1548469)) (node (lf 7315693637) (lf 8560117987306438590472) (lf 7315693637) (lf 7315693637)) (lf 2056427)) (node (node (lf 30239724216359) (lf 819754091852234768) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 9372026963314640552008) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 11141283878) (lf 16040943819) (lf 16040943819)) (lf 3457321)) (node (node (lf 61026049810471) (lf 963869282075574312) (lf 61026049810471) (lf 61026049810471)) (node (lf 13624729743) (lf 1130533258238197772) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946281) (lf 14496956504) (lf 62129856946281) (lf 62129856946281)) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 132503030849709) (lf 112156629106728) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432137) (lf 138004682408046) (lf 14027432137) (lf 14027432137)) (node (lf 1085498367919587536) (lf 118760409858116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9814001136676590682123) (lf 918841537910636588) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 135801968418967) (lf 9372062976718496792620) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007711) (lf 1130533264412213352) (lf 1007711) (lf 1007711)) (lf 140204310323415)) (node (node (lf 14429642887) (lf 1117024657037197347) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 1144013269855109172) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 9933258764) (lf 7047274535) (lf 7047274535)) (lf 17114808566)) (node (node (lf 57727112224777) (lf 1117002666804314128) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 1135024762163822678) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639725) (lf 15838904428) (lf 139104127639725) (lf 139104127639725)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 1144046255204073512) (lf 1482805) (lf 1482805)) (node (lf 186924762021956) (lf 1130511269750145062) (lf 186924762021956) (lf 186924762021956)) (node (lf 8121131123) (lf 135254426697816) (lf 8121131123) (lf 8121131123))) (node (node (lf 94567463469188) (lf 1144021519413788718) (lf 94567463469188) (lf 94567463469188)) (node (lf 8120639541) (lf 900815589428756526) (lf 8120639541) (lf 8120639541)) (node (lf 1585320401457315920) (lf 76974940848136) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 66528306077753)) (node (node (lf 2326588) (lf 112155286634512) (lf 2326588) (lf 2326588)) (node (lf 98531217821732469624815622) (lf 8855355989767643299894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 114358605185036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457291)) (node (node (lf 1417261) (lf 138546787385360) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 9372081028500401651824) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 11812503588) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3457357))) (node (node (node (lf 2617368583) (lf 13087014928) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025317) (lf 8855247897879028072492) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 138005219508342) (lf 135804116164759) (lf 135804116164759)) (lf 136905641205941)) (node (node (lf 1171591) (lf 109957605818435) (lf 1171591) (lf 1171591)) (node (lf 2056381) (lf 1135002771931267118) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 7674593206973476683784) (lf 1990891) (lf 1990891)) (lf 1121531563521933528)) (node (node (lf 29140078338053) (lf 1135001672419213328) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259986953) (lf 9372062982216054931510) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 127552879132686) (lf 132506789388489) (lf 132506789388489)) (lf 3473693)) (node (node (lf 103915728511117) (lf 810743593928343592) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 1130537656016338952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192058031) (lf 114360350015526) (lf 132507192058031) (lf 132507192058031)) (lf 3318163))) (node (node (node (lf 1140924423) (lf 109955995164712) (lf 1140924423) (lf 1140924423)) (node (lf 65424767508503) (lf 9150503889449974857772) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288969) (lf 1130534361507938372) (lf 6510288969) (lf 6510288969)) (lf 69826975162455)) (node (node (lf 14161436819) (lf 117660831187030) (lf 14161436819) (lf 14161436819)) (node (lf 16980091061) (lf 9150485879449511854132) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 7674737322161552801800) (lf 6778560549) (lf 6778560549)) (lf 14020088513050675347516)) (node (node (lf 88859811120685952352403462) (lf 98962489376784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 8855401037858544992332) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930667) (lf 130853696077934) (lf 68727060930667) (lf 68727060930667)) (lf 3408175)) (node (node (lf 11142328850567594852366) (lf 1144013269854748712) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114362766901390) (lf 1130494775464869902) (lf 114362766901390) (lf 114362766901390)) (node (lf 13577312605488510992464) (lf 16376004724) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3178861)))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 1144026463994478632) (lf 1466419) (lf 1466419)) (node (lf 131955422757064) (lf 1130494776001740822) (lf 131955422757064) (lf 131955422757064)) (node (lf 1085498367650955440) (lf 8560226107782356140102) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 909820592747806859) (lf 1080971124496269356) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1107986675685277846) (lf 810743596881182766) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810643) (lf 16846225512) (lf 1810643) (lf 1810643)) (lf 9372063017957968363734)) (node (node (lf 3825393673) (lf 1144046255204073539) (lf 3825393673) (lf 3825393673)) (node (lf 97926681079912863791333380) (lf 9298276004821570879540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 792724803277864972) (lf 7986798631) (lf 7986798631)) (lf 3187075)) (node (node (lf 10920940896786378424328) (lf 112156629106704) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1663051) (lf 9372026971011221946454) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 101165136543766) (lf 132507057823917) (lf 132507057823917)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 131954482479139) (lf 11074117765) (lf 11074117765)) (node (lf 11363464596172608782372) (lf 6641611587432091074604) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 48934106488855) (lf 1130533259983028262) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727597867061) (lf 135255768875116) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918828891447050372) (lf 107214464090164) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16711622839) (lf 918829987938271278) (lf 16711622839) (lf 16711622839)) (node (lf 193520556769360) (lf 738671711876317192) (lf 193520556769360) (lf 193520556769360)) (lf 13872496543862660726840)) (node (node (lf 1228942) (lf 136347495235600) (lf 1228942) (lf 1228942)) (node (lf 15503909063) (lf 963870382258569270) (lf 15503909063) (lf 15503909063)) (node (lf 62129453998121) (lf 9933275150) (lf 62129453998121) (lf 62129453998121)) (lf 3244303)) (node (node (lf 11068532865973856059404) (lf 1144046255204073488) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12248998395249496195084) (lf 137998642511880) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826572574823) (lf 114360215797796) (lf 69826572574823) (lf 69826572574823)) (lf 3244369))) (node (node (node (lf 4765048839) (lf 138549404860432) (lf 4765048839) (lf 4765048839)) (node (lf 134702322458773) (lf 7527091331768779194412) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068054) (lf 1130522266074546232) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1135043461982863540)) (node (node (lf 44531361898505) (lf 1135017070347386952) (lf 44531361898505) (lf 44531361898505)) (node (lf 137451571396778) (lf 9372026949020989390894) (lf 137451571396778) (lf 137451571396778)) (node (lf 1990819) (lf 936845488643768328) (lf 1990819) (lf 1990819)) (lf 1121531562716496056)) (node (node (lf 99517413499013) (lf 900815587817930768) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 9371864833728054919240) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 972859992816943126) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3195173)) (node (node (lf 6936768500368374268044) (lf 963865983540641832) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 137998642544652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 972878686393663544) (lf 17114718443) (lf 17114718443)) (lf 3473761))) (node (node (node (lf 4899086345) (lf 117660831105064) (lf 4899086345) (lf 4899086345)) (node (lf 93694038668630720082395158) (lf 8855401020266358947884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 991321) (lf 1130531063107223622) (lf 991321) (lf 991321)) (lf 140204444672243)) (node (node (lf 12080816274) (lf 1144031961552699427) (lf 12080816274) (lf 12080816274)) (node (lf 8523341871) (lf 8855355988668131672116) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 114358336749576) (lf 15638241445) (lf 15638241445)) (lf 1139548161054703804)) (node (node (lf 1035927981531652258) (lf 1144013269854748688) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119311039013061) (lf 1080976068271931468) (lf 119311039013061) (lf 119311039013061)) (node (lf 68727060930661) (lf 1044936278552674360) (lf 68727060930661) (lf 68727060930661)) (lf 3506485)) (node (node (lf 131403519221931) (lf 100062001020968) (lf 131403519221931) (lf 131403519221931)) (node (lf 1712209) (lf 1130537656418992142) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 8560226100085774745656) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3211631))))))
set_option maxRecDepth 524288 in
private def p29307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6127a5c1431ece07c47a54f9d81b602120c2c06d02960a640c24f9b8a2a0cd27ccc4e70d6a3c8a746c14b1d193e5e06980249f2b10fc19b4e8d851e3a327a7cf4f0f813ce628a8f389eb314cc7ac4f938bd21c527c8c31500de11641a14815831a014428f86af10293b1e2598ec69043182c2af47f990421fe27c7c3a309551cee40f873a9f1b00ec044478b90661e2c1684f8b83fe0b7a7c4c6250d3d3e1e27c85690c0616ca7c2c4c106693e0e1398f529f03052c7464f7f806e022240acf090c4619f440a876c9efb1a3c1504f7b85e2077a196c31306593de601b8086819b0cd4066873f0f493d76292855c8f371e6c410805f1eb93dde01a80869eeb00d40444f5f87123d7a7b9c27302e93dc6252845a9edf07ac2e54f6d87460fe2784c1431e113dae2b3858a9ed313f42ae476b84023aea1e9c76b0f510f161e983c509553d9e28c83349ecb00f405c4f638cfe13827b0c0531e8d3b7e31482de902b1e5440a47e990421fa426246fb8b5e16cc37d8ede8307052c0c14f5f89fa15827aec7a31e093d3627e8f4c9eb7050c0288f098a3e3c227acc29103053d5e21d826d02393d361898f4c9eab06cc16f4ef59dea1e6a7a6c0451e993d4e0a1852102e93d462948ec09e9f209c3ed84b89e9b0e141964f4b8f521dac0b94f49807a03027a3c30d0a3a10f419b4e598012006472c41d783ae071c16f4f459d1e1e8a7a1c0091e83005407e476b8fae1daa79fc4d70bd5113622684aa9e7b3bbc2a44f3b8a923ce619a8eef9dd21fc21b9c31506e63bba79bc6250a0e138279ac4910672122a799c3131cb13cc601e8f0c9e5b09f479642498a3a110c19b409b807a006c04d824905bd1cd63eb87349e5f13ec36885609e5b050c79647698072019c04640c981921da439fc8110e7d137e26f84d3040201ac0c04f2d8a2e016c0ba4f2b8c4a1b1c352426b8722023a133c26b05a6099a794c33908b53a360388e8c9e4f00d4043801301753c9634487148ccb052401f81648cbf0e8c1fb45b98cca132c32f45b58b7213242da477190161dc2791c5150a913c860d181f68133026405b4f1f851a0b7a78ec4c71cab13242f5415b83ee1b9c72a402f828200bc0dc815a9e3703bc0804f19813202ea78bce7305be18b411a46a78c4a1982351c6a309a61a9a0c2c53303091e4e41e82d10f2e1e4a78ac283106e1e1640d87849e270c4c285832e9e2307840f481ad01713c3e350869f05321172786c09901712036410880c8493092407d4f0b829a06b40124f0984ea05d2783c01709c13c162908335861a0cd2781c30d00be0cda407c801101d3c0611482de9dff011407e4efd829614bc2704efb8fce1cc277cc0f5089a10b277bc6430c7a25f277ac8210e653bce3f387f09de306ac10547c390361f0a729c6e51ca53bbe01d832c8c571384376862b09552096291855c8e3b001c3ae881f0e391ca641287290fb612ea40cc8290d761cae3958818863f0c2c18f4eed861a0cca775c75d1dd3207c3d04ee784ea27e2772c14102b53b8e03180889dbb1bb476e4ee1861613a41ad831e9dbf072416f4edd8c4e12aa76dc4e906be1522060c0ef01f902f605e800b01813b66375869b0e2d3b5e2ad841d0c411c2e373866d0e153b5617585870de93b4e0d58215041d3b462c08e528e331bac38c4703895a1c0a767c6ef0bbe1c62766c6e90e021c0c312850109c1041610c861881ff03fc00681048123052401c850904ae05aa047c0910012023a765c063011d0ca602283288e4710a41f4845c8e43001c39187209d931bac33f87169d8f12f43888ec59c9e1f623a5c81b0e953b0e27f855e9d83052c14781829d7f13ac0ad4ead862a3ab275ec56903cd3aee0a5852903013ae611882de9d6f08a414e4eb5903e1fc2759c0ef02393abe1898eae9d630c4c0a4804700493abe197841706591ff640f87fc87c30f8422a84aa8f3f1f5c3cf475f90421d7a756c45106ea0d0a755c1fb05bd3aa628285b28e371bac0c2852f0a661c6a753c53303053a960a581849d4703641074ea185be18b43524e9f89ae197274ece8709793a6e37585e90e313a660a5853503093a2e2d28e8a9d2f0bc418447fb90221fea74ace95175216945454e958b4216b45434e9385ee3a4637487029d1f20843cd4e8d8a6a060a3e3c8330f8d3a2e20e83d89d131d4c3ed4e879ca21f6a3e6c7e30f991f2e39587ca8f131f343f187889d0b1e7c3eb87629d070bc47384e818efa206c3aa47158dd61c5273fc79b10421fca676c2b900fa33b273ec53d00fa338a73dc5690b61201640285fc9cf31df440d88289cef06ac1064565898e1a822b1c563098e159273ac72f105920c605085751ce1202629586a0900b20c441988048e5b1cb44044e5f85d2397a411ce4f104539ae1728e6a9ce705340a782de9ce306ac0f24e6f8dd20be42d687049cdb14f42ff46f38dca1bca735c6e50c7e1bca3a9c8270ea539a618b83190955399e23484230869399621184489cc702d40af81e69cc3160c0df4e5f8b061bd272ec2291cb706ac17a82de9cb3141c1964e578eba1f9e40f87648e3f1c7c3f384c49cab1c4441c877990161de23bac8330ee9394e2fe86f5100e394641388249c9f20cc4184e4d898a1fc440f87e69c9704e4397c72f0eb1392605381391c8f039c722c753104e1d02721c3a907e9) (ReplayFast.packedGroup 6 0xf0239bc22102de1cdc831c77903e939e673c8240a0c318f4379505f8c7a3f1a82ec72b106d416e33d870ea0b319bc387505784421e2a0e0c23b038104ee057813aa0ab148c2af50538e5620a2828d045024d1f363e6883aa09f199c38747958f2a20b2826c50902cd412e414872b0d81412641590478f6e0f02822c7530e91410e0218164a08313fc0b3503f82ce05942638009030140f601c81689f6f0df47db503b8a4205ca81cc6090abd40de27f855c841301ac10450358f161dec1205033846e0572813c043204d3b4627b8ed0a06318a411a4ec180da3b02817c7351f39097e021850904be05aa1b7c36f065940b6283832e899313240da82de9f3b00a40268f9ca05703bc12a81009cff142c023832c8fdb39fc18f43df83e20f7a1c0c4fd07021fb2799c0451e651fb602087ec87df0fbc25550298daa1242813c4ff204b09540b55021847a4082811c4f7063d3bee28d802901b63bea810c4f502b9407e1a68334a03b18541c0855e874b0e942b9501b8a4e157a7eac229053d1cc67ea8730a033146c02880df1df707c40428efb02e5405e36a838b0ac5405629a8180891f10ec2475013863e39fc2a3405b80b609cc7d050118696017479d500f8a1205aa7fbcff70fe5403601c808ca01713fc0b4500980723f6a411c8230e21401e01c81e2a00b060c0c0816b1cba05a2801c50b02d51e4e3c9870ca0030e340474fff8c2a157a7fec50b02d13fee0e981689ff300e40b24ff78ebe05727b9c039010d3b460198f7302b90f7e28b819102e50f661ec84a107bd186e2d2861a841308247684fab9f563d2a7fac23701fd3e5602e8f949f0b193427047bb80620edc3dd47bd89761e3c3ed47bb882a1ef43dd8e8f1dd23e127f9c53303013fc623789ac836706cc2704fef85de098a79dc51509d23cea7f6c52309f2180c2ae4feb89f215727f4c0351eee004c05c473b81ba1cea7f3c067010d3f961da8ee09fc7182c4124fe1806e3d067a080869fbf13ec29286c30ab93f761d183d48e77015c39d4fdb80c6021a7ecc4e50bea150a7ebc28b02391e8602d87a08e77024c39d8f4a9fab3ba47824fd389d21ae40ba4fd189ce1adc2a44f4b80623d2a7e7c5dd07f53f3611482629f9714943658560811701940454fc58a4a1b0c7c44f459e8a0cda2a6c3a307ad152e0328ed489831534260854a9f831fc42a14fb780ce39821d3c3a7013d3e167c2831e8e771cec0654fab9cfe3e8e27485469f3314b41a14f839e0a0f4e1e98f529e970edc7704f378dc2189436f4f0f9e1e3c12789c4a507ed3c3e3d5876d02e53b561018ed18a5e0602064c0c902ed3afe29a83429cc3149c1a14e5f8ae217aa724c4a107ed1bee28086fa81eb39a407a48338a663c3a413c06d1f81207e3728ed090370ba47244815807a3eda409c5171f5520462958fa2901714647a54801808e3c4a38dc14b0e351fbe1758e608fdb0c4c7e247eb80c2021a3f1c3531f311f8613a88148faf0c4c79b4249861a09223eac05f1f051f4e0a08ebe8fa31b9476a470b896a1c2a37bc6e50ded05760a0815c82ef050c0bb4337861a0cda0b9c14302e51c36373870c8e271b9c389470f8dce1c3a3cbc6e51cbd1bd637286f48e231b9c388475b8f2e1d6a3a7c7970e9d1d163cb87448f231f8c3c847b98fc61f823cac7e30f711c9e3ca87268e731e5439c47478fae1d1a003c7d7000d1ea63eb87a8812f202c04b47b790161eda3d6c80b0f591dbe405876e8e87202c3a1477d90361df23c7c8270f1d1c9641387248f6b209c3da449d90661272076c83301d91e0641987808f7f200440947b390221efa3c6c81f0f1913163f784c48f631fb426247af8fd6131224ec7d109391e463ea849c8f1f1f4c24e43a18f620e823c6c7af07411d1e3d983a085a31e4416847378f1e0b42392c78d05a103b63a380ec812f1cdc04b40078e4a001a393c727000d135e26b85b09ecf01647b34fc980c63dda7a9c05f1ea53d861aa8f60805f13c40174ef986323be2782c05f1e091c0e374870286530c4c1944ead80de3ab2761c5291d8518c63768630836b05340da47178dd61c5a0c0c14b030105fe0a5817e82d705240b541678292059a0b4c14902d105f60a5817c865f0c4c19745738dde15ca380c6e90e011bfe37486fe8dfb1ba437e4343862a0d0a11ac14f046910b618c842c82cb05240b247058dd21c127e3c2ed0de50cae189832a864f0c4c1934ea780da3a9a7c8c5311f213d460368f508ed701ac3b54e9980e23a62737c4ad1cdd3f161e5832a9f870b6414e4fc1829604640be4fbf804a13540c043338a2a0c3479e83328e771cec3cc4ef388b214c41498f2a82eb145c0a18ef302e93ef612882de83d301940a582010301078e0f182d503d13eee25083f89f7317bc2a14fb781f6006c05b4eb580ca021a3b2c5150eca3ad479147598eb20b443f187909ee708dc0804f5780ca3d623b6c7950ed91e860c78f728ecb050c18687650f4205d47ab83369f6b10ec08e4fb387460f6a7d8c06101110e1e01d83871dc53ebe08e800d010d3eb6295856909c13eae0c786b31e123bce77985489d4f052c14c8ea69f5312942314fa782960a44299817e9f4b0e8c1fa4f5982963d623e0c8270f813e561868f9481eb3b7425580f508593e8e79f869e9f43050c0ba4f738286145c7b94f9f8406)) (q (ReplayFast.packedGroup 6 0x4fa8ecc6ef035e0b7a8ebc2f502c2195c1315133a26607d28eac2f505be09840af8f0aa3a7058432b8266a3a342d452351cfa16a29828dec0d7237947367678f62a39706840f051c9843e1e2a0f7c2cf03de0a0272dc22b1cb53e5e17691c5026d035606a8f96a38f375c6d082731c011aee31e847f0d75471673a8fc6a3871dc43ab51c180da06028dfc56903c146f606880248e37061438d91bb80d604fa2ebc4870bad46e6036813ea36f043409551b583420b7a8d9cba722c62a220d9c2d905aa06ca8d8c2d905aa098a86ec31721b946be1168630a35b098c132804302d146ae481890509c146a638a81ab01b244ec75382128ae70ea42b951a7845600928d2c6570db145ce34c9172a34712941fa51a1807e09a28cfc20d2336083a0d9ce7303660b7a805c03f201546760868448a33701ac0c15199845a0b7a8cbc313062a0e4a8cac16f1695464e1168268a3230b7c73981af09c145de17a9176a31f447450b518d80fa28b28c5c087072d46263f88ee91ecd006e00d811ca30f030c8c2c107027d460e030813ea30305bc6e7517f80ca05f28bec0dd1a5545ee16781f4a2f302740da517783c245d612382dea2e71a4c2705171882e38028abc58722ad45be3448716874b06bc1d2516d882e0f628b5c75322393fee01f8ffaa2d312941ea51678b021bd20cdc19b02a2098c10f81310502119433386dca2cb0c8428651638f2e39d485a516189c245640bd829ca2bf0b640f3515d8c721fa28adc6330de54566341868d09c1455e05581bea2ab01d407551538b9e1754270515187fe0fe28a7c1ab03c1175e19c84608ba317442eb84e0a29b0d1c79c47bb868e1eea763c6e71d8d44661a59118a1ef145c87b4fab86b63eaa77dc0571df53f4e1af8fd29e770d2c79d505385fe414a896c4b122593ee62888fb8a227139c889501f80a6407a862c4ad21890e1627e8384a2970b9409b501d89fa40721efc05107bd3f5e0798fd68e8f0c3c3a3478d861e1e321d0c30f07414526174813aa0b70bf482d512b85ee44aa8a3c2ed0271408e0199022a077017c81d436f808a0dba124c05d049103c612880f0a22f141c88b4ffd808e3ff275fc0711d7d3eb638c8fad0e2d451620384bca2870b9424284bb22833a2409b513f85da1d4c09b513d85da04da82dc4b520b544ee06c813ea27312cc25d5137896212ea5f5cbeb095544d608c813ea267393c386827b0f1544c625d912f9d8a1c3a896c4671cc944ae32a86fea253176438c51278bc61a1438a51258816039a891c1390eb620bc37a51218b5a1c0a88fc5df09c144760548138a237176c38a4f638d0a3d8a88cc51509d2446423f8f22a2331fc4774828788d643a2142c28705960a122e4c5670b9103c607890309da31d7c7685117808a0cba7dcc4e51f710dce27e83729fa7063c7e9511580c63aca889c5130d5a1522888c4170cbd442e27b910aa21f01841fb4f0f80be3c3a885c0332215202e02f880aa21b00cc27b8ee49e0f0064783510b863e3a147724f0f8a423c3a884c4e9063d3a7674e86f483bb00fc0ee437786ee0fe2883c04321fd441602390fea20707641e880bca1df184429490ee83bb14140ee81689ebf14947af4f5d8d963d7280dc61109f2406a880c0fd04d143fe0ea90969caf395c77250fd8c2a405a87dc0c307ed43e60c48084a1ef13940c88546a1eb0bb437a501580e24052879c52b054543c61d9849ca1df13e42af43838d0e116a195c50300760e0c1954103806e040a74fce9f0b6143b600884e0a1d702bc4a240cd80b20332874c053066d439e2b48efca1cb0c4c18a8398a1c7144c3588548a1c3057c0ef432b87920caa1c4c3890659437e26885b6870b0e1436a85609deb0c7c77a8084a1bb0c541fe50db912e02a4421459d88ee11e44cb45918b22167427050d986320c5422e4fcf88360ce406c8fce8adf1bbc2b784aaa1af044408b80248f1f12cc373878ea1ab124423050d38362083a868c313062e0f52867c59b0b1e1382866c6510cb21382865c4b320b23b1425d50c980fa03aa863c4d3098e1982862c5a107b9416617e9058a18742d474484baa18342d485fce89097942f625f80e70e8b1d143f241c3810203aa0dec1c3058e06f285dc0c307f942e67d483fca16f10647b650b585d2029c09c4e1387460f7267ece1319fa0d3470f50b386ba0d6c68150b19c2a33d41b48e18a15f108c2358434a15b1a1c38b50ab8b420f52854c5db0e31429e299817ea14b192412050a3885203e2850c2f31d21427e035817ca13b3e041fd507d9f223afc14e4829a0fa20a284dc53d1be142661d5809ea12f14140b44f3f89a63cfa40cc8191f8d42566db8df3212714140b3509182de07ca847c3c1092a12da846c5c30e19392e7258772a1171e2c3bd505989664162844c4790869421e0d181bea10b192473c4469884611a422450838caa1c02840c5bb0e2141fe2498434a0fb1f0c21a507b82f20a6a2c9c59f0b261382837c4b520dd4196417905e900f0b9c32486f2900b20142fe849520ca201a829c5c30e211e5611482648d771aec82986f2877b1e541de4e7985ce39e437950798a5e05fa83bc7e90f4541d67278710a0e706246e550718eb61f12837c66d0e1d41b629e8600a0d714f471c5069867e1382833c16f05011e1e3bc8786900b201438850658f6a) (ReplayFast.packedGroup 6 0x34240708d46a3b712841fe4da585ea36928eacbc5188a066462751b980d646e28e6ccb91966037466f51bb87460ff28adc4a907f9449e2ba91dc9a87334c6a180db1a3d447e15c8b4aa2170ce41fa4eb580fa39369188cda82e30c1c0b84da582c213ec131474d8e861d320fccc6d193e06645ed41719b4a08a40b88d0503f23ad417a9065022a3aec7265065845246ea828c0fd04c1393603e8cf11a062f6c0ca82df038a33426d4c53300d606020fcc9e1043628ac0b681f914621c5c38c8ea71b4f082409f41f985fe170c89f88350eee414c0fc84b5018644d45104da5a4ee05c26cdc5bb07f535169088d2e9a8305bc6e94d3f8aba2094676c5250e2932ee29286a0903f0bb409b875b20c919e62dd91fe8c8b451c72280e28513449c88f871882e3086c682817104520a7414d8107022a043c08c922b0c8a0a2440f8679245d207e17a82291a0a1bac16f81c504c618cc245881f08fe33b248ac7931c09207e5ca913d20e242ba3c9c79324f119e617a867905be071413192791f8a1e4e0c7818d1a0519e65ed818d18850a2617a822923b206dc443888313c228845168475051244fc1d688350e9219d451886eb22e60b7c8ea81611e160114094848b1c2e01fc8858dc08ceb0bfc837464584520a6c915829d0cce0bd48ec926923ae191433c91590cea22c233cce7300fa2f6a33ac91511ee0bfc25a92748c8b221c441915882e334140b889e100fa2ab44f082ad19e2374c32291831a891916083857785da414409b428985da463c73a91de82e335040b889ff00fa0bd466d8cf117b6061c6638cd1038a093612682de84df104407441719a823414137817084e31e043a8426f80fa49ba0b8c21b14560bb48ed8a2d02e204f408382ed110a2204441888705f61b948ad826f0f2604dc3a8875b1c9e20bc37a85770afe207c06280c7051228c42e190530e1a124c33c82750cea09c40768cdb0f6201e400342898f020bec38b86450cce475c10f878b03da0a2240fc0ef197601fc0928a0d1aaa121c08e800901811e4e441888705ea474c132821f1a7e191451885c31ade0bec13a81ed0f2519168e6871684df33c46e98d4d00fe037c0f8881f141905c68ad928102e2336c08f8d9a82e30bb4442888105f61b940b8827504de09cc6d48cc91b4e01fc09281371b461d44364878b1b4a06a432286391c9a3f42940ccf11b3e01fc0868121141a28842438e02a3b70ac46788dd300fe28348ed8d9f027a353406f81f1103f380440f927f882e285a8edc2b104fa1aea6a0cd411a0a0bb48ed80631fb63f247bc815f22be099c93ec5750c6649ec37b51db827e01847bc8d6f1a8b021c7bc815f1b06061c6b34d419a0a49f48ed927d13fe35046a280611ef235ba93ec06324fa3f6a6a0cd4100c2021c93ecf7922b6057c133515b85da456c93dc82d0e5e44f26a0cd4d04e63502915c2f500c648ac04352799ba6336c0c98daea3770a7c29991bb03013ad617a8eb52457057c915527782fa427c8dc52758e1e49ce89f8834a4e305bc1568dd2a4df05bc1568cd4a4db380c6d1811f1a0149a611486890539495e031811ca33714ac79f86a0841b0834870cec1233604fa682d257035634141838a2f00fa4384934526b806a077a870c2f519d201948708086a4d3495c0d58d05060e499e06c820aa4af341415d8307145e01f492b5265853a498e3338712a4c301b476a525f80c6460a7d7c0631f5d43867bb90e09a0b28bc488890d05ea0c2410a821b15ae2ea403e925d0452476492f8bb10b8649845d691d722b20a7c14e8115021e3b546828ca91ef24752930c53d0572381470485230bd5497e17a822923b2244448686eb0e2e45bc16f9173175a07148d884fb0a7a0ae4702525d945e47c45a682ad241f483c678525b85ea0c226a4cd2919c2036c6a4525981b23b4a92bd1f124a149562188dfaa4a72afc0b78b34a4a333a48bf8dcea49f023c925524d896a414a29dcb49165214ec5a5524b80fa33a2924c21703563a8a732c46b1cc9491e347924582320a7a921d1291761488e34d9222a46741e4919524187721bd27e0c71f1f8148fe7d390791d3205f484f90b980da42e291ec00902f948ee23e8d00833705bc0cd52399e26117291bd0a71d3205f40368460a46b01f403f8a0ca4673a6484f83faa46333440c58d02a45f01f467852198452475c72e86ed243148b6086867b050948ae01b8260a453004407e51f1a3e22d32913c2d904d1489634d8714a447176438a522184ae0782751c5dd1d45487e2d1912aa43b34ac06d8d4aa4370bdc0af90ff049e1bfa846c66f211948661148e5d0dde458290bc78b242b1d4485a47738ee61cbc85a52138a561aa28afc2f522be0982908c0db19e1483e8bf8dd2a41b156c1cd520b8aea06fa904c5a503c5481e2058b74a40b098416f8151034206ea901c405038548068d1845ca3ff199c38a51fd8a620ff28fdc339072947e62b89178a3ef39a476645e582a2098a106c5e5041a14cc38a51f5a16a2a1a38dd0790e361c528f9c5a10e0547c6517816f15ad47be29c819ca3db44745c051eba2c62eaa8f4d1631691479e19c83faa3cb0fec7c08212a3c317748f051e3893e12941ee51e181b242da88dc14f234d39de10b81ab0bb6446c8cf85331ced477e5159167142d47760509122a35317a48d451db8186))) (q (q (ReplayFast.packedGroup 6 0x2b5405390b508fe1d5c3aa87430e961f0c56492a7027e4aae06180e3255301f44f052a7820e046409582b11559104620880eaa54708a45a652998e9604a238ec71d02b94a4694882e9014e4a649518a2f00fa4a9607187430eae04ca951c63323894a6606192910c664714517807d027e42d408387550e961f0c09390af055a4a645cb529f8a621a8294cd13516994a4631981711f2e2a2a945c33f07e9498e17d82ff169d496e684871890771cbc41d51c5a38a42d2910d1c3037547a68f48a608def1d6c37b521d814e1912906c229220236a414f4cd98836483266ac0a71515332e66a8ccb032a33628fbcad7148e44942c38abea24b291c8e890e1814e42363ab877103791fb61dd87eca0e71d5c05381a30ee206ea759cad508fe04c26dac7c1086933b62918cec9b5714cc36c480588160bfc2e188049a13177c9484ce5a08a04c2671cf8107f92b6656c8db520e6338a56cd2630322065c6d545fb85b2093c0f0453b8dd21c5c38c852b23ed05c62fd8171042a0aec92c8d090a5e43820b8c53b02e20bd48908a170bf60b04516847f057627fc44182a5060e02a409a87570eaa1d0c3a58131025601fc083810d141a288409f80c315b244945154ad98b462b648508ce5093e14b473ec52b08c5372e17d908c95b3168c943855119c914ee2fd830724b617ec15d82c102e21ba417a9121251e39cc56c871b1a7e1c5c38c852b19ca165c90891f70df239f4008800d00123eb4116869104d204747f08045027e14ec6e54e7d8e2e1c6429582c11a7e0aec38d832f2306372c73e921d1f5a08b434882691d6604fc29dc3eb07e60e5c03e8d9d0a76338a90ec8cd21db01f46ce4e7d802a3c1c07e91929b972b5473e8ad299cb4a3c17a86ff24424a2c32881af21d92b660b885fb251e496c15d82c119ca41e4412929f02e20bd489086e915b24a640b792111b56372c93581972306002490e529f9692426c5a5529985ea1bfc94582570012078c7bb926a99cb17ec15d927719c94a2e17a91210dfe095c7884ce58bf60bd40b8912124b60aec1608ad900fa33947f09183001248745a78b490b8635da672cd9d19ca2d3c2e18b48a3073f6c8c18086a4d733a46e781891b6d484617a82472421498e666818b19a5496e2fd817105ea168c8f986ff04ae078c788803524952b268578ac8a45f0cbc400804103bd488617a92210dfd17ee17a85fb245308541844cef820e44ea408c2f502be49aa2fdc17105ea17ec1849121251e086c67788871106285c515840b102202a4516928508fe1d5c3aa87430e96039c061813f020e4a4c095921b856227fa677c1710bf64a3c17a83090dd21c5c7398cef0452476494f917320cb004401180fc99df0bd4184821b10224a3c69f86e91ce61c6c88f807d20ca08b490d8cef24be3f847bb808722be00447d6506585ea0b7c94f81c51fc233ba408c6e905ea39cc94783090caa44ac9458ec903aa08ac7d6922904cd17ee4088a3113c205c417a9121142e496c10d8a2b0816170c17f80a9026a1d443ab87551c9e1d0c3db872d0e96039c061813f020e17ec516847f0e1a17fc359812a8bf7195489585750bf60f0429c849524c61b62408d25b043605c437482f5245e08a494582df038a072413190a10ca2128411482f523b2204480a9065252a47f609e83fc902308a414e9101027a046440891fd0d3d48be94c92a3223e48ba951d11f25433f846c1529f85ea0b7c0e28260a23f0ab488f4ad995b22ab45698ad5157e19bc156853d08fe4a1435f872b0ea94a660b8928f05ea44843748e730caa44ac94587010b2e0754116822b0942099c07e8011001200dc02284e1253248ba677cccf19de062c66a5299a5321b64370868b0a620474244813f072e030c1ff807d055a03a459a929d8e824a6e3a99284a533154c2918527252f107c1fa52958a5e17aa949c7190e2e177c8b952918bc64332947c2f50cb216a437f528d8a521572945c2f50caa44ac0ea8262a51318cc0ec86fea50f168c30c5285815204d21bbc37707f94a0e176911ca503169420c861ca4fb109c340864f235d48c62c9857309c135667ed8bda82e305c46ac9231057643842979258a4d301f41568cea99ef0d2c67b523182e2449e10a925aa20308a414d4d5982e20854684c1ab24cd05c66848171057649da682c4911bdd05c668481711a0a44046ac512380fa497c6ce5101801200548919127220247fe12c8d7aa2030bd4880512784aa35ea891c2ed05ea0b6412391269ab334240b88d0505760b048ff8d59224601f493e8ce8a4571cbc09b521d82de36747bc8d68a24747fc17a922a9b9b0bb48914d9d82de334a6acd1ff05ea278451689ff05f648c49158d9d24d20bb43728c5905be06846ac8d69026e09e43ac4d9d85ea28b491589e105f60bb437282f518b2487416f8259034204dc3a8878b0c7a373413c8d9ca4fb0bb417a8f791eee09a493e81e2a46327fc17a922b18b20b7c0d692311af649a6176803d026e078c3ad85750c7a1bde41786f6a463220c44382a5004a435c0778a2104d219c423a8633103148ae17682d9224f078489381dea3ff0bd40af824704aa021c8ff924b13fe48764438c5905be3c2c07c8429144204346ac51ff827a47fa908c1cd05bd47fe62c82df23bf072c8eed21d19d1351e8de813e9a1305c492d4cb99972) (ReplayFast.packedGroup 6 0x1b820d8c1b12131486e88f921a9bc337846d881b91a4947be13091ef02d14ad628285b0a56719ec38952b185de0c2241dc83b0e21458611486570c9e45827aac6ef1ea94abe2f085e709c1485690a8098a55b13442d852ab822a043c01252a785b2420e06c913b210601b410552a382e22a2c17689cf05721aea922d24515154a66333866d053e046453e524585da1aea8ccc6ed2331485601e803f04cd47368e28b4d175a19bc5d85181a38a2ea2891c9cf238a28ba841d083041d434e04c80b7002606c48699083841614bc0c1504585ee420a759c0a7015229ca6fbcf77006a004c05b4ce780fa273a65cc07d13fd32ce8e68cb901b6037c693409d818644d203ccdf700f20bdc0b8830705760b041528eb319661c6c38c87172246474404e85750dfd14ee25687030b2a14ea659c17100f20a941608df71d660c1c15d82f719ce32cc03e8a3113fe28b405392151c9e372c51591f3017a34aa659cce7060e0bdc3748cb3095a1c0c380859504960b7c0da800b0026021c6744cb3817a029c6598fe11a1d339e18382bb05822a345448a61139e448c337816f00fa45fc6734eb3948e278403e90b5208a3aca779c7532169027629586eb1ce6096412586251e560b7c2b881b50fae002c009801f013a021c270813f09f63bcc2298399246a3302891ca4714c246044e74df780f205c416082bb060e491494c91231bee4a8c31e91f099cf334c7d38ce6a2472b545a58a2d24ee029c03e816f2246347c7bb8cd2a53305c403c82bb060e49143199299254701e415d92771b9d4a668e291f08acb18942b2865aa52305bc6b45245948e29844e792772301490e21484aaa40b09dc094412b8e9604aa8fbc633215d41a61fc83fb075241a2472c8e511ce00928f7c2610a1209928dac2630a0a46b28a8c07d145d41fe2ad8616900b02a4402419ba36a41fa03cc17100f2066c17b80c5843a0c2203cc19b05ee01e437f857522a203148e8c2e9014e068c8e4d0b52267470c0df40c580f2066c17b870109421bfc2cd8171113622648d680c5018644ca8a8c07903360bdc38084a10dfe05c452380a7216a1d5c3a183090c0e184c95583f8a26708b418491530c260fe268ac5051cf531ae17f87752265191608c9100833701e40b882ef0c8a066c68a8a8b19aa2eb417481a320fe474410f8229169a0bec1588c6b0f153456322819b1a2a0bbc03c9151014e068c8e4822920fd45460b8819b22a1345632282ef00f205c468a8a8b19aa0ba40d1907f043e47449518a8b03460bec3c586e7248547461748751026541fe174826302a241fa68ac64505de01e417691d1014e068c85a87570ee206ec0a88263045234528e8c17122a3207c544449b857201f4098419b8c8a0bbc03c81710336126c114826302a247445458cd505d245428e8c2ed026e1d443ab8e4f0ee245bc2f28d13814e1c760d181ba8bcb2a1c54682ff0b864934386871d14f9126e322819b05de01e468981a323922d3417d85e50dce125c24d8bb1216a1d443e390ad0e2e2e5c333846b2339179605382e902661d443ab878b0ee2087c2f281baa393068c05382e90dca42d43a887570ee206ec3f781511692419613182fb2391344e689864483371914177807902e2066c1148263235a05442aa86e108ca419417480a722a3068c83fd221026541960b88a8b139e0bb409b807d0eaa1d2c0948db5820e483409f419b85de191403c81711a2a2a2c8f88b4d145e01f485a82ad05f61d443ab87550f021dbc3a591ef0335345637282ed1a26029c0d190b50ea21d5c3b881bb02a2098c10f878b2252498a689c171139e298403e82ad02de483a38ec6672489191656b8171148e029c38e8229155a278403e82ad0c8a030c8c2857695931aa4229813e8e3b05c4177807904c609940a88ad723a21d5c3b88743148e0bac18491f7037627847fe91070342432416f83ff094612a41ea44f18bb20e8c20c87151f220fd203cc079252205c489484f1014e1ba41778e7324b61ba400f8011120a419473480b7095a1be447385851a2913c637482ef1ce6226c92d44258152344a063c2b91a5d01e694886590ca21954177863302e208dc5648079018e1c7485a80a705d2068c3a887570eaa1dd43a187710f86039c07181bf037600ac03e807f09e205743b1879f1b6a1094709c3b5204536d65d78ba70e930bfc2e181f68e3b029c17481a323e642d43ab87550e861dc43e180e701c606fc03e8a17145a0ed4212c47f0871031e5468a8905fe11fc0628a870b8641fc09b82c703ee1ddc3bc87c1107210d42499052818b47cc53980a9250a273c3ab807d0e86038a03cc2ef02e208dc06180c7018a1d240d18425046e04fc083871d216a029c17481a30eae1d543b8874b0f8606fc0dd84f100f11c7605382e903461ba45d78ba70dce0bfc85a87510eae1e2c3b8821f037e48142ba858501823d245c08045095a384a212c0a705d21ba473990b50eae1d543a187710e961f0c0df81bb0aea13c474884a1027e041c0538db500f3050423f8129086a01f403c8311084a1c726dac909145a454c8a890c88e93030c3748a8d15120bfc23f813f020e4a6454385c320fe4a1409a8a7301b612b41d1812909561d242108db4a0ff1d443aa8e4f0f8641fc3885299a3e629cc94289cf0eaa01f494c4ac9a52219543198171148e)) (q (ReplayFast.packedGroup 6 0x1e452391e9856643860a980a721c1455e17686e500f22a7c52a8b17216a068c03e82ff0ea21d5c90e8e4f0f161dc4061821f22ae44d409f8afd160e045485b84b51daa16ec93251e58aea0f628e7c0791d2e473c6d8cb15056636c28e7ce9706120b4c37d8de300f24404159924705da01e454f8a55014e42d40d1807d0eae48743a18771018643240df915707fe15d457e813f1dae197c83ec11520f9344e0a98d12a367412c735510185660ae458946fba2021bec1788305139e029c4ff807913e20aa48d6cd25102a35c28d0ccdd220635c2880c6fb060a44046f1483185da1d4c72888309b632c545458cd502a634943328db0a2e315d483650a5a50639d48b34831a28e20c437a46fb8df627fc517807913e20884173917122961d543be90a4a2e31bec03c89f1055227fa5a4c1ab21051bee37d8079061208545a48b15169a2a2c66a82a702a64382892caad0265438669786651b752d2637d8309042a35445a490e121a6088403c911f02a6449288fcce7223d44961738aad2169434e03c90d2a1c344945a4c07915d62d2453091cf0b06054c870512580f20a9c869ca5522c62c42486c079121a2a7a801c04720051bee37d915124b92ab63aa877d047d2436523815322491bee03c86fb15d6192486946fb8df601e4880890d155a18fc891816f1ba6483c853817f0a521b648c65123a552447e6788d8322073de401b9073802a03ea556c079153e05bc03e920e921b1bec8808e0a8df718cc37d9123155a1bec319890d14c22d3405386f70b062d246a8c2190611243603c86fb209a2ab4319830904323544153890d20e62a2a486c633061208644868d50a0e7054c6dd4d5180f22c545888a55014e160c37b4aad8df62ab46a0c07913e2273c4f08a2f13fe08840d182eb216a0bec3728758955b1bec880863300f2440c93b8d5105ce35045308aad239e054c8394d51951633548f881531a4219946d64d418c6601e46a08d50a20701e458a91c514a9440603c8e79855a0acc575473789f6197237dd2290c6601e4184821b1cf2068437d89f113c228bc4ff82e704420aa417d86e520691bee03c87370e361c642dd9101162a2d348f886faa20301e486980791aa20bec0b781f50eee39447e34d51921a2a7a39bc0791aa22c5456b8b4d17622ea417292630dce1cda6a8c0791aa2434c93b92709cf349dc3198079220227c451789ff04420aa473c510180f2440458a8b4d23e20a9c61a8d6b01e20b7a880c63300f2354493890d395d63f1c825c82d0e5e452a7c3c00d002a021a6a8ca9f155a243615982211cf11cde2e187368df70a9c6e946f785da1bdc8a3456b83ca078401f900e83fb13ac0ae419b81b244ec73492af236616cc2b583f901ea05c61fe8339083d02662b583fc80f305c403c819b060e0bdc04c8701095a412a04cc079060e47fa03cc0791d360262087c2c50e1d026604c819b02e201e486982f70dd208a416f8f551ce6243475581ff03fa440414e9135021e2b2437d84d3098e14c421691db0dd2428425583a30b6534d66a88d3501b633ea564c0c123dd243617b83088df70bdc00890cd0df3099402182628133434c03c819b05ee05c437d82d9045a026438086ff094212b405e8eb323ca036448185691f0e179c56485b2813301e40cd82f70caa243437d8659045a0b643748e7302e246b437c809901423acc1d680d922e2468488f4099833619548f2819b00f20bdc18486fb045a195432c91ad05b21ba473981712206036404c46fb83360bdc0b886fb236a1bfa8f2c90d1a5d1bee03c819b05ee0c2432a86e905be07f40ff8f5521a646b437c86fb236744ec1d183fd0956115407a51ad921a066c17b81710e06469605e8eb31a5d460600f8011016d447e1d183d723ca0c4c95740998132479400892ae8133026405b91e5003e4aba869c07903360bdc10c91f302e2412e05e8eb31a553e2e91a80d90bba106c84e4ce38a7a412c830490da436447c5164905a2c628aa481cce3042522661098f812375066e0b8819b15162444486807923d208a417782bb1eaa41ec517915119aa46b48b08bad057234bc6fb8cf0833701e48f4822921a605c417782bb043241ec7c591a5113246cc481916323d208a451591810572029c3198c6d0335240e114817125324a8a44cc07902e222648b1807904523d5448289032472458405391ad84ca066c7bc8bda913308a47aa889b1132273c6739161235a098c13284ff1ef207e46818cf11d56336e0c78cda9f171bac7c58718a09711fc31e904aa54f102c05580ea9f27105c19c80d90cbd17a606c913b074617a47c9927f87f246ec20b8f90a3d3434c18391e9169a28bc156915102e201e406c9170a3d3434c03c821902e247a46739163247147a6869830700f208648f452458e8643228f4c07902e2036489d8107248a47a40b89171055a458c4e7517199e235346fb808f1a5e3acc06e9170a48b2d2451582ad0aed48e603e8a2aa3d713fc27d8266a39b0ce491c51a5a3d62a32869d2b10576434a108c0d90421468691a807d24fd08462ee8210a13b427410850d380f24a9c03c8e9b25620c0c16082a500f205c48d291cd21a6029c69550d3a1a600f48d051cd82e20a948d28633239a15946fc51a594c22a34544866f248941ee08a907aa13314042d84dab8a9e36aa564d1a51592) (ReplayFast.packedGroup 6 0x15d41678884a4cf0bcc0f6526594c20884510526383e2373a145c28b2275497608c8f7c8683046489d4073822e0d0403952358d0248ae213845aa4531a04345859281f310a407c82db095518ae298862a8fdf10140754777906a1ddc38986670fdd05c60b883f8a4370aa412051f9890e107a8f6c037072d472617c9120a3870be43268700a36f0be416f518f8a0a16ba510c2e523f1026e2cb85a922e501360268a212352026a510c09b00f227c44f0914b05ca1d443aa87810efa1f0c8c789ff05f608845108a2d05564722510c2210e2e199c8568a21021a0a0e1548282a31f45bc76c8a2d1442190c8575085844242128a8c57503c5415e17d9056a14b11d48db4fad8e2e18b47d64e819d02452a556c2e5155a452a841c2ed214918be31784290469026e04d915100f227c4172804d035608548e18a2d2436463c8418215056e47b290dc2f90b5a15ac73751ed8dd20be40d582df0462087c172888711061d543be823f02a207842cb85a909c205ec93351c3809a085417c81ab230307b4841511f84620a72862c379011110ae21586309f1702a45ba4f6581522bf2798c4dd004608d2686c6290cc12e9e1728132920b0884154823e910b1bfc121c6330485220625a92b2900b18841f58618852b0fac09f40e785860c2204dc09b13fe28c488f8a2f00f227c411089e105ca01341789121142e463c15487550efa090431986ff0aea168c4028a2a8137447c51780e7052a1ba402682f12242285c0548d2b1af6026c7b24295809a0bc407381ed145a01e490d89f083db0afc18440e7860e01e44f889e11462447c51780e7145a0adc02682f12242360c50b80a9047634ba073c04d043628ac2e186e90dce0bfc03c89f105ca0bc415f9121142e463c054840b0ea21d5c3aa8e4f0eea1d0c3e180e7018644d4510813f096a1c4c33387ef0f1606840f682df052a03fc85792891a191fbe167821f120902765d38b8123da02a420587510eae393c3a1924d01ce02745ca423b9e6200f478d813e847300d405c41a5898e17aa0cdc10d0fdd013602689ce81db0c4c18b91812189033e31286a0809b08ec11c804d05e6354410c82e9014e04cc3aa874b054a44ec1088107051e3e2c093404d80f227c411d82390336029c17481eb110a22045158a17231e161420587510eae206c3a187710f6e4a9c0de81bf078201340ab82cf034a1264067913b0e7a041c07687208337029c174813305e612b438087030b4e15d43748e73014e0ba43ab8771037e068416f86290dd2066a7c2c4ad0e061c042ca85a71f0914ee29384e0847308e4894823b05e608e43748e730a7648a403c8eb3017a0c1c687413ba10e470c09d522984760bcc06242398472273a90dc2b701fe35c28fcc24124561dfa8d6c751026d3c5631290c70d4108e611d82f31e2a47cc05e8239235947263218240a35b029c03c8d0f81fe343a11cc30705d208ec1798f1523e6029c03c89f113c228c48c781a30dce0bfc11c4f1584760bcc17480a713c228ac0d181330eae1dc40df85750b0a1c0c50b4e9f85e60c223acc7590265350605382e923912ea62ba85850e062bf211cc2f30ea21d5c3c58771047206fc2ba8703017a03fc688412b82561d52103c20723f1241614e816d03e908e61678239037509fe3c0878b034244ec06c8107041605b413f47ef85fa19ec78a905a8df7140474f42cd83423a8a11dc23b054a28bc4e790b50eae1dc43a88781014e01e44f883070df627fc6a082c3044224145188717215242b43338a2b14421fbc08682cd050524164f889ff04421b9417282fd0f16068484146fb80f227c485a875b105e0afc5d4423b8df628bc4e790b50eb620bc3aa87c30eae1dc439780a70dca01e44f882e5235a241410c89e1034606ec8948a311cd60bfc51682d1043e08ec92390af144146b637d8a2f139e42d43ab87710ea2029c372807913e20b9418482d5235a3a8c48251ad939e27c44f081a3037646b415b8239145a1e2c8b782ff146147fe1699151945e447e03c89f121c3452c6d8c75b105e201a5d4ce6b14590b4e03c82d323fe36c410c90e1162a45445458cd517520b94159815302661d5c3a1876f0ee243240cf85f5037943861698db1043247fc86982b300f2438488f4db1a3fe01e46d882d323fe486c1598de2a437434c6a882d51d4547fe169915785e248a284ac1e11f8700fc74bc4ff02d52ebe0fd8fc295a734ac3328db6921b160c84a45e5962e39ac5d742e194aa0ad454442d3a2ae0b4c1708079162a0acc8a88ad285c31bec03c85e522de3b6438b91010d26243474b82e1231a2b4a74bd239174e2e4c8a5847519c924368808b1116262c1c03e853d08ea33c4702826b1c05179637d85e5121a3a5a8d0c5c31c11448e06b8cf11ef2360a74bc07d15a74a84678490d856601e488082ed16222c5c09b82ff0b861d443ad8e4f105e49343868fc7160e199c319913502323df43b586d88bcb01e454f82b322450b8631f853d1c161cdc70242d380f20b4c58a915105664682169d1570df63a5c48690d306120b84169914b0ea21d5c72787711a262b4c8b785e495a72a2415a8de2921b291c486858315a5473e27f81e2a2af01e48e7821b22ae2c5456b8a8b19aa0b948f7ce4b1a25455e8e7821b22520bb437d807922ae452c3ab877123de344c159911ea3df)))) (q (q (q (ReplayFast.packedGroup 6 0x333c0c88dac9cf3103c20089369cab12142418a109b4f14442a34d8f9d0a384a6c0c4ff09f63c440f181e1007a489a6bfce73234e0b7a6bbc4a107e92ace2078409156535d62048a089ad70bec8334d63894a0ff26abc4851fe102060408d9c9a8b1ee425f4cb9890a1afa00dc01300351e0e26e84cd0cc1100e0578585211a452209dc0af0b0a04ea153c4031d360a9a31fc3071ac90a9e026893b12ca25dc38b86670c7e261c153822105f6419c3c1875322952d3e5a7813e8c7f1c5c3338ed922de013449d8977136a0ad44d9853d135211d431f89b715aa03fc2458d8e910b068c0fa48539ffa424c33283d88eef161405781bc8807013449d89770566100c69f440b904a148c72a4403809a24ec4bb89b90806261c110840b042a25440a98aac881701344c3893b136625940b783070815100e026893b136625dc2018215060e0c144a881530eee26dc48680ff1ac91dde2c188848807013449d89b312ee26e410e89651a8a26dc8e4899f0eee26d48a5893b0a7a0bfc2e187510eae393c39686750e1a17e42ff89a90cce15d41ff8403023244d48508993060e0a8406b84a11daa442a3bbc04d136626e44b285c305e225dc172885710a60afc5bf80ff026e1ddc6c08755059e3cfc3be8aad0482054431986ff0b2e439c27085231971351602689771a8a46cc4da4d45857e339a510c2ed0ea639448a386f50142454240cc643144118fe31f88189a8718cc3804d3f81fe35ea688c1371cea1e5a673c0ff1b051dde17f86e7026e1d443a9878b043e1ddc92384b51351335627c8e7a9983142432e4bab8c7a190c58a4ba99aaa355c35c8d4c96eb14243314b4f81e60b7a56cc0db1a6d2a1e2458dee85a745bc856811c841b0d5c7c140f3852e03ca105cd451a99074601c809da01e05ac28286fe809b082c0e8809d05a60bc418480790e2e039c149813f01ae08347b9804d0d4f13fc69f404d83a20134353918d213648e2353c1d119d1083604e871705a60bc40e8820b009a01e40738309052249ac16982f103a201e41848075150d082e0e8809d05a60bc4184804d00f20afc856820b013a1c5c17886eb1d361c6c106813f01e60b7c0e58faf1a862d3c674420d81ae3dcc925420b83a20b4c178809d06121c5c36586cd0dd639cc85682bf009a01e435381ab03c2077c10682df04163cc455f8fad001a16ac78646a7813a1c6438d8ad924be3e1c0479257010e04fc01d8baa83a30c1c5ba82d3013a2ea40e881d500f247fc37f85090d4e1c5a5d4cb75013a1c5c38c8ba9013a013403c91ff15aa03fc8808cb99ad635fc0c58d6497570fcc1f5839297533e7c6d34b8587ce1c625bfc5a90ca61bfa5bac307013a45bc02682d3042a1c6c03c91ff239239e407f8b75198635ac5a7ccb902de4aa256ac2f31a7e13ec27c86fe81e703cc55fc62d04690abe0b782af22f6419a515c5010cc5179682e86be8817468483c8dd2813b0b4c04e8bab146201e458b82e50bca47245c2840b223a02a492287568bcb027403c8b17176247fc515904b0bc928ae1528bb100f22c5c15f9085169d027603c809d162227c41698a2b00f2472457e8f65081601f494e80ea9457027403c89f116fe47fa170c07d01d6391409a428b8322373a04ec2d317520b848e486e905e201e4515809d0356085418482df05160b0a04ec04d00f22afc161809d0a7a0c1c6f88a872552170c6608df4957f01e40269101157e381429e918d15aa02748ca920e957f2afc95485c31c1233067f6882509f61bfa55fccf1011e3fa4697838f1c0203748918d4c813b2b54172809c945728ac55f4ba9a3fe013403c8b7f80fa2a1a170c2d3175247245bf82e5223a1d543a587570e8602a41704ba9a47201e454391fe91030bf44404abf85e24484933804d00f203fc5a48abf198232e495485c302de35dc83c8d68957f023c8bf8d6924a6102c6b9838f230635d401c818b1ac528ae17882152242013403c80ff157e28ac1838b75198632e495485c302de360483c8d6a96eb45fc7f48d6b1a2202a49294a2b85e2085455f82bf14552afe159804c94574484026807d00f203fc6618fe91a2201e407f8cc3009a452c0548755157e1d2c2e1912502623604083846b0a963df45ba42e1945648e4159812701c7461c07142d385a60b82569d0731ef10b8603c90d3162a2c4452a82f31752029c17490b50eae1dc48438a9f13e203fc03e913b198e3f2468b42d385a62b4c03c82e119ce2a1e1838ce9220635ea170cad3150e3354179804d151214f403c82e1234a381425687030b4e1574863870099ab2a248d98a8a95a7013403c815315a60bcc4868db7060e44046dd4ad3809a054c03c91ff014e0c1c56948859c0e424c6dd42d3809a01e4169888505e6335453082a724ca18cc38084ad1d6647a605e80ff1a2d335693391f5043922168708a8a85a72214026807902a60b4c179890d1b6e0c1c8f4490da09a424c37f42d3809a054c03c82d3057e0c1c4868cd4910b013403c8a87014e054c5698885060e0b4a892c07d024d33560268a8b19aa2d340a98221054e0b9489251f585e60afc374804d00f239cc07f91e91136339c17282b3026e330c3aa8df70e96344409881271d6611ac0838f8514fa05ec7be51e9809a01e48f44885950e029c03c8b1105ca0bcc8fa87570eaa1dc43be81bd0376) (ReplayFast.packedGroup 6 0x2f6a5fdc53b17f62f441a287688a77052427f853a97f70d841ae831b068a321c6458c7f1d5a41f461492c3193a3e0461e827d05ba0f9c1f48c9904262fec0f8808313b141f696182db054644ec80a4ead88a2122263fc075068a0b7416d8c6124f231fc0378ead08a232747cc853520fa0fa464c8c3d04262fec0c6827503e2276293bc6ed0dd614c493b52cd87d22ffa93cd27918c14b2e0168fe4a32b1bbc376831523291fe63fc915d0b113bb621e8eeca593114c37686eb0a660a6435452c78dda1bac299869ea58b010c81552c38dda1bac366844ea53f1bb4375929ea57f1bb437492be889f14c4227869e990731e435a8c70990332043568c8299831bb437482570da63302960c6ed0dd22dd612b8b74a57f095c6604c7f868a3e4463f52bd8dda1bac34f86a1087609b41e952bb8cda32ba95cce7f24ca321295bcc95256b10c465643d387a63c0a29dc6ef0dda0c5429d52b3807e074c78c52a986ae014c79c52878c264a1a953c6ef0952128c63d8c6f062a18aa951c6c50cb54a861dd831ea53b39fc63e5299823e30aa943c6ef0dd24a1a944c6ef0dd217b42f78bd3250f075495a5279823e30a293bc44f0d51151627285ef0a89499663e834d17b5495e63686b3195d4956243845aa4a71acc3588c5ea47714b46294c7f98fe31cc1a68bd0a27313a42738c78a01b019480650f98582354280ec4070b023a727ffcfff137a161c4d04fff8b0a160c4d24f9d89d20d2c791467d887a147433e4e3d8a2e1522000c347076a13bc19a8001063d37f612a86649b8b04ac09b4d9f88f244e26a6c5c31d8d341e17585831d3933462b182970a4a157a3b1d13d0e633a246de43898712341c67c43678d9200a43988367008a00ec39cccc7024a364a1b9d279031a061c6684367868a1b2439c808f06cd0d661b98e211c220d64711473986e20a5c29283450abe185401486c907121ce46838f911bca0d843b14d079c220d847114739852e14942af861519d10d9e1b38cf51a020d6467f43678e720d9c1b08e148e73385c1ae8e268e631b2414b802906e21cc41a287391c7a34023b1c11f1b451ce61a282970d9200a41b88731024a1d8c0144731868a0cb41c4c3891a020d3470b438986920d5467a437386e6385c1a38e2686e70cc41a78dc486e30d140474029852e1b2c29286c91c06341c014837119e20dcc6fe834f1c023ffc6f14371868a0d546fe8f911b3d00a668386cb052e00a4678803b071100a636486cb1c06367c68386cb005237f41b88f9080531b2c7538dd31a0e1b2c292873100521eac782402980a61ce409e8d4d1bc6407470080df005234bc7ce900b1b753e7601590f88163074c7fe402981be00a47ce8093031236ec7fe9105036e381c1dc80b09b3f04846cf500b83a6402a683c6c30d96341a7ffc38f1ffd3c0e2908f029b8b38541a48e209b7b119c89b4d078d92380c92a8e0a99af00dc045492f830e335a14bc6c90d861b2c2ac84ff09fa0a5c047892f1b7a10c46838dc50326382a6decdbd19e946768ce8995080226828cec40f08122d6a897c4b3225d36f66de81931bf53fbe70a84311c55386e2068413131d3326026899e925f380c6e081931a011e7e03f892e8ec7048c67c8f9119910a5e36486c30d96156427f855509f213f414b8e1b09c61d8c23d804d12751d8e71a8e170c92380c6e083ad006605743b1879f20463fbc0478d009fdf0d3471ec11f1c463e446d14e1b9fde283c50485811c62386c2188e3c9fdf023c7f7893700fe48ea7f7c31d08fa385a14bc5590d8613e42aa84ff0d961b2414b4689826a3a2425c4297a48a28bc5098477146a10343338297147a1a248568a05144e12c421184b90fb21f1c8ce42978cce3fa45bf8dc11c6a380c17e89e5047a28144fa913b052e3fba922c2f30dfd48e624284be9e9f12c47a790aea3cb02848f2419b8442066a918c5fd0e5a1f7a913c2f323e5483e258846d097520a64038649105147fe0358ebaa2a336a48a84b7f85fe3fa2215c21b250d06c617c8b7e81a7034c0d84233846610aa3b2c05f0ec941d625990750975468622891a0a3eb0ba409c4fbf82963efa66fccdf0312371a8d3ce750fa146969418a98a34712a41fc51a180de0d0a8cac53509c146462418a6e93030da44c0518d890a120c5b85189a3123ee28c3cfb91dde407a8bfc65702c214328bdc4e1035e48c28bac2f70e0944be89784bca0eb41d43ec51519d4e04fa898d0790302045409f51259ee20ff2891c01d016d3fce0358ff2a0e712a41fa4f9f80fe04ba4cbc9811f3e41cc84d4981932e266c8658980a24339fc0e983d8a207213c200884a9e77475479d51018632137426a86a108b5437e89f87da890328ec2408a149e7731245e28c4f1e76311a869c5050b6d426e4d3840113353cee0298f3a9fe7427c7f98fd4a11b149c6bb4e79a346118a6bace791aea24d26eecddd19be06346e350738802419e8658982a0bb1024207903d890a2d72807c4fb09fe098a7cfcf9f132d17ee17a85fa9fe3271440f89c29fd312cc8984fb1943e286c86589fa8b43166c2d0832e9f5b061422d4f9f8802268a7b2c4cf09b616da798c50520793ace26390de9d0b0bd48c84e7b8ea645226d6c503064d299e1dd8a66999700e47d8425384a645d248ac6eb1e011e4e48a87931b5a062c0cb8cca9b5b)) (q (ReplayFast.packedGroup 6 0x92601c825515a5001603d8331000a17b44098bcd0492322c5ff839884932f3440980050bda147403d837119820e3463e891717a22f5c27486ad0a861fc47748249177e4b145e04917800a31f403d8c9f00a614741b884e91e72245a5e6c813000a17b428e807b06e232546608ccb18e62f3489c85430fe23ba41248c25004e3b045e44ccb9982147403d83711996009c6ac84e9258a3b0c5eb89170fe23ba477e49178bda0dc448b85429dfb14747604ec389d217b428e86ad0a861fc47748bbf1d8343a421d84889ab301ec66592c51825332e33384a70662118c2444335991a3fec19a4813800a17b428e807b06620dc463e8ccb1916317c92984e91026150c61d87f11dd209246138d591d8206648068bce9d83322c92986670dbe28426acd0090731332e0968c7d000a356427485ed0a3a0dc463686b3102606642a187f11dd209246658bda9ab317b428e83711f461fc477482491ab2308c013901f178d35661b8851d0bda3e8c3f88ee9049213a44098ccb203e2f6a665c0270116307a629cc3718b6204e02f881297ff00e463884e90a3a0dc40488c910d5a150c3f88ee9049230448158c268dbb1bbc37582032529009e01c838d1dc50016002807b193e32546548c7d122e316436e8ca506e21bbc3758027098e17ac0f5820318863c3c0c8900117b5009e2748371004e3fec5fa83bb22121e647478ee90fe609247918c2f17fe314c9308c4298a706446ac4bff8dde1bb400880391dfa2db65ed81911885009e013803102d22d960e98bf4922f199c5b08cc124ad1b769438c58800b04b400285ef0c7318e462c400580f60014263812d192a0dc436e891719822d945b68a33071a07e248bc07b06e22d845b68a33071a245c0fc46dd80f6001426386670dba1b6448bcc1d107f010c81246dd84be3072045c039071a022a096c07b193d001603d86ef0dda052436e800509c23c1c48b8c9f1982147418683710dd62d9409684e5107d2d963339256825b330412f807b066204b479d9287182904b6008812c922f052437686ef09c200440b58f070a3a01ec198830d06e21bac5b08c9f227220fc48b8b65025a2f4c9438f3a96cb1bac1b8830d0a3a01ec5b09139107e2d9248bc6eb06e20c3428e807b16c244e441f891716cb09546529287181120fe2f7883f1232121c46d4917866201ec5b080751e7618e69438ca4825b0e34046400580f614140028ca50bde327a002c07b0a122d8428284e30a3a0dc40028c970a861fc477482491ece30ac09e8bfc800b159c03d86dd0a122d84271851d0cce0ffc198830d06e2129c0028463020e199c3758639090e1b645b78a0f16ca0a947608709096e310c64f87dd03221d2c09646398dd2245c5d98c9f195a18e47e04b61993e17263568cac800b142427186dd00f60dc464f85670a3a0c3437585430fe23ba43fe82491ece001438f8623185a2ffc0348b610ce62dbc2e48a37071a07ac5eb818117d706446204b6196c243a41c68bd6800b14742a187f11dd200147cd46dd8a3a199c03d8331061a0dc42538c8b18e2116c2748beb0a0a14246468c910bde159c31186ad0a861fcc3f887e91dd2050c48b824918761b747608c2697d713a41b886ef0dda1bac0a484e1107e32349438c4c907f17bc2b3883f124223e433686731f8101ee629838b00f6311c62684311812097c62a40cd824a313203dcc53071613fc943807b0b9603346518c7508623232066cc53071613fc2e58ccb0c2a20942ae8525019a143c946830d0ace4adc63c8c71186e31ec27681431ec2188c83b4889831a3d6a2e5c6ed0dd2196a066cc77191e10c4653825f182d01ee2e58615250e314c1c58ccb09fe0dc437786ed0dd205242a984e11e0e00440b481d311122fac03d80cd1d8640e403e887ca0731ba42c0807d111d3b0e4318581109d033637786eb19422fbc76a83eb0bd630fc5fe81eb0a42024c06d80cc97d71ba437588f3125a160463a8c8d0862305412f8ca29113216c03e8888866b0eec5f5407b8a3216ec1c580530b860cd43d18e8f00f61b0c2bfd2b718f901ee1c58331094e116c1c584a90dd20ddc3b5807b11fa24442338c9480f7008c008801f1d8632942bf858111c6213c472846700f60c7c6384ec3a0fa21f2629cccb06e21ba43758c5318b24a1c30a85cb1d8640e450a8a13141e28242e1907d8b023c3c61f50398dd201f44cc8995131e1604652500b942a283c2e189da98a713fc6438c530c2a172c20f4ccb97b60e3c665833109fe321c8ad4c998aa61382643c5232071172e5fd84a909464a1c80583dc86e30dc42e5834525712fee25484a307ae07741ea40b18952128c88280b107b5172e2e583452539113e35586ed0dd631c45e6844f18f52f3635586b30d5a316c95f8c789407159c2f7858a900731d49438c468ed309d450145cb82921bb43778315190e1384296850f094612a4315919517f60d6c1af836309d20c2c1a28769179e2f345e18bd917aa0fa45de81f100ae2f140a19289250e2f4c2b385cb0ffe200c3f4876d0c4605cc5eb818f19822f1a643cbfb06b60d7c1b1834518fe1da45e64c7f8a121414274830b05b60fa463f804b00de01c40338bc117862f3c5e98bd7177a145c1f38bd50ace07c40bb8bd925860a6c93b41778286188c13e84c50eda05da63fcc7f0072010c5df4c7f811a) (ReplayFast.packedGroup 6 0x2fda03dc6ef0dd2434a002c005139621a42bc871e800b15ec2c3887b0e3d0006096800506621bbc25486eb0a3a0004291807b0bd6037606c83f680f7182c62c400198fa01ec1da83b70002325c0ee8bec8003037428e8c7d00f60ed41db8001000a2fec19884a9050e092464b8bef187e074c0c7866504bf318c12a8c1c80f7147463e800517f601ec12f8c4f0b96325c27783710dba30f420a92b30f422fb212fc07b000a2fec198837104be2d6c1cb80390fd6139a12fc51d00f6037436e800517f6172c0008331095217d461f819117a6097c1fb40dd800a1ae428e407b8a3a00145fd80dd00f607741438bed0f7619f45ee46b9866212a41fb867d841230cc00081910cf901ee06e851d000200145fd83310952188412486b90f7601ec9598be10322097c5dd407b97ee2f740c8807b17791eee19884a921f51ae619884a917da00fc0e98f1907ed03762f6851d18fa0014198837109521ae412480dd192e30f43d3c4ef0f431e6c02940dd89520cc4002851d049231f406e8f4b1d1e1fcc63e84e90a2a0dc4601825f10251ae60028bfb050e316233ec25f1789037602c80dd0f75172e37786e9231d1476198800520e5139e0028415866212a41fb43b98772037420a42878dde1ba428281d50b6d097e01c87ea849308241fb4001800231f2096c005191100060028001191101ee0e98f2680a700c49504001983a00041da83b700a6010c27f807b03ba3fec628407b97de43fc5f24053876e0ed412f807b025a023c1248be717e22fb45dd86b700a645347ce424983ba318c5e9811f1e9230aa096c043000a0cc47a0839681173ddc5f7407b84be001419883710dd220fc12a8505194601ec28e4001983a00145fd833106e22824000902700f709241cb4001983a00145fd887d0dd228741b88a0900860cc437786ed0292000431e8a1b00f60e5c27f8c9880f712a48878086800330740028bfb0dd20dc412f86ef00f6326c28a80011946077428285af17e217b47d5400189d214542fa85470fe61fc47478ee9000101ee633887d0dde1bb416d814909fe13842948525053a3104655827513f5009e2ad9196800b0dc40028027025a145403d825f03f21aac0458edb0fe23ba47ca8c05050e306c7538f05180d0a1e28a8eec811701ec12f8c0c80f704b428a8027000a11941b8913900f6320c2a487f11dd23e546129009050e2f2203dc005025a009c88c807b08622f5c1248c1880f704b40138005223214541b8843118ce2f5c35c90091db630b43f88ee91f29009e03d8c9f004e001423283310dda1bac253808b0d561ad435881f917ae32ac0c88833188107e628485ca81171454013800506e2022c5e48191186e311c3ea928718ee31d47dc87f11dd23d847ca8c7b1d4e3092045c08b000a1bb437481f916ea001404581f909ce1414943883f1811139e62c800509ce152e2188ca289cf001401384e708622fac5eb44e7800a1f545ed851506e210c48c38ca683f307a42188c6683d3097c605408b800a009c0cc808b04be2efa045cbc908622f5a013c00500f60dc401c80270a12097c2e5809102d21aac04581e909d2302c0c78c0718124a1c2a581d3182a305c5ef8fb900621fb20f4c37100f6001401c80270a12172c048808b0a2a1aac62d8803031e30dc623854b18ee3ee43f88ee91f2a30947538eed18f5022e6308fdb024630a2013c00500f6009c04581e9201230a20f4c12318c1022e1248c12804f001401c83710a2a009c0458f951fb630b2045c3710f521fd460c824918ce063c35c8c4118aa4a1c2a58ca31f72329a013c027011607a40fc8249183907e600283710a2a3e543d487f5094e0cc4232810708ba1ad437686eb05b60a6c354852b03f2063c6328c451f724a1c63141f9824630d20f4c027007207a47ed8c1f031e308a0f4d00904923012045c027227200141b8808b086231ec6128c0d258a314a045c0050d6a14541b88f950f4e1efc2188c7b186e188c13e867c804f01947b9400586e2001448b8027025a022c6388c5f19261adc0fc8199031e2f3c61d8c4d0a664a1c2a581e9191a323c8c48bf883f3317c35b8c9309ce14547e887f10fce3ba46348c11179e07e461d8ea72022309a0fcc05f0f4205d47818c2704da10ec88a408b825a009c48b837101160e340fc8bdb18da14547e887f11dd231a463e41f981160e3448b807b03f1022e096891700f631b44ed818f03f2022c62149db825a009c48b8c6d0d6e31f42738515000a0dc437582db0a92285450687f116fe3fa477489db05fa307463489f900862f6c83d80888fab183436e4027800a01ec37686e9004e322c64d8c9d0a124a8a013c02709d231f2013c91716da1fc43f38ee9192a2ffc6338c79179a31a45eb8027185a1f545e04c698a2a407a5ffc0050a121bb4374865b0d8a32ba19ac4a90946129c943833496db325428a83710dda1ba4656850916da1524355865a96db142448b80050dda1ba45b692a318d12db60cc818f16da097c0458bbe979b06640c78bd71783022c6204917800a245c6574b6da0022f0a569c6ed0dd614cc14886a0922f325460e86cd00f60dc437686eb107e095482184e3098e1414161869f052210ec800891718e62f4464b8c3d005a3c0c3d18c4f1d1e074c18f83bb17d9245e5ed8c4303224af2409cb6d0a8d1476509864913d5))) (q (q (ReplayFast.packedGroup 6 0x97e232825f11a60a1c17688d909761f6c3a9911d10950a1e12f88d3062a0c5c19a88d9096623841fa85d911b6420c425425f84be0a1c19ac3ff04022362143c2ed062a0c4c46c84b311c23e9432f85bb0bb2030c42588db0826394c8f290bc84bf2364124d0df0975080617681f9a28212fa0f4c317062643441eb857503bb02846e641a588623e5a096c4b321b213c447040b1871e18542b1408d898e13442d9408b89d6151a023c3470f36384a001c569034a16ba000c003008e000440080b1189501ee03c893a80e31a2c22d4053887e30ba023c001008e142c757400387fe00040018c58800b10245c3400381622002000c05307fe04b4002901500e20924096853b189e05240968005232a14242718f81000614ec000807500a60ffc5fd83710bea311c1da92cb1d1e1fcc62a807b23aa0a4462b85130d5a150a03dca090982444c1ce86b718ae4b0c6224005825a14ec64f8c7d06e2000400180530bea4b2c74787f321ee310a001c12d0a760c54000805307fe2fec1b886ef0dda0524001800518ea325c01683b717de00fc03d8ca10a5a13842848ca3011630fc28b819100a2314495981d317fa059406f80850e6a1fd47e8825e81170014096807b194201c476a8c5080f70014628800500a604b403d8c3f202a16ec1ff808c80f70014029800318ea0edc5f7812d0a76325c000802d07fe2fec1b8819120322ff49598c50800b000c02983ff17f607741438005076e2f92002c05307fe2fec045400380a60ffc5fd81f9025a14ec02983ff17f607a4000802d00ea04b429d805307fe00141ce8bfb06e21bac2748ee10f323a3c3f387f30006287c03d85cb06f617b46d3407b89d2000c096800106e201ec61f851700a238f47d0826d0cde49dc71f407b89d2000c096800106e205248ca85091946444c71f92c325924a646314003825a000402983ff17f60dc4001819903220a1c6318c3f25824b0c0388ed5194638fc65085130d5a17cc2a14005825a14ec000805307fe2fec1b884a91412000c1438c97032230fc80a80711daa08041fc4003825a14ec0008149189e31440c88505232a30ca000c001000614ec00240038002000c002cbcb0072021c02983ff0952443a001c05307fe2fec0018335000a2f4c1438bc4800b01ec1ba800506f632340a486ed0dde0c54650852d09c214242a5437b862a014c1ff8bfb0dde1bb40a48505050e48ec2704375862a1bbc376814918ea31dc282852d09c101ee02983ff17f601ec0fccc7501170a1c623407b86e2144402985f309d2001403d85430fe63a3c7a5806707fe2fec04581dd050e2f9203dc31500a60ffc5fd86ed02921aac0fc83750d6a1ac46518cab0b9601ec298859286eb0c5437784a9094605246468c910a0a1ab43158c92800b019c01c8004866b000c02983ff17f607a664b8287189d000e0f4800284933b54046c201234500161bd808c800709242ba831500a60ffc5fd83710dde1bb40a48bd117aa2f2427285f50a5a0c2c1da84e10a122f5c19a83b917760f7c7ec87f30fe23a3c4068fe500062efc3fc84c306ea2f0c5e281d30cca08dc12a864b178e063c00243df97a2145c2898bc317b201c476a8f5923aa188450c43b98bea13947a58e8f0fe6150c28b8bc306eb01c476a8bc4866b1ab435a86b717b22f3c9618bc68493014c1b885670be207a45e88bc909ca14441da8bc504922eec7d58f4b0f321e7474787fb0f661fcc2c48fd9066a2ef41ba8bc3040240521bacbc90616050c0c7871f178e18d49608bd6866b17c41dc424980a616ec1ff8bfb2566468a0f4c0391fcd014e09680530a76327a029c053025b0004642405380a63224066c3e71951014e644863909ca14e41b885670a221054277812d00a6311c5e28c4523aa0c2c124811f18420334375837508a228544398f9114161fa43398c5680a7322409684ef082a144431c85ef09ca0dc43748bdb04923a3c22781e906ea0f7c0cc8a13253a00b402991090b0e2d944e441e98c7213940008371029207a40cc85470fe21f9c19a8c790a1246549538889186d0cd61b8802d221204946488509066907a60f48c66889f113c319857e889f322431c84ef025a144420a8bdb04923a3c2b384e506e21ba41ba83df0332284c439887722b90f7e31c84e506e2316c01680532212139c5f342498a2217bc2b384e506e21fcc3ff854721ee06641ef8c34825b13bc20a85110c7217bc2b384e506e209243f987f11d1e1f9c3fe8c5907be04b45e480531776113c5df43df9ede4052096ce8f0c7213941b8812d07be30dc0298be1180e113e0e98dfc825b18e496085110ace0dc4966812d028606440288fa104da113c28885670c661474961857e8a3b18cc27285390a3a188c3f4887711160dd436b451d87d23002227c63909ca1aac28e92bf253e31ec655830b0c6e1fa2124c63909ca0dc42a186ab257e0c5431c83710dde12a425181490a3a15e435a8caf0c564b0c5698c3b21ee0924227457997ae32ac87b8ad31881147635592bf0b9113be20a85110c7217bc272800106e231bc6248bcb09de147474787f321ee150c61c86ab15a64afc640451d86e2014c5f481d30cca095460744ef805a14442f784e506e231740cc8fa30fe63a3c029910917d2139e1d681d3017910560008c850072019c8624249979e0dd463f412d87d2) (ReplayFast.packedGroup 6 0x1c5c248848b08a60a5426a84cd062a0064008831309a1037626c84d50bd607e406e47fd8aea1fe691884be8fdb00040f047d5a16642c23ddc0a1026913462ae918a83f31b7426881f9068a107c3dd80fb07fe11942dd84bf0fb2393c2e584b30e220bf414a848902321efe09688d083f313440fc841f083a1eee2568e6883f31b742dd841707fe119407d84bf0fb61d4c3ec8e4f0f4212cc38882c508ca07e407d47a190ce4a1447944d18b7603ec37484d1083a105c3d047b3a17e45223d0c12d07fe172c47784b31d8e12f416288630f3b45ac3ed413b85d204ea3cdc0a91a511b76011801101fa03ec23d8d928b9704b449644e580020b7416b821503c11096162813681bb0c5418b80dc85a70854778428789ca1b720a3d12900460064143916f0e321c5c85682d30cce051c2568295003e004405c802301fa172c272879b10a21094471479b896211bc25c87d90f8e44b4086884911961dfe05486888b97233c47c885b11d604342048d5c828f44a48b78719215a008c00c82d3027e0044096886311a223f40a38087111e12c423785cb118a0b041f5926889cb101c27245af85de16ba38fc7930cfa21e236ec8eb0812216a35cc12d11691ad68ce84071c3519f618a83130cfa33f41a5868786ae33ca33ec3150626383c1dc8e1e8ccb339409b464b8c6615e21fcc34507f118e673d87da8c6b1e0c2bc40eda39203b22fac12d124917ce23d9141097117c646e88b9090a172a2ecd14b1151172e25c85c99d12452a2d9c3590a76212a2d7c2c106111626156815304422ab22bfc001200915e617c85a30dfd113e256844e8a97452c83884348a77156c87244c188fa020c09843f989220d621cec307199903ee1fc8023002203ec29d84c107f222fc2a588cd04420e722a5c8bf057e242432187831af1151e2d190a0873b14ec26082a5073a22c41fc88bf05ca135400c85470482190c48482bf110e060494888cc8a8f1dfc39783f9229622fa2a1d08b047d14ee18384c18a7613041ce88b107f222fc172821b110e215c44d8d13014e392a260c4c11d3e244229dc04d10ad0e761ce888705e60fe445f84cd0046004400f816b054e489c10c88e70a5a226c05f8153015e03ec685452d8b46453a28ec023002203ea1fcc23707f1144615d830884cb0bbc11482bb04c913c611482bb053513be03e8cb689d34524273ce89097d1396209884e89bb0bfc83a44d1868a0c5464283130032004404492648203040460e44c38862325225bc409097911de76284b6889f0c5c18990aa887f0854741441d825a237a20ac6630dc10ef60968862873b04b4488435980220d1400c808906b10e266a2882c8707203c325435986260c541c44335895a1c020a3c91d0826218a096c12d062a0c4c19a814708ca0d620a3c12d062a051c1ce835d068e0e0c67c439d828e080419a812d068a00641ce8f75077a0d3467f43bd866a0c5471043b986c633da1cec335025a008c00c80110626007c18e88e507b215d41b84147866a0c4c70a831506263844096834506260d440a38cf487070d140a3437186e244f21bad1a72291051e00c8011011105160a281470e490cd61ff812d098211dc100431981b24372141c2ef21f104b609684c083d3021c1ca41a584420a0a096c37503d204b40d284be825b0c641c1812d06261f6c3a98e51228e43d4050857522d90c661ba83190fb61d4c7289147077643d218cc1e9025a12fc25e8465096212cc18c83b9073a0c5418b841b06690ee61dc8900873b0e74841848510b90e762428918863312cc2588315063210fc20d839d08b61a1c490908310cd0e7647c908310a10e0e0f490df070610721bac1e906ea04b420d8417082a0ef41ce90df07070c5418c84bf097a119425884b311c60e0c47943bd877a216c94180a90eae1d4c3db87db077e125425e441580460064008801f082a23921bac1e906e90e760f48313073a385220ed23911d90ef6176901d22ce160424a83bc873b0c4c0f484c1025a0e74232838d071612fc67a8e190fb61d4c72891471f8e43d420e86b71bf60c1c6f2441d8626217422780db083a353c48c83eb0bde38721cec12d073a105c227c85d00220c4c00f80b911da02a4698439d8626385c24284c086eb0c4c70a41e9825a0bb4227837503d2130c2328487073a23da261c1e909850e76211813706f71d543e1843283d3113c23284d1075a07a43ed84bb073a12cc243881f06f6249a268c44f08ca44fc3ed839d090e13421bac375025a113c23290e1227e1f6c2688487073a0fe2268c44f08ca0ffc18a881f121223b425d84b3124e3e942ec8919082621721cec39d0975130e40f8908898343841fc444f87fe10fe1898315072a00640088086882b136426a84cd09ba215c84191aa87f3215c03c88be87bf437c12f43b9a1b20c5408c9100873b12cc25883ff062a0c5c48083f50bb223e4209885086f70ffc18a831711da101c19a891884bf11ec25d41e985da1d4c7289241228d04b618a825f11b2212c1ce83ff0812104c1bd88d311b620d43ed81e91aee36f42dd85d90bba235447088ad025a0bfc388439d91b2097c18a831921be12fc25e84b109662354470845b0d0e121446e437b87fe0bb418987531ca2451c87a80a1248215d41ec88d286eb0edc1da8dcc86e339d487a43358bb20fd2143c6eb1cd1)) (q (ReplayFast.packedGroup 6 0x31b40008c31011e2f6c0c9802b0dda1bac0928c9509a232b4810875d0fce40ec02d8c2f00d2114c60186a903e214ac65444d18dd21bac362856487f3310c0258c6d000230c40478bdb032600ac13a8f090ece1d7c8108cad09a201bc64283f91f051346636808f17b6130e08f8c2e87f3396493243818dda1ba41c043dd800230c437686e9046e08f465686cf0e6d0e0627d865a86cf1bb43758cba869f000461886e9046e08f465686c50b710c56008814b0dde1bb41a98349193e31f429484fd09c10c4e0008c31069e0d4c1a48c89193e31f41c0832b17ea00bc65242878a561bb437588090d5210ec19b835306ce327a0cdcf7f183903ee07d8c1c825b131c34f40fd85b6199c14e8ee681f7000461880fd18da064c0c380fa81fb00440008c310dde1bb462c808f17b6065c0c48c9f18861dac0a5852921de300c2708f2f09fa32b463e80fd21fa130a07ecc7d194a12a42518c8907aa037c1ae83b5131d03ee5ed8cd7188503b663e8ca5000230c416e84a905ae128c5fa81e707ba06e453340bb85b20b541304091852e157a013c1530379008e30786fe803f189488f40198cce44b2008c0270022006438c8866803303ec008801901da216c1898027096612f43ec8e4f20a649644224011804e1c64008801981da03ec013831507fe3e941434011803202440118011003e02e405d80fd1a2d024618991c90b95006600c8313012204b48e485f5033608541fc412d81da0c4c09691c91239024607d84b301da02444758319862e12f2048c0fb09660c6404885c3115e451418bd29b0fb5024618c80fb1d8e0bfc04888ae833703ec20985cb077a1ae200cc0fb0a2200640138315062e0ff41fa80d907fe066c2e586b9090a2dfa0cdc6e91cd212b424284bf0fb61d4c3d084251fd1006607d8319003203b401386670e2a1aac24284d50e3e13643748e69095a066c14384bf0fb21f6c727875309a218d43d0471f85763ada00cc0230032004400f8fbe89ab03ec26a841324721f64727853b1152231c31ac4b320a514ee24286b289ab03ec0768921118213362599142883b104c1dec2ff1a990d666a592631be9066e45588b3116e05ae23c90ca81db0c4c178821b06120064008808709aa0c4c17883bd043607b41fc8ea522521334160816b24d60a9400c8011010e2244438886f033621fc20e80ed06b221e220ec4870a750fe618982f103da009c26a81ab233d0ef61de863507f21072344c21b077512de25984b68c6b009c18a831708360fd223bc47720b113662fa85cb090a432c3df43bd8626086c00885a3244e491431a82f11e22095c184431381f60ef426c922722520c4c1ff8027062a0c5c23d868909661e0c1fe88670186206a344c4b90fb61d4c33e90db0d11136638f87db0ea6136433e884289b303ec18983ff0e3e1f6c3a990b5004e1c6445384d90633009c18c478381f6009c2598719114d1c7e07d831307fe1b7623d84be877b0c4c1ff812d077a009c18a8317114642ec40d467d85d204da306c2bb1fa903b643c80ed10810d6636a83588c173934304c189032e376a2f8cef30fb517662ad86de8a23009c38c44d9896612f43ec87db1c9e1d4c85a889f20a6224a268c92112324164467434b818642f2189c315004e0c5c1fa41e98e521bd206ec2dd0fd902fe66f8dbe804f009c07d40bb91e602a4433409189663b1c25e82c50f39009e2688091017616ec763802705fe1ae2013c091017612cc05f80dd062a0064008831305e6009c3038603010e0d2c1cb867d03da0eec2f8402785e61ba405f802701ba004492281e904363c44184862104ae1b4431a41e9817e037426c801f036a0b7c0f483090c42092c368878283d3024405f80dd099a0064008860b0a22021c76a830702d21c7a048c5bb0176024406e80270bba211417f80bf20ea182418a801900220c4c23281e8812316ec05d84b30812009c06e85dd115e0bfc38888350ea6182405f831500220c4c00f80b9025a42d42ec9075112e0bcc232821b0b46078c2bc839501220c22304d1030812103c46945d990c61024477451181ba0c5400c80110626182c8c540bb81ba44a401388f30a2202fc6f580dd2252009c47980bf0022007c10d8867114e02ec20480ab1a6d14462048866817f02fc01380dd0c0a183430483ff225216ec1dd851109663b1c25e82c505fa1f6c4658753223a2122288c3bb05de135400c80110612172c9228891010e060c43382571d690eee1778510817f009c06e860d22520eec2ec80bf0b9517662dd83ff01ba3b1c25984bd0fb61d4c17f85dd0bb102fe4798011003e18d405f88a7015e34aa2d9c47b0d65147617e8ec68777009c06e86050a3a0ffc89483130b66231c45d84b308f61a246c483bb1b2d16ce01380dd0c1a0ffc008801f08360fac05c85b308ca1ace273914a8b67004400c80890b6611ec6a446ad88f61a22268c5dd01b90d2e00c84d51d4a0c540088313010e19f41cb88791096232487688ac81db0c54189834a804f0374076802701ba44a42dd85cb09663b1c25e844f858a45021a5c07f028f33d40a38cf8804f03741ff844f01ba44a42e5812d07fe03742dd88630bba103c45a88df05fe41d42328479004e17d20fcc1f9069638ec3578e0486971ab435b8e0c83f3382c72086b31c71051e1a58d0281bb037436e80fb028e) (q (ReplayFast.packedGroup 6 0x32b421d819721d23bbc3f1408b86a6000461884eb0316017c0458caf21c63bbc7a3408b80be0004618818b06a61454275852b257a1aac71e81750fe209b47748286810b03b4025804f0d9a2b4c621803d005e321428a8001186200ac1ab92bd098e14ac654805b091e43a202dc00118621bbc37487a30f521d7c3fa87d3011606dc2f685ef0b623292027c03d005e32142538caf011e2f6c1ab804f185e118c2218a0a809f00bc642808f17b60d5c0008c31005632bc01e851509d614e418681410dd21bac0278c4325523c8c3558b61010a09b402d8f5307a632943b3876d0cda19a43af84c516e615ec3e94085805e32141ab8001186200ac28a84eb0dd6021407e8671019a43a47758ee481fb0f4c3368b30819b06dc29c8b610d560d5c0008c3100561454275830d02821ba4338866b21d21e8c3d4875f0fd21fd40ae857b011608dc65285ed0df5021637486eb16e619bc597405b8dda1ba4280865a809f000461884eb005e321402586eb051e0d5c28a8a1513f219ec3378f3d21d100f60008c31032e03b2017c0fb007a3254027802f193e3d3460e402f983a000461884eb009e00f464a84a909460dbc2818329194a0eb402d8bf507b606e401787610ff6280c066405b809e0ca402d83cb19120da45ed80671ee9016e0008c3109d6013c01e8c9500b632bc25484a3010a03f4617811b183a0dbc281832907b63d0c7ba8bdb01fe00ac819411b8eba1d7c3f387f31e5a444c6218cad0296141c8ca40fd807a325402791a1098e0dbc60e4085811e2f6c60e804f00b632bc7998cad0652444c1f483cb0fea300c8178bf4809f00f464a805b195e012c63e80fd011e2f6c08d819b193e013c7568c2e809f09cc2898001186213dc019804f010a307424886ab0a921fcc747875f063e44340ae80ab036e08dc40a8bf484e7144c0008c3109ee00cc37487330e6a1d7c3fa815d2226152411b8cad0d5616e20cdd0fd18b1046e62c8c89011e2f6c07e8c7d00b632bc37786e30dd21bac08d8bf5142628540cd8a09076a0ebc65281d90b6e16d44e485010c0e1f446568ca9105a1c242178790833703f40478bdb02362fd40008c3118fa13dc019805b195e1bbc25484a30dd20eb41ea902303b2406c7478c9f0fe6144c80991130bda4264656411b991231f425484a3014203841db83d7131d03f663e80fd193e0d8c07640fd807a3254814804a807b016c65782db094e119407e8c7d007a30bc22f84411d7e310c151827d164e0d7c1b08c9f1f6e2f6a01ec0fd18fa00f41b080ed811e2f6a01ec01100b632bc07e803d193e149c37786ed01da21d427040ed98fa13ec95a403d800230c463e804b0dda1ba428986b106be10c476d8cad183a1fcc12c80ef1da200f451580ec81fb016c07e85350a4e327c08d819b06d62f6c0fec03b1dc5066e02d80fd0a6a149c0cd811b995e327c3588c4308ca0b6c2538c2f08be0a8c220827d16860d3c36b40fd88ca016c65780011862129c07e8c9f09d6046c87187f10fce07f4617845f1e5a3afc62141fd80b603f408d819b83362f6c0008c31195e327c27590e30fe61d7c015815d046e30740228f1a833701bc7c6411b80b632bc07e8c9f0d62144c232804b094e0dac1b28bdb1912019c1f3832b07d20d0c6548ca51806117c2a28e8d0fe2310c3f381f100ae05ca07ec0110dde1bb427e84e110ea120c441405b80b62f6c033819a80b73e44617804b2586048464a404b98da023c5ed805b023609cc64f804b01fa32147c884c281fb000461884eb032600ac1ab8f23024a1fcc64a875f03f9012e0008c3104e6327c275805b0236012c636808f17b6064c657851301fa0a6464283571e46047c3f88c2f183a3ba40778fb521d103f61398caf04ee1b6464f8c6d000230c40478bdb0326310c07e836318fa0d3e7998c1c853309cc65782770dbe016c29a8e99234244ea13bc273193e016c08d808f17b631b40008c3104ee32147c0811b18da00046188bdb03261da4621427789d6064c01583571e462cb41548ff684e731b40478bdb04e6049464a427380b609cc65786c906cd09ce02d804b18da0004618808f17b6064c01582730d9e32b4810875d0fce22246218529030509ce0088c6d07ba016c08d808f00021bbc37682d705b60e041318af715da230c13a8277188630bc29491a109c2321427e9264823731b4355811b06ce32bc35783811959046e3558c6d0dd21bac64f86b724ae1594656405b80b6046c6428535011e2f6c636811f024a30bc8d08c948237004402d814b0dde1bb408d8c9f0a5209cc270411b98da023c5ed811b098507f61a7815c8237000461884eb011e2f6c1ab805b18da064c015829924ae3c8c3f98c1d0ebe3fd40ae405b84da31b40008c31011e2f6c0c9802b0dd60b6c621829d05363e446428f530ece1d7c8108125195a32541a7845302ba3f142758c9e809731b40008c31011e2f6c0c9802b0dd60b6c025826d00b646e4621829b023601bc6428f530ece1d7c8108125195a32547e2834f03fa327a139cc6d000230c40478bdb03260b5c16d84fb09fa403c6569265047a27aa02dc2db053a01b414f404b98da023c5ed804b00da130a025c0110096005c63686ef0952128c62183f9195e016c642806f24ee4a7c3158c2f192a0a5c370850704e6327c7e98c7c80b7310c29083f9195e) (ReplayFast.packedGroup 6 0x5c0a48430829b0bfc0ad401d8292008400e82f1029a07842ba83dd111a0774010814d02923dec00e45b183461d222c9d0b10faa38a41b18cfe86e70dcc6e98dbb031233c22c8c1871bb515ee7028dd3031636ea182c60b1c9a36bc0c88dc280430c1418380208acb15d430b454988f6016a2a2c08324dd14d610a8b4886570bcc195452d895a1c1228cc66d20de11d42f2451782be0d2228ac2b11f05144611790a289ef1a0c118829e89830ab426044eb842e39c2270c4fb09f21bf226dc00d00120472268c52309fe2082233c73122950ee60f1900307b10ca615e832886a7119c1a941cd800207321adc35b07710d9610484d0829f053c1b244d98c06335216bc0371fb5037616b80dc874b16641d242af85f60aba26ac6e718d513462979130869f0a441a744cf83aa4482262c2b12149130e0009210893302ac90141fd857a07f20f7c2fb03dd094e000825280e7035c03941b385ba06ca247c36b0e2d1236179808a8903103c2098a0e8117022c38c447182de35ba223c6e9236d0f5617c83d4888712941f6845a88830b9488e435d86720d7221ec585208d10c6043926a87bb1ba41ee442f8c8e18ec262429d857e0a721fcc7db1b790f2e20986dc86c31ee412f435988f212ea181c47f1b8908f62dd8358803b31640a6814f003a0bcc16f401d9ce6007445082ef21c2225200ec01d047a34ac0a481b91b6d08f60079122803b39cc00e82ef10be211c82590f4803b39cc26d84cf1be616c47b28419001e007405b82ef029605241b083030796346c68f8d25030e21b4446823d0ded0f2e0a58149079602fc0708cdd199a061c66943dd85e639ca1edc3e12249040633d81a480430f6c7398021001e04021edc00f0042053c0a4905087ab085c29643cb814e21aa1dfc6970e2901be4da89b90cde261a034c06900de39221dbcfff129a254c2c08956817301e44c940138026002405c43af867244421c3c135063a1d5c3aa87b70f860efc24c8432870b103c25f43818e8a03a21b7c4871e51022e045871686d71a5c348808486d312cc394880686cf0ce422e41db874649fa028c33907ed00ae015818900a2395c7d041cd839a076c16f43658a4a18b40424361801e005c043435f8e2e39cc0cd435d9e263ca2016c02d06ba014477a435585f2470c0d88e910b2e0212045c52b1d2215a404542759c0638dc13a8dd886a7108c258844686a31a9448a869e80230044742434f802245ea1a4c01122350d1e0088d7e8137004404d434380224aaa19bc01124510cae0088f84865300448b0431580224aba189c0111a110a660089068852300448a9428980220a22143c0111a8d09f6008925a84ef00449494273802246f206ac01101a906ce00881b283fb004490c41e9802245ca0cdc0111ec505d600890e682e700442c941418022174208dc01122b103f600890d681f7004486740ef80221642076c011219903360088f0a81170044766408580221382012c0110049017628b805109d6064c015805d1f420ac41548ff71c79017628b84eb032600ac3b387e70ebe1fc40ae82b70a91016e25981e880a704f4231404f94b6207c52c404b96e6438457c403d898e0602017c0fb007a327c0178c850096129c02780530d961b5402d845b192a03341aa834917b607f463e4053809e00f464f802f190a012c37584a700a601740428c9506aa2f6c7af8a3b0902116c2388b98810b00f464f804b005e3214027805d09fa1bac2538fcb195e02146178463088628a202ecc7d068e0d24644819b1929014e027803d193e00bc642804b094e0174292836700a60a4c22e838501150176027803d193e00bc642804b094e017422d8463010a022e1359264810b0e1c5ed83510336322202eccaf010a013c0178c8501160174066cc2f195e0b6c18a8c43054609f44fe408b810a013c01e8c9f005e32140258f51188628943378f530ece1d7c2468c9506aa0c4c5ed4085807a327c0178c850876014c657843d00bb123464a40538dda1bac292869e809f00f464f802f190a012c37580530876016c0278c43258e285495d8a1080b71b2c36a8caf087a3252027c011007a327c02d8ca90a46014c21d802f190a012c0008c310dde1bb437486eb10ea284c50a8f2f09c232b427184fd18fa013c3b38f5304da19ec3548cae80b700f464f802f190a16ec62c80851e1d014e01e8c9f005e32140258a0b00a632a428c805b0f561db402e8c4300be05cc62c808583d612a4375900b0c2a0fd202ec4a71ea2118c22e86cd15a5016e7818337188601747a88c2e80a70044505803d193e00bc642804b000230c437786ed0dd2129c291887514263cbc2708cad09c613f463e804f0f463c0c6218f5108c60a5c569404f80661d7c324815c807b00bc6428001186213ac0428c9506a6013c657843d0d6200f4199404f80960004618804f0316065c6218f5717b5013e0278ca9005e32140428c9506a6012c375808b15a6310c95e84c700b61a8c136829300a60f4a02dc02f190a013c6548085192a0d4c0008c310a2a129c21d845d1e063b2c02d802b17b5022e1a98515000230c427586ab0a921fc47748f951ece30746178c0301de0a4c0348765023a310c21d8f5721d22f6a027c02f190a021464a83530a2a012c0008c310dda1bac253808b188614bc027883305223d5c36386a917b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94e38c916f0e362d14567803f22522e7420982c1144e01f40b782ad24de37447d7829481c700fc5d280e3173a10745678b9d08262e94259834f05e206ac10a84bd0fb61f7c3a9872d22962c349588253058207845d09171144d038e01f80e30bee2e9425984f5161a42fc8a545f7881247845bd44f584320a0c5d0848521960eec5a240e3974a2b3c17f84b3007e17dc58684f522962dec3a880e31c9e086c38885bb250117de01f84b305de17dc5d084852196430c5a28a830576183e10d83088bef038c2f4c21b0b5d038e01f8a83216a029c3ab87550e861d2c513807d08f6038c094454988f6430a1a7cb9d069e2a0a275c5a51dad0f560d8827a84fb12b473783a30b5a12ac31391e31f66141c757800d085909ee38b867f03f900fe01f827d135212cc4d88e9b12c644a44d5808b133a04ec4a784070e2e1c642ef827b08f6122c3598d931c4e25d414a81dd01820f5426d427d807e26a425989b1135e09f48d485e9129e0dd44ce427d935e09f44d443d585e2245415d814b02c246c213ec62b04f7258c01f84b3136245bc4c2871b12720ab40b78dcf042f0c1c6e9403f807e26a20a6c5870a9105268308e8706b100fe0a68149135e1ba417c91c9133a00fc4d887190b76085c4d59145080e1f6c3ef87530e5a452c4ba928f04fa177c37f835f0aea26b42fb853d1271085e34b803f829a05244d791c9133a00fc4d591450fb2393c82989630356111c107d13b01b2046e8ab82d300da3f5a01fc14d029226bc8e482f90b4615e413d89630356085c1ea84eb088e142401f8f0d0c52046c107427b829226bc0a685a32392267417f827b07fe10044c8837b12ea452c3a887531c9e1f6c38883590b7641fc4d6437b8af2168c947865104e60c4c2a8861684f70bfc0a489af029a168c8e4899d097a1f643ed8e4f0ea61c3c8a58975225626b4337837b1309052613d89b105da05244ce901d225226aa0a4c27b13621c5c38c86b1135617941ff840d1322177c34487531ca2451c7e390f5014215d41ec83210292183a358c14d05e2086c870830912ea0b0431545e585da17ca13dc27b135617944b1814d05e208548ab88310fb6438425d89750582355a2f2d2730c6909ee0a682f104360c24870897505820eec4d68d570bc905364a7827b135e1ac40a6808b1361053613d89af05e6489c4d584ad0e021ba40a68963074603d489d414d895a1ba40d185c3029a030c1d180f5027d1ac64a7899d22921abe3a986898fb6097a13dc68904f61a5e89489b084f709ec344c9ab053b49ec3cb427b86ea267437282e9235a10648f08e4f0eea258c17f81a30e221e2c2dd8f6d01860bfc387827b135a437c6cf427b843e199c0d182ff03e605b413d829d130919a62ad8e608c57207c4d6460f8c7a26b22f2d0cb1309168631c914486f70bbc37489a909660d643ec87db1c9e1d4c8a48f01129e06ac4b186350d1226aa188c21b03d90c3e0b0916486170c44185837b0b410c2e18783110616183c045830b0bca1024203912910b117961859129109a104c474430f86220c3c18586690f8a1f043ad87db026a12fc43280a90826179447845a1861e0c2c495862b090a11bc2d0462b861e24ac18588612252246c209860f897e1f6c3e086688b4318ac491458f85f247241938dad0a0e1bfa188c47b06150c3e1858311061e1b9c259847b0f7912762ef8336886f1ba489582f70b36163c1af430d8d161a04010430b8c1e244c1858311061a215403c88bd01fe452c3a88755093a1f0c47a8433086e119423f847d0c66192448388d7121e0ce417986ff1b0a0a9c2d0803b19b1183e30786968d531d6c8a542ab84420aac40c469f8b9a1c6234dc3390746105c1fa45d19c9e174234bd129054d1a4607d813e8ba30ce4388870f0b76199c2e8466ba46a0e4c19082728cd30c2c18884328c8f0fbc23143ed8d360fb4912463b8ba60efa1f6c3ed08c518ae85688fa8c2b1c5c22984591c4509c60d182708c1f01e442a428582de0a1224ec311061e1b9c25a849c8873190c21c460b80fe33ea2a5c6430a95180e114924686f70c2c188837b227917d61d58393073600ec07d45e5a44e247a2e8cf712215172e2c090f48b7f01f415981308b6f0bbc78041cb8396094a2b4c079136d159e25f874521910d8e7028d03031a376a1a6c3631c320d34712436386c60d5c70844f5896e3a24220427185f642420d2d14b04e20692247c2ed1d390d862ca8020833f11ec4038829105a124c1b0417797562c4c3248bac80ab14f403e82b920da17fc09780e9033e067436086bf0ace16fc02a84f502ed123689e843188f6139a1eec5a5087d022e17984ad01150dae16080fe817302e4579435580863a5a1a7c41321810cae0c38dc0813315a404c400f801e0caa045c00f01150d0e007848c866f003c2474329801e0daa18ac00f06a90c4e007834e8137003c04d4299801e0d0a148c00f066d0a260078328850f003c18a427d801e0c4a13bc00f053109ce007829083fb003c14441e9801e0a1a0eec00f04f9066e007827682e7003c13940d5801e03520adc00f03f9052e00781e88293003c0cd4141801e05ca08dc00f028103f6007811a81f7003c07e40ef801e03ea076c00f01dd021600780ec804b003c3eb4021801e021200ec00f0049005e76f8700801f0074010814b001e) (ReplayFast.packedGroup 6 0x1d864af899b077a2652286cd551a02036c69c43a782e60e9a192c32502c614321d3c3a7016600723afc1af03c90f4e0c683d28ebb27040cf897a8e9b107c35a8e26800b104c002473584121cd23a4c4851345180e15e86028e8b3bdc71a4737893e117a39ac22905451cce2d5859900410e9e1d3801c8e6334e46aa8dd91a02370471981891df51ca680183988e4f0c141b986d50d9611822fbc5f706c51a1e8be8dea8cc303846954381870212fa126c00104990d6e67e835b0d0e383a214c47b1bdd03ee2f580030cc1027e08b80fb019a027a1f7c17308520fbc22e4721881e10245af434d9e7e0d342f547118aa61564010470f867e1a2c23047098b3e0a4422f84270282198c2a786d68df712fc3a280ea869b08d48ec4147869a051a371c4c70cc51b7667f8ad91aa50e9e06683a68d9b129c92a802e8d8b1ad46f5466f8bd6008491a91f907f519860d781e68c6308bc14d453b884e18c2289c5a90cc10abe33782ae85c3268c20389ba842f033416f410b8216086c35b81dd81c6042c2bc864d0362487c10d85a305e60c242b586d1035e10ac2ea80208217042c10a82e10d6d042e01f81dd01c6472436682e10dd2042c24581591a721b1435b822903ad077617080e305e61ba438b87190a5607740d5821722ad077601f80e305c247240d4815903ba288c5cd8b7700fa0ae405480eb0e9a04c20eec0e30e2e144c04d924504da0b840ac848b23921c5c7ef8719007e06a407184bf1c4e38bc3ed841f07ce1d4c0ee9151068a388c29d8dd90a7a0f4a289c2e101c60564245803f0e2e1c6429585bb239206a417986e90d4a1894316924505be15d40e481cf0ff21e6c5bb42e18dba038c01f91c903521b8c93382150d9a1bec17085128dc7038c36e803f239214d4362c1a90d9a1b1437186fb973e12cc35646e38a261b8c25b86f58fb61d4c09a46e3968e11ec03e8135055a339236ec3d501c5042e0858413173e2c242668b9a8a77452c585410b82162e8c29d8b0e8d9b3e2c0d480a90d8b2ddc5be83bd15791b0603e89cc8acb1ce470141a98aca06a45c9415988f611fc5ca41578142482a003c15702b2001a35fc07f19c11ae62d4859700411ade23d8a86861713b418546b1a5063a2425b430f84f61c5c14b85ab0cae0c3a26bc4cb09ad0c2e1858f6a8d2f1d1c2174007800e10ba344c4bd1d0e1f4233fc40f21810ad629e82b50d8117de0cc8cda8b1702a40538a708acb104c903451393be0ef451444f58dda3ae2275c58b06171fec275405586160152275c30b0f5d10be18587b0800f0c2c003441186161c821c3c1ad05310d3e10d84ea84df01fc13740e580fa0392188c2f10621085e78f8ea0834f02a4202847d070d047603f87ee823701fc2084109892610ca082ce5b1cba0472071c0e3172e00fc03c90e1160d038e0848e9b0212038c01f8105034e085c17881ab042a036489d811b18b20b7a10bc4f514fe0d3c54041a7842e0b540d38217042a0bc441883518fb61b7216ac2150b5d085e27a8a7f0403104c24641058212038c01f810523c249241008485042e1d4c3ed84bf097610242598b7c842f42d49418a7084032a041ba8b7882ab12cc0ce41058432084475191e1249244ec2ee82d500da07b46a881831ea23acc082410981c604240aa9129007e1234209881f173507f68cc835082ab00fc38b916f0e363b248948155040207f421782f1042e438454e4217852e138c01f84130a2615942fb82ad02de085a2fbd0e113dd159635583091bd6373c6f886cd170a05bc6f78de709060cca289d0e115d110be8b190e114a508068948155007e104c7648717058207f414b86570dc2119410041558e2e199c8b78acb168210bc0aa8b090ea2088415487811ad6288a217d16f0e363b2438b82c103fa0a5c12991d302c2288c7f0879284a708742d7410981c60424129434f88260a0686f923884a718ac40f8ba2833b12148614109807e17dc084819c8353104c2048b76833b06740d3c41321c22c220cec10b0b662c3a085c4b3097a1f6c3a98155077a042a0aad14b161104261a782f1007e17dc10d830903da0a9408484b304a60ffc204840f02aa2af42758ab482ab0bfc0aa855b0c42187c2ba85bb104643d20aac03f249e282a085d14b1539042618586e511fe2b445878a29168e0bb48a5807d05f605bc11087510eae1d542bb8aad0f161e043b7877d021604240aa81a703520a040ce82410e4e144c217434f807e159427a834f082629fa2b2c03f0bee19fc259868907fe103c2a48a4505fe1592344c4b3007e12f43ed8753216a452c529467f95a22a1458782ed216a029c0d187570ee206ec0a98a288bef123420985f70bd22e7c315c4b307bd17de24684130bee2e7c53f8627896615222fbc48d081e0ffc16085f715a2291455a84b3238a156c861863308ca1b822fbc5f7150a28a45b190b5238a01f42ad87550c664874370874b018611942f2c5e5027d17de25982ff0aca42d48e290c30ea218cc2328e4f209e1b6a2b2c4b305da29a42ad825f0fb21f6c7278e510e221bd42dd85648bcb041c09444f58a92458c2598b9e869f2a1452283bd14fd094e25985e481c7038c74d803f01c6094c8948b9d08262e8491c87df0e5a1c642dd85ff0a7a289a129cacf22de2d1438b866704a62c348a582a904421d443c08d6b144d)) (q (ReplayFast.packedGroup 6 0xa46014848700e6023c23290ad02fa03fc1b1823d86d201fc66341cd86c61202039c3070052121c04782c1057e1194856923f0bde12fc3ed8e512496209c07c83bd100d01c607f8d8c805300a4178830900e61db41788251005207b491b82c1239242b403883ff083e0ce479485d707de3dc424f862f027a05c485085bb039a08f213bcdb31b92062c6f6423d864a03e411e882281f316cc4fb407180e20c5407c813d0e6d0946340825081f304fc7dd8111069901c6387833f027a3c4c038407385e200a418480730052204c07c4217a12a079207cc0f90d960bc401481ed05821b44039854f0aaa0c4c29d842708be04f416c92350dda48dc8568217083212bc1f04217811e32cc7e181e10b4a1afc40780be81f3023c014807305820bc40f680f9083212bc10b813d0e12201210bc2c10dae42b409f86bf042e186414881410dda0f6a10bc2f103da48dc160860507c603742558819094d03e636b861f0c4216942cf8291028212bc3f784430dda12aa039c2f100520c242ac802905e207b491b8073082e0ce41a282c10d5610ec07f84af042e0f9409e80d701a2175c07c801d0d961fa40b184e304ed085e160802905e207b491b855900e60ce491a8417068a42b4355843b027e044408b823523b21c4436b85eb0cde05c427184a9042e058c13bc0ff04ee0c966e78df1031636da039c41f011e01cc2fb83eb07d204f41d292350e1e1c8c230873300420e9c36386cb064917de09f8111074e02d48ee4559805217dc19c82c105e207b42ac45f785e200a40f69237011e37ac2f7c413081e120455c90ed165515662ac857b8d960fba2acc393073600ec8c142518d161b1c128437787260ddc1cd45538dbe203437044f7882a36fa22bc629049e198a20ac41519d606246e84415832624ba048c68b01210fbe2ac85530fde3ca21bbc03b20590d9e2bd8415031e06546d7436386c617dc67881911ba50d566df8355032a061c6ea43559bfe062c6e84099849e0b7a014c21b05e20c1c04c80f30051094635c86fe81e70ce491a80f30aa60c5435c849f0dfe1b0c27b40f383621b7c370868f0d160c3432a91d90fde03cc1b341d786aa03ee0e2824c805302641788339246a03ec388802900730ea40d79183071e00d401c8ebd221500a604c8339246a03ec38886ef0052105c1d791fb027a0c8c1b3849f07dd00a604c80fb067248d438883a900520d943b5837680530bc4856821b013203ec2ac8339246a1c441d486ef095e12ac92181d70d1e00a43f48457027e07a4061815f0e4e20a408f81251b45075e178821b013203ec2ac8339246a0c1c36d86630ff6075a07dc09906720c1c128918300760e4c1ff807501f6030c2c8c47b070103ee10d8307013209441789183007200d436f868b215a0ce401d8393082e03ec01b9151068a1aac21d83fd075219bc27182770acb11ec251cdd90656380a20ac5911b850f3e70485ef1c0909de6ca83331b150946370833907320e6c20b911703af1ce46c1409985e20c1c10d80992392107c0d881d719a2157c13b813d0e1d075e0d886e90dbe1b8479b868f0d160c3432a86b9035e47643f78b4f0ae603cc1f9845c81330c1c04c8603003d02660478307043648dc0398099027a034438781d719a2157c27d86da83af3cdc370808f005e075c32b801105b20d2423d874d0e661efa0ebc0ff08f6159204cc08f043604fc04c8cd10db609dc27b84fb083e321c22a91ba813304fc91b8073043642b436f868b08b2115c04c84a3095215bc1fe4099827e1b7c22b84590d163cdc37082f103ae195c0088251061a093c1d4809909560fdc8af83cf095d075e79b86e10dbe04fc08880ff082a2afc10b81630a0e075c024482d868214d2414c7e7104203a43a187df097a12cc50f90831479209e2468a34904714744ec421785e204fc0888235042d182e41184830c15208e5048a150d62284a410ca19146e1ac451a46bf88f61afa11ec2ff047920668ef83049027121c2ad841b0672187c31092350baa05020bece99213e41e40be90a7217108f611e8ec6900f279440389d6882b3cdc20a46bf8d7e0da64f58a1506d2284a407c409081e35d455990ed16492036284830c8adf15bc2f544f78db61b7c27d84f686bb3c7479f866320aa1b6213bc6db0dbe0d7427d855f0a46134c13b48039c0204f408f8da08fff0e6423d874c84a3195c12891d906191fee93e86db0dbe195c12884f723b212940108711067e148c94b44f78dbe116c794833f0abd007e34786db0dbe13ec33184d3003e470427b47f58e7200a23afcf3f0bd61ccc3af44a7894e18bc16f47f38952442c01747ef884e18bc3f6d1d90041019e20984091581005600a806300ce11843f4c30d157e47623f3c413081228623f1c22124350efe2f183be8faf127438c47d5880e0ef23e9c39300760e6a3dfc2f51cc51ee624f91688f63209c32347af862609cc19f87908f5702d41d347a9867248023d1c485171d0d6624983588f430c6c1ec479da2962c8a289c2f9093e109c38085131d211e6e0d584468daf134c263868b0cc61b5a3c8c3a308320fd23c1cdeb1a96037c674466b890e19aa3b6d2490a8e06c42bc849f0c9a0c4c139868b0a9e0cfc29b882708c519ae20c83390ab619ac34d43b9816a0ee23b4d14b12e11d9e4bf90e113891d964b890e11331) (ReplayFast.packedGroup 6 0xcda1bdc2090aae09cc09e8695046308c415141f984120bc42058f1d03f20b640d7813d21e617aa18ac029004a0fac1f8820d000600ac161831506f6000c014802507d60fc4106802b062a175419b8fed0aae03742268272866f11643104315804a08341f983eb00520e542328239862a37aa015c2f11db244a438b849d074a0c24161928f0471000e10682f1061200941f583f3041a082401480030baa0cdc1368415028200aa20ac69504d500ae0db88050ac2138c27f802b24d635d2015cdbf19fe375c710852100550cde014802507d608342668414800700941f583f3041a13340148f3f066e133c374800301b9133e178813d21aa1a7478f81af0bd5133689486c488b30504376844d884e12bc2554415827a0fcc19b8491084e117204cc0990dfd0836012821b07d600a4183820d1fc6158c27e84fb089a01d403083910736144420984090fce001423d8414889b0bc4014820d1fda3f8c27d86ff0436158c20580250e2e0fc41f983eb072a08e622584af0999083618380250412086c1f983eb0186083403a808f00c2021c7b9803b04720e4a20acaff05720b943324355a29627ca11cc465034a1f9c1c0420d860e0094104821b07e60fac11c839710021e4c3f3813d238e083211cc02507d60fcc104823904363cfc18380290d6a0cdc136820d99fe38a46eb8e2106c6083219bc3f3101209ae09e90d484730c1c012820904360fcc1f5849d04d60e5c28587930fce08e2135c21b0d6a08e64018cfe80a3037417891770611009601280510472023c130c38d085108e6028823903cf02841ff81e6847300948ee4051804a0144009c013038d02266e3818b1bd101460128782806b06bc8df4013802608e401a83ab00a202220fcd22f072d071e3438d4a804b086c01481c7004a02840e980131eee3b5478e8fe3060e1e4c3f381e788f61bd425f41758672118a012c21b038e3cfc01282f102ea000489a813f013e0b7c088815f046905d6014821b038e3c747f18f3f004a16ec17881e70aea05d410d8029226a0c1c1b387e708f6110c3fc8a37219628020e3c02505e21bac76c87170e36177c1948b4f02c24a3c0e380131eee086c014813f060e114c22c8373099e12146808e031bb2388c03f8514838f177c38b832905e200a401286eb169e05840f38fed0a02140c10d830704ce04fc7f0845308b21ffa022c41f0d6a09aa012c1c5038e06b40d782d9043616ec01482f103f200940228f1d0bd63f8c295871f0d220c1c13080370f261f9c221847b0fce082c25f87db0ea611341588ec705fe2762022c1af066e1c5c0e281ad05b2086c1788691027e0c1c229845904c2369402282d70ffd07e60be8ed9252900960e481af043600a417880251e3a3cfc2f58fe3067e14ac1a681c5038e086c0149135060e07e21a6d0c70dfd07e632e834d034a07e4267434d88b60d34789426b8ac60d520d2c37304d60d9a012c2f100521c5c2f181c50392071c0d681af04361a4409f810708a611640d283430dfe3924012841f068a114c23d8dd91c62385c30a87a71a71069638b86671db2069420a834d883e0b0c291838f06ce133c242834d1c05148e161820b06e60d3426741a5882610240338b3715fe0bec0d244159db20b0c6df8415007616e4288cfef1c4d10561d28d35082a39520bcc17905a50a3614687ec899f28cc51c90831435133637584aa8903431c2ae445f88ca01f41c0444da50a287a221ca3b14660ef44f1409f827e044434883ab013d0fb627c91ce867b0cf4292846087cb44d44fd8a050d62281a1cdcf791ee6099a1cac39b072a13f441243e39f92401c7ed43c78812104c5c4863d00090e9619c839b23f633b47b4436d881e10243908b5d099a2bc21b4d0151b5243521abd135247a1a421a6c2b1056e27a218ac4130812001459b90cb17150c3625f84bd090a120c2598b708523109c32d423d875e12420e6c11307f60fdc789846307da1a742b741138672392207dc1130a210176204840f20ba1c8459290cb16b900a61788029035608548c0403d8a52157a014c029090e00f48e482f101f60c2410d841f03620174367855f0e02148c846405d81f600f40d8805d225619542cb830d0db101760148487007a472417880fb0612086c02e4147a4ba40c207dc029090e00f48e482c10da615e402ec6b5083e01c201ec02905e200f436a830900ba1dac074d13502f90176014803d05e21b541848487011e017485684650a72086c1ff841f01f603a43648373074607540e98e7f09a2478c02983fc81f7209c25f87df0e861eb439685ff0b76402c03f826f06da030c19891ba81d311441f4813e80bb00a424382f1007a1b54184808f04361b24367843b00ba03a4047821b05e20dcc07d807281d312047008cff1bae38b43f08e2a80bb00a424382f1007a1b54184808f043603fc02e807386e6363426786b480bb1204038403d8052121c178803d04360c2404782c108ca42b407f924b047900f601e86030052121c02e841f00e6023c0be81cd08ca0d8c25f87db0fbe1d4c3a18147018603a403f848d1425051e01783a3027e114422683c7028e44f4509405d8052121c03982f10612023c0be81cd02fa121c0478e291c0233fc6eb88030dba04fc0e984511b7e38841ab805c807b01cc148868f0db244d408c92470c52035c7be803d0cc5))) (q (q (ReplayFast.packedGroup 6 0x11ec13b404585e2005c18482f1002e079c01c91c90362014c0f6804480a7023c35a841f017e377441f8d72807300e40478487002e10a201cc01703ce0bc40f6803906120116243833905e20b042bd8729060900e60f382f10612000c856847b1bde0b0436a830519d239fc01c83ff01061d8201cc5930ec9005e18381e705e2005c0478339090e48d4079804500721c42022c6e106ce154c284845723b1005e18381e705e2005c8e4804500a601ce24380f280a71ad420f84f6808b07540e280450dfe44ac223800d028d005e18381e705e20dcc1b180170002071427f82df08ae014c24387f50db5014e178830706e60d8c27f81d303aa005c2af84d11cfe024419f8073083e46ec8f1805283cf42b400181ce82ff0b8400990cb02fe101c4c141e3927a24c449b87d51285077e4bc8e6b1379075e17f895c839f24f4498894308f6071e2e184dc832324d44a0893d081a12320bfc989137e432c4dd40e581fe03920a0ce991f5903962dc875d1dee366206ec75d0b721d12015c6b5083e124471340298672479c0898f130add004e4df8407134d000e4168013000600a401582f1011e037403087eb027a0e8c34d841706723ddc7b9832307ae078c24f85ab08c612742958e8b0ebd037617891c9226a04fc07381171fb63f2416b83e310223dcc0e385ab07860f3416c82dd09560a44134404182fe41e429486188057004c00180290056169406e82f10612010420c92810baa201409e83f306ca03941bd855701ce1ebc0e4842703c60f146f580479b9e379c6f98de5008e36da072c4910ac2117427e87b88057004c0018029005501766e7926b032237c480b833d206d00ae8e480cf082e492c01584131bd5010609f91dd0222045c3d540359db21c6c1b186a706e5005e1b181d706e5004e00980030d360ebc19c84170436005c3f580b5064615341ec849f0b3216ac24e85eb0a56014a00bc01300061a6c1d78339082e0d1410d802908760e5423283070412030c8e4813d002e104c015836306e61a9c205402b9466207c51a40179c420e046eb8e01238e0f4a009c08f043600a42b180030922004c183813d06d20d8c72a926c8027124410d8563226a04fc0be83070222045c1b183a71caa02d42864003802604f401582f1002e000c38c8029006a01741dd80e500c23ddc7b98f7903c6106c020861e81cb004c00b8029000600ac09e803500ba0bc420d861f0c3a37ac2a881412332073c3308ce880bb0bc418480e70836187c30e91ff09f2154404c8231028100d6009813d0056005c0018029006a151c2d1849f0c3a0fa4248845c806b005c0478029002604f41b482f106120a94001871901ca0eec0e4805d1bd60c341f487db0fba43543a9872b0cce00d489782fd05fe27645548aaf0a8232e201ad18d006a0c1403e85391972077a072c0170052004c09e80c300560bc418482a500061c64073836d1bd60fa486a84150cce1a7404c8141061a18643ed87df0fba14e41f687530e861cac65c80a101ca0d52020c55107220df40a080412455077e5718d9d16ad0766374857908564a3c328824b0aa2004201aca3d006a451a009c02b002e004c20d8029019f124421440998d2a1a74146402b8056030c09e809900ea033c1ff8590819f005c0018719011e0ce488587a9094a119423186671bd6104c204806716fe2e2a04cc02b027a0bc400b830900061c640148099019e34fc0e4c15f048e09548518172819f033c1dd8d3e819f0ffc061909f24d611ec01a90bc8133005c6f5924b0fcd00ae00b8013083e098400b801303ce4772009c0130f05009637482f103aa071402286ff05be058c0af8d0c802f005c012808f00c2000c0148f730055010635080cf232500ae19c8719060e04f40158041072202c4900404184360d9c020402b86724544015838d08c1021e2898462808b1ba40ea81c501320272012c029004a005c00180d101ae086c3b5871905e20c1c09e804506e60102022c563067200040ea81c509fe15cc16f855d029e145c19e804508c501063f38040808b112c150862e804b005c09e83070186000c38c821b005200941ff83e900820d8c8a8845f08c10106061847b217a0e0401a920d01fe00ee6b0811f1b0500d60548fb0804b00941b1802ba2a2405473c40258fce368467f811f1c01005e0018719043600a40b884a5002e158c19c83fb0716116c292855d099644d43504017802e086c0018171094a1c64014808f06720fec1ff838d08ba116c03181851ee60d141838367088611ec5d48dd91c46202c71940178436000c0b883ab09521284014813f06ae1a440888117004a0ffc1f0841f068a005c22983991d62010423d8730802f0c1c1d583570e32086c1788537002e00ac0e981d90f26110c1f2882105620f3c70340178952128474881c9002e1ae2015c30704360d8c22183e50562082a012c3070436000c0b883ab06ae04fc250871900520fec19c84510d6a1b740e981d9008a42843054003841a00941f883f307d600a417882090006023c0308f77010e3dcc01b803b006a078c0ef8fed05b204f41c98465005607e415186950d3a05042f541f985e200ac0738269047217542d18141095e3b72015ced9093a039c28082688007083401283f107d600a41788003005607e418a830883f30fc41f983eb03f217541bd86210b46) (ReplayFast.packedGroup 6 0x37600184bf0fb61d4c078401f88f600e402f801f08021024001814f129612cc31c84ba803f00e4248805f0072037400180bd0dd2389c69c807116fe0bfc83a86670b76044489a813f1aaa0f6c0f8849f003e3762088c3e904d5037601c8003031a02f42488d3880a711ec01c86b50072017c25f87db0ea6000c20f80bd00a634dc06e83bd00e1037605481a480a702f40c68d368093452453240438836037201cc47b0072017c2438339000602f469c8071031a0bfc5bf90750cce16ec2eb8f7123f900e6021804900be11ec001840908360ce43748111096612ec3ed875300720bfc5bf90750cce16ec029411180061024038895912da068c8a482e90eae1d543a987710f861f6c12f849308660ed40df40438092106c19c805f000602f469b8071031a0bfc8978ec70cce16ec02140498006063c2598049080e1024002848509761f6c3a981a4809311ec0c784b3097a1f6c3a98003009203c60c681348093000c05e818f096612f43ed87b50ea60ce417986e905fe0ef45bf8ec70cce16ec0c881a5015207241c6837f06961ba489a813f02e2476c0888117073e0ea41d5801d078206d42ba82df0e0a03c4818824f0091072619c8f2908c204f46b141a5a292254a0c8c33900a5063e02f800300e202f4001821d1a5500464ac801109d1063605490ea80e302a4057895880bf42b402f912908f600aa02fc3431db21c6c8948003017a11ec02f83ff080e1024089898912a6259c09e82fb2292068c05782e91a321cbc6918bf304f20b4202fc003068a1c5c38c807107d60a542298107087612fc3ee874b0c2a376469c8d5500be3c0c04987a50e7e032c06d812880e30ce43eb83430e32044c06b80d1040e01c417986e900c20d1c27c850323da36320bfc4832079053e390909a800b0014170414785ca1f8a0a0c25b0499042e00181dc820311fc21c40e585fa0392079c003021503a62378f4e81cb043408040dd890e0ce42ad83930fa60cbc281837719b21bf43f58112817f000c4a640918d3e0bdc0488085093e1bfc2cd80ef065246ba04fc4870672156c66c809f0fa61faa058d27d225641142cd80ef094209cc945409f8672121c2ad83f70bea473204ec48520e9024617b80850e01008e01186d881132a5c1ba8b8e810f1a243e88587092a4122039c07f070101ae25987b280c71d2c260406185ee196437f405d810a1bfa023c485096611da022c483023a1d043a187b50fbe423a01ec9a1134e170c4b04039a2922512001c003068214d400140358b3a265a00fce990282117200ad0671345004624289c28007000c00a821b05e20c2401a83bb02fa00e423d801f008a1ba42a38579251e127c12c824b0ca20044023803d20ea3fa42dd866703b210ac248852708b5011e4b6898d08e2250a022c003002a086c01a83bb007211ec00f8ff11a0a00f483a8fe90b76199c20d8339008702441fd403d85fa075a01cc5e9002900d607f8015043635ea014d25f073500962528646803f44a400ac015003e00940be90150052454407481191fe6021a014c17d0576144c0be90151f4e0a3c2314025803e000c00a817d1db2073c0128029006a04647f9403581d20052014c5b90eba3bdc15c8e0a804b007c00a817d00060aec072401f802a05f476c901500060bc415f801f239206c4039808f0b1e1ad420f8761007a0d6a00fc01502fa0afc34782f103da4054366860302fa1a3c76c9015003e0094243835d237601ac3b584df03021b8c36c402582fa1a3c76c9015003e121c20f835d1aee0fd41fd84a50f61005e2e19074802b005c1788309002a00a401a800308f64724012801705e200ac6f7804320020e4401c83bb03a20c9201cd1c908f60b0c0bf80390089010e001847b239200ac6f78339006a0bc4021838b081637ac6bb817f0e0213841dd848080870bc41828039013a010c6bd40398986095c37f40359db200d438c4029802e0bc41848015002e00942148039200210a424883911e6a011c1928f7300c2018c1fd8f131cfa00a2023ced90e3212741618161064901160448dbe8073005400b802508523cd424880390d360ebc20b804508160c141cb9003027a0722022c4171bd61a6c76c849d05860c842d58161008d00e600a8017004a10a479a84910072011402e838b09fe102c8f38f5d0123442c09e8fa880bb005400b80250006011440084291e6a124423d8ce9072e0ffc25f87db1ca202440e5815f013e04f402e40918b721d7477b906b03bd011600b926b004900e61788ed90e320b0c24e8161060a3fb46c04025802e005400180252392078c76c87191d3e00d6161928f0939009600a8038802f00541838017004a00d40d28564806b4724001893f03c63b6438c8933093a0ac49478ce6802f0c1c00a82f1002e00e401a847b067201140489001034a3dcc030806323ce3c4c0e6919b08c502466ec8e03031e061c7178dc10162102c7b9806107f5011619c836306e6102c00081d5038a13fc2b982df029e01141c58053a2160fec6bb84a5027a191a022cd011bb20634701403580060bc43758ed90e2e1c6401a849d1f0e014c0d2804480a707140b08f16808b11ec06e8dd91c0605841954039800624fc40f8940802f000c2b1808f06c6064200ac2f1002e0c2402282f1002e079c01c91c90362014c24381ed0582094400a83ef1ee6)) (q (ReplayFast.packedGroup 6 0x12400884b3000602f4023803901b20d0486080aa817f01f4156812e815712cc25e87db0ea6000c0e48a5f0a3a16ec0b884a107be411453c4039807202fa023c3ff0d6a03640698339090e479c34892350fa61784388403985d217ca00ac0050022012400a8039008e104c74d80aa808f3a6c4d340399d362e2a00ac0050092004400a8191082612cc0018341008d0056008800513461d24259870701f2450c00a89a512e61ba401c41918966000c0a740c7818e26820a7c9a1170e067453a40899d0e1e5a024c08907fe001410c8341009102260448005002242a40a78283000612cc25e87db0ea6072486080b1a29625ca044c00521520224055c003002229ec4d387a30105022625980050432000c8548011032202241dd8046811312f43ed8753010f43040e4406ba2962c02023d0c114ee011c52f404981b2074201ac47b038100460028e9b00060014008803507fe101c20480130d6a12cc06c834123ce26240d285bb05fa20ea01ac06b006a000c02481e280d700d40088005010e000c03581e2810f1ba4001895905e612cc25e87db0ea6077401c81d31292195428e87010b76128406c8170807344d408c85b7040a13c201ac011000600d401c80ab010e43048a4849509661d5c21e8bb68073000c0088035007202c4024c4b3063100d61db8035009212cc03880871389012634485a1137900d64ab803512b100e600880030b6a001405e8049007202ac0438d3d0b0a0d045a98bb7008e2eca01cc039090a13a2024c003000a0d040ec804909661d4c0e78088806b12cc2474011800a004401a8219050634fa01ac409000a0d047e78034837f036419f83fc8023000c00280bd037e00440ef800303ae078e038810988f604220ebc003096612f43ed875305064a140ee4011837e000c05e81d7000a00440efc06b00e20864695401188f6077c0e0801083bf07040e9c949008e25520dfc1d7037e39ec1a841bf800a06fc141800303a629743598fcf2321074e1418003096612f43ed875303ba4a0c0e941dda296251a0dfc00303b212cc0388fcf061a1f6c3a981be83b312f43ed87532292012602491a5002101260ec8049090a4a0c54a41d99292011c01c41d786820012044c0891771075628185072489074e8a5914914b507462ee909c839f1f6c91c41cd8576449a0e5c2fb02de22120cbc19724a1070620480a902131ab409a849509261d5c3aa87b70f860f040848434837f451c8a48a98821315d40e5409f85d6161c3729149015e1d443ab86f70f161dc40e0409d890e0272033c0ff1b2500b61568284803f081c7219178800b007c0018005148625840168067013e2b1c8568ac301e317c491c409f803e00144b0802d00ce000c52184b3218100b600f8005005a44a4563402d896600b400f8003000a290c4b090c107fe027c559402d8966007c0018005148625840ce8ac28047104c1c48796800b008c001801f000a42b4016803d9716269c53d8413086242d2016c00308f600f2002c47b003e000c01181bf005a03c408481a30009072e3199244800b42d48618d410eaa1d4c24985750f861f6c25f8413000a2e2492286332111042653a8a7914f6104c38c86b30b761f5c52887f90aea0182078c0030de203c477987db097e0f1c8e240f1903e29da016c0bf1346269c0d182e901e23b6438c87510eaa1d4c4c185bb0fae1dd43e187db05f60ac40fa84e3097648e4332816f005a04220dfc03d090a2e1c00283bc807b0bfc2598707097641d43ed803d0b861d4c063d0b514e9008e8948003003e031c0a784b30c5606fc0118003017a029c86190c109060ffc04f8a09011e13ba011c4b314f211ec12f8b7f0fb6199c3a980230393452c52841bf817e06e60c6825e829f000c05e89a714f611ec85a80a70ea634e43ed84870e4212fa063c003017a44a40c8814f14f62e3c0538d2b060e031c50f414fa252064417f814f0966000c53b84852196450c5bf8a5f14a2199c0a64191817e1d244d3818f896612ec0c6c7db02ff1d4c33e414f8966430c86090b508ca05fc1ff85d10ea1053608c860c81f31d244d384b3049103c633e80be81bb0c1c697409d8d1e03c2029c5c3013900968a58a9a803f007c02984070812037401283751379009606e80530812007c012837512d5009606e80530812007c012912906ea2712012c0dd00a6102420083ff003e03e44cc8025013e2702012c33905fe121404e8b7f219616ec3338025131503e6175814c81e30afc2ec40dd80a61024203840107fe000c4a2894b12a644a44ac80dd013e255206ec2ff0672000c242809d16fe432c2dd8667129200963f991e7221635dc08c8024816342b40018a9321062a62041c5f1097d017e20d809e80a711ec00f8053062e12fa029c00309d212344ab40498d62298c8658a94807325541ba89c0803f11ec00f80530072017c02483ff080210240a784b304be02c43ed87530ed1012606e805f0072014c00f8003097e1f6c3a982f3017a03c40388d370092184c89580828093000c03881ed0b5e01240be80f902de348a078c03900a6007c25f87db0ea603745bf8667000603c4011808282230c1c1b9408385e6243405e9285010503ee08c80fb03d1020e07f808f0ed2363468b8d67198e184c0418d9703721e7a011c2f30caa02c4160802281e30bcc184836b1af5) (ReplayFast.packedGroup 6 0x12c423790c3010e297c0d6802a803300140718013004a01ac055810d1b7a1f643e380190e2d02ae3b18b3a810f104c8948b3680cf021c0128013000a019c07f80ab1b7a1f6c3a983d5037102ae01f80f30b1602f468b4087802601ac00280e31b7a1f6c3a980b11b7a1f743a5846f08ce2b9c08680bf13d901ae012806b010a021a030c69f0e321c5c2e98693029603bc03040858dd60bdc780871905761c5c2b886990296021403085052361021e012916f00cf001423d806680e344a4012406b804a004c00280e31b7a1f6c035916f0f821d4c0ec913f03ce057c3198e6680d700948b780050026038c6de87db0ea601ac8a58b0300e22bfc4b98413039e27b2038c75300e2294485a897280e31c5c38c85cd0296058410d8a210526058c4b989ed027e1fac9254025800a004c0128b7d00e22cf4086846f1b7a1f743a589a7017e287a038c0250026001403882f30dd22df42378dbd0fb61d4c3e0914b160a0aec1148f010cfa42bc53d8633007a098c5c7848b143e071415c8dde80e30014009802516fa1d8c5c8405588de0bf433d8fe8804b001400980ab004a015403880871b7a1f643ed8e4f0ea6416c31a8aab229619f457382d514bd021e23784b3166e043433d8e650f921f3c3e587530e9e1f7409a8129097203844d04071800a004c055802500aa021c00980051b7a1f643ed8e4f0ea6416c31a8b391556452c837870b15ce0b142dd813900e207b2043cb3702d62e1a02acb7716660bf4259847b097641d43ed85c30ea62af433e853514e100960f181df01560bcc37484b30026031c02a82bf1b7a1f643ed8e4f0ea618d4012803d0caa06448954025804a02c48ab8413010d015600980c708de12cc6de87d90fb61f7c3ee8e4f0f8e1d4c3a1876f0e5a1d2c3958635029e01540e4810503e107e60838e6483e3268c85a8a76839325848618a4280ab004c0e689611586104c02a89dc829f36f43ec8e4f0c6a1f6c3a9846f0966009403580b10e1616ec06c8ed321860722063cdbd0fb61d4c8a58aff029e00f4063414f9b7a1f6472784b3029e2e1c0e686751581078e0028013096611ec01f80f3218629c20efc005002602ac0718dbd0fb2393c82d87db1ca21d4c0ef8b3b166e451c3cb90f50c6a028452f8575087e2aaa0efc013015600140718dbd0fb61d4c3ec8e4f0ec62e248a581e70c6a2c0c0e68ac481fb487c07e41d3836a1d42055c0ab03a6004c0028dbd0fb21f6c727875303c6077c90f810883c7074c055801303c617a46de87db0ea644f40f341ed9306029c52f41e794f242d44d241e383a636f43ed87530fb2393c055801303bf452c582905b15ce0c440dc40ab8026074c0ef8dbd0fb61f043a987d91c9e11bc25880130156269c86190af0c9629ea055d05b03ba11bc2588013000a2ce44d180ab218629da0efcdbd0fb61d4c3ec8e4f03be44f45c841df8ea607640eec42520dd076689f8b8c83a7004c0028b7d000a004c25981d316f21abc8a58afb0bd2042407141d38966121425d87db0ea600fc079858b026906e633e81c8836b1f1c73241718e32173485487170dd61894316857905be06d48bc81d282c30bc43074141821a19ec732410985e61954160912b0b5e46d43088613045608b436c86e1005203bc2448531072e200477f826681fb0bdc32a912b057a08a48da40f9863a361a04dc2f5057a08a43ca86f904c647648eb814101fa06e2022c5db1e4a39da009c17101f2004c04d827b000a05c408481610ca6491428285750e2e0a5c271916f1d361c6c38c80bd0d5610242c58d371a4634ec0228d1d07ce062c1998d3282c3102407184b108de058425c409b802605c4084819b08de102425884b90fb21f1c00287190e2e122c3338e2701360a520ebc1fd040e06d40e9c01b027d066e002858b017a11ec0c2c48b1a71026e083912c80571c6438b852b05e203cc23780050916389c0e9802b052a2e141a28e23013646a40c2409b8136136c0608d9281373764136819b01360a4c7c186ff0a12128a0e9c2f10c1e15e40558f2a838327d401a8aee821304240b8415f85e2057c15d8fcc82e305c40e041d1821a19c473241ad85ea1bac89581b10b2e0d7a0b8c46f096212ec0b0c7db0fb21f043a9817082bf1bac17a8f01035a08a48ec816102be052c14c87150e6a04fa0e7c2b9039d05c6211813702e204d20e7c7dd0e561f7c396853d1cda19e465c403d8452111c0d682f523b200f2038c0d900e244ea0e0c005007d06e61c38fd4834b0b3c11f41919e020af42b68ea9236104163368cef08d101c60d58213120601b4254810480930af411491d705ea476407e8fd5020e01f409440138092004a01ac10d017d004e0028013032201c420481a5006a038a0d2c4b10d590646009810981e603e6237840909621dfa009c005007e36f4258846f0fb21f6c3a987c11ca245244ac80f9002626fc2e589c50212108c09b817188660b2487840f99b7a1f6c3e080f923ee15e207cd13f1389034e0b7922c80930124259846f09761f6c3e0875308de108c09a878f076610ca055c21b06220eec033c48b00cd0126002803f081212dc07987db0fbe02f42c587530e86455465b91490d81011e208873c807b0af432a91d70df203f414c8fd4807311d400ac66d16fd004625981b8800b005485680030092004401e8015000a)))) (q (q (q (ReplayFast.packedGroup 6 0x156c1b3409b86e641041b140118136004407580f32252006404580a31b7a1f6c3e080d301e636f43ec87c708de12c407489c11316108c06740eb81360044075813502be18cc07990af01e61f041fc4135a252006405180f3225236f43ee874b0fb21f1c045846f096204d40a28413039e07445024145898a2d4a09acb55006a28e2075c09b01d31d8c07940d3a3ee057a067c10d0ce21122051c2c11d921c5c187868504f6334439991d723a645fc1158efe81370044894825305de1c6438b85df0cce034c15282bb060e028c002808b019e026c074898b026a2502074c2eb0d7603a2067c7170cce033c0a2847b01d5033e2098deb082e033a0a2ca35026a2d4a075c7190b76207c075413582de05c2075d13d0ea21d4c3ba87db097e104c5478a3303962d42074c2e91a2226ea069c01122520bbc06240a38a56075a04dc955103e255a04ac46d03cd005e17f8fe920ea19cc33b85c5002d016e15280d2806701fc20780ea802300440124017896612ec3ed875321864a0c25984bb0fb6394483a86e705da016c3798145061500460198017075a004423d809505ee026c079803f150a1c0c0d185751a81026e23d91370fb61d4c33e801708f644dc3ed87530dd203a404d80a3152503a6374895901471eec13e409b874612b437484ab08420eb40fe8413226e1f7c39687db0f821d4c3ec87c709621bc44528135026e03a4219803101460b2431987bd22ea06343fe409581c644dc3ed8753012a44f44e24095a26e1f6c3a98e51012a026c20991370fba1d2c3ef872d0fb61f043a987d90f8e1dd425881571252108c09a813701d210cc01880a3058e0b1416487bd031a07dc06180db0bc9063627984230b8216f43c687470fee1e643f8842f0b1a0c7c31b86230c02111429f8f9c82af437c89b409ba27a2eda04ac18d216a1e5c4df401187460eb437384b305fe004404d86f10dd212b423d84ab20ea2dfc25d84210b8a170c3ed87bd0ea61f040ab866d0ce604d48578433012a13cc1c183a082af03cc53f409b85fe12cc071846f20ea2dfc25d85c30cda19ec3ed87c10ea644f45488bb316a647dc04d401780060e8c00b86e905ee12b425584210352055c549895908f6104c25f87db0f8206d66a1843482af11ec0d182e9095a0e8c33e87570eaa1d4c3b887c30fb610cc21a84bf063618cc1ff917502ae0f5a0d4c003075a1b9c25982ff002211ec83a8b7f09761ef42e285c70b861f6c4a9889d0ea61f0409a84350866028c31184f30d2d005e0018017035206d4549820112b106d60018017035211ec0da829d137d06d600191c522c6474485a90c30c6615d43aa8493103e12343e18433176a0ffc207831b05822dbc1ec9215075d06a64e2815d976e07642098430802f12cc1ef8003002e10743138a90802f0bfc4de847b002d00ce0f1803302ba038c0d4876308322a642378dbd0b4a1f6c3a987c1084604d421980a10f4106a617f86e70bda0eb407181a905da11bc89b907516fe016c3ed85c50b8e19cc10541a981c60bfc20c846f226e41d45bf87d90cce19b433d87c70b7642dc3c880d7066206a40da81df06a60aec0838fd4836b19a410d861a83532a5453182c1027a3f520c6c4b1138a11bc861415d83c60526071806388f6063489b40338006078c031803308f6052440f8a98829312cc5bf90cb0cce0574176814882bb0534531403380c6000c0f18011103e11ec0d182e9138a07648e880a721861d5c3aa875309261dc43a587c30fb6422421981bb093612fc0da86410066363c0ae40638006078c20c820700c6270c54b8bb905de474485a80a7238a123417481a30aea1d5c319840f0ee22dc40dd83af0d360ce40a8801f0b9e17548cc80210aae4592031c00303c619ac0318959153229bc207848c80c719ac23d860303c610641028497035206e44c6899b0cfa1d5403189428373068c17490b5014e47143a887570ea618cc3b887db037606d40a88b3105de0b0483241a9938a06e405381a8840f000c0f184b3040e08241ef8a94841312cc1ef85491381081e259800303c61064335820707be0822105ce51028a1bcc27684ea8413255c536807f081e023c67f42078cd612cc0f18419040b0f7c30182c1246608144c5867f165d0816047847b218626642a2894082871d8c5844061886e0182023c1f503ee050c02341fd895a16b474941f1a16a29620f3c66d1fd1078e17b91f283bf01545aa41d9953242d44e241c988ca1b6a0e2c4ad208906e63358b72836b120c1c241a980fe103c37d419b84420bec2a1419185c6031c1678aac831336dc8208ff9207e37c41458ce8828334840c48cb4819701ac3e6888081330a8c27d8098808f015c02380ca81230c746c4406b896a0502030c06105ee1c6404885d300d505c66e790a71bf1058e0468fea829f14f428c414ba0c620e209cc46b1b89024631d80908213170c0848dca825714e41cb41298a9e1862084c8390ef220dc3c282ae820b15542cf862081df06ac10d82f10b4615e4028856a818f02bc9109148817f030c6cd40b184fe1d42055c0a71a15021e2fd856a80d71c5c0b886a4805b00b43c381ca80570acc095914a8033009438b8667005600642588dbd021a06d43ec4019800a0064033803f01e6162c0cd810908f604d40d484e68057004c0028019004a019c0358b331306) (ReplayFast.packedGroup 6 0x3e040c1852f2375004e002864f0cae08dc0018013018205a405d82870425004e327865709b60e8c1438899037e06ca008c6f91591001611b800301b2006411b80031d3608dc00180052275002e11482ef1d5613c2002c013000a10ec11b8003091611ec0058c95060e16dc0ff81db175d002e002843b08f6122c009823700061a8c00d84db1aaa07ac7d782ef042a0c1c68080b7001634e403680db0021004e002843b0d6d002e1a48ac8800b004c00582370006004c8f08004802b3d4430f401381e6004c002803f017a162c0ac818480270bbc11b80030026038c25687012142196432880d901c61654010850f0916056401f8d55002a0a1c7b64015875a0f241e88e171a7200c406d8d01011e0e3c1bc83451c5e388c88480591e89004e11b800301b244d411b800300263a6c23d83af0922023c2b18d551c4e340471780df1301004e11b800301b208dc001813f022e44d4079823d1d3611ec00983071bdd004e1ff80131c06005471783af0ac500560cc81951a023dcc6e04013897e1f6c3a9813705d2274c4e3816b13a900466aa8d391c6e376413a809300ae147c064400b8016038a006c2f71d9e0172005d22700e1000e0058003001a004c54d400d8016000c4ad800d1542104c0088aa7096600545528d0701d228fa00ac00d0016000c5508011154e12cc4ad84132392430451f40118016000c4ad800d1542022c5528011002e458c51f40118016000c4ad800d1542022c552841305022a8a001c00d0016007c012801500060714008896a800700540e280230006042c258846f008e1f743a583df08de2b9402a8ab100922792011c47b004612fc25d841309662b7a011c7db0ea642d4527862b1499007e00c800b001a00540518253002b007c012801f002a018c01180f3009e25b401c8968809f03cc03180470fb61f04027913f00a62b82027c0f30fb61f043a987d91c9e44fc0ee805315c9008e011804e80c712142378acc809f00544a28063007d008e00a80470fb61d4c01190b51495011e25f84131b7a2b2a011c7d90fb6393c3a990b5149e07745224015800611ec00a896d031e251200ac47b000600542598adf149e104c85a875b15c61f9491c4015a18612ec5278a49002a1f64209814d0be6393c333810e803f0064045802301c6007c3b1808b15c236f43ed87dd0f821d2c85784c50c66057c558401f81c6007c4b3896912d62514044920e803f038c3b1801e8047000c0118969103e25aa011c01f091a104c40f8ada803f2b74570809b14990036894800b001a2a9c01284b3244e0f7c552400d804a489c006801f01c6008c5728ae1007336f422780948047489c00f876301c5007e913800d0006007c4b58ae515c20554526401f8c56207c5714015949e292c0b58a40801b489c00680e30bd21d8c0a48a4c801b17a4913801512d62934335847b001900562f4866b08f60044006862b149d0046315896c801b430c05384b313ce2aec20785668017004400a800b00324724074897c80170054008800b01e600648e48dbd001a005c0748b1b163e104c0e789f4802f03cc8e48dbd0fba1d2c237916f0ec6070200ac00b0022005400b897b0032022c40f897c802f006400880150016022c006804f003e11ec00b401f9636026c58f40178046207c58c40158016004400a894700ce068c17490ad22de022c01f896f0e3225f46de82fb0b761b943ec87db0e4a1dd43a9822723ea02940568046802b00440058067002a12c42378763011601a200ac08b215a038a006d12900170044005800d01e600544bf803912f500560798003002a005c5908b1d0826009491c87db0f82007c029d1f71cdd005e17f841d012a2c6200ac0f3004a0054590922700e500562f6802508de489c00a8017163d00360058011001a014c590897f163a297404dc41301e1014e17f809b12f2014c4bd409b8966107458c819d14ad00360058011013600344be881f12f500360068b2100e7207c591400d88f612cc03484bb0fb61d4c00681f080d3430c52d400d896612ec3ed8e5120bd002e008800b001a01a48e4802480d3042c001846f00d225fc0e3897880d311bc0348413003d01a658e80171635007e00f83bd00cb1234591401f82862c6a006c011001600341798025001e12b4380807309a61ba41d180650956034c20b833b2222007c16f80f702e610b424387d280cb002c00682f30dd2003c25683a309a61c042558073002203ac24184bf0fb21f74727874b020a01a4061813f00ca041c1528f9e80cb04fc0328ef90dbd01ce36880c480d3120c07584bf0fb2393c039810480cb04fc0ed852b1cbe2d3a006c0650022002c10e800d00d20afc06640658022002c01280650d961b5410e8def090611bc06980e30bae04f41d7410592fe18d44bc40eb881a103c4bc40d395f225c420e8af480cb0874006904100c903360c48df10316065a034cdf1031206546f140659b6e378c0c381931b9e33a40328eba8017004400582f104360c24012834f0b4a10649408105077218847e58273065a1b4410b82331fba033403481e88017002c04dd2270049002e008809b057e0c1c012800d019e002c192926b0ab6023a04dc011004a033c04d800c819f40541b28790801b27dc31589f4801705440b281670312002c00684cb060208d400084c902cd026e04d8ff9011e)) (q (ReplayFast.packedGroup 6 0x55c156816f1ba60b040498dcf043604240a44141857607340a0413d826a02f409e82bb0682050689a81191faa36a4322413d82b2034c09e82ad014504f60578d2f060e34aa094c5a706c102c62d181b10af2193418982730251027615482210162452a046c00501a5018e04e80ce803f018c89e401781d21e5c06c401182aa0864011800182aa005c0518219060e00040b48011055a0562008c01f05de08a40088262803f028c15c8092802f005c10c8168802f085410c8001060e005c177813d003e023209ec2db0dd21bbc631909904c502361838d82803f007c04980a3042a034c10c8149060e000409e912b038a195409a80bd011a46c47a18fe1015e100c2db8183028104f600b8170803f085406980a30432052400f808905d6338a00fc30705de028c10c81490a7a1aac0008215027a007c0fd80a31fc20dca09ec0d30dfe0cd409a80bd02c602bc6964017842a034c10c81490aea05ec2c1808905e61c0a000c307000100262ba80168003086401182150002413484982190012005e069814902f6160c04482f30a59002600082152086424c6cb40018012001404482190292085406980a300023ff40a8858321ea20ac3b8872d037a1ddc050813507b20ffc300853f082e0132004c00502a20bbc0008219029208540698703080604d2000d10702a2086410a800500f605240698403026a00040e280930572360a000d09700123cc428280011a2a061c09e8016830f135c0c381b3042616dc0c14155831606340aa418b8436062a0c6c0bb02ae001401c82e302a6029c159802982661d5c3aa87710efa00a20c5c02302ad0626722811c830f131c956418581e20acc05141259ab6357c0928cbc82f704d40698585029105e60a480890b0204d20bbc005001e05ce40f809282e30dc40074003800605da05cc003017101ee001807a80df000c037416b800633220b4c003054d059e00191f082cb000c74a415d80062cfa0adc00312150566001898682af000c4b241558006291a0a6c00315ad052600189b2828b000c5c1414380062e0209ac003133d04c60018aea822f000c59a411180062ca2087c0031695042e0018b4c820b000c53e40f780062e5a07ac00314a903ce0018afc81e3000c4bb40eb80062c1a074c0031621036e0018b1281b3000c58a40d580062c5a069c00312a1033e0018a60819b000c54540c9800629ca063c0031511031600189f08177000c4f040b78006273a05ac00313fd02ce0018a2e815b000c51840a58006285a051c0031275026e0018a0c812b000c5164093800626d2044c003136d021e0018b688107000c5d84079800626e2034c003151901960018b6a80ab000c5ac405380062d9a026c0031325012e0018af28067000c55b402f800629aa012c0a92549008e001804c801f000c2b4400580f2000e0028003010e0224007862b0065003e23d8033010e0094259800f0006036489d802301e6012c1d7802f00aa11547c784ad00a501560438025096612ec3ed8753237616ec2129074809700fc8618a528047021c01284b3001e000c21d80550046012c029c06912f9012e21d804a8047036410782d30f36008c577404b85e612b437483a3227603d43804033801e021c4bf8b1d08260194043800f12fe2c74209802508f612fc04187db14ba1f0402980f2801f11ec007402383560bc427a817b0e6600662728032801f008c00780190006021c3b3846701c6452c3a987db097e103c7c9804a806706ac178843f05be02d4059822f01aa05e400e400f801e008e2598032801f0064001808708ce489c8a587530fb612fc1d18023012a104c0078047173d008e1d18003010e00fc0238023001e270a044d1e1004900ce2e484ba800700cc25980030d5e452a019c003033e024c0438025000608dc23380f30112489c3ce8ba50eae008c3a18bb900be00ca044c0930006021c23380f302ba0bcc0438025095a1ba40448002812b021c23d84bf0826008c5da4093810e009400189c50dd212b41798089a2961d543e183a30956108423d81b4810f3a6c043808b0031021e001819f010e000c894808901c642b48a587530fb60f2c0118bb28113119c0014087810e067c00140878006008c4e090ad08ce038a039c153004e06ec2ba82cf04864912038c6e720ad00ce54c8b73014e00ca033c119057e01247be40638eaa1d2c2df405d9c8e2e9a02cc2e302a60acc122405785b2021a027c2e9018d010e33580428093478406740478bce06fa01dc2f31aa100e60018a9e8063489c0ea8326805306940dd4023a2961d4c3ed847906b2152a00fc25d1f79006e05481ec80274814098400b85d244cc8fa4005803208dc00191e1046e000c74d823700060014005801280233d54144400b857a08a40ad82ef06123d54144801104c600040054013800a0b0400940178076331a009c2370006449c11b800301b208dc001913b05de08dc00180170026004416c8898802708dc0018029002614e41778309000a07142dd81ff040613648cc828723d613fc27e8f4902220f6423d83ff097e1f6c3ef87530e5a17fc49e90b513a1005e00982370006001400b88990c9e195c0d985272375005e002864f0cae08dc1438002802708dc00180d9046e000c89d82ef000a08dc00180130dc21b642298ea709b62b2416c822d2426084a009c01300da) (ReplayFast.packedGroup 6 0xb403c81590cf60082007c0d3001e055c008828301e2004c02f815880270a0c07880d3057e499c05181850112054c0278aad1aca36e416782cb102a1a34341809f1bc203b409a400f81a600b403c82ff0346006c37382e90146003c0ac82bf00261c4c0288835106e05b439287cb043e491c14d81f9007d004e069802d00f2028c0078159057e07ac00d85bb000200fc00980fd011236d40e9913c8027000405180d301e206140a9801d001a004a00ed0b7009210643c880d701a2214c334801d1aca00dc3c9400f855a05bc000800f007d00b68548719215a45bc0ab85bb0e2e00fc0ac8667021a00b4051405185fe052c3894041819a05140598153032100c600080e2803712d4010401581520034064400f80d61e24916400980ba005408591290112017400780d904420b94041800905fa006c0a6803105a21cbc09992850142029c0a283dd019900c602e800f01b2022400d814d00220b3200dc08305fa0024154822105ca017400d80cd04360bc401881a1008204cc3a8878101ca000407b4041819a028405481e502ca0512018c2e50442002404182fd00360334168819b0e5e05440999285014248240a2401b814e068c3ac401580ba0054002815900c201e400d808d0cfa1d443e3806b0043000401f401b80c200140ac82f3043615e42f485a3251e03bc02883090ca201bc0ab81af04b2008403d8041006215440b7842b0a5635b200ac05d002a006a013ce81028d006e02e806500ce04c4913811708821d543e187570ee2006c067800102ba47dc9228575004e02d2033c05d00ca489c03380f5019211043a887812252000403480e50209019e02e9227001a47a2032c15901e2088415482e522961d543be82410c6615e4069805f8b12028a00ec2990c62007202ec0230291015e265812c808f011c15982b70129011e02380c4809f06dc8218d70808f0ae406d404381b203d41ba80f2805311ac2df401385c600a2006c0a7015e04d2003c0230019000e89480228003000c1768007226a030c08c800d0002004c09b87570e86207c06d868f0bae02e40d380f304de019c074401780ca00bc17e8042800f001c009d0e10005001e000800d00060bb40038039002e03cc88e80130eb602e44178fcf0b9603a200bc001000600348f0882d01d2458c07a4013a23a02a40c440078002001c06d90ad01aa04c417d800d00060bb4378913d0ea21d543ad8e4f0e9620bc023801701d203d42e182f109aa1c340d08667094e004c1b780b8802701fc23e8012808f000402f80b909820312003c81f0007000c0068001000e013c0a280f30046086c02380b1022e0aac0a1404f800e0034027821b0045013e003882d001a00048e480230832169402483b901fe03ec0b38d68800f000c0068007014e013a003c003001a001c027c0cd0192489c0114007801a001c0118001244e03648f082e902661d5c3b89227029a068c0dd81530165001e17480030002051407981330eae1d543b8877d00e60292001c00d0046000400180d9000e011c00ac2f9043602c407340078002003407a82e9000e04c489a80c3004a01f406240078002003407a91490eae1d0c3a887750152001c008811d018a02e40e582710672106c05f400780020eb400680bd0152343a001c003000e005408580cd0b1202ca00ac3ad001a02f4172911d0eae1d0c3a880a92252005408e805d0186013c02b841b0226479c69386072141015e0198065005e04440d18070809f0b9410c8fcf17c6019408882fd013900561ff804f227600ec10c85dd002a0842027c00d05ca44743aa874b009e030c06f813f020e049c15482b30169013e894800d05e6013a003c00d000602a41728341226a488c061800705e60174027c40507fe44743a887750152009403e80bb015a02dc04d82ff034607dc00583390b7615d46bb8e90800f0b9488e87510eea1d5c054815b029a002404180cd05fe068c0058f21004a206c90b804f03e615f428d8077076208941118097000d000e00080570622086c02380ff000616e46bc404784360bc418880010b4615e4184834d008d015e924800d05ca44743aa877d0002086c02b810b029a051c001805f010e023c059817d0101015e10d82f122520b9488e87550efa151c05885790612127c3198f15054a051c08781a7060604440838174808f086c92491350232035c402805703020262006c00d0112000487080f080871e2c178821b239500360008169225201e4373800101e2003404982b705ca03fc23f864300623f3c19c841b02ae0bfc354883d103a1f1421a81010842124c18d804302b201bc11081470e2640d43bd878103dd010e23f811908c61994333807502561af2018c09308fe489c09a804d092200c407c400d800205a407f8043244e04d40268031012100060238109001a000474d808b004604d40a480d30276055a084d12900010036000800d008f00140448001215a05ca006c047077e0032023c5a90fad002637386e50105000600280790212002404985af0012024c301800103d6056416080a302fa49c2004c81f011247241d1881f011211fc9138149095a1ba47c7842708420bbc04682e9026e1d443ab87550eea1dc439687c3086610d431980090e0a04a4023815705fe068c2e185b1210e07d42fc873b0bf9042603c813d02820564416817d0146))) (q (q (ReplayFast.packedGroup 5 0x1400d803900060354009805d000e03ac939924c8027001400980f504360bc400180d5003600e400080eb227a1d44727878120de036c1888309018a016c0984013800a000c06a801b00721bc405390b50346458c3a8800b00ba393c2ba858701e6000420c80eb20de12d406d80190026156c84086168037008c924800501ea458c02e86f123c2010a00cc01908e600c200cc00501b200c405390b50eae1d0c08d805d0eaa1d2c03f8345000a10ec00c8131018a487424c81c3018603cc1ff813f216e197c08a8f988033001401a80c4802f02dc07a801f0199004e007801300960b9400c86e5229646cc1b887510eae1d5402985750ee21df400b801b02220074008804d1a26026a00ec2bf0096378c159809a8037004c02580190dca452c3a891b300a60dc42ba87550efa005c2c4809a802f0b94017821b06220bc40888221120a054400b81e1008a068482b80328033021c913804d00aa026c04780a900fa32dc11d8cc680131bc42f680090622489c37885ed001203f407f800d017a005468b401380460132007c005001b004c00d800d02c2034a006c019001e024c00691b301e100360db801b0032004c0078089244e003405e80471a5d006e00c83071a7d00661778013001e024c00c807900363544184815704360074069817f1069007633a80208037006403c801b002617b400782bb02b201bc00482fd24e90066009800f00c205da009c00f0126004c0b48019010a056438b82b108fe00747a1802b1c060004245402b80ba024c12a8f5901462b547bc853d1b861824681401d80ba024c0518ad50a7a365200cc08902d2003c009805d012605c489e8f970b061d5431980d30e96057c0ac84c50041004e009815900f2006c02e800f0126006441a881720a6004400e83bb01e1007623f8643056a028a00cc00f01261d4c3e08e5120be022400e800f012600643198e670041006615d822905e6099437c82631e8603042788fd50a66000402b857e8027003c010809300ba01e417e82b1029e028a007c0190026003c01580f1005a01e402e815900420b540ab85c3019500b60ac81ad215a022401f80a305da043415681388057006411b81688033004c0ac800f0bda00242f480f1030a4212009c00f22de0c4403c805d0036004c044913f106a414c0ab83710aea00640bc401da29603c2009c00f062200f40b4400f801e05a4007805d01a60a7404481c502d616bc09d8010801f003c3338013003a03c415f80d3014606140a9914b155a1d5410f877d053e01640838633039200aa00ec2bf050603f43018eb71faa022401f913d00da06043aa8dab0f8647da009c00f01a6) (ReplayFast.packedGroup 3 0x2cc00880a7000d002610d8013017a02a40088307001e002c00a800f0012011c06e400b8152006405b81a30b0e002a00cc001056634ba00ac0b301b20acc02040138022086c05280c9002a001e17491ef00010016011800c800700140018124800b04946be81211985000e091811f19890006002800300460004924803880030014011800105fe44a406a4003800a0004011912901aa0bf417f8131007200448f0821122760a3c01d80428003001400180d90046002491380db01e60314023807d2252000406a80eb08ea19b400380f505d242d43aa80250e96030c8c2812e800f00242bc80ff0916431c7c48d908007)) (q (ReplayFast.packedGroup 2 0x86c8a587550e9600249138237002e023c324802908fe009c0828063018d002e003800105ce08dc00880090436002c4298dbf002a004c6fb8f8702060064159863e803302ac05b401581c201f405b87730e39004e000821b073a333c1598237016e029c65f88151961002e20c8008800f086c0049227019a) (q (ReplayFast.packedGroup 1 0x3400380010436000c05b8db12169000e0058001046e054c07f821b000201f400382b30aee041c11b8009244e005c2328011060e000a008c001000e) (ReplayFast.packedGroup 0 0x1400780ff1af6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29307 : (runProg 6 (evenMask 217) (s29307,get4 s29307 0) p29307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h42 h64 h72 h76 h78 h79 h80 h84 h96 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s29307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1180,(R Z5359 u84 84),Z1180,Z1180⟩,⟨Z2041,Z6164,Z2041,Z2041⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7711 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z160,(R (R Z4293 u84 84) u112 112),Z160,Z160⟩,⟨Z1382,Z5496,Z1382,Z1382⟩,⟨Z2259,Z6592,Z2259,Z2259⟩,Z3028⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4692,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u96 Z1643 96),Z5622,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2553 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z985 u84 84),(R Z4839 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1856,(R Z5808 u112 112),Z1856,Z1856⟩,⟨Z2748,(R Z7244 u10 10),Z2748,Z2748⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1255 29),(R (R Z5403 u84 84) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R Z6248 u24 24),Z2083,Z2083⟩,⟨(R Z2892 u128 128),(R (R Z7775 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z247,Z4362,Z247,Z247⟩,⟨(R Z1411 u95 95),Z5517,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2315 109),Z6676,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3047⟩,⟨⟨(R u12 Z574 12),Z4720,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1750,Z5651,Z1750,Z1750⟩,⟨(R u49 Z2591 49),Z6960,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3319⟩,⟨⟨Z1042,(R Z4872 u72 72),Z1042,Z1042⟩,⟨(R Z1894 u39 39),Z5860,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2774,(R (R Z7376 u64 64) u128 128),Z2774,Z2774⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3988 u72 72) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1330 u10 10),Z5419,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2199,Z6440,Z2199,Z2199⟩,⟨(R u42 Z2960 42),(R (R Z7852 u64 64) u128 128),(R u42 Z2960 42),(R u42 Z2960 42)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4456,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u96 Z1452 96),Z5555,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u49 Z2490 49),(R (R Z6752 u10 10) u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4797 u72 72) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1809 103),Z5694,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2648,(R (R Z7067 u64 64) u128 128),Z2648,Z2648⟩,Z3393⟩,⟨⟨Z1120,(R Z4901 u72 72),Z1120,Z1120⟩,⟨(R Z1948 u46 46),Z5968,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2794,(R (R Z7551 u64 64) u128 128),Z2794,Z2794⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4043 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1354,(R Z5449 u112 112),Z1354,Z1354⟩,⟨(R Z2240 u111 111),Z6512,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z2996 u106 106)⟩,⟨⟨Z366,Z4588,Z366,Z366⟩,⟨Z1500,Z5584,Z1500,Z1500⟩,⟨(R u113 Z2521 113),(R Z6822 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3104 u128 128)⟩,⟨⟨Z927,(R Z4817 u72 72),Z927,Z927⟩,⟨Z1833,Z5775,Z1833,Z1833⟩,⟨(R Z2678 u84 84),(R (R (R Z7187 u10 10) u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3491⟩,⟨⟨Z1143,(R (R Z5335 u84 84) u112 112),Z1143,Z1143⟩,⟨(R u103 Z2004 103),Z6052,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2829 103),(R Z7638 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1193,(R Z5373 u84 84),Z1193,Z1193⟩,⟨Z2045,(R (R Z6188 u10 10) u24 24),Z2045,Z2045⟩,⟨Z2872,(R (R Z7729 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4300 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1386,(R Z5500 u112 112),Z1386,Z1386⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z6628 u64 64) u128 128),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3032⟩,⟨⟨(R u12 Z515 12),(R Z4700 u112 112),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5639,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u113 Z2557 113),(R Z6889 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3228⟩,⟨⟨Z992,(R Z4845 u72 72),Z992,Z992⟩,⟨Z1860,Z5812,Z1860,Z1860⟩,⟨Z2755,(R (R (R Z7256 u10 10) u64 64) u128 128),Z2755,Z2755⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1281 93),(R Z5407 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z6272,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4372,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u12 Z1416 12),Z5522,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2325 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3051⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),Z4729,(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R Z1760 u106 106),(R Z5667 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2605 113),(R Z6975 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3331⟩,⟨⟨(R u29 Z1057 29),(R (R Z4889 u72 72) u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5864 u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2778,(R (R Z7397 u64 64) u128 128),Z2778,Z2778⟩,Z3649⟩⟩,⟨⟨⟨Z87,(R Z4004 u72 72),Z87,Z87⟩,⟨Z1336,Z5427,Z1336,Z1336⟩,⟨Z2212,(R Z6460 u24 24),Z2212,Z2212⟩,(R u42 Z2965 42)⟩,⟨⟨(R Z321 u15 15),Z4476,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u29 Z1472 29),(R Z5572 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2507 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3086⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4801 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,(R Z5698 u112 112),Z1820,Z1820⟩,⟨Z2652,(R Z7111 u24 24),Z2652,Z2652⟩,Z3433⟩,⟨⟨Z1125,(R Z5317 u84 84),Z1125,Z1125⟩,⟨Z1962,Z5992,Z1962,Z1962⟩,⟨Z2809,(R Z7571 u24 24),Z2809,Z2809⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4253 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1358,Z5467,Z1358,Z1358⟩,⟨(R u42 Z2245 42),Z6528,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3002⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4607,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5592,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z932 u84 84),(R Z4823 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1837,(R Z5781 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R (R Z7215 u10 10) u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3501⟩,⟨⟨Z1147,(R Z5340 u84 84),Z1147,Z1147⟩,⟨(R u103 Z2010 103),Z6068,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2833 103),(R Z7661 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1199 u95 95),(R Z5379 u84 84),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2049,(R Z6208 u10 10),Z2049,Z2049⟩,⟨Z2879,(R (R Z7740 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4312 u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1395,Z5504,Z1395,Z1395⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6644,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3037⟩,⟨⟨(R u79 Z551 79),(R Z4704 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5643 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6906 u10 10),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z999,(R Z4862 u72 72),Z999,Z999⟩,⟨Z1864,Z5816,Z1864,Z1864⟩,⟨Z2763,(R Z7276 u10 10),Z2763,Z2763⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1293 93),(R (R Z5411 u84 84) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u42 Z2150 42),(R (R Z6400 u64 64) u128 128),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2942,(R (R Z7826 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z270,(R Z4404 u112 112),Z270,Z270⟩,⟨(R u12 Z1423 12),Z5530,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2383 45),Z6717,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3060⟩,⟨⟨(R (R u12 (R Z591 u10 10) 12) u16 16),(R (R Z4785 u72 72) u84 84),(R (R u12 (R Z591 u10 10) 12) u16 16),(R (R u12 (R Z591 u10 10) 12) u16 16)⟩,⟨Z1765,Z5671,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3351⟩,⟨⟨(R u93 Z1082 93),(R Z4893 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1927,(R Z5868 u112 112),Z1927,Z1927⟩,⟨Z2782,(R Z7501 u24 24),Z2782,Z2782⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4028 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,Z5434,Z1343,Z1343⟩,⟨Z2224,(R Z6476 u24 24),Z2224,Z2224⟩,Z2979⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4508,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5576,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2511 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3093⟩,⟨⟨Z883,(R (R Z4808 u72 72) u112 112),Z883,Z883⟩,⟨Z1825,Z5702,Z1825,Z1825⟩,⟨Z2660,Z7145,Z2660,Z2660⟩,Z3451⟩,⟨⟨Z1132,(R Z5323 u84 84),Z1132,Z1132⟩,⟨Z1966,Z6008,Z1966,Z1966⟩,⟨Z2817,Z7580,Z2817,Z2817⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4268 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1364,Z5475,Z1364,Z1364⟩,⟨Z2250,Z6544,Z2250,Z2250⟩,Z3009⟩,⟨⟨(R u65 Z440 65),Z4619,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5608,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u49 Z2529 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3158⟩,⟨⟨Z954,(R Z4828 u72 72),Z954,Z954⟩,⟨Z1847,Z5787,Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R (R Z7227 u10 10) u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3531⟩,⟨⟨Z1167,(R (R Z5347 u84 84) u112 112),Z1167,Z1167⟩,⟨(R u103 Z2019 103),Z6092,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2843,(R (R (R Z7677 u24 24) u64 64) u128 128),Z2843,Z2843⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1236 96),(R Z5386 u84 84),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u103 Z2059 103),(R Z6224 u10 10),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2888 u128 128),(R (R Z7758 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4350 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1406,Z5508,Z1406,Z1406⟩,⟨(R u45 Z2306 45),Z6660,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3043⟩,⟨⟨(R u79 Z557 79),Z4712,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5647,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z6931 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R (R Z3261 u95 95) u111 111) u128 128)⟩,⟨⟨Z1009,(R Z4866 u72 72),Z1009,Z1009⟩,⟨Z1868,(R Z5856 u112 112),Z1868,Z1868⟩,⟨Z2770,(R (R (R Z7291 u10 10) u64 64) u128 128),Z2770,Z2770⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1309,(R Z5415 u84 84),Z1309,Z1309⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u46 46),Z6416,(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R u42 (R Z2162 u10 10) 42) u46 46)⟩,⟨(R u42 Z2952 42),(R (R Z7841 u64 64) u128 128),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4432,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u12 Z1433 12),Z5547,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6736 u24 24),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3072⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R Z4793 u72 72) u84 84),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u103 Z1796 103),Z5677,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2628,(R (R Z7021 u64 64) u128 128),Z2628,Z2628⟩,Z3380⟩,⟨⟨Z1114,(R (R Z4897 u72 72) u112 112),Z1114,Z1114⟩,⟨Z1940,Z5872,Z1940,Z1940⟩,⟨Z2786,Z7520,Z2786,Z2786⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4035 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1349,Z5440,Z1349,Z1349⟩,⟨Z2235,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2235,Z2235⟩,Z2990⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4572 u112 112),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u93 Z1493 93),(R Z5580 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),Z6812,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3100 u128 128)⟩,⟨⟨Z901,(R Z4812 u72 72),Z901,Z901⟩,⟨Z1829,(R Z5756 u112 112),Z1829,Z1829⟩,⟨Z2668,(R (R Z7176 u10 10) u24 24),Z2668,Z2668⟩,Z3456⟩,⟨⟨Z1137,(R Z5328 u84 84),Z1137,Z1137⟩,⟨Z1973,Z6024,Z1973,Z1973⟩,⟨(R u103 Z2821 103),(R (R Z7617 u64 64) u128 128),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3758⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4276 u84 84),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1374,Z5479,Z1374,Z1374⟩,⟨(R u42 Z2254 42),Z6560,(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3017⟩,⟨⟨(R Z455 u77 77),Z4680,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1535 93),Z5616,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2549 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3201⟩,⟨⟨Z979,(R Z4834 u72 72),Z979,Z979⟩,⟨Z1851,Z5804,Z1851,Z1851⟩,⟨Z2742,(R (R Z7235 u10 10) u24 24),Z2742,Z2742⟩,Z3540⟩,⟨⟨(R Z1173 u24 24),(R Z5353 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6144,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7687 u24 24) u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1181,(R Z5360 u84 84),Z1181,Z1181⟩,⟨Z2042,(R (R Z6168 u64 64) u128 128),Z2042,Z2042⟩,⟨Z2867,(R (R Z7717 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z4294 u84 84) u112 112),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1383,Z5497,Z1383,Z1383⟩,⟨(R u12 Z2260 12),Z6596,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3029⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4694 u112 112),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5623,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u113 Z2554 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z986 u84 84),(R Z4840 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1857,(R Z5809 u112 112),Z1857,Z1857⟩,⟨Z2749,(R (R (R Z7247 u10 10) u64 64) u128 128),Z2749,Z2749⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1260 29),(R Z5404 u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6252,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u49 Z2895 49),(R (R Z7781 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z249 14),Z4364,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1412 u95 95),Z5518,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2316 109),Z6680,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3048⟩,⟨⟨(R u12 Z575 12),Z4723,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1751,Z5652,Z1751,Z1751⟩,⟨(R u113 Z2602 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3320⟩,⟨⟨(R u29 Z1044 29),(R Z4873 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5861,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2775,(R (R Z7382 u64 64) u128 128),Z2775,Z2775⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3992 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1332 u10 10),Z5422,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨Z2209,(R (R Z6448 u64 64) u128 128),Z2209,Z2209⟩,(R u42 Z2962 42)⟩,⟨⟨Z300,Z4458,Z300,Z300⟩,⟨(R (R Z1463 u76 76) u84 84),Z5556,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u49 Z2499 49),(R Z6753 u10 10),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3080⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4798 u72 72) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,Z5695,Z1815,Z1815⟩,⟨Z2649,(R Z7095 u24 24),Z2649,Z2649⟩,Z3395⟩,⟨⟨(R Z1121 u24 24),(R Z4902 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1953,Z5980,Z1953,Z1953⟩,⟨Z2796,(R (R Z7556 u64 64) u128 128),Z2796,Z2796⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4044 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,Z5452,Z1355,Z1355⟩,⟨(R Z2241 u111 111),Z6516,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z2997 u106 106)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4600,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1505 29),Z5585,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,(R Z6823 u24 24),Z2522,Z2522⟩,Z3105⟩,⟨⟨Z928,(R Z4820 u72 72),Z928,Z928⟩,⟨Z1834,Z5778,Z1834,Z1834⟩,⟨(R Z2679 u84 84),(R (R Z7203 u10 10) u24 24),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3495⟩,⟨⟨Z1144,(R Z5337 u84 84),Z1144,Z1144⟩,⟨(R u103 Z2006 103),(R Z6055 u24 24),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2830 103),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1195 u95 95),(R Z5376 u84 84),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2046,(R Z6192 u10 10),Z2046,Z2046⟩,⟨Z2873,(R (R Z7731 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4303 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1389,(R Z5501 u112 112),Z1389,Z1389⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6632,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3033⟩,⟨⟨(R u12 Z520 12),(R Z4701 u112 112),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5640,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6903 u10 10),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z993,(R Z4847 u72 72),Z993,Z993⟩,⟨Z1861,Z5813,Z1861,Z1861⟩,⟨Z2757,(R (R (R Z7264 u10 10) u64 64) u128 128),Z2757,Z2757⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1286 93),(R (R Z5408 u84 84) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z6276,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z263,Z4376,Z263,Z263⟩,⟨Z1417,Z5523,Z1417,Z1417⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6704,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3052⟩,⟨⟨(R (R u12 (R Z588 u10 10) 12) u16 16),Z4731,(R (R u12 (R Z588 u10 10) 12) u16 16),(R (R u12 (R Z588 u10 10) 12) u16 16)⟩,⟨Z1761,Z5668,Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3333⟩,⟨⟨(R u93 Z1070 93),(R Z4890 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5865 u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2779,(R Z7489 u24 24),Z2779,Z2779⟩,Z3651⟩⟩,⟨⟨⟨Z88,(R Z4012 u72 72),Z88,Z88⟩,⟨Z1337,Z5428,Z1337,Z1337⟩,⟨Z2218,(R Z6464 u24 24),Z2218,Z2218⟩,Z2968⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4480,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u29 Z1473 29),Z5573,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2508 113),Z6793,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3087⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4803 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,(R Z5699 u112 112),Z1821,Z1821⟩,⟨Z2653,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2653,Z2653⟩,Z3434⟩,⟨⟨Z1127,(R Z5318 u84 84),Z1127,Z1127⟩,⟨Z1963,Z5996,Z1963,Z1963⟩,⟨(R Z2810 u39 39),(R Z7572 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4254 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1359,(R Z5468 u112 112),Z1359,Z1359⟩,⟨(R u42 (R u12 Z2246 12) 42),(R (R Z6531 u64 64) u128 128),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,Z3003⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4608,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1509 29),(R Z5593 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2526 49),Z6831,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z933 u84 84),(R Z4824 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1838,(R Z5782 u112 112),Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R Z7216 u10 10),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3505⟩,⟨⟨Z1148,(R Z5342 u84 84),Z1148,Z1148⟩,⟨(R u103 Z2013 103),Z6076,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2835,(R (R (R Z7666 u24 24) u64 64) u128 128),Z2835,Z2835⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3855,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1200 u95 95),(R Z5380 u84 84),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2050,(R Z6212 u10 10),Z2050,Z2050⟩,⟨Z2882,Z7742,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z195 1),Z4316,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1396,Z5505,Z1396,Z1396⟩,⟨(R u45 Z2302 45),Z6648,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3038⟩,⟨⟨Z554,(R Z4707 u112 112),Z554,Z554⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5644 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),(R Z6909 u10 10),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3237⟩,⟨⟨Z1003,(R (R Z4863 u72 72) u112 112),Z1003,Z1003⟩,⟨Z1865,(R Z5853 u112 112),Z1865,Z1865⟩,⟨Z2764,(R (R (R Z7277 u10 10) u64 64) u128 128),Z2764,Z2764⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1299 93),(R Z5412 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u42 (R Z2158 u10 10) 42) u46 46),(R Z6404 u24 24),(R (R u42 (R Z2158 u10 10) 42) u46 46),(R (R u42 (R Z2158 u10 10) 42) u46 46)⟩,⟨Z2946,(R (R Z7829 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z283,Z4412,Z283,Z283⟩,⟨(R u12 Z1427 12),Z5542,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2385 45),(R Z6719 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3061⟩,⟨⟨(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),(R (R Z4787 u72 72) u84 84),(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16)⟩,⟨(R Z1786 u39 39),Z5674,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3352⟩,⟨⟨(R u93 Z1083 93),(R (R Z4894 u72 72) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1931,Z5869,Z1931,Z1931⟩,⟨Z2783,(R Z7505 u24 24),Z2783,Z2783⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4030 u72 72) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1344,Z5437,Z1344,Z1344⟩,⟨Z2225,(R Z6480 u24 24),Z2225,Z2225⟩,Z2983⟩,⟨⟨(R u103 Z342 103),Z4556,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1485 93),(R Z5577 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),(R Z6806 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3094⟩,⟨⟨Z894,(R Z4809 u72 72),Z894,Z894⟩,⟨Z1826,Z5703,Z1826,Z1826⟩,⟨Z2662,(R (R Z7151 u64 64) u128 128),Z2662,Z2662⟩,Z3452⟩,⟨⟨Z1133,(R Z5324 u84 84),Z1133,Z1133⟩,⟨Z1968,Z6012,Z1968,Z1968⟩,⟨Z2818,(R (R Z7587 u64 64) u128 128),Z2818,Z2818⟩,Z3735⟩⟩,⟨⟨⟨Z139,(R Z4273 u84 84),Z139,Z139⟩,⟨Z1368,(R Z5476 u112 112),Z1368,Z1368⟩,⟨(R u12 Z2251 12),Z6548,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3011⟩,⟨⟨(R u65 Z446 65),Z4620,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5612 u112 112),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2530 49),Z6840,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z959,(R Z4829 u72 72),Z959,Z959⟩,⟨Z1848,Z5788,Z1848,Z1848⟩,⟨Z2731,(R (R Z7230 u10 10) u24 24),Z2731,Z2731⟩,Z3533⟩,⟨⟨(R Z1169 u24 24),(R Z5349 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2022 103),(R (R Z6099 u64 64) u128 128),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2846,(R (R (R Z7681 u24 24) u64 64) u128 128),Z2846,Z2846⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1242 96),(R Z5387 u84 84),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u103 Z2062 103),(R Z6228 u10 10),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2889,(R (R Z7762 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z226 65),(R Z4352 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1407 u95 95),Z5512,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u45 Z2307 45),Z6664,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3044⟩,⟨⟨Z558,Z4715,Z558,Z558⟩,⟨Z1712,Z5648,Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R Z6947 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨(R Z1010 u24 24),(R Z4867 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1869,Z5857,Z1869,Z1869⟩,⟨Z2771,(R (R Z7331 u64 64) u128 128),Z2771,Z2771⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,(R Z5416 u84 84),Z1316,Z1316⟩,⟨Z2189,Z6424,Z2189,Z2189⟩,⟨Z2953,(R (R Z7842 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R Z296 u72 72),Z4436,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u96 Z1440 96),Z5550,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6747 u64 64) u128 128),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R (R (R Z4794 u72 72) u84 84) u112 112),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46)⟩,⟨(R u103 Z1797 103),Z5678,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2645,(R (R Z7026 u64 64) u128 128),Z2645,Z2645⟩,Z3382⟩,⟨⟨(R Z1116 u24 24),(R Z4898 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1943,Z5956,Z1943,Z1943⟩,⟨Z2787,(R (R Z7521 u64 64) u128 128),Z2787,Z2787⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4036 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1350,Z5441,Z1350,Z1350⟩,⟨(R Z2236 u111 111),Z6496,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z2993 u106 106)⟩,⟨⟨Z354,Z4576,Z354,Z354⟩,⟨(R u93 Z1495 93),Z5581,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3101 u128 128)⟩,⟨⟨Z906,(R Z4813 u72 72),Z906,Z906⟩,⟨Z1830,Z5757,Z1830,Z1830⟩,⟨Z2671,(R Z7177 u10 10),Z2671,Z2671⟩,Z3458⟩,⟨⟨Z1139,(R Z5330 u84 84),Z1139,Z1139⟩,⟨Z1974,(R (R Z6028 u64 64) u128 128),Z1974,Z1974⟩,⟨Z2822,(R (R Z7622 u64 64) u128 128),Z2822,Z2822⟩,Z3759⟩⟩,⟨⟨⟨Z153,(R Z4277 u84 84),Z153,Z153⟩,⟨Z1375,Z5480,Z1375,Z1375⟩,⟨(R u42 (R u12 Z2255 12) 42),Z6564,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,Z3018⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4687,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1564 29),Z5619,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z6856,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3202⟩,⟨⟨Z980,(R Z4835 u72 72),Z980,Z980⟩,⟨Z1853,Z5805,Z1853,Z1853⟩,⟨Z2743,(R (R (R (R Z7237 u10 10) u24 24) u64 64) u128 128),Z2743,Z2743⟩,Z3563⟩,⟨⟨Z1175,(R Z5354 u84 84),Z1175,Z1175⟩,⟨(R (R u103 Z2028 103) u111 111),Z6148,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R Z2863 u24 24),(R (R Z7696 u64 64) u128 128),(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3826,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1186,(R Z5361 u84 84),Z1186,Z1186⟩,⟨Z2043,(R Z6172 u10 10),Z2043,Z2043⟩,⟨Z2869,(R (R Z7722 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z164,(R (R Z4295 u84 84) u112 112),Z164,Z164⟩,⟨Z1384,Z5498,Z1384,Z1384⟩,⟨(R u12 Z2261 12),(R (R Z6600 u64 64) u128 128),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3030⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4696 u112 112),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5624,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u113 Z2555 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3209⟩,⟨⟨Z988,(R Z4843 u72 72),Z988,Z988⟩,⟨Z1858,(R Z5810 u112 112),Z1858,Z1858⟩,⟨Z2750,(R Z7248 u10 10),Z2750,Z2750⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1261 29),(R Z5405 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 (R u42 Z2090 42) 45),Z6256,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R u113 Z2921 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4365,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1413,Z5519,Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3049⟩,⟨⟨(R u12 Z585 12),Z4724,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1757,Z5663,Z1757,Z1757⟩,⟨(R u113 Z2603 113),(R Z6971 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3325⟩,⟨⟨(R u29 Z1050 29),(R Z4874 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1905 109),Z5862,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,(R (R Z7387 u64 64) u128 128),Z2776,Z2776⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3996 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1333 u10 10),Z5425,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2210,(R Z6452 u24 24),Z2210,Z2210⟩,(R u42 Z2963 42)⟩,⟨⟨Z303,Z4464,Z303,Z303⟩,⟨(R u29 Z1468 29),Z5557,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2505 49),(R Z6757 u10 10),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3081⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4799 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,Z5696,Z1818,Z1818⟩,⟨Z2650,(R (R Z7106 u64 64) u128 128),Z2650,Z2650⟩,Z3399⟩,⟨⟨Z1122,(R Z4903 u72 72),Z1122,Z1122⟩,⟨Z1957,(R Z5984 u24 24),Z1957,Z1957⟩,⟨Z2802,(R (R Z7565 u64 64) u128 128),Z2802,Z2802⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4047 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,Z5453,Z1356,Z1356⟩,⟨Z2242,Z6520,Z2242,Z2242⟩,(R Z2998 u106 106)⟩,⟨⟨(R Z375 u16 16),(R Z4602 u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5586,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2523 49),(R Z6825 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z930 u84 84),(R (R Z4821 u72 72) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1835,(R Z5779 u112 112),Z1835,Z1835⟩,⟨(R Z2680 u84 84),(R Z7204 u10 10),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3498⟩,⟨⟨Z1145,(R Z5338 u84 84),Z1145,Z1145⟩,⟨(R u103 Z2007 103),(R Z6056 u24 24),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2831,(R (R (R Z7651 u24 24) u64 64) u128 128),Z2831,Z2831⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1196 u95 95),(R (R Z5377 u84 84) u112 112),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2047,(R Z6196 u10 10),Z2047,Z2047⟩,⟨Z2876,(R (R Z7732 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4306 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1390,(R Z5502 u112 112),Z1390,Z1390⟩,⟨(R (R Z2292 u76 76) u106 106),Z6636,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3034⟩,⟨⟨(R u12 Z522 12),(R Z4702 u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5641,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2574,(R Z6904 u10 10),Z2574,Z2574⟩,(R Z3233 u64 64)⟩,⟨⟨Z997,(R Z4848 u72 72),Z997,Z997⟩,⟨Z1862,Z5814,Z1862,Z1862⟩,⟨Z2759,(R (R (R Z7271 u10 10) u64 64) u128 128),Z2759,Z2759⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),(R (R Z5409 u84 84) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),Z6284,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2934 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4384,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u12 Z1421 12),(R Z5527 u112 112),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2363 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3054⟩,⟨⟨(R u12 (R Z589 u10 10) 12),Z4732,(R u12 (R Z589 u10 10) 12),(R u12 (R Z589 u10 10) 12)⟩,⟨(R Z1762 u106 106),Z5669,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2613 113),Z6986,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3335⟩,⟨⟨(R u93 Z1076 93),(R Z4891 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R Z5866 u112 112),Z1924,Z1924⟩,⟨Z2780,Z7490,Z2780,Z2780⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4015 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1341,Z5429,Z1341,Z1341⟩,⟨Z2219,(R Z6468 u24 24),Z2219,Z2219⟩,Z2973⟩,⟨⟨(R Z323 u39 39),(R Z4496 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1474 29),Z5574,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2509 113),(R Z6794 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3088⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4804 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,(R Z5700 u112 112),Z1822,Z1822⟩,⟨Z2654,(R (R Z7127 u64 64) u128 128),Z2654,Z2654⟩,Z3436⟩,⟨⟨Z1128,(R Z5321 u84 84),Z1128,Z1128⟩,⟨Z1964,Z6000,Z1964,Z1964⟩,⟨Z2815,(R Z7575 u24 24),Z2815,Z2815⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4262 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,Z5471,Z1360,Z1360⟩,⟨Z2248,(R (R Z6532 u64 64) u128 128),Z2248,Z2248⟩,Z3005⟩,⟨⟨(R (R Z429 u10 10) u13 13),Z4612,(R (R Z429 u10 10) u13 13),(R (R Z429 u10 10) u13 13)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5595,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2527 49),Z6832,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z936,(R Z4825 u72 72),Z936,Z936⟩,⟨Z1843,Z5783,Z1843,Z1843⟩,⟨(R u113 Z2714 113),(R Z7225 u10 10),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3506⟩,⟨⟨Z1160,(R Z5343 u84 84),Z1160,Z1160⟩,⟨(R u103 Z2015 103),Z6080,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2840,(R Z7667 u24 24),Z2840,Z2840⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3857,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1229 96),(R Z5381 u84 84),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2053 u39 39),(R Z6216 u10 10),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2885,(R (R Z7747 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z201 1),Z4318,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1400,Z5506,Z1400,Z1400⟩,⟨(R u45 Z2303 45),(R (R Z6652 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3041⟩,⟨⟨(R u79 Z555 79),(R Z4708 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5645 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6912 u10 10),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z1004,(R Z4864 u72 72),Z1004,Z1004⟩,⟨Z1866,(R Z5854 u112 112),Z1866,Z1866⟩,⟨Z2768,(R (R (R Z7282 u10 10) u64 64) u128 128),Z2768,Z2768⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1304,(R Z5413 u84 84),Z1304,Z1304⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u46 46),Z6408,(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R u42 (R Z2159 u10 10) 42) u46 46)⟩,⟨Z2947,(R (R Z7831 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z292,Z4416,Z292,Z292⟩,⟨Z1428,Z5545,Z1428,Z1428⟩,⟨(R u45 Z2394 45),Z6720,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3066⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R Z4789 u72 72) u84 84),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1788 u39 39),(R Z5675 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),Z7009,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3357⟩,⟨⟨Z1091,(R (R Z4895 u72 72) u112 112),Z1091,Z1091⟩,⟨Z1936,Z5870,Z1936,Z1936⟩,⟨Z2784,(R Z7506 u24 24),Z2784,Z2784⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4031 u72 72) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1347,(R Z5438 u112 112),Z1347,Z1347⟩,⟨Z2230,(R Z6484 u24 24),Z2230,Z2230⟩,Z2985⟩,⟨⟨(R u79 Z343 79),Z4568,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1486 93),(R Z5578 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),Z6807,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3098⟩,⟨⟨Z897,(R Z4810 u72 72),Z897,Z897⟩,⟨Z1827,Z5705,Z1827,Z1827⟩,⟨Z2665,(R (R Z7157 u64 64) u128 128),Z2665,Z2665⟩,Z3454⟩,⟨⟨Z1134,(R Z5326 u84 84),Z1134,Z1134⟩,⟨Z1971,Z6016,Z1971,Z1971⟩,⟨(R u103 Z2819 103),Z7606,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3739⟩⟩,⟨⟨⟨Z141,(R Z4274 u84 84),Z141,Z141⟩,⟨Z1369,Z5477,Z1369,Z1369⟩,⟨(R u12 Z2252 12),Z6552,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3012⟩,⟨⟨(R u65 Z447 65),(R Z4675 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1531 93),Z5613,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z960,(R Z4832 u72 72),Z960,Z960⟩,⟨Z1849,(R Z5802 u112 112),Z1849,Z1849⟩,⟨Z2734,(R (R Z7232 u10 10) u24 24),Z2734,Z2734⟩,Z3536⟩,⟨⟨(R Z1170 u24 24),(R Z5350 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z6100 u64 64) u128 128),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2852,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2852,Z2852⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5388 u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2068,(R (R (R Z6232 u10 10) u64 64) u128 128),Z2068,Z2068⟩,⟨(R Z2890 u128 128),(R (R Z7765 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z4353,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1408 u95 95),Z5515,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6668,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,Z3045⟩,⟨⟨(R Z562 u76 76),Z4716,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u42 Z1723 42),Z5649,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2589 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3317⟩,⟨⟨(R Z1014 u24 24),(R Z4870 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1870,Z5858,Z1870,Z1870⟩,⟨Z2772,(R Z7340 u24 24),Z2772,Z2772⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1322,(R Z5417 u84 84),Z1322,Z1322⟩,⟨Z2197,Z6428,Z2197,Z2197⟩,⟨(R u42 Z2958 42),(R (R Z7847 u64 64) u128 128),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4451 u112 112),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1443,Z5553,Z1443,Z1443⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6748 u10 10),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3076⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4795 u72 72) u84 84),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1799,Z5679,Z1799,Z1799⟩,⟨Z2646,(R (R Z7030 u64 64) u128 128),Z2646,Z2646⟩,Z3384⟩,⟨⟨(R Z1118 u24 24),(R Z4899 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1945 u46 46),Z5960,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2791,(R (R Z7530 u64 64) u128 128),Z2791,Z2791⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4040 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1352,Z5442,Z1352,Z1352⟩,⟨(R Z2237 u111 111),Z6500,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z2994⟩,⟨⟨Z357,Z4580,Z357,Z357⟩,⟨(R u93 Z1497 93),Z5582,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),(R Z6818 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3102⟩,⟨⟨Z907,(R Z4814 u72 72),Z907,Z907⟩,⟨Z1831,Z5758,Z1831,Z1831⟩,⟨(R Z2676 u84 84),(R Z7180 u10 10),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3488⟩,⟨⟨Z1140,(R Z5331 u84 84),Z1140,Z1140⟩,⟨Z1975,Z6032,Z1975,Z1975⟩,⟨(R u103 Z2823 103),(R Z7635 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3760⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4280 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1380,(R Z5494 u112 112),Z1380,Z1380⟩,⟨(R u42 (R u12 Z2257 12) 42),(R (R Z6568 u64 64) u128 128),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,Z3023⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4688,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1566 29),(R Z5620 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),Z6857,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z983 u84 84),(R Z4836 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1854,Z5806,Z1854,Z1854⟩,⟨Z2744,(R Z7241 u10 10),Z2744,Z2744⟩,Z3566⟩,⟨⟨Z1177,(R Z5357 u84 84),Z1177,Z1177⟩,⟨(R (R u103 Z2029 103) u111 111),Z6152,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7704 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1190,(R Z5362 u84 84),Z1190,Z1190⟩,⟨Z2044,(R Z6184 u10 10),Z2044,Z2044⟩,⟨Z2870,(R (R Z7726 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4296 u84 84) u112 112),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1385,(R Z5499 u112 112),Z1385,Z1385⟩,⟨Z2276,Z6608,Z2276,Z2276⟩,Z3031⟩,⟨⟨Z512,(R Z4699 u112 112),Z512,Z512⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5638 u112 112),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u113 Z2556 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3211⟩,⟨⟨Z991,(R (R Z4844 u72 72) u112 112),Z991,Z991⟩,⟨Z1859,Z5811,Z1859,Z1859⟩,⟨Z2754,(R Z7250 u10 10),Z2754,Z2754⟩,Z3577⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u29 Z1266 29),(R Z5406 u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2121 109),Z6268,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4368,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1415,Z5520,Z1415,Z1415⟩,⟨(R u109 Z2323 109),Z6692,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3050⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u16 16),Z4728,(R (R u12 (R Z586 u10 10) 12) u16 16),(R (R u12 (R Z586 u10 10) 12) u16 16)⟩,⟨(R Z1759 u106 106),Z5666,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2604 113),(R Z6974 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3327⟩,⟨⟨(R u29 Z1056 29),(R Z4875 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1906 109),(R Z5863 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,(R (R Z7396 u64 64) u128 128),Z2777,Z2777⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1335,(R Z5426 u112 112),Z1335,Z1335⟩,⟨Z2211,(R Z6456 u24 24),Z2211,Z2211⟩,Z2964⟩,⟨⟨Z306,Z4468,Z306,Z306⟩,⟨(R u29 Z1470 29),Z5558,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z6763 u10 10) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3082⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4800 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,Z5697,Z1819,Z1819⟩,⟨Z2651,(R Z7110 u24 24),Z2651,Z2651⟩,Z3401⟩,⟨⟨Z1124,(R Z5315 u84 84),Z1124,Z1124⟩,⟨Z1961,Z5988,Z1961,Z1961⟩,⟨Z2805,(R Z7570 u24 24),Z2805,Z2805⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4048 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1357,Z5464,Z1357,Z1357⟩,⟨(R u42 Z2243 42),Z6524,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z2999⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4604 u112 112),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1507 29),Z5589,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2524 49),(R Z6827 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z931 u84 84),(R Z4822 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1836,(R Z5780 u112 112),Z1836,Z1836⟩,⟨(R u49 Z2682 49),(R (R (R Z7214 u10 10) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3500⟩,⟨⟨Z1146,(R Z5339 u84 84),Z1146,Z1146⟩,⟨(R u103 Z2009 103),Z6060,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2832 103),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1198 u95 95),(R Z5378 u84 84),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2048,(R Z6200 u10 10),Z2048,Z2048⟩,⟨Z2878,Z7733,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4308 u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1394,Z5503,Z1394,Z1394⟩,⟨(R (R Z2293 u76 76) u112 112),Z6640,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3035⟩,⟨⟨(R u79 Z550 79),(R Z4703 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5642,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,(R (R Z6905 u10 10) u24 24),Z2575,Z2575⟩,(R Z3234 u64 64)⟩,⟨⟨Z998,(R Z4859 u72 72),Z998,Z998⟩,⟨Z1863,Z5815,Z1863,Z1863⟩,⟨Z2762,(R Z7272 u10 10),Z2762,Z2762⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1292 93),(R (R Z5410 u84 84) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u42 Z2144 42),(R (R Z6292 u64 64) u128 128),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u113 Z2939 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4388,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1422,Z5529,Z1422,Z1422⟩,⟨(R (R (R Z2381 u78 78) u106 106) u112 112),(R (R Z6712 u64 64) u128 128),(R (R (R Z2381 u78 78) u106 106) u112 112),(R (R (R Z2381 u78 78) u106 106) u112 112)⟩,Z3056⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4784 u72 72) u84 84),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R Z1763 u106 106),Z5670,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2614 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3337⟩,⟨⟨(R u93 Z1077 93),(R Z4892 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1925,(R Z5867 u112 112),Z1925,Z1925⟩,⟨Z2781,(R (R Z7500 u64 64) u128 128),Z2781,Z2781⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4016 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1342,Z5430,Z1342,Z1342⟩,⟨Z2223,(R Z6472 u24 24),Z2223,Z2223⟩,Z2976⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z4500,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨(R u29 Z1477 29),Z5575,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2510 113),Z6795,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3092⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4807 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1823,(R Z5701 u112 112),Z1823,Z1823⟩,⟨Z2659,(R (R Z7136 u64 64) u128 128),Z2659,Z2659⟩,Z3439⟩,⟨⟨Z1131,(R (R Z5322 u84 84) u112 112),Z1131,Z1131⟩,⟨Z1965,Z6004,Z1965,Z1965⟩,⟨(R u103 Z2816 103),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4264 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1362,Z5472,Z1362,Z1362⟩,⟨(R u12 Z2249 12),Z6536,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3006⟩,⟨⟨(R u65 Z434 65),Z4616,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5596,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2528 49),Z6833,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z941,(R Z4826 u72 72),Z941,Z941⟩,⟨Z1846,Z5785,Z1846,Z1846⟩,⟨(R u113 Z2719 113),(R (R (R Z7226 u10 10) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3512⟩,⟨⟨Z1161,(R Z5346 u84 84),Z1161,Z1161⟩,⟨(R u103 Z2016 103),Z6084,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2841,(R (R (R Z7672 u24 24) u64 64) u128 128),Z2841,Z2841⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1231,(R (R Z5385 u84 84) u112 112),Z1231,Z1231⟩,⟨(R u103 Z2057 103),(R Z6220 u10 10),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2887 u128 128),(R (R Z7753 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z218 u13 13),Z4336,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1402,Z5507,Z1402,Z1402⟩,⟨(R u45 Z2304 45),Z6656,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3042⟩,⟨⟨(R u79 Z556 79),Z4709,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5646 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R (R (R Z6916 u10 10) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R (R Z3260 u95 95) u111 111) u128 128)⟩,⟨⟨Z1005,(R Z4865 u72 72),Z1005,Z1005⟩,⟨Z1867,(R Z5855 u112 112),Z1867,Z1867⟩,⟨Z2769,(R (R (R Z7286 u10 10) u64 64) u128 128),Z2769,Z2769⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1307,(R Z5414 u84 84),Z1307,Z1307⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u46 46),Z6412,(R (R u42 (R Z2161 u10 10) 42) u46 46),(R (R u42 (R Z2161 u10 10) 42) u46 46)⟩,⟨(R u42 Z2949 42),(R (R Z7832 u64 64) u128 128),(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4420,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u12 Z1429 12),(R Z5546 u112 112),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6730 u64 64) u128 128),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3067⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R (R Z4790 u72 72) u84 84),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨Z1789,Z5676,Z1789,Z1789⟩,⟨Z2626,(R (R Z7015 u64 64) u128 128),Z2626,Z2626⟩,Z3366⟩,⟨⟨Z1095,(R (R Z4896 u72 72) u112 112),Z1095,Z1095⟩,⟨Z1937,Z5871,Z1937,Z1937⟩,⟨Z2785,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2785,Z2785⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4032 u72 72) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1348,Z5439,Z1348,Z1348⟩,⟨Z2231,(R Z6488 u24 24),Z2231,Z2231⟩,Z2987⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4571 u112 112),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u93 Z1488 93),(R Z5579 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),Z6810,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3099 u128 128)⟩,⟨⟨Z900,(R Z4811 u72 72),Z900,Z900⟩,⟨Z1828,Z5706,Z1828,Z1828⟩,⟨Z2666,(R (R Z7162 u64 64) u128 128),Z2666,Z2666⟩,Z3455⟩,⟨⟨Z1135,(R Z5327 u84 84),Z1135,Z1135⟩,⟨Z1972,Z6020,Z1972,Z1972⟩,⟨Z2820,(R (R Z7611 u64 64) u128 128),Z2820,Z2820⟩,Z3756⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4275 u84 84),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1370,Z5478,Z1370,Z1370⟩,⟨(R u42 Z2253 42),Z6556,(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3016⟩,⟨⟨(R u65 Z452 65),(R Z4676 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1533 93),Z5614,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),Z6848,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3183 u46 46)⟩,⟨⟨Z962,(R (R Z4833 u72 72) u112 112),Z962,Z962⟩,⟨Z1850,Z5803,Z1850,Z1850⟩,⟨Z2736,(R (R Z7234 u10 10) u24 24),Z2736,Z2736⟩,Z3538⟩,⟨⟨(R Z1172 u24 24),(R Z5351 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u103 Z2025 103) u111 111),Z6120,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R Z2861 u64 64),(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,(R Z5389 u84 84),Z1254,Z1254⟩,⟨(R (R Z2082 u72 72) u112 112),Z6244,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R Z2891 u128 128),Z7770,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z244 u77 77),Z4356,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1409 u95 95),(R Z5516 u112 112),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2314 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3046⟩,⟨⟨(R u12 Z573 12),Z4719,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1735,Z5650,Z1735,Z1735⟩,⟨(R u49 Z2590 49),(R Z6959 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3318⟩,⟨⟨(R Z1015 u24 24),(R (R Z4871 u72 72) u112 112),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨Z2773,(R (R Z7352 u64 64) u128 128),Z2773,Z2773⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3958,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1328 u10 10),Z5418,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2198,Z6432,Z2198,Z2198⟩,⟨Z2959,(R (R Z7848 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z298 u78 78),(R Z4452 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u96 Z1446 96),(R Z5554 u112 112),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6750 u10 10),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R Z4796 u72 72) u84 84),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R u103 Z1808 103),(R Z5693 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2647,(R (R (R Z7052 u10 10) u64 64) u128 128),Z2647,Z2647⟩,Z3385⟩,⟨⟨(R Z1119 u24 24),(R Z4900 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1946 u46 46),(R Z5964 u10 10),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2792,(R (R Z7545 u64 64) u128 128),Z2792,Z2792⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4042 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1353,Z5445,Z1353,Z1353⟩,⟨(R Z2238 u111 111),Z6508,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z2995 u106 106)⟩,⟨⟨Z360,Z4584,Z360,Z360⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),Z5583,(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,⟨(R u113 Z2519 113),(R Z6821 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3103 u128 128)⟩,⟨⟨Z926,(R Z4816 u72 72),Z926,Z926⟩,⟨Z1832,Z5760,Z1832,Z1832⟩,⟨(R Z2677 u84 84),(R Z7181 u10 10),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3489⟩,⟨⟨Z1142,(R Z5334 u84 84),Z1142,Z1142⟩,⟨Z1976,(R Z6036 u10 10),Z1976,Z1976⟩,⟨(R u103 Z2827 103),(R Z7636 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3761⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4292 u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1381,Z5495,Z1381,Z1381⟩,⟨(R u42 (R u12 Z2258 12) 42),Z6580,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,Z3026⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4689,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1568 29),Z5621,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z984 u84 84),(R Z4837 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1855,(R Z5807 u112 112),Z1855,Z1855⟩,⟨Z2745,(R Z7242 u10 10),Z2745,Z2745⟩,Z3569⟩,⟨⟨Z1178,(R (R Z5358 u84 84) u112 112),Z1178,Z1178⟩,⟨Z2030,Z6160,Z2030,Z2030⟩,⟨(R (R Z2865 u24 24) u64 64),Z7706,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29307 ok29307)
