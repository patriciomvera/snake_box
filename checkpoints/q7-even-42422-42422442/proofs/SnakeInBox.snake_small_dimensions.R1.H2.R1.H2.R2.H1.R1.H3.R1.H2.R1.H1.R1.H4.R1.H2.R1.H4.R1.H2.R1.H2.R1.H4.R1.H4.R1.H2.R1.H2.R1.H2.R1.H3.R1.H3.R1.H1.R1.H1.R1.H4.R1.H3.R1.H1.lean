import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s37654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 208914994659388) (lf 1153018271025725452) (lf 57349)) (node (lf 119307280507017) (lf 864780749122306076) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094009373) (lf 116558433779736) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 1130494775464869902) (lf 1810587) (lf 1810587))) (node (node (lf 11208417415) (lf 3440927) (lf 107763145932836) (lf 11208417415)) (node (lf 1035923583015338118) (lf 1144021519413788718) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 8264916051025648255006) (lf 1630279) (lf 1630279)) (node (lf 827427) (lf 1130500274499485732) (lf 827427) (lf 827427))) (node (node (lf 9731956875) (lf 3539291) (lf 129757942218856) (lf 9731956875)) (node (lf 61026184060967) (lf 963886881576763476) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027415751) (lf 9371900847131911159852) (lf 14027415751) (lf 14027415751)) (node (lf 1621353597059760200) (lf 1130534361507938372) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108257235091) (lf 878287698908119056) (lf 140749299974192) (lf 117108257235091)) (node (lf 93089501971846011145191444) (lf 9371756716550672252944) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 117661971955796) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153052362061512880) (lf 1153011673687425032) (lf 1153052362061512880) (lf 1153052362061512880)))) (node (node (node (lf 1335429) (lf 17249067201) (lf 7231862345302922264590) (lf 1335429)) (node (lf 10478164980977407000588) (lf 774708756708950046) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341855) (lf 7895918118056491204636) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 972862741596012564) (lf 6241820701) (lf 6241820701))) (node (node (lf 684626317392527492) (lf 3195187) (lf 129753513033766) (lf 684626317392527492)) (node (lf 7046733833) (lf 1008905283517022260) (lf 7046733833) (lf 7046733833)) (node (lf 48933166964805) (lf 105563719991326) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 936839992360697894) (lf 1892515) (lf 1892515))) (node (node (lf 26939175854093) (lf 3211625) (lf 8781397866791225835556) (lf 26939175854093)) (node (lf 7010555477762724118670) (lf 6346364587667236257808) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978770662473870) (lf 7896107279136445759534) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1639370194860933164) (lf 1130531063778312272) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7822230220957885309074) (lf 9663963152) (lf 9003056039848619868208) (lf 7822230220957885309074)) (node (lf 12013854871) (lf 9371900831738748370960) (lf 12013854871) (lf 12013854871)) (node (lf 119311441649815) (lf 10402988040) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724904574675183108148) (lf 882780298319167496) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 114359142055956) (lf 4630618117)) (node (lf 999886538786652302) (lf 963877533244899358) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702576) (lf 8264925057125391384604) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321375) (lf 11141341222) (lf 15101321375) (lf 15101321375))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 13153894456) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 963875884313002048) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 9371909846634584522782) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 1130522265537675312) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059465) (lf 3342703) (lf 7969885242734605287460) (lf 114908697059465)) (node (lf 4362477585) (lf 7822122127965194256400) (lf 4362477585) (lf 4362477585)) (node (lf 5839167571) (lf 109963242962996) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 7231754255613330292744) (lf 17114718383) (lf 17114718383))) (node (node (lf 118207768879251) (lf 774708756306296856) (lf 8560226106682844512324) (lf 118207768879251)) (node (lf 516157) (lf 7379409281792660979736) (lf 516157) (lf 516157)) (node (lf 53332287332425) (lf 1130522262853320712) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783987) (lf 7969930263337716285448) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1543577607) (lf 3522833) (lf 127553416003606) (lf 1543577607)) (node (lf 55528894341157) (lf 1008913530458210348) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663171) (lf 116558702215196) (lf 1663171) (lf 1663171)) (node (lf 123710025179345) (lf 16846094424) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 702640716170477700) (lf 3211601) (lf 114362497499206) (lf 702640716170477700)) (node (lf 97318390243469) (lf 14227767331) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502109321) (lf 105564659515436) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986864231) (lf 138004547862584) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161191059) (lf 3375485) (lf 7969876236634862157862) (lf 14161191059)) (node (lf 1482931) (lf 94567664025616) (lf 1482931) (lf 1482931)) (node (lf 102762974726248130400632900) (lf 116561118134336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248936113) (lf 8559964864919107715080) (lf 17248936113) (lf 17248936113))) (node (node (lf 13745439023113) (lf 954846689523949592) (lf 1153040265822011472) (lf 13745439023113)) (node (lf 2056383) (lf 7895990173451506008088) (lf 2056383) (lf 2056383)) (node (lf 123709622493337) (lf 1130494775330652172) (lf 123709622493337) (lf 123709622493337)) (node (lf 16577798361) (lf 7674485122781442850828) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 548869) (lf 1720444884563509310) (lf 90169483231246) (lf 548869)) (node (lf 118757524684948) (lf 10940022812) (lf 118757524684948) (lf 118757524684948)) (node (lf 12953559213) (lf 8265096191712208519192) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 1044920335231418382) (lf 1826971) (lf 1826971))) (node (node (lf 1677860873) (lf 3309861) (lf 127554355527716) (lf 1677860873)) (node (lf 7046750245) (lf 900818892459933748) (lf 7046750245) (lf 7046750245)) (node (lf 12027736542807803314182) (lf 95668115193886) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 942187) (lf 891802896575283236) (lf 942187) (lf 942187))) (node (node (lf 10671497359) (lf 3440993) (lf 130857722298476) (lf 10671497359)) (node (lf 61026049777679) (lf 1144030864524427348) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027382927) (lf 7379508373079091216430) (lf 14027382927) (lf 14027382927)) (node (lf 15638241481) (lf 936857584546742342) (lf 15638241481) (lf 15638241481))) (node (node (lf 86321931657349) (lf 774708755769425936) (lf 1153029268558086192) (lf 86321931657349)) (node (lf 99517816152213) (lf 7896071233846752313360) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 139652339056726) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896979) (lf 8560036922513145774088) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1335431) (lf 17248821441) (lf 792711603501269006) (lf 1335431)) (node (lf 103914386137229) (lf 864780749256523806) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114341567) (lf 7084324429206577840156) (lf 17114341567) (lf 17114341567)) (node (lf 14832803997) (lf 1130534358286712852) (lf 14832803997) (lf 14832803997))) (node (node (lf 900803498022609030) (lf 3391803) (lf 17181229094) (lf 900803498022609030)) (node (lf 7046897673) (lf 1144013269854871604) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874311) (lf 9371810767442782191646) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 1130531060959739942) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398543) (lf 3178861) (lf 7305703376888051138596) (lf 44533509398543)) (node (lf 8781505959783715618958) (lf 7379382255796850196496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 184723389874192) (lf 123156980039726) (lf 184723389874192) (lf 184723389874192)) (node (lf 1957999) (lf 1130534362850115672) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 954842291477176336) (lf 972885277557686328) (lf 1237015)) (node (lf 16577454247) (lf 6420169582758764707864) (lf 16577454247) (lf 16577454247)) (node (lf 9076798002144061571270) (lf 747682759421771784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547861) (lf 140746615619592) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 135249863294996) (lf 9463472261)) (node (lf 1335331) (lf 1144021518340046878) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151792) (lf 98966515908636) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 2089183) (lf 1269816) (lf 2089183) (lf 2089183))) (node (node (lf 24740957921293) (lf 3293509) (lf 15570108472) (lf 24740957921293)) (node (lf 26941055131661) (lf 1144021520621748288) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502125765) (lf 7822203208151649861676) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 1130533260654116912) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844559497) (lf 3228021) (lf 1153040262869221412) (lf 114910844559497)) (node (lf 106114751783057) (lf 6641539514444890226704) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295916691) (lf 9371846808334429126708) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 78074452492296) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268893319) (lf 864780748853870616) (lf 1153040265016705092) (lf 10268893319)) (node (lf 516147) (lf 8264852997332330070040) (lf 516147) (lf 516147)) (node (lf 12691760790363645214744) (lf 1130534357481406472) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783959) (lf 1153035862943596552) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2617368583) (lf 3277079) (lf 8560027923010472411158) (lf 2617368583)) (node (lf 125905692565637) (lf 864786796906020910) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953868501719538221060) (lf 8265096193911231774748) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 141302345474265) (lf 15838961772) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 774704907479523460) (lf 3391829) (lf 17181491270) (lf 774704907479523460)) (node (lf 130303739076749) (lf 14362001443) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 9371810775139363586092) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 17181925432) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944596496403) (lf 3506557) (lf 8560226090190170095654) (lf 15944596496403)) (node (lf 1990835) (lf 6641611572038928285712) (lf 1990835) (lf 1990835)) (node (lf 134704470319301) (lf 7896161332227578953792) (lf 134704470319301) (lf 134704470319301)) (node (lf 15906709681) (lf 9127264264) (lf 15906709681) (lf 15906709681))) (node (node (lf 48929945346057) (lf 1143997876691820568) (lf 48929945346057) (lf 48929945346057)) (node (lf 1400987) (lf 7379508360984463310872) (lf 1400987) (lf 1400987)) (node (lf 15101272265) (lf 137998104985612) (lf 15101272265) (lf 15101272265)) (node (lf 17248887001) (lf 91268860657676) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 286731) (lf 9445881521099734106302) (lf 118756785979406) (lf 286731)) (node (lf 237595) (lf 954852741669879836) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 9371954879332323426328) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 1130493676355878932) (lf 2056395) (lf 2056395))) (node (node (lf 79791760533807327459983364) (lf 3457321) (lf 135250937036836) (lf 79791760533807327459983364)) (node (lf 3825524745) (lf 12080930868) (lf 3825524745) (lf 3825524745)) (node (lf 13490512007) (lf 9371729702649489375262) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 1130533259848810532) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11745222795) (lf 3539297) (lf 17181818990) (lf 11745222795)) (node (lf 105015240155303) (lf 1008923977362178134) (lf 105015240155303) (lf 105015240155303)) (node (lf 13624729743) (lf 7379562416274619760686) (lf 13624729743) (lf 13624729743)) (node (lf 7315742763) (lf 1044943975603830854) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108257235077) (lf 878297594512916496) (lf 7969930285327948841008) (lf 117108257235077)) (node (lf 134702859460757) (lf 7822320286348798918672) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426780905495) (lf 9371954912317672259668) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 7305703361494888349704) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1153035863346249742) (lf 1597579)) (node (lf 990895282651873420) (lf 900827138461597726) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 7895981168451274506268) (lf 12819226783) (lf 12819226783)) (node (lf 8523620447) (lf 1130500273559961622) (lf 8523620447) (lf 8523620447))) (node (node (lf 2885787659) (lf 3350935) (lf 114361021104176) (lf 2885787659)) (node (lf 3154485291) (lf 900827140743299136) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 9371846796239801221150) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 1130537658029604902) (lf 7315726437) (lf 7315726437))) (node (node (lf 44533509398537) (lf 3309933) (lf 891802890870915108) (lf 44533509398537)) (node (lf 35737416622125) (lf 9371630615761105649680) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843409) (lf 9371900848231422787630) (lf 1843409) (lf 1843409)) (node (lf 1648378493627318318) (lf 1130537662458789992) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 47830836371475) (lf 963877532305375248) (lf 1044949469739221048) (lf 47830836371475)) (node (lf 135252682358934) (lf 85772107743256) (lf 135252682358934) (lf 135252682358934)) (node (lf 9076798002144061472918) (lf 85221278416904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 8560172030501967134728) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 1098959680723943444) (lf 10000375941)) (node (lf 417827) (lf 900827139401121836) (lf 417827) (lf 417827)) (node (lf 140750441906352) (lf 105563585773596) (lf 140750441906352) (lf 140750441906352)) (node (lf 53332690018385) (lf 16845930564) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 86321394720907) (lf 3260743) (lf 2097208) (lf 86321394720907)) (node (lf 59926672416805) (lf 954873077803057219) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 7084360466799689891884) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 107762541953080) (lf 16443547813) (lf 16443547813))) (node (node (lf 936845489248256140) (lf 3228023) (lf 7674638259462424887334) (lf 936845489248256140)) (node (lf 12953460909) (lf 7822131135164449013776) (lf 12953460909) (lf 12953460909)) (node (lf 8929188018558074372242) (lf 139650057355316) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718383) (lf 1152999579059339272) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171532435) (lf 900809545872900120) (lf 1153035867104346182) (lf 118208171532435)) (node (lf 1564861) (lf 94568200896536) (lf 1564861) (lf 1564861)) (node (lf 14564384981) (lf 140754333794312) (lf 14564384981) (lf 14564384981)) (node (lf 2023639) (lf 8707908112678497615880) (lf 2023639) (lf 2023639)))) (node (node (node (lf 79187223900077411688054791) (lf 3375389) (lf 1044917583901818902) (lf 79187223900077411688054791)) (node (lf 1026915284114751620) (lf 11677319203) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377215173) (lf 9371954881531346681884) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976714764496) (lf 16846323828) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 25840603766799) (lf 3408215) (lf 135253889826896) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 15033720928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560226109437932765320) (lf 8265042159511796252716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 936856480001851419) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190542357) (lf 3408255) (lf 1153049059096592422) (lf 46731190542357)) (node (lf 31339638579221) (lf 7822203192758487072784) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 9371909865326282195008) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248886993) (lf 118756383326216) (lf 17248886993) (lf 17248886993))) (node (node (lf 48932092846101) (lf 734173611149213724) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 7379562404179991855128) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 1044920335097200652) (lf 778333) (lf 778333)) (node (lf 135256306680024) (lf 118756651761676) (lf 135256306680024) (lf 135256306680024))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105599) (lf 17181032462) (lf 77978150488493595035746308)) (node (lf 1269907) (lf 1008895937198424092) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 7084261378811794538524) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 85222083723284) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432581) (lf 3359023) (lf 107763280150566) (lf 84122371432581)) (node (lf 3288637449) (lf 954870335466537012) (lf 3288637449) (lf 3288637449)) (node (lf 15503777927) (lf 7822230222052832739358) (lf 15503777927) (lf 15503777927)) (node (lf 1876131) (lf 137999849816102) (lf 1876131) (lf 1876131))) (node (node (lf 11745353871) (lf 3260771) (lf 6494001601647080685604) (lf 11745353871)) (node (lf 96218744414351) (lf 1144037461594194016) (lf 96218744414351) (lf 96218744414351)) (node (lf 999913480043151502) (lf 8265006131814288850990) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9224444023324234301610) (lf 140754334302278) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136348821) (lf 864780748316999696) (lf 8707836077074692112432) (lf 117110136348821)) (node (lf 1098981675319574676) (lf 117657408552976) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441748167) (lf 698136016694919176) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679221) (lf 8707655911099364409352) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1089541) (lf 3293443) (lf 96766955749396) (lf 1089541)) (node (lf 10551960965571011592206) (lf 13087522846) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738222010417) (lf 7379481341585722294300) (lf 35738222010417) (lf 35738222010417)) (node (lf 8523603999) (lf 1130534358420930582) (lf 8523603999) (lf 8523603999))) (node (node (lf 11476770955) (lf 3473729) (lf 130853695766576) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 13087801408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745221) (lf 139648580960286) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 138000520904752) (lf 7315693637) (lf 7315693637))) (node (node (lf 79724190736521) (lf 3244399) (lf 7969876235535350530084) (lf 79724190736521)) (node (lf 35737416622097) (lf 6641530507245635469328) (lf 35737416622097) (lf 35737416622097)) (node (lf 123709085524113) (lf 7379562419573154644020) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718439) (lf 5239505895649074839560) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777027746147745798) (lf 734172511369134104) (lf 7969885260326791331908) (lf 10256777027746147745798)) (node (lf 4362543157) (lf 6346391613663047041048) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603545) (lf 891797947497889800) (lf 48934106603545) (lf 48934106603545)) (node (lf 1684415537856004198) (lf 7969885227341442498568) (lf 1684415537856004198) (lf 1684415537856004198)))) (node (node (node (lf 13221666949) (lf 3326223) (lf 107762206408726) (lf 13221666949)) (node (lf 1466531) (lf 13087637548) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 9371810766343270563868) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 13959913552) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 95117487743109) (lf 3195211) (lf 127556503011396) (lf 95117487743109)) (node (lf 97318390292645) (lf 1008916280780783688) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013061) (lf 7896017206044386557996) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944167) (lf 138002668585016) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 3342711) (lf 1153018272770555942) (lf 1543675923)) (node (lf 1466419) (lf 6420241635954756255760) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 9371909858729212428340) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248936169) (lf 1153002877594271752) (lf 17248936169) (lf 17248936169))) (node (node (lf 14429708439) (lf 10939990040) (lf 1153052359779008582) (lf 14429708439)) (node (lf 2056381) (lf 7084333434206809341976) (lf 2056381) (lf 2056381)) (node (lf 14564384969) (lf 10403020812) (lf 14564384969) (lf 14564384969)) (node (lf 16577896681) (lf 1153049057083326472) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 8560226081394077073430) (lf 13355786375)) (node (lf 56628003266567) (lf 954858784151683107) (lf 56628003266567) (lf 56628003266567)) (node (lf 954873085387358340) (lf 7379472335485979164702) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1153045214430691536) (lf 2097403) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9961448981879765196806) (lf 3359067) (lf 130856380121176) (lf 9961448981879765196806)) (node (lf 26941189349415) (lf 17046986878) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 123156845821996) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1130522266879852612) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801187861) (lf 3539327) (lf 972874282441310256) (lf 46732801187861)) (node (lf 31339638464533) (lf 7379508356586416799760) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 123158724870216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153052362330144976) (lf 17180983304) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10330573028832560988168) (lf 878296495806578716) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532541) (lf 8265006119719660945432) (lf 532541) (lf 532541)) (node (lf 1827037) (lf 1098963530625744908) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 7231862344203410636812) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 90117) (lf 208914457788476) (lf 1153030365653811212) (lf 90117)) (node (lf 119307280490633) (lf 878307490923020316) (lf 119307280490633) (lf 119307280490633)) (node (lf 499757) (lf 117657945423896) (lf 499757) (lf 499757)) (node (lf 1827027) (lf 137998239203342) (lf 1827027) (lf 1827027))) (node (node (lf 13355901063) (lf 3473695) (lf 108862657576996) (lf 13355901063)) (node (lf 3288653861) (lf 864790095440904244) (lf 3288653861) (lf 3288653861)) (node (lf 56630687883271) (lf 9371720695450234617886) (lf 56630687883271) (lf 56630687883271)) (node (lf 876647) (lf 90170355810340) (lf 876647) (lf 876647))) (node (node (lf 87420906365063) (lf 3318163) (lf 130857453863016) (lf 87420906365063)) (node (lf 61026184060943) (lf 1008922875703066708) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027415695) (lf 8265105209906579554348) (lf 14027415695) (lf 14027415695)) (node (lf 1908967) (lf 1130537660042870852) (lf 1908967) (lf 1908967))) (node (node (lf 99516339626131) (lf 734173610343907344) (lf 7674728336952530599984) (lf 99516339626131)) (node (lf 93091568025198314593337380) (lf 7379562399781945344016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 123159530176596) (lf 1761367) (lf 1761367)) (node (lf 1153051262549885104) (lf 6494001586253917896712) (lf 1153051262549885104) (lf 1153051262549885104)))) (node (node (node (lf 1597573) (lf 2105569) (lf 7305649321597894688782) (lf 1597573)) (node (lf 10478164998020038606868) (lf 810737553727979550) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581247) (lf 8264852999531353325596) (lf 1581247) (lf 1581247)) (node (lf 761885) (lf 1044920335634071572) (lf 761885) (lf 761885))) (node (node (lf 7379382255801213173892) (lf 3277107) (lf 130853024677926) (lf 7379382255801213173892)) (node (lf 3825606665) (lf 1008905279020490804) (lf 3825606665) (lf 3825606665)) (node (lf 57729259987013) (lf 7822284265248361283614) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 1130517866820010022) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898509) (lf 3228009) (lf 9002758795676143108132) (lf 44531361898509)) (node (lf 8781505959783715651750) (lf 6420151563962208682000) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 9371846805035894243374) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 1044953871208480856) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230218758660702340) (lf 10939924496) (lf 9076843016143592292400) (lf 7822230218758660702340)) (node (lf 16577355943) (lf 9371909838938003128336) (lf 16577355943) (lf 16577355943)) (node (lf 135804250415255) (lf 16845438984) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662549) (lf 891787497708126216) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 118757188632596) (lf 2483200005)) (node (lf 999903581552459926) (lf 1008895937332641822) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047669808) (lf 9371729701549977747484) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827031) (lf 16845684774) (lf 1827031) (lf 1827031))) (node (node (lf 1155085) (lf 3195205) (lf 13288128568) (lf 1155085)) (node (lf 15772016811) (lf 963875879145463872) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 9371954882630858309662) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 1044931880975925296) (lf 16443580645) (lf 16443580645))) (node (node (lf 114910844559503) (lf 3482023) (lf 8560181053094384680996) (lf 114910844559503)) (node (lf 106114751783085) (lf 9371648630159615164432) (lf 106114751783085) (lf 106114751783085)) (node (lf 102158438002440724053245970) (lf 7822320306140008218676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1958063) (lf 7674476113383164837896) (lf 1958063) (lf 1958063))) (node (node (lf 87421443301511) (lf 810737553325326360) (lf 8707800059272789360708) (lf 87421443301511)) (node (lf 499763) (lf 86871619387416) (lf 499763) (lf 499763)) (node (lf 53332287332377) (lf 1044920334828765192) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577880279) (lf 8560226073697495678984) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 135249997512726) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 1144008874291871788) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 117658213859356) (lf 1728707) (lf 1728707)) (node (lf 141302345490649) (lf 15570108443) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 774698310208405636) (lf 3244369) (lf 118760544075846) (lf 774698310208405636)) (node (lf 130304007577765) (lf 14228414548) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 7822284272944942678060) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 138004682096696) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161207443) (lf 3391869) (lf 1153029267886997542) (lf 14161207443)) (node (lf 12148170899) (lf 7822194185559232315408) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 117660629778496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040730801) (lf 90169080578056) (lf 16040730801) (lf 16040730801))) (node (node (lf 31337759301653) (lf 963853888912908312) (lf 1153049062452035672) (lf 31337759301653)) (node (lf 1466539) (lf 8264925054926368129048) (lf 1466539) (lf 1466539)) (node (lf 14564368585) (lf 792718755963994124) (lf 14564368585) (lf 14564368585)) (node (lf 17248985321) (lf 1152999579327774732) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 155655) (lf 1720444884026638398) (lf 91268994875406) (lf 155655)) (node (lf 972861642219094152) (lf 10469531676) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559197) (lf 9371900836136794882072) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 1130531059349127182) (lf 1728715) (lf 1728715))) (node (node (lf 40133852274697) (lf 3326245) (lf 129753378816036) (lf 40133852274697)) (node (lf 3825606695) (lf 900818886352986164) (lf 3825606695) (lf 3825606695)) (node (lf 98531217821732469624815622) (lf 7822203200455068467230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876611) (lf 1130512369127571492) (lf 876611) (lf 876611))) (node (node (lf 11745239183) (lf 3473761) (lf 135255768875116) (lf 11745239183)) (node (lf 91276186993368266130636814) (lf 1144030862041055299) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14966988943) (lf 98967723868206) (lf 14966988943) (lf 14966988943)) (node (lf 1908937) (lf 1130517868967493702) (lf 1908937) (lf 1908937))) (node (node (lf 99516339658901) (lf 878296495001272336) (lf 7969885249331675054128) (lf 99516339658901)) (node (lf 134702322573477) (lf 8265006115321614434320) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 139653010145376) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896947) (lf 1153012773199069192) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1597575) (lf 3162371) (lf 7674638246268285353998) (lf 1597575)) (node (lf 846763051944411276) (lf 864777994370547742) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564847) (lf 7379472334386467536924) (lf 1564847) (lf 1564847)) (node (lf 123160135106716) (lf 1130537656821645332) (lf 123160135106716) (lf 123160135106716))) (node (node (lf 900803498022609028) (lf 3473723) (lf 11811618864) (lf 900803498022609028)) (node (lf 10920724719606016802824) (lf 1144021519816441908) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 44535120453641) (lf 109961766567966) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990819) (lf 1062940781927301158) (lf 1990819) (lf 1990819))) (node (node (lf 26939175837705) (lf 3195245) (lf 7969786163542802956324) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 83572547584016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 184724396580880) (lf 139649654702126) (lf 184724396580880) (lf 184724396580880)) (node (lf 69826438324271) (lf 1130537661385048152) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 17044108140563) (lf 954852740864573456) (lf 1044942872669356088) (lf 17044108140563)) (node (lf 16577257623) (lf 6641530511643681980440) (lf 16577257623) (lf 16577257623)) (node (lf 8191327264458147414166) (lf 1130494775062216712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 7305793433487435923464) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 17181081620) (lf 10000343173)) (node (lf 303139) (lf 783720904101576748) (lf 303139) (lf 303139)) (node (lf 140750441922748) (lf 8264952078723155656732) (lf 140750441922748) (lf 140750441922748)) (node (lf 1826975) (lf 2056248) (lf 1826975) (lf 1826975))) (node (node (lf 24740957888517) (lf 3162439) (lf 15838576696) (lf 24740957888517)) (node (lf 59926672416811) (lf 13422362691) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595147973) (lf 7895990184446622285868) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 1130534360165761072) (lf 15906676933) (lf 15906676933))) (node (node (lf 792713258540826760) (lf 3277173) (lf 8781695104366632828964) (lf 792713258540826760)) (node (lf 12953460911) (lf 7084261372214724771856) (lf 12953460911) (lf 12953460911)) (node (lf 16309215443) (lf 116560312827956) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 6493893499862860808200) (lf 17114718439) (lf 17114718439))) (node (node (lf 118207768879239) (lf 864774695835664408) (lf 7969930297422576746566) (lf 118207768879239)) (node (lf 516123) (lf 9371657641756916432920) (lf 516123) (lf 516123)) (node (lf 12691792317210438467608) (lf 1130537656016338952) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089207) (lf 8560262102494514708488) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4764852231) (lf 3293463) (lf 7674593214670058078230) (lf 4764852231)) (node (lf 125906229436549) (lf 878307492130979886) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940559313576148996) (lf 9371900838335818137628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 141302345474257) (lf 16846258284) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1171471) (lf 3424597) (lf 118761215164496) (lf 1171471)) (node (lf 6936768500368374268044) (lf 14362001475) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906121) (lf 109962706092076) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 891820483057057819) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465171) (lf 3539325) (lf 1153035864956862502) (lf 29139004465171)) (node (lf 16308920467) (lf 7084333429808762830864) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 8265096213702441074752) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248919761) (lf 107761266884616) (lf 17248919761) (lf 17248919761))) (node (node (lf 48932092846103) (lf 1144003925751349272) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056363) (lf 98966247473176) (lf 2056363) (lf 2056363)) (node (lf 15101272217) (lf 882790748511567884) (lf 15101272217) (lf 15101272217)) (node (lf 1153056760913527000) (lf 96766418878476) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 548875) (lf 9445881521099733975230) (lf 127552879132686) (lf 548875)) (node (lf 253979) (lf 954870333855924252) (lf 253979) (lf 253979)) (node (lf 864795044384964764) (lf 6346391615862070296604) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1663131) (lf 747682760227078164) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432583) (lf 3326251) (lf 17181212708) (lf 84122371432583)) (node (lf 7046897703) (lf 12080144436) (lf 7046897703) (lf 7046897703)) (node (lf 118210990497927) (lf 7084360459103108497438) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892581) (lf 1130537657895387172) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911367) (lf 3162467) (lf 135256305746036) (lf 96217938911367)) (node (lf 97318524477583) (lf 1144031964036055126) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966907023) (lf 105564793733166) (lf 14966907023) (lf 14966907023)) (node (lf 7449960523) (lf 1130531063107223622) (lf 7449960523) (lf 7449960523))) (node (node (lf 117110136316053) (lf 810737552788455440) (lf 8560226095687728234544) (lf 117110136316053)) (node (lf 134702322458773) (lf 7896107262643771342864) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 9371954913417183887446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 7674638242969750470664) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335443) (lf 3227907) (lf 82473304375316) (lf 1335443)) (node (lf 8117414155484147122316) (lf 10603487262) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 8264916049926136627228) (lf 17114325167) (lf 17114325167)) (node (lf 6510338079) (lf 137998776074262) (lf 6510338079) (lf 6510338079))) (node (node (lf 5033271307) (lf 3375425) (lf 118759067680816) (lf 5033271307)) (node (lf 3020251147) (lf 12885426211) (lf 3020251147) (lf 3020251147)) (node (lf 48933703852101) (lf 116558836432926) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852597349) (lf 1130538757541249062) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035244958226898321416) (lf 3342701) (lf 1044925280483213348) (lf 10035244958226898321416)) (node (lf 26941189365777) (lf 5829873768000938803216) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206673) (lf 8265105211006091182126) (lf 15101206673) (lf 15101206673)) (node (lf 17114718443) (lf 1130538761970434152) (lf 17114718443) (lf 17114718443))) (node (node (lf 47830836371463) (lf 1008913528579162128) (lf 140751984590904) (lf 47830836371463)) (node (lf 135251876954262) (lf 7895909108658213191704) (lf 135251876954262) (lf 135251876954262)) (node (lf 9076798001593970114710) (lf 137997836550152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260759) (lf 8707745983091911983112) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11074117765) (lf 3293453) (lf 7969930269934786052116) (lf 11074117765)) (node (lf 1351843) (lf 11543085091) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 7822284264148849655836) (lf 1597507) (lf 1597507)) (node (lf 53332555800657) (lf 13288128539) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 95117487743115) (lf 3293511) (lf 108864805060676) (lf 95117487743115)) (node (lf 59926672416781) (lf 954873085252239432) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906183) (lf 7379508371979579588652) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369543845) (lf 138001863180344) (lf 15369543845) (lf 15369543845))) (node (node (lf 936845489248256136) (lf 3252619) (lf 7969786164642314584102) (lf 936845489248256136)) (node (lf 11879686289) (lf 7895918111459421437968) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 7896161325630509187124) (lf 1744981) (lf 1744981)) (node (lf 16040960233) (lf 81372987424776) (lf 16040960233) (lf 16040960233))) (node (node (lf 14429642899) (lf 900803493190197272) (lf 8560262136579375169606) (lf 14429642899)) (node (lf 1548467) (lf 7895981166252251250712) (lf 1548467) (lf 1548467)) (node (lf 119311441764505) (lf 1130481581190922252) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577880279) (lf 8781695088973470040072) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 7674728322658879438870) (lf 9597689991)) (node (lf 1026919682161262724) (lf 11678277678) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111478853765) (lf 6420241643651337650206) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564942040) (lf 16510050422) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 25840603750411) (lf 3424599) (lf 17181573200) (lf 25840603750411)) (node (lf 8707709974640019669132) (lf 15033172035) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 9371846803936382615596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 936856485035114564) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801155093) (lf 3441023) (lf 882802288551723056) (lf 46732801155093)) (node (lf 64325255864371) (lf 8264925050528321617936) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 9371954901322555981888) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248886961) (lf 127552476479496) (lf 17248886961) (lf 17248886961))) (node (node (lf 48932092846089) (lf 711654507528044572) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575925) (lf 105563317338136) (lf 4362575925) (lf 4362575925)) (node (lf 761883) (lf 1130531059214909452) (lf 761883) (lf 761883)) (node (lf 140753999036632) (lf 127552744914956) (lf 140753999036632) (lf 140753999036632))))) (node (node (node (node (lf 1106053) (lf 17249067233) (lf 6125057700878335901710) (lf 1106053)) (node (lf 1269899) (lf 1008913529384468508) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 7379409283991684235292) (lf 8523358271) (lf 8523358271)) (node (lf 794717) (lf 137998641856532) (lf 794717) (lf 794717))) (node (node (lf 110510650499205) (lf 3440943) (lf 114360350015526) (lf 110510650499205)) (node (lf 7046832165) (lf 963869287243235380) (lf 7046832165) (lf 7046832165)) (node (lf 8486466154191170060422) (lf 8264952079822667284510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 882796796832153638) (lf 1925351) (lf 1925351))) (node (node (lf 6420178585566483398790) (lf 3309923) (lf 747687701855387684) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 1144037459110920259) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071971074081079438) (lf 9371810776238875213870) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1941613) (lf 972891879123910736) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283269) (lf 878307490117713936) (lf 1153040263674527792) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 123154966773776) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748119) (lf 1130481580922486792) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564565) (lf 8781442887394336833544) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 9932570644) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 954849988058832926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 95667980976156) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321431) (lf 11006148635) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624254603) (lf 3506497) (lf 134152230699056) (lf 13624254603)) (node (lf 11745468587) (lf 954868685058244672) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 8265096195010743402526) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 1130511270421233712) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316511015053) (lf 3260783) (lf 8560172045895129923620) (lf 97316511015053)) (node (lf 4362477613) (lf 7084252365015470014480) (lf 4362477613) (lf 4362477613)) (node (lf 14027399313) (lf 105565196386356) (lf 14027399313) (lf 14027399313)) (node (lf 1958119) (lf 5460866824533992112136) (lf 1958119) (lf 1958119))) (node (node (lf 10256777031044749778950) (lf 702645109250031640) (lf 8560181070686570725444) (lf 10256777031044749778950)) (node (lf 35737953542169) (lf 6420178589958019465240) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 1130512367248523272) (lf 53332287348809) (lf 53332287348809)) (node (lf 1684415537856004182) (lf 8560181037701221892104) (lf 1684415537856004182) (lf 1684415537856004182)))) (node (node (node (lf 13221798021) (lf 3408145) (lf 108861718052886) (lf 13221798021)) (node (lf 1351717) (lf 954857684640038947) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 109961632350236) (lf 680003) (lf 680003)) (node (lf 1585320401457348688) (lf 16846028880) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95118293082253) (lf 3244363) (lf 134153572876356) (lf 95118293082253)) (node (lf 95119232770189) (lf 1144024264971190307) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 8264952087519248678956) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986815079) (lf 138003205521464) (lf 7986815079) (lf 7986815079))) (node (node (lf 3422724115) (lf 3449251) (lf 1044926379994841126) (lf 3422724115)) (node (lf 3557187603) (lf 6641602564839673528336) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 9371954894725486215220) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040927441) (lf 82472499068936) (lf 16040927441) (lf 16040927441))) (node (node (lf 14429642887) (lf 10201096216) (lf 1153055658313941062) (lf 14429642887)) (node (lf 1564851) (lf 7379481339386699038744) (lf 1564851) (lf 1564851)) (node (lf 119311441666201) (lf 738675560435449868) (lf 119311441666201) (lf 119311441666201)) (node (lf 16577896665) (lf 1153051256106614792) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 10134610055) (lf 3522845) (lf 91270471270436) (lf 10134610055)) (node (lf 10847144907794593103878) (lf 954870335063883822) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026930679425286276) (lf 94568603549726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843877) (lf 747687708499165220) (lf 843877) (lf 843877))) (node (node (lf 9961448981879698046982) (lf 3391835) (lf 134154915053656) (lf 9961448981879698046982)) (node (lf 26941189349391) (lf 17046683715) (lf 26941189349391) (lf 26941189349391)) (node (lf 1486246156182241290) (lf 139649520484396) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 15503777959) (lf 1044942876092203076) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840614172431630340) (lf 734170311808974864) (lf 1044931877552980016) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 98965710602256) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 139651399532616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153052362330144944) (lf 6125057697579801018376) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10330573028832560971784) (lf 783715955829489692) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074925) (lf 9371810764144247308312) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 1130537656284774412) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 8560027917512914272268) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 155653) (lf 1711431637323710524) (lf 1153035863212032012) (lf 155653)) (node (lf 84122707067016) (lf 900827138327379996) (lf 84122707067016) (lf 84122707067016)) (node (lf 499741) (lf 123155503644696) (lf 499741) (lf 499741)) (node (lf 1827019) (lf 1130511268139532302) (lf 1827019) (lf 1827019))) (node (node (lf 13356032135) (lf 3490079) (lf 114360215797796) (lf 13356032135)) (node (lf 3825524773) (lf 864790088998453300) (lf 3825524773) (lf 3825524773)) (node (lf 12027736550504451858498) (lf 7084333437505344225310) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 942183) (lf 137999715598372) (lf 942183) (lf 942183))) (node (node (lf 9731956871) (lf 3375457) (lf 135255500439656) (lf 9731956871)) (node (lf 61026049810471) (lf 1008922871206674499) (lf 61026049810471) (lf 61026049810471)) (node (lf 14966988999) (lf 9371909854331165917228) (lf 14966988999) (lf 14966988999)) (node (lf 15638257865) (lf 1130538759554515012) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108525670547) (lf 711647910458277904) (lf 7969876242132420296752) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 105562780467216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254355) (lf 139652204838996) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986913395) (lf 747672308692598792) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1138823) (lf 2105537) (lf 8560027918612425900046) (lf 1138823)) (node (lf 10478164998020038606860) (lf 810734798842003486) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 9371657643955939688476) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 1130531059751780372) (lf 15101305045) (lf 15101305045))) (node (node (lf 900799099506311300) (lf 3424565) (lf 134151559610406) (lf 900799099506311300)) (node (lf 7046897713) (lf 1008913530995081268) (lf 7046897713) (lf 7046897713)) (node (lf 40136939708425) (lf 7896071241543333707806) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 1130522264866586662) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854089) (lf 3260777) (lf 1153012775078117412) (lf 26939175854089)) (node (lf 8781442908838841073806) (lf 6641512492847125954576) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750363153) (lf 116559910174766) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906676909) (lf 1130531064315183192) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230220957683957892) (lf 9664225296) (lf 891820483057057848) (lf 7822230220957683957892)) (node (lf 16577355927) (lf 9371954874934276915216) (lf 16577355927) (lf 16577355927)) (node (lf 118211661586583) (lf 738675560167014408) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662517) (lf 936823494652919816) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 127553281785876) (lf 4630683653)) (node (lf 999903581552459918) (lf 1144003926154002462) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187618913452080) (lf 7084360458003596869660) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 17114587351) (lf 11812429872) (lf 17114587351) (lf 17114587351))) (node (node (lf 15944059559947) (lf 3227973) (lf 13959299128) (lf 15944059559947)) (node (lf 8633859947400709554314) (lf 963877535526600768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 7084333445201925619756) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 1130531061630828592) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316510998665) (lf 3178869) (lf 1153030367264423972) (lf 97316510998665)) (node (lf 97318524526737) (lf 6346391609265000529936) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150867) (lf 7896107282434980642868) (lf 14430150867) (lf 14430150867)) (node (lf 17114718443) (lf 7969624018563054534664) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671562903) (lf 810731500307120152) (lf 1153035866970128452) (lf 10671562903)) (node (lf 499755) (lf 7822131139562495524888) (lf 499755) (lf 499755)) (node (lf 48933972287513) (lf 1130531058946473992) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023667) (lf 8707800026287440527368) (lf 2023667) (lf 2023667)))) (node (node (node (lf 4764803079) (lf 3162391) (lf 17181098006) (lf 4764803079)) (node (lf 99517413499013) (lf 878300895061114926) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 123155772080156) (lf 1613893) (lf 1613893)) (node (lf 141302345490641) (lf 15570526312) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 774704907479523466) (lf 3277139) (lf 127556637229126) (lf 774704907479523466)) (node (lf 130304007577741) (lf 14227767363) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668971721) (lf 7896071249239915102252) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 138005084799032) (lf 7986798663) (lf 7986798663))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 1153030367398641702) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 8264916043329066860560) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 123158187999296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248919785) (lf 91268592222216) (lf 17248919785) (lf 17248919785))) (node (node (lf 48929945346069) (lf 1008889885857701912) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466523) (lf 9371729699350954491928) (lf 1466523) (lf 1466523)) (node (lf 119311307448473) (lf 1130500272888872972) (lf 119311307448473) (lf 119311307448473)) (node (lf 17248985305) (lf 81373255860236) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 548871) (lf 14093884494345342271550) (lf 96766553096206) (lf 548871)) (node (lf 118757524684936) (lf 13087506460) (lf 118757524684936) (lf 118757524684936)) (node (lf 12685058221) (lf 8265105198911463276568) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 9932333076) (lf 2056403) (lf 2056403))) (node (node (lf 4899086345) (lf 3227943) (lf 130852890460196) (lf 4899086345)) (node (lf 3288653833) (lf 900827139937992756) (lf 3288653833) (lf 3288653833)) (node (lf 14430052551) (lf 7895990176750040891422) (lf 14430052551) (lf 14430052551)) (node (lf 942147) (lf 1044925283906158628) (lf 942147) (lf 942147))) (node (node (lf 96217938911371) (lf 3490145) (lf 17181802604) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 1144030866671910996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730767) (lf 7896017207143898185774) (lf 16040730767) (lf 16040730767)) (node (lf 7449976939) (lf 972886381565771846) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 783705503086960656) (lf 8560181059691454447664) (lf 117108525703317)) (node (lf 103915996881045) (lf 9371810759746200797200) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 8265105231896812109908) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 792708304966385672) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1204363) (lf 3187075) (lf 8560081961807954444302) (lf 1204363)) (node (lf 990878240020267148) (lf 878307491057238046) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564831) (lf 94568469331996) (lf 1564831) (lf 1564831)) (node (lf 1826911) (lf 10403102742) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 3506491) (lf 107763951239216) (lf 1138699)) (node (lf 10920940896786848186376) (lf 900825483422728227) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57730333745223) (lf 7822320294045380313118) (lf 57730333745223) (lf 57730333745223)) (node (lf 8929278100447367282850) (lf 1130533259983028262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361882121) (lf 3244397) (lf 8560081973902582349860) (lf 44531361882121)) (node (lf 1450033) (lf 7822104113566684741648) (lf 1450033) (lf 1450033)) (node (lf 1712329) (lf 7896161322331974303790) (lf 1712329) (lf 1712329)) (node (lf 69826438291503) (lf 1130538760896692312) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 47830836387863) (lf 954870333050617872) (lf 1044943972181000248) (lf 47830836387863)) (node (lf 104465551376534) (lf 7084252369413516525592) (lf 104465551376534) (lf 104465551376534)) (node (lf 9076798002144061571222) (lf 792718755695558664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443416757) (lf 7674728314962298044424) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 6125057704176870785044) (lf 11074084997)) (node (lf 319523) (lf 810742501865848876) (lf 319523) (lf 319523)) (node (lf 1153027620231151792) (lf 9371756723147742019612) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17114587295) (lf 13153894427) (lf 17114587295) (lf 17114587295))) (node (node (lf 9887580933094851559428) (lf 3211591) (lf 16375513144) (lf 9887580933094851559428)) (node (lf 59926403964941) (lf 13423370312) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 8264925065921484406828) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 1130537658700693552) (lf 15906676901) (lf 15906676901))) (node (node (lf 936828446616682632) (lf 3162487) (lf 1153049058962374692) (lf 936828446616682632)) (node (lf 11879702673) (lf 7379409277394614468624) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 117659824472116) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 7674485120582419595272) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429659287) (lf 878307490654584856) (lf 8560226107782356140102) (lf 14429659287)) (node (lf 417835) (lf 6420241640352802766872) (lf 417835) (lf 417835)) (node (lf 123709622509781) (lf 1130538755527983112) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781975) (lf 8707836055084459556872) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4764917767) (lf 3326231) (lf 891795194289520662) (lf 4764917767)) (node (lf 810742502000967812) (lf 900815587817930787) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 8265105201110486532124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345441489) (lf 15973179502) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 17043571204107) (lf 3539285) (lf 127557308317776) (lf 17043571204107)) (node (lf 8707709976289488486564) (lf 14362894422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443769540) (lf 7822320301741961707564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 891820488761327684) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190509587) (lf 3359103) (lf 8560262118987189125158) (lf 46731190509587)) (node (lf 1482805) (lf 7379481334988652527632) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 9371900858127027437632) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248919729) (lf 108860778528776) (lf 17248919729) (lf 17248919729))) (node (node (lf 31337759285257) (lf 1143997876692082712) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056347) (lf 8264952076524132401176) (lf 2056347) (lf 2056347)) (node (lf 14564270233) (lf 891797947766325260) (lf 14564270233) (lf 14564270233)) (node (lf 140753999134952) (lf 9395699724) (lf 140753999134952) (lf 140753999134952))))) (node (node (node (node (lf 286739) (lf 9445881521099197104318) (lf 129751902421006) (lf 286739)) (node (lf 1286299) (lf 963859940924637212) (lf 1286299) (lf 1286299)) (node (lf 1564735) (lf 6420178592157042720796) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 1130494775867523092) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110510650499207) (lf 3391789) (lf 96768163708966) (lf 110510650499207)) (node (lf 7046750217) (lf 954862087988478004) (lf 7046750217) (lf 7046750217)) (node (lf 15503909063) (lf 7379508364282998194206) (lf 15503909063) (lf 15503909063)) (node (lf 1990885) (lf 1130500274633703462) (lf 1990885) (lf 1990885))) (node (node (lf 10671480967) (lf 3195235) (lf 17181868148) (lf 10671480967)) (node (lf 131403519221927) (lf 1144031961552699459) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040648847) (lf 7822284274044454305838) (lf 16040648847) (lf 16040648847)) (node (lf 16040960235) (lf 1130533262130511942) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 810727102260609040) (lf 1153035865627951152) (lf 99516339626117)) (node (lf 846776247694688404) (lf 8265042144118633463824) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103366625961301253300994070) (lf 698134917183275016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 7969786148149640167432) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 3260675) (lf 90169885884436) (lf 1597587)) (node (lf 1302559) (lf 10940039198) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 9371720694350722990108) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 1130511268676403222) (lf 8523604055) (lf 8523604055))) (node (node (lf 5033287691) (lf 3408193) (lf 127555160834096) (lf 5033287691)) (node (lf 7181017131) (lf 12886237248) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874309) (lf 117658348077086) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 140754334040102) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389090457605750796) (lf 3162479) (lf 140748494667812) (lf 10035389090457605750796)) (node (lf 4362477615) (lf 6346382602065745772560) (lf 4362477615) (lf 4362477615)) (node (lf 1712273) (lf 9371909855430677545006) (lf 1712273) (lf 1712273)) (node (lf 1958123) (lf 140754334580840) (lf 1958123) (lf 1958123))) (node (node (lf 10256524826167014998022) (lf 1144003925214478352) (lf 140753058463800) (lf 10256524826167014998022)) (node (lf 135252682260630) (lf 8264843990133075312664) (lf 135252682260630) (lf 135252682260630)) (node (lf 1777753) (lf 882790748243132424) (lf 1777753) (lf 1777753)) (node (lf 69826975162455) (lf 1153029265873731592) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 13221601413) (lf 3162383) (lf 90170020102166) (lf 13221601413)) (node (lf 1368227) (lf 11544059948) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 7896071240443822080028) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 13288824902) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293049483) (lf 3342663) (lf 114362363281476) (lf 95118293049483)) (node (lf 59926403915789) (lf 963880277192015939) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 98967589650476) (lf 119310502125705) (lf 119310502125705)) (node (lf 9003074085041038983332) (lf 138001997414456) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 936845489248239752) (lf 3277175) (lf 8560081975002093977638) (lf 936845489248239752)) (node (lf 12953460881) (lf 8264852992934283558928) (lf 12953460881) (lf 12953460881)) (node (lf 64327403610195) (lf 8265096207105371308084) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248936173) (lf 6051198663690790535176) (lf 17248936173) (lf 17248936173))) (node (node (lf 10671546503) (lf 900827138058944536) (lf 1153040265150922822) (lf 10671546503)) (node (lf 1548459) (lf 8264916047727113371672) (lf 1548459) (lf 1548459)) (node (lf 15101272279) (lf 698139315498287116) (lf 15101272279) (lf 15101272279)) (node (lf 17114783959) (lf 9003056017858387312648) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 8560172038198548529174) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 11677491246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571875973) (lf 6641602572536254922782) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564942032) (lf 16846340214) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 25840603750407) (lf 3211609) (lf 127557845188696) (lf 25840603750407)) (node (lf 8707709976289488437388) (lf 15033983072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262142083443769480) (lf 116559775957036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 1130517868833275972) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465157) (lf 3473791) (lf 891809487940681776) (lf 29139004465157)) (node (lf 64324987412517) (lf 9371729694952907980816) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 116561655005256) (lf 134704470204565) (lf 134704470204565)) (node (lf 15638077617) (lf 134149546344456) (lf 15638077617) (lf 15638077617))) (node (node (lf 10330428896601853558792) (lf 878288799225069596) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575917) (lf 7822284261949826400280) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 1062934733606715404) (lf 778323) (lf 778323)) (node (lf 140753864818904) (lf 135249326424076) (lf 140753864818904) (lf 140753864818904))))) (node (node (node (node (lf 1138821) (lf 17249067201) (lf 6493992582353198022670) (lf 1138821)) (node (lf 1286173) (lf 1144003926019784732) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 86871887822876) (lf 4228243487) (lf 4228243487)) (node (lf 6510321693) (lf 891797948303196180) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370117) (lf 3457327) (lf 118758396592166) (lf 110511187370117)) (node (lf 3825508361) (lf 963869282075697204) (lf 3825508361) (lf 3825508361)) (node (lf 1646665) (lf 9371756724247253647390) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 1130511269750145062) (lf 1990887) (lf 1990887))) (node (node (lf 1187857) (lf 3342691) (lf 7231871364596804927524) (lf 1187857)) (node (lf 105015105872015) (lf 5756068777307456864272) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978771065159822) (lf 109962840309806) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7315742765) (lf 1130522267685158992) (lf 7315742765) (lf 7315742765))) (node (node (lf 6641530511650192507012) (lf 900809545336029200) (lf 8707908134668730171440) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 139647641436176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1130484879457419272) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 9002803816279254106120) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 107762072190996) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 963859941058854942) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 7822203199355556839452) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843423) (lf 11007123492) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3522881) (lf 135251742343216) (lf 11476787339)) (node (lf 11611234443) (lf 954868679756505152) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 9371900839435329765406) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1130512369932877872) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697059469) (lf 3285391) (lf 8781532974780047196196) (lf 114908697059469)) (node (lf 3288702993) (lf 7379400270195359711248) (lf 3288702993) (lf 3288702993)) (node (lf 15101206673) (lf 8265006135112823734324) (lf 15101206673) (lf 15101206673)) (node (lf 16040911023) (lf 76974940848136) (lf 16040911023) (lf 16040911023))) (node (node (lf 87421443301523) (lf 734173610880778264) (lf 1153030369411907652) (lf 87421443301523)) (node (lf 3825639449) (lf 6641539518842936737816) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 936833943771676680) (lf 53332287348761) (lf 53332287348761)) (node (lf 1684411689229664342) (lf 8707754990291166740488) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 1105927) (lf 3440913) (lf 114359276273686) (lf 1105927)) (node (lf 3557138469) (lf 954857689941966892) (lf 3557138469) (lf 3557138469)) (node (lf 1614019) (lf 7822320292945868685340) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 14496235547) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293049477) (lf 3293515) (lf 135253084520516) (lf 95118293049477)) (node (lf 130303739125925) (lf 1144024264971190339) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 9371756731943835041836) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 127553751547960) (lf 7047274567) (lf 7047274567))) (node (node (lf 3422740499) (lf 3187075) (lf 1098969576328593446) (lf 3422740499)) (node (lf 7717953587) (lf 7084324422609508073488) (lf 7717953587) (lf 7717953587)) (node (lf 64327403610133) (lf 109964048269376) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040927409) (lf 7231799291609604079624) (lf 16040927409) (lf 16040927409))) (node (node (lf 7895918115861830975622) (lf 13087473688) (lf 8560262142076933308496) (lf 7895918115861830975622)) (node (lf 1564843) (lf 95667712540696) (lf 1564843) (lf 1564843)) (node (lf 14564384921) (lf 1130493675819008012) (lf 14564384921) (lf 14564384921)) (node (lf 17249001705) (lf 78074720927756) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 96768029491236) (lf 11208351879)) (node (lf 11745419399) (lf 1008901984982138926) (lf 11745419399) (lf 11745419399)) (node (lf 8412670170696942895236) (lf 7822194193255813709854) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942181) (lf 1130494776941264932) (lf 942181) (lf 942181))) (node (node (lf 87420906365067) (lf 3440987) (lf 135254426697816) (lf 87420906365067)) (node (lf 61026184060971) (lf 17047249022) (lf 61026184060971) (lf 61026184060971)) (node (lf 1925323) (lf 7896161321232462676012) (lf 1925323) (lf 1925323)) (node (lf 9076870068535266164902) (lf 1130531062973005892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657363) (lf 878285499884830736) (lf 1062946276330897456) (lf 86321931657363)) (node (lf 64325255864341) (lf 7822230214356251344912) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 7896161336625625464904) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1071986469257216176) (lf 738665109437841416) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 84122774184073) (lf 810733698323603484) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 109961363914776) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 140747891376140) (lf 1810635) (lf 1810635)) (node (lf 7852630077) (lf 7674638245168773726220) (lf 7852630077) (lf 7852630077)))))) (node (node (node (node (node (lf 286725) (lf 2089087) (lf 1153040261258608652) (lf 286725)) (node (lf 972861642219094152) (lf 10469269532) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 139648178307096) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 1130522263255973902) (lf 2056415) (lf 2056415))) (node (node (lf 1122313) (lf 3522847) (lf 118758262374436) (lf 1122313)) (node (lf 2617548809) (lf 878307492533633076) (lf 2617548809) (lf 2617548809)) (node (lf 12027664485213765386246) (lf 7379481342685233922078) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 843843) (lf 882795697320525860) (lf 843843) (lf 843843))) (node (node (lf 96217938927759) (lf 3408225) (lf 17181769832) (lf 96217938927759)) (node (lf 61026049810447) (lf 1008922877850550356) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040730823) (lf 9371954890327439704108) (lf 16040730823) (lf 16040730823)) (node (lf 1908965) (lf 140754334285892) (lf 1908965) (lf 1908965))) (node (node (lf 117110136283283) (lf 878288798419763216) (lf 8560172052492199690288) (lf 117110136283283)) (node (lf 93091568025196665124454420) (lf 7822284257551779889168) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587159) (lf 123159664394326) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852679219) (lf 7969741112153366380552) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1204359) (lf 17248821441) (lf 7674593210272011567118) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 878300893987373086) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 6641602571436743295004) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 1130533258775068692) (lf 15101304989) (lf 15101304989))) (node (node (lf 900803497552822404) (lf 3359035) (lf 135251071254566) (lf 900803497552822404)) (node (lf 7046832137) (lf 1144013272338382900) (lf 7046832137) (lf 7046832137)) (node (lf 48933703852103) (lf 8265006123018195828766) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925283) (lf 1044926383417786406) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898505) (lf 3309929) (lf 792723698129174564) (lf 44531361898505)) (node (lf 8781505959783715651726) (lf 7084234350616960499728) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 184724396580936) (lf 117659421818926) (lf 184724396580936) (lf 184724396580936)) (node (lf 130307833233580) (lf 1130533263338471512) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822230220957885309060) (lf 13087408144) (lf 936856480001851448) (lf 7822230220957885309060)) (node (lf 12819161239) (lf 6346382606463792283672) (lf 12819161239) (lf 12819161239)) (node (lf 135804116066455) (lf 1130493675550572552) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706483601589) (lf 1044909887320424456) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630814725) (lf 3358983) (lf 134150351650836) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 1144001175226966046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304816) (lf 7379508363183486566428) (lf 106115624304816) (lf 106115624304816)) (node (lf 14967038111) (lf 16845766704) (lf 14967038111) (lf 14967038111))) (node (node (lf 24740957888523) (lf 3260741) (lf 14496235576) (lf 24740957888523)) (node (lf 1417261) (lf 1144019866924638272) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 95669054717996) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 1062946279485440048) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697043081) (lf 3195253) (lf 8560262117887677497380) (lf 114908697043081)) (node (lf 11879702701) (lf 6420178585559972954128) (lf 11879702701) (lf 11879702701)) (node (lf 16309199059) (lf 8265042163909842763828) (lf 16309199059) (lf 16309199059)) (node (lf 140203773485231) (lf 1152998479547695112) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118208171548823) (lf 864774695634100248) (lf 8560262135479863541828) (lf 118208171548823)) (node (lf 499739) (lf 7895918115857467949080) (lf 499739) (lf 499739)) (node (lf 53332287234073) (lf 1130533257969762312) (lf 53332287234073) (lf 53332287234073)) (node (lf 17114783975) (lf 8781587002582412951560) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1543626759) (lf 3211543) (lf 7231862349700968775702) (lf 1543626759)) (node (lf 125906229502117) (lf 864786790262095907) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565910847266882) (lf 139648446742556) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 123709890961617) (lf 16846225512) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 774704907278172292) (lf 3375445) (lf 135253218738246) (lf 774704907278172292)) (node (lf 130304812884133) (lf 14228676692) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311039013001) (lf 8265006130714777223212) (lf 119311039013001) (lf 119311039013001)) (node (lf 6912794663) (lf 138005219033144) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 3441021) (lf 7969930279830390702118) (lf 1220629)) (node (lf 1466515) (lf 9371720687753653223440) (lf 1466515) (lf 1466515)) (node (lf 119311307530437) (lf 139650862661696) (lf 119311307530437) (lf 119311307530437)) (node (lf 15906709713) (lf 96766150443016) (lf 15906709713) (lf 15906709713))) (node (node (lf 31337759301641) (lf 1008913529116033048) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056371) (lf 7084360455804573614104) (lf 2056371) (lf 2056371)) (node (lf 14564368537) (lf 85221546852364) (lf 14564368537) (lf 14564368537)) (node (lf 16443580633) (lf 90169349013516) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 155659) (lf 9445881521099734106334) (lf 114358739402766) (lf 155659)) (node (lf 118757524668552) (lf 954848888546943004) (lf 118757524668552) (lf 118757524668552)) (node (lf 12685058205) (lf 9371909843336049639448) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 738675560972320788) (lf 1728667) (lf 1728667))) (node (node (lf 4899151881) (lf 3326247) (lf 134151425392676) (lf 4899151881)) (node (lf 7046832167) (lf 12080021539) (lf 7046832167) (lf 7046832167)) (node (lf 15503794375) (lf 8264925058224903012382) (lf 15503794375) (lf 15503794375)) (node (lf 548899) (lf 1062939682415673380) (lf 548899) (lf 548899))) (node (node (lf 10671480971) (lf 3514795) (lf 135255903092846) (lf 10671480971)) (node (lf 97318524510375) (lf 1008923970718318659) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040681671) (lf 8264952088618760306734) (lf 16040681671) (lf 16040681671)) (node (lf 7315742795) (lf 1130522267014070342) (lf 7315742795) (lf 7315742795))) (node (node (lf 99516071190661) (lf 783715955024183312) (lf 1153030368069730352) (lf 99516071190661)) (node (lf 134702859460773) (lf 109960827043856) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003799) (lf 9371909876321398472788) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662547) (lf 7231916385199915925512) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1335435) (lf 3195139) (lf 1153018271159943182) (lf 1335435)) (node (lf 990895282651873428) (lf 900806791725080606) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2089151) (lf 7822194192156302082076) (lf 2089151) (lf 2089151)) (node (lf 6510338135) (lf 16845553686) (lf 6510338135) (lf 6510338135))) (node (node (lf 1006739467) (lf 3522875) (lf 108863462883376) (lf 1006739467)) (node (lf 1400875) (lf 900825489529700416) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 7896107270340352737310) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876069) (lf 1130534359494672422) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398541) (lf 3260781) (lf 1153018272636338212) (lf 44533509398541)) (node (lf 3288719405) (lf 7895891089861657165840) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 8265096203806836424750) (lf 14027399313) (lf 14027399313)) (node (lf 1648386740300103782) (lf 1130533264412213352) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 47830433718279) (lf 963859940119330832) (lf 972891874627551288) (lf 47830433718279)) (node (lf 135252682358950) (lf 7379400274593406222360) (lf 135252682358950) (lf 135252682358950)) (node (lf 9076770979996205891734) (lf 1130500272620437512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1103514964915290292) (lf 7969876220142187741192) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 747678905762365460) (lf 13221568645)) (node (lf 352291) (lf 864785697394393132) (lf 352291) (lf 352291)) (node (lf 140750441922736) (lf 7379562406379015110684) (lf 140750441922736) (lf 140750441922736)) (node (lf 1843297) (lf 13154607172) (lf 1843297) (lf 1843297))) (node (node (lf 9887652990688889487364) (lf 3227975) (lf 16509747256) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 954873083104755784) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 9371729710346070769708) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 140754334122032) (lf 16443547845) (lf 16443547845))) (node (node (lf 7674638247921714299016) (lf 3211639) (lf 792724797640802342) (lf 7674638247921714299016)) (node (lf 106114751766673) (lf 86871082516496) (lf 106114751766673) (lf 106114751766673)) (node (lf 16309182611) (lf 123157382692916) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 8559928836122088685576) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671546515) (lf 900803493189935128) (lf 8707800060372300988486) (lf 10671546515)) (node (lf 11584834534455200006170) (lf 7084324427007554584600) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441764553) (lf 140747891343368) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023655) (lf 1153040260990173192) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 936831191234314262) (lf 4765048839)) (node (lf 1026919682631049378) (lf 900827139535339566) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940565910645915652) (lf 9371909845535072895004) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9445746397716005191888) (lf 16846274670) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 17043571204103) (lf 3359063) (lf 134154378182736) (lf 17043571204103)) (node (lf 8707655931444491223180) (lf 15033172003) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7969930299079227113608) (lf 7896107278036934131756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 1130512371275055172) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004497941) (lf 3383707) (lf 1153040263003439142) (lf 29139004497941)) (node (lf 31339638579237) (lf 95667175669776) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307415701) (lf 8265105220901695832128) (lf 119311307415701) (lf 119311307415701)) (node (lf 15906513073) (lf 114358336749576) (lf 15906513073) (lf 15906513073))) (node (node (lf 48929945329673) (lf 1144021517937393688) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150015983770) (lf 9371756720948718764056) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8265118743802991411352) (lf 936833944040112140) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 140753999134936) (lf 114358605185036) (lf 140753999134936) (lf 140753999134936))))) (node (node (node (node (lf 548883) (lf 9408965512754617893054) (lf 135249460641806) (lf 548883)) (node (lf 1302683) (lf 963877533110681628) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 6641539521041959993372) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 1130500273425743892) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370119) (lf 3457325) (lf 11140530214) (lf 110511187370119)) (node (lf 3825606693) (lf 954862082686738484) (lf 3825606693) (lf 3825606693)) (node (lf 14430036103) (lf 98966650126366) (lf 14430036103) (lf 14430036103)) (node (lf 1876163) (lf 91269867438118) (lf 1876163) (lf 1876163))) (node (node (lf 11745222791) (lf 3228003) (lf 17181884534) (lf 11745222791)) (node (lf 105015240155279) (lf 1144031966183538774) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978771065159878) (lf 7896071250339426730030) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040943787) (lf 1130534361642156102) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670533) (lf 878300893047848976) (lf 8560262124484747264048) (lf 117108525670533)) (node (lf 1098981675319574692) (lf 116557896908816) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038939215151126) (lf 1130480481410842632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679253) (lf 8560081958509419560968) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 91269397528596) (lf 7158066364012550996100)) (node (lf 10551816850382935736334) (lf 10603749406) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 7084333436405832597532) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 1130531059885998102) (lf 6376054815) (lf 6376054815))) (node (node (lf 9597722763) (lf 3440961) (lf 129754184122416) (lf 9597722763)) (node (lf 7181033515) (lf 12885450816) (lf 7181033515) (lf 7181033515)) (node (lf 44535120437257) (lf 123155906297886) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 96767425577008) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389090457605750792) (lf 3211631) (lf 7305793448880598712356) (lf 10035389090457605750792)) (node (lf 3288719377) (lf 6420169578360718196752) (lf 3288719377) (lf 3288719377)) (node (lf 15101206729) (lf 9371954891426951331886) (lf 15101206729) (lf 15101206729)) (node (lf 16040943791) (lf 1130534364192292972) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256777031044749778962) (lf 1144021517400522768) (lf 7674737355146901635140) (lf 10256777031044749778962)) (node (lf 1107989973884518550) (lf 9371648634557661675544) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332287348821) (lf 1130511267736879112) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798732086116386390102) (lf 7674737322161552801800) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 10066788374) (lf 11074183301)) (node (lf 1400995) (lf 11543273516) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 8265006121918684200988) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 16845946950) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 86321394720901) (lf 3162443) (lf 118760409858116) (lf 86321394720901)) (node (lf 90671650296583557193433100) (lf 963880284506996808) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 7822230229749414133804) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 114359611818040) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3309943) (lf 9002803832771928522790) (lf 1204243)) (node (lf 864788446912544912) (lf 9371657637358869921808) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 64327135158293) (lf 8265105214304626065460) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040960177) (lf 8559955857719852957704) (lf 16040960177) (lf 16040960177))) (node (node (lf 118208171532423) (lf 10200834072) (lf 1153051260267364422) (lf 118208171532423)) (node (lf 1548443) (lf 9371720692151699734552) (lf 1548443) (lf 1548443)) (node (lf 123709622509721) (lf 1130484879725854732) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249001717) (lf 9076842994153359736840) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 7969930271034297679894) (lf 11208302727)) (node (lf 1368103) (lf 13087653934) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404162) (lf 7084324430306089467934) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1153045214564909264) (lf 2097307) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9961448974183116652550) (lf 3277145) (lf 129756868477016) (lf 9961448974183116652550)) (node (lf 1433647) (lf 17046683683) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443753096) (lf 117659287601196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781959) (lf 972885282054144068) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190509573) (lf 3506559) (lf 936845484885475376) (lf 46731190509573)) (node (lf 64324987412501) (lf 7084360451406527102992) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 117661166649416) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248690353) (lf 135249057988616) (lf 17248690353) (lf 17248690353))) (node (node (lf 10330573011789929414664) (lf 774708756574732316) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575901) (lf 7896071238244798824472) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955020955674) (lf 1130533258238197772) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2089211) (lf 17181016076) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204357) (lf 17249067233) (lf 738668407972724750) (lf 1204357)) (node (lf 10478020865789331144716) (lf 1144021518205829148) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341871) (lf 7822131141761518780444) (lf 8523341871) (lf 8523341871)) (node (lf 761941) (lf 936833944576983060) (lf 761941) (lf 761941))) (node (node (lf 110511187435657) (lf 3162419) (lf 127554489745446) (lf 110511187435657)) (node (lf 7046897701) (lf 963877534721294388) (lf 7046897701) (lf 7046897701)) (node (lf 44535120453701) (lf 7379562407478526738462) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 1130512369261789222) (lf 1892547) (lf 1892547))) (node (node (lf 9346855575561) (lf 3178857) (lf 8560036937906308562980) (lf 9346855575561)) (node (lf 131403384938639) (lf 5829855753602429288464) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065127054) (lf 7822320302841473335342) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7315693613) (lf 1044949473161969744) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822122132367603810436) (lf 900827137522073616) (lf 8781695110963702595632) (lf 7822122132367603810436)) (node (lf 1098981675319459988) (lf 8265096187314162008080) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804250415303) (lf 1130485978969063432) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 1153018270757289992) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 108861583835156) (lf 1409392645)) (node (lf 855771350710796430) (lf 963857187447791646) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702584) (lf 7895990175650529263644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114603743) (lf 16845668388) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624270987) (lf 3547567) (lf 17181311024) (lf 13624270987)) (node (lf 15772000427) (lf 954870336271843392) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 8265105202209998159902) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 1130517867491098672) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316511015049) (lf 3309935) (lf 1153029267752779812) (lf 97316511015049)) (node (lf 35737416605713) (lf 85771570872336) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 9371810779537410097204) (lf 1728595) (lf 1728595)) (node (lf 2089199) (lf 6493884492663606050824) (lf 2089199) (lf 2089199))) (node (node (lf 10268893331) (lf 711652308504789016) (lf 7969930296323065118788) (lf 10268893331)) (node (lf 4362543129) (lf 7084261376612771282968) (lf 4362543129) (lf 4362543129)) (node (lf 48934106505241) (lf 1130517864806744072) (lf 48934106505241) (lf 48934106505241)) (node (lf 1684415537855905878) (lf 1153030365385375752) (lf 1684415537855905878) (lf 1684415537855905878)))) (node (node (node (lf 1006706695) (lf 3457297) (lf 118757322850326) (lf 1006706695)) (node (lf 29140078338053) (lf 1008900885470511148) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630403) (lf 9371846795140289593372) (lf 1630403) (lf 1630403)) (node (lf 1585320401323098192) (lf 14496784472) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 6346382602072256233604) (lf 3178833) (lf 17181474884) (lf 6346382602072256233604)) (node (lf 103915728511141) (lf 1144024269602144328) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668906181) (lf 7379562415175108132908) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 138004279394360) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3219847) (lf 140748628885542) (lf 10134659219)) (node (lf 11289920812058490978322) (lf 7379472327789397770256) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 64327135043605) (lf 7822320312737077985344) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248936145) (lf 7674521149379438624776) (lf 17248936145) (lf 17248936145))) (node (node (lf 1253401) (lf 954852741401444376) (lf 9076770976141740277840) (lf 1253401)) (node (lf 1564827) (lf 7822203197156533583896) (lf 1564827) (lf 1564827)) (node (lf 15101272277) (lf 747682759690207244) (lf 15101272277) (lf 15101272277)) (node (lf 17249001689) (lf 6493893502061884063756) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 11006312484) (lf 13355835527)) (node (lf 15503581351) (lf 1144009973803499566) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276495052932) (lf 7895981169550786134046) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 827459) (lf 792723704772952100) (lf 827459) (lf 827459))) (node (node (lf 96216999387275) (lf 3490139) (lf 17181638744) (lf 96216999387275)) (node (lf 26941189316623) (lf 963886874261880899) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 8265096202707324796972) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 1130533261996294212) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 734172510832263184) (lf 1071953475719856176) (lf 99516071190675)) (node (lf 64324987297813) (lf 8264952072126085890064) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 9371900862525073948744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153052362329948336) (lf 8560027915313891016712) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 119307280507029) (lf 810737553593761820) (lf 119307280507029) (lf 119307280507029)) (node (lf 499765) (lf 7822320290746845429784) (lf 499765) (lf 499765)) (node (lf 2056413) (lf 1130485979371716622) (lf 2056413) (lf 2056413)) (node (lf 208914994790460) (lf 7969786150348663422988) (lf 208914994790460) (lf 208914994790460)))))))
set_option maxRecDepth 524288 in
private def p37654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x230e461895f00de4c82999c0450ab6056423681b9118221964ae8864a663182c2d4532f88ba015423d53038e1a1c82269c6ed08be134c981532d862649ba995c6e30e614ca63718488a64f1f0435643a980ca4c6a1d1c3a307520fba992c8b112b14c8e4af89150d2125363de894512ba2532990c8cd256d4c7622e931ca63f21cc43f47bf85860fba3ddc22903491a163df86850f7516c601e85b0a63b016426f847ca637115c372858909154c6618a926ea62f10d43268596a62b234c3808903124d4c4e94f891e8b63115435e855908d916be2d786030b614c462e9930f8a8a16b2986c78d0d9e1ab2953c55b08d915b6367856d254d244e22e8912a6171b942c8848aa6130804983c075014d0ed637b807909350ece1d983db0769215e4a98856a60b1aa434e93038b42126a980c01b03b921a649e8868873f14cc94b439b873e0f4c1cd52ff842618c4210880923ee08ea97ec643091a16a297dc1c70c8e16b297cc18d0c5215ea97bc53125eb18f433a52f38c921cfc40752478866491a978c0490142009407152efa5de40ec0f790c6a5df07b40f990428ae31f2c2b852eda5da4bbc844829d21914bbe15082a920fd4bb67b98f69053e3d8a36dc6db0d661e14380891f12ba25343dc52eba22a424c1bf904aa5d33d4c7ba837f1ec54b9e129805304d94b9620c863325094b8e9719043218e078c82f52e3a5c640ec0f59032a5c707c40f29056a5c3057c0ce52df8bd24b3a96ec5370bd2208c33b48979286225a96dc51f0a2e02fc08d52d985620c3213ac6d304e915ae2b58614a5af02dc06f52d5821e00da23fc45d0da609d40cc847ea5a710ac1d652d182be0772967c8270ced4b3630385188487085c9478242a59702dc08d52c98c861852963c0b701c54b162fc85fd0a2d19e622e862508fd090e32582428cef19e42fc8676915f0f3c45f88aea5870bb417a82bd01c1091621882448463085411852c18c8219c295fc0b701c1151e2a38792928f23344af8946a57b095c15e8036a57704140a952b980521ab295bc6e70913115c24452b588ae01bc245494b927a252a941c20125054ace02c819ea563095437a86ac8b37058c2cd8550a55f1bd403b8280a55b4a7c46f48cb919625744244e2b9dca0de471552ab8ac24aa64b388eb92b623aa953c45d09c2013c23e52a58d5a1fe43c88614a473092c91c826292c7105c21e483f92c620fc4838658a5470fdc21f52a187f21ffa235c45508d5121622b8484a53f2574465529da53a4a7c84f828321114a7e14d828f20f54a7683e90b50512425294dc07501454a563fc9294a533115435a84b508d54a5e31e8670a52b1e3c30a5293857602f408d5291a52204bc090900ea5233f740948feea51f057c0cf40e98c9a10d440a40e581ca00740745205885a4812942d2850cb14a363fb86450faa204a945c41711ed4a261fc861b0c5e4a1e32d928588822206486890f1175165e10b824288a3165c4208880889f084432c855d0445069e1a5877a8343068400f81a6815711441e8844e815302ac00d80a8a50701d4054483180b211e2417c019106220ba940c0bb01c549fe3fb87c11026180c3c9527d8cb649ee405927992da2412913c343244d21be4ad886ea4ef10cc40b52758d8a11da939c255050149c612a86fb050115c621788108ad315a42b88614a4df09543778280a4db0da41f7526b8f5a1fc2934c361075d499e02c81a291ef0fe42204837906e23dc2e448178fee205a932c45d08fd498e22e825300b600da930c6cb08ed497e365847e926b257449a45058a0214142d28614a4bb1b4c02d847a9193240c464488b8ab62ffa41ec83d1115030610d80c0a4b70c4418783eea4b324f447b52518a12141c1934845910e196c422891090fb494443e52578e520c9a8f5c62723d5495608c8326a4a71044117525192de2412927c197030a00da926c181032200da925c2bb064d08be314822ea49342c48068509215d0916325821702320912923c7f70c921d4440a524588161132921c8c510a3254c428524182f6231c431c93d10c524b64a9892ca47f257c461523d925a254c46248ef92de23ba91dc873120d22564b2889491e747f44834841908223ca91cc8c91206222291bc409244548d62e488f59186257c47a48118fee2042919c8c312be24828f7c69123de24a2918c8a512b6259a917c2bb064548b64218968a457030c38d9222a45325b44b052278812111a195c3b707c60caa912c25704b20fba911c2bb05e14886908843ea43f22d4439c96510e54876908843ca43711842318614a43315042cb521786c2485615d840d07dd484e1088623044548468fe88b4a41f103c906c18b0889482e118822d081e068a904c6231001481e0c9820ea40b085c0e2824292271b3c23e48bd908a22f2416c82d12261a4244ec943113922664b78898a407057c01b5201842e09128ffc5450af547f64b28962a3f722cc8fcc96f10f947de4bb8885921e22124b6c96f12d947d606182f0a3e7101c22351f1881a0bb28f7c95d122547b64b6896f116547ae2088230a3d3105c1fb82110662110406488bb044a210e4218878826b08440648225026a216e439896510b508be10a818d045d111610a822e888711141e08442a3cf084430e83f70445197e1098633083208ea32ec65f0be219728f2c4fd0a2d) (ReplayFast.packedGroup 6 0x4e0c28d93a527350c5618a92aea28f01e489dc91d272d25be4b78079123644ec89c84b5228d408e811938b26664e9c101856d210a44dc28d875d02a24e8a9d3d38b20464e76842913726664e0c28d875d02a24e6a9c5d02327164e74101856d0a36421489b93a3274b024c0a89297272d4e8e1cd8b7920fe40d41be908ea7431904120539da10a44dc9c59023272e01dc9ce939fa54e05429ced38327372e4c9ccd083210e162c82a5397a0f641fc1499088922715d4489538b80f2126c349804f08f54cce03c891aa047013c1da86c508fa179c811807926664212811d023009e05440525023876a246c745c75d0a350ed684283b500f24cd21dad085076a4cd2744ce891d1618521dac04f2706126c1da8693204611f2195c42b0655450e1f183b6a047179c10485750fe119ee33d846aa043408c24f9020a26f40240918fe6911b223413d4ffba716450c25a91369ff33fec25a8ff8a27712fc259913aa72b1bcc24d5025a04a12a48115393a04a12d4810511da23e12d488e5383a70641fa9c8d089097e421a3c6c7f50f1a1fca9c5c4a9093e44ea9c1c0752706246c28d875921254e0e844938b0a364e0c94b938f854a41f21c8c3910aed4e36365847aa71724748449383852641ea9c0c15f12b54de6301860b0a314dce21583aea6cf1464230934f89fe00da99ad0890952420a999d087094e420a986c0d1006d4c2e41480aaa2831904900512d8c4e08b249ec93d228212a48a35119a23244b4145911ea2330a4c1529118a54f146c94bc31524171bd4939496f92de450424f913892df12cc253913692cb2094055495f8c9610d4900495d90c600624adc1dd12ab10b44a9c64b2401250e49c8730927b12fc2539142923b1bec24d491b8dda126a48cd2970c7a4dca48bc1e52665113e30e844e921f11749a7447f84a611fa486c215241504d620081349207085c9b3490180fa4e0a47fc049270123f6039937891f71174986426388ae4c2a111c211044508de1098236847b084c11e424b8496098a112c2110449089e1088226843f084410f422184220882233c45508cd11a622a846888df1154237423b842608ea11cc213047109ee126827a917f12e49534887917e221a43dc8bf10f5218645f88609157243c45548b1921e243215cc8b1057120ee458883a90b322c442c489f9206227a41cc9031071234e48188d290d7240c43548539206214a448c9431121217e4a1885e914b256c45248a992ca22a2449c9651125235e4b788d680e325bc0384543927a150a41ac93d106923e649e895489f7254c27d48e392a6238a451c95f11450d7e4af835e909f257c42748a192ba2282423c95d108d20ae4ae882a8d23247434848e592361a4246ec9190d21236e48b86908bef24042fb48d991fa17da46bc8f90bed22ae47f85f6915323ec2fb454391ca150a27dc8db09f5228e46c84fa9143235c27d489f91ba13ea1e7c8ab079d224e45483ce86bf22841af4847913e0d7a41ac8a306bd0ae644982b880e3211c0384019906a0062419c833003120ae4158018907320e400c483b90760062994c21526694c160359328a5e7020c98243b588be0ed21d4c4af075109d61298274a55f095495745478ff2151a2cdc4630b354ade3fb92f280df01bc95b483188ba20c2913c425244d498622e9260a4bf117492f527588ba49d28f5c21523d5059610c81648f271fe43c942c584ae0b12407c7f7101d204e3fb8812902b1fdc40a422b842a08aa116c215045908ce10a823284e7094c139426f84a609ba138c25304e111e622e84788e331fec38c449b88be126a2a8c4630aa109b6129826c8483085c1204247842e091a11fc217047d4826202920888f7117423d447788ba11da9abc64926ad169e37b85a6a65b01f49965389885e4a32074c7f701d1497622e925ca70f0f8c1ee83ae850300dc34f8280a70b06f401b5383827e02929c0c14501414dfe07e803685eb01dc12a831305010bbe17783d505e94df62fe851ca6f71d0c3be5379827e0282953c045254d4dde02784eca6eb17e49b9c5fd0a314dc6365932ea42f10ac90b48ad809e029a43cc879079e243c456488f9162223a9b7c20300964da29b6c11b06ae4b2c05e876d05e54dae02784e1261149de3229276a64b1ef4436d32510d94da603b80a6a6cf10b411f5365905e23329b1c60b0b654d8632185aca6bf241c474c96511d14a9e22a86b5254d15ce90f843a8917115c245456b8ae615aa236c45508d94d7636e8488a6b7044401b448b8b16122a9acc0bb0c294d5e3a89276a6ab05640f281b889a7020c26953538a2618522d3c45f0106169c24d53518e1a24563988691126e257c48a400f801e03da9a7c05908f524ee4aa893d12754c6620d927d8c6249f200ac6e10e1a1ef44a7895912be22c448a886d0d2200540dc492b92be24aa28fd3190a37146c302851e90ab257442a493992a624e29a6c2d30d724c0a99dc20326754c76362931ca697042c054531d8ade4c72453c96f114e0f3a9a4c55b008a05ea426c84d01214d1e458886c8cf719ec244484d909a22c446a848788ae121a9a2c18b01cd4d0e101804b01454d062ee8208a67f1f441d9458183fa029a2bec57d0bf6160299ec7c50d594cee02580a6a6731f442d7447d88ba11f299bc0f710ae233a99ac62904594c8630586050b51)) (q (ReplayFast.packedGroup 6 0x4f5e0268270a7ab4ccc26b81cd014d4cce26b9332921f1b14487520380f6480a4b7c55f12dd0c7e03e831e8f7701443dd81a5244a4c329e9c05304e14f46368826ea77b1b4c9de53cf8c8e48029e6c053029d1eee02887baa797485c93953c980ae0e34136841125c14f1e02b86d1072609ca9e2c8f10b254f0e02a8478a7831b4c02d92648e2f1c5c16253bf8c2a05842a853bd80b611f29ddd23308d5167628085998b3a166430a53b98ade20c29dbc05b271d244e02c891289971b1426553538a224d4a9dac96b10094ece360846a90930d841d8406f80de21229d8c081271d132e265847aa537080494d53af89d6013498453ad840202829d5c6d104e54ea61b0842b07614e962fc85aca7471a4c138539f881a488a9cec1c102c94e660268077271d4e5e3638270a593151496453958ab611b29c9c1fd01414e3e37786c7270749cc139921704e14e06369827296430cc4590537f87ba0bc29b2c6d304e14cf61708270a54f122c2c58837906e2342933c159015e00fc22b93650915490e026826ca28f013c052513780ee0282894c6430b51447603c84d70149420e3258596a0ab013c27180a4a047057c9bf92d0863f0c7c9055021885a0ec2745c15903c606d2245c06d091500160029008924b010433d43cf912e0f3a48cc659119f22a4483467b8a52238446f923f253e19ea42bc15f24cd1e261b083948d131be4939465385861ab22e5c6030c1614722bac58d0f790ed646f8528874724e407c42ff8c12184c28c40f986061cc2002c0f9000a01ac17f849d210e13ac270908921021b7435a931509110b962ba926481f303e40028481223a421403b92a7204503e617f911d000a120484280770b6a0b9423284ed0dde49cc0358255093a41fc07c83b521220eac2e59055013e07ac1d143b5a0fe16d481081df03d60ed49c0905481f338ec03b86ef24e60bdc24e909301f21f7484840f98ca2194c03586e52636162446788d110ae24e447c80f901ee1ef434280b50d121e2421088a912e24cac40543a38a3624643a489e70745172e28d89190e9226cc1d1c70926790b9617282ff2102138c84442e5800a0bfc24e82e4861f120428d42e585ca1b740358489253e247c7fd908b20fa1db48494005800a490c8414005800a0b96152907e800b001488e807705ca4a9c89442e585fe13548434005a23a01dc17f849d210a3a2c08e9023226e38f471f9083252e23fc26b84cd0df642340ef9089210249cc36c86b505ee0c3c3808921123e249491f893524b222fc39890350e1a07f4845905505ca019c00285cb0b1a039484882290745001635a8921123e48fc432929908ce00142db81b89d1741f417f91472706447403b88ff210a0bfc24e9083099a3a2c8405147a23a01dc94b91470a36490e92182fea707420c921c4d72111451e17f911d00ee4a5c8a38067093a420c266908d2102415436c86b503fa40d445f914ba4661c028a3d08505fe447403b9297013a027c03b8255093a420c22f84cd0df6423484092730db21ad417b87011242247c91f88550a3e22fc07b8fe7206a02b401b817d01c1447683d911d274944f635c80af00820b4c067924308d5235646a9298a23b4e5c3b99092a04b10bc1f75021a63616249ce501f90e6479a80ec3d50461406e35987009ff71ac43804e8b9fce23d628f88d5918a238c29448ad91ae21c2037d29f00dd223647a8466876b40d483f81f1210d0bfe17f8077076a02a40538049123a4e7a28fc04125310bfe804907b115a147c446806f11aa223c373806b05fd25be35e846c85ff09ec17f907c915b4e5c9999082911b4e5c9998e8a8a3f0ed4842851f111a406c03b891d115a4082446c51f210a0ed44469333203e0a2c745901c911b40944b793928a3f0ed44468077123a3fec03b80a7009202a428f81509ff7223403b891d076a42144568ffaa0cf0f441db4833906603da7fcc04f2275223683f8ff9111a41ec74593a2a04704a483e4ff9a28e22361da9383210a01e448d939509361b5c8118067014e02a40278049023a44747fc80af20ce0c2407b88571119419e8a584b52279408e456906692df013c03c80a6876b4e641019023076a25bc9c1938f21061f9c1cd9055206a423c9d4837d20fd4ea66a285910fc242429c7c049272e24f40a2938ea74f1d0c939539b881611129ccd0092736408c1da93832732024c9d386ef24e61d0c28d53a792de4e0c1da90232732051483d93a5a0fe4e8e145907ca7374e6c811851b0e864aba9c7d07f271e42229cdd39b20114e7646892590b954e6e81183b512de4e0c9cc814525394e6628d890327364e7407893990e8634829ced399195d4e4605d80e0a66b0d8c0b2502380f2247448d896f266a0514811533580f241a602480a4876b42141da9068927b01dc05243b5876a24f44b780490d8a179c23e5147a66a421288cc36702c924f688c896f0092421449e913b8d8a11ea88cc96f0092421403c891b09361a4c23e85e72721408e88c913322360a3c893496fa10a408c4b790692276451c101908126ea4de43f390350afe423c9c5c55f1ae9451e842902320d244ec84291370a364e945c7513b80f2246c89d5069a0d2420c24f9080a0d301e448d9081096a4222419c8571065419e83484b520cd25be8429147204625bc9ce5147a10a44dc8a3902312de) (q (ReplayFast.packedGroup 6 0x2d826f3c2991bcd39b610a8c2d0c02183c0bc816f19ea2f442f285789bcf379c70cc2a3051a3a5a6f3c2a30d761ba46f183d707d20bc49398e830e6e008c1eb83e500ae1b1c9f292b1107b1e941cc46bb907a0a8c6f383e907be1aec41e832707ae0bc409582d302162d826dac931119211aa41ecde3107a36d42328ea11b730a5c6d84db5907a365416983d707d20bc41ef86bb064e39b438682f71b6a4d34494893502162d849958db8907b0fa41ef86bb064e042c6f1804f1cda20f475082971da120f61f483df0d76378c0268df50c02184c025870d05ee00e41eb82f10c12183c41e8ddb269a24a45b08935025e1cc484286e324a23a2241ec2971079335e2af837f19ad20f635c870d042a30b439089311266232441e846f049605e470c4db987d20f7c6ca8db9025e49446de4ea19d42016c0278da49d4336d40268e869bbf234c49f46bb9bbe1aec7508da529d20a9c93986ef1d193a8635d8ddf29d20a6414d92730dde370a74dc63329751aee6f183d707d20bc46ef8e6d1bea1aec6638301066e39ec7638b608d770a0c35d804b0e1a00e410a8cc7185a1c8419b893316c220f404c8ec704962f440b78e129bbf39b410d821924c6378c026803907ae0fa41788e9b1b2a0a346ef92730dde0a9c6f84e9b85a63a6c35c934d198e24c4180833711922d842358ec71b5212dc29a8ea09d8f49cc37785350ef93a6e6da828d1d3649cc37782a71df53aae2cf83b0850309541404e8f88be14826face8f29c237d2747c2cf05a63a3a6f1c3d707d20bc47558ec71bc6538c73f82d529d5538e1eb83e905e253ba755c3d707d20bc475594e329e253caa77c219043653baa79cddf05060a3c6ed93971be153c616994eaa9df09c41298697006d53b620c843ea9d7086410d8a5514b200daa74d4e905060a646d454e99cf60a346d254e7a9ce0a6c1478e7aa9cf3a341418ea69d570f5c1f482f129c6086410d8eab29d200dc12994e6a9d30f5c1f482f129c63aaca6f94e785063a3aa71c2190436095401b869729c637d4a7382711d1d539e1678a58a9c7538c1688a58a9cb0a6c6f854e38d2e538c1698a58a9c709c46ed54e185a2376aa6fc69704e153760d68238906f162441b931aa9b72dc42e08b6ca9b31b2c3648576a9af186c9108802a9ab191c3e881d90b5902fe31480bf016e18541ec8230a9a7187491841d783a2075c01b54d18c62084430e88a8a99f0b0419354cd885a191c0ec8596a99710b40e2823ea993191c0e38240a98f191c0e38596a98b10b40ea823ea9871874a5854c18c3a52c491d8658a97f1874a58923b0cb521864308910a97b182c30285aca97708f4a5cc87d0cb152de2e99496a96b25b48fc842128fe08f439480eb0a414d8e32193630a41173e2a28643091a173c97e85ab29671ec40d492fea96310040648224a95f18c43198ca8a95b47047e184a5239952ae08284970a354aa6393877c900b187c3cf88052552529aa54c497006d529e2a085b90ac952963e592b6a947062c1cd43298c86125c290432586520f7419254a18c8607042ee85aca93f0634994547b881e51eaa4ec10b0e860d34193549b90324e229abc7c926ad526640f94958e825252a4bc18d0af152562198814a927189c907497392e62022a48d1ed1011523e2f59416a91b20a4a275475905251d2a45c899061552262a68164a90f012c05254858bd619caa41c407089552062d3891d075d517ea2f8966a8ff108431c880aa8fb13fc060547b831608aaa3cc6cd04e1506e0b3941aa8d71094a3547918f22154292bc0eb24ad4bd631392f4a8ef20949ef54758a6217ac33b54738c4e4bda9f7c62527dd491e40e9246a8e3102c225546f884a0d2c226546d8e521204290546b869247caa34c63f103619caa33c62728a9519629a8152a8c314d4a3054639032491aa30c74302161472a2fc8eb0ac9510627f9440a8bb09f4969545b8e4a1c8c35654598f2a4822a2bc41b1011258e1dc8962a8ab208c97b54538bd65146411944f8a6219daa26c423088d512e31294498bbe0e7aa23c3ff0f3e2002a13c41101b608ac0be818927da17f40498037257a509c09f80c0a8870364a21544585760d1408587518ea210cc193544381a600daa20c101018150fe1b08398a87b22ac4b4543b8f6206a41d95439a422200aa0bc823282d50de0c9857a870b0ffc1c28800a86b1b3c23d54338c7a50c62988670a8571044a15542f8e860c8aa16c54902c923b643d88eca857189c9f6542781b608aca1382f0a8535094175542785d60624a12c6cd04e5508e20286230e36200aa10c18b0731507e2a285aaa83b1254356541b8f2a0e62a0cc35112c9505e2998676a5eb14cc97a541582ce0e6aa09c1930731504603e8036a81b189ca06540f904a1132a06c82925ed502e3209204a813107c2108c86a7e710c49f9540788422024a02d1f7047948c60b78222870b48c41c2540387c60bb2a00c3dd05d94ffe0cc8444a7fb22ac4bb53fb91d615829fcc63b0baa19ca9fbc62727354fd641393f0a7df18ec9f753f18bbe4fc29f9c10722814fc63128672a7df173433953ed81b608c29f5c42323e54fa602b826ca7cf06a43d883b0a7cb1b1c13753e384de09b4349801b24e54f863138230a7bf108c22553dd90be220a9edc1fd25a148d60f8855b008a48d423653d98d8e) (ReplayFast.packedGroup 6 0x88a993c63f085e204a95cc4310232091a93cc6310cb149c60cc87ad0af548e606d947aa467241432c50698f960ec2791c62f0c3a196278fc7411e3720640744f1183b2240a228c45104753c3611e93dd026d19be298851d0bfa19ba784c40f045d05ee057803f02f53bee31b81ad04753bce084814c9ddb192c76ec10924013b5e32c8ed1a4f22022763c64d086a204a761c7ad286d3ade440865a9d4f071421683ac9d431cfc0744e9786460c9c05b94109d131034a0183968f8f188c112474b8e961f1c4074e8790f625ac4014e838f92203a734ce690a3939fe20282249cd34b2c03f8516902310cc3a088109ccb1e943564e498f8e4c9a71ec4350c9a03a44098739264d388621685969c3b1ad48a585b09c3313446f542e78d9a0b9c13842e580b20b92707c4d71ff126c610c821b136138267048f0d1e1212cc7764e099c123bdc2538ef29c13128424f8f1a9b9f393c72f84a11ca9370e36580550bc649926dcc02b2571222e0f7888a9b5b36b45928171167136b60bc8173163926c61298053006d183e47988028c1339a43048e890c1e26c26d0c49d24b926c64d882a9054e3ada4d8ce1d1d85183e3a989b11b4a00e43078da11c3201f40428e0e9b4b014c70449b18c1e26c46d68da50c1e36e24d8cdc3136239fa6e1c29d05323ada304ce690ed218226d8c05b1c4118263048e689b53252c3d046139b9e01f4309400f801e06e2309c1431c79182630786090c26392474146139b6239946e146098c1e38843b7861300364a5c30446139d0e370c6d482931b61182630486131b9e1472746c05102993a263078da09d0f3a1c7444e839dba0a847414e4985523922744cedd052a3a5a743c2a905223a9a732c29f05523692724cdc3053a3a32720c1cd041138f610d82170626046a704c6cd05d209c2307ce650ed238f472080771c8a00e4704860e9c7b392414582851c7939967248e65053e0a9471ece3d1c463912704c2e91c1139b609f85189c470134710c2e328f1384e3ae85209be30fa41eb821504360384072805305d937be25284889bd7051c8344de781d614626f1c5e309e9373e189807d252e373a6edc6390479373e309860911aa145a6cac7012466147a4aec623080a200a47ad1fb087d2356042927082f725740bd46bb8f9216a217fc6cb009e137423d4039807239141528e488137379c72740399cca384c04d803905fe1aec3a98f1e8d770bfc72282a51dad0bfe6e78e6d04aa3b1c17f88d50d7612a425a8eec8d77086c10c8e6d04aa1aec01b8e4500720c7c6ed812f02a2269a35dce4505fe026c7368dcf04aa3b1c01c87531bb604bc47a86ba91ab391417f8e6d1b9e095410c821b08be00dc026829b1c791aee02688d485ff026c7368dcf04aa3b1c01c8753063e39146ed83e904320f5c10d8efb00820bfc22f8037009a012c1758e8d1c460b3c36086bb1b2a33ac2598f229bb700e404d8ddb0ea637c26edce451cda00e418f8dcf04aa184c10c86090436376c026803708be14626edc29b1bb520be02581a4807338846e78e6d04aa391410c821b00723c7c6f1845f006e013414d90848073373c73682550c260864304821b0072013441740399c8a373c7368e2100720fa41eb83df05d6378c93883271d12042c6fe48d59df60a6c743482f806e180622f851680730b1c7048def04aa3b1c6f58039096a37c41678e8c807309547638deb0432086c417860108be00dc01c8e89025e0b3c46a8e8c9d1353946ed4e218c26373c73683e90c120f7c3779273064e388428b4def9bde0b3c8424deb9d4237aa710c3df07ca4ccc26b934b1bdb0734710480582e62012307ce3d052e3922300c6130c1218043078ded059e3a22763c2190436117402780368d4f1a9c3934ea1859e3a1a736ce451c820a2c7244e09809a53ba417c4811bc511a691f882f02da11a26e7ce091cca026c6e78e4505463922710c7d10761373e3b28dce9c3338647224e1f84a600da70ec2a31db9384e3b3809a9c1f184c304852093630a641518e82935b26c42db89ac9c1339141538da09bf31a8c3934de38c26182428b4dd980b24b8238ac7152561375629781549b7b117422f84f29b33086410b85a103b9335e34d87268137026c72246bb88ca1274736923908d5026e7348de307ae0fa417886bb1bb2335c6ea8d991b7a026c6fc4dfd825e2d826fcc2d316c20cdc3a18cc69b7b183c300804f009615e466b82d31bf233ac67a8dfd1c4236f42598e1d0a0e387a6fec55b1cbd37e60278e4e9beb02bc09080ce9b7b12846754d999bc61aec6ec83d707d20bc466b8dbd05a614346cc812102962d826dec2d307ae0fa41788dbd025e3a826eac3d707d20bc46f186bb1bb2368466b804f1c9e012c02682d31baa383c1418e130dea4e9a6eacd9509ce141c6758dd51bcf39542518e649b2b3754027804d0096365410a8c2d29ce0c7c6f38bd102de05c466a87ad19e9379e04c929116c13756027804d00961f9c6cac215185a0f5c30083e50c1e0e742bf8cd502f233d266bcd95009e01340258df51bb60a6c6f88cd70fc637f266bcdd51bb637ac1eb860107ca183c6fc839d0afe335a6eccdd90d76378c6f38ec71da23c44153850d1c113c461538f111df6016c14c8e8c9e2304ac252913c9da3141c1538f109d8f04ac169808707ae0fa41788ea182aa)))) (q (q (ReplayFast.packedGroup 6 0xf8c1ce55c787f22002ae2c8971105570e6409523199949563a19254ab830fdc1fa8c32ab7f0f6c1b192d524011cf60d4873ca003400408f902eab7b0d8490b842b0ff653f2addc643123956e63d6819307353996ace8e65073556de38584f4ab6b06f496a4e3d81d21ccc71e55b385865512a9bd5370b5548363d892b6902b1cfc40a489580e601ec10340b1a41a2254207818b0162106c1b093b3072a1e5436883f9068209c42208053116a08cc8fe8617100156c6a898978ab57123428d40b18162518c6c54895a41a02c41fc889508360d84ad59546ab5f4e9cad6d1f7047556ae21588b3116a47e44b688732ae6566431c93e7a74e4f9c11d559390e60cfcad44895a41a02c41fc834128c6564c43988b5112a1102ad4c8b50881569e12c9542a41b0d04906553984fe48ba92bd47f24ae376a906c0b1048f0d1c72382469c8b48b43e34895883255cc66142479c8a485a058d4a50162362c694953307f2106c22088b523fa225445991f906c20474a918247081e062c9d9920d072a1e54640825b10020ac416b86172a71091e20d953307f2110445991f92a4622d443995992a660fe420d8441116625b4123559f80fa49ca058c361294a02c49d9879506820fe46c5841b088222d48fe880118e3185c90740b1a94a0fe46388d371882106c0584c71a94a31c2ac6c5dd0766235499c54a38ff60afc1f75385881a099c3d5839698e3105c19c840d06c20fe422088b3116a47e44b6934b18e2091cacf9384848f0d842168ea7038a0ec43d886f9101218b4123811524e54836207947b241a17e430b88010f2a4ecca5183db2b19548e31c9522ab4b1ca43be55a387a20e62ac9cd072a0231c2aa7c70b2a9d4e166ed8c228573070c9c240b1aa8e188c20682c7116a564c43991fd0f8e482440180b10d6e0ae2ad0c0730149567e61180f11881567613387ab0735566e40c8570ab333204a808c22ab2f3334a808c40a5ab045496a5595a3f608ea40ac649102924ce2e9854525f11c46311880285731c4415c89330e41564e45a88b304224d2cac8c359114d563e20e823cab1b480402992c6a6b7045c9ad558b84320d8c90a55898c461014ac18222ab0f176c10647098e121eac3f8410d82260432ac2c265031e0e6aa87c0f1083a543aac1d22d2411560644b8876aaff099495f42f385e61db4175557d881a1c9413382f2aaf71934902548b882e4a2c158948b116555e631191e8a47b48f439055418306065401b527f885e0d84385881924fe15c43e595410fe64e2439987391d8e0ebc1d885ed1b724ac401a81dcaaef47f4a2c5575a43e1102ab9c1c5257155c68fd8440aadf47ec11e556d882e1064647556b83ae165aab4c5d90e79559e3ca87ad2a7e2002ab2c3af2ac71bd4ab0c08124e5557e1a090beaabb0f8c1ea83e90ca5556e1f183d5072d04360868036aab305fc01b4e8f88c23a3aaabc3650f2555565da83bf2155554e1cb83992aa3015c138527f86ca1e9493f554f8bda1fc2aa6c7950f5a2004904861f18d1552e3118c64aa9322f4aa3c341088149de3e49276aa8b13f438c554386c600daaa0c7ab0fd954fe30f8d82aa7b1c2c3bc4e878806188c7439500aa7721cca805539818608caa9bc60b0a2d54d67f982891fd1402e87690850512426a804d00b20120a24809552f888a54bc1184653a44a194c1f7553386720cfc666553180a64e5aa97c05101c554b690f8442a5234a447f590b102464032a95c8191d4154a60968feaaa4f0d941f7552588ba117c276552381e208f2a7dd4fb073918062308600aa43247c94f9304aa3f47ec21d551d80aa4992a8dc12320010b1605e82c4902f193421a8816aa331e844a588dc8e9b1d34356551786724a2aa70c62929c15456a528d8aaa2722f421f5511a412059c3ca857ca92f1794a4b550f8c6e08f2a52c8192949543621683eeaa1706a410455098682110a99ec0532679541e20793feaa0b064c2be5503835209dc99f8d92aa03188ca5854ff877e110aa7ec6ad29ea09fc1d754fb87c60bcaa7cc797264553de1df8c10a9eb1f143e786ac8e6b1cd439d86aca0430d8481054f3881e1112a78c6430a3953be206834704ce0aec176473d891a16ba39bc7370e7a1ab2a13d239284d249624f89248cdf18f43374e1d898a3872445c4bb111502fe10a80bea9af0fe4a6b447f80b211faa75c6cf08ed49c63149270a9bb1b647fd4def80ca37ba402c3ff100952862a694a0a96f1514a5b54218c6e537289ec1212279501e31c9406a767103ca10523187fa48c29cac0452729150e22d8542908f0944423483584a220d21afc25106bd0ae612782b889f7116427d48a388b2228a44fc459113d228622c88a0a74f18e49d347c7880a1f1a3a5c6490e95386603c8e18808f011c9d94d9981063662a23c61f288d16c625d85b092df01144b753db80ea4f6a9f6c41127d94ffe31493fe84c701b413154e9884e4502371c6e306061c3439854e7881608ba95cc64b25710b9636782e4a6cb016c9b24ff989c63fe248ec085123909d602d8274a9c710848fc896d29c5539621394c6a9c718e49d3823b0f6206a42d654e1888a08c405b924ea86f065c119541b87f2186c40094118c7225844b591f912da22f411e947f06064a2a9d3c42110114d2e202862310e647f4111941b24114cae30f8171080a) (q (ReplayFast.packedGroup 6 0xd2c9f55685a43e5602b41c4250696111ab40c2931f1559fe0d48238a82b1e54a0a567d8f62553ab3dc48d2b9b190cae6567986820cf467356778e5203ac192545d83aa5172b3ac19504d60e6ab1fc7032c7d56c6ad8880aacbf0b04a3e55d184ae0954191552fa6b654baa02d47f084218e4a0255c3872a59cc13855b78bda56daab6c3610f561e94a7e47bf8ff61efa96bcffd25ad55360ea81cf006d54be19294cf04fa00daa93c7f92a4d3ff6028805307351c5e2fe84ff2a5d02f605e87169e9702245fc4f3f9e7e3d2c08f81271ff954562a68614aa070fd4220541d84ee0eb211bc237103255327efc25304b20e5a52fc51d0a3613f4a0e4237846e34a452f96750666100ca8a8247023a10b432585972c1248040e7810f1fbd51b621695d09fbf3f7cb3693ff95e22bd401b4fdf881e1e546b2928b116a47f440086172a5d06663d686290331297e69482372a9a5454207824714c2297c683841f06c210b4412953319ce597c9ff80b125160e6467f8bd5116606540c1896d11de192c7ef92d5035207540ec80371a0613fc31a85b90a821654a36880aa7a759cc9e98394846f091cb3a95332cee55b4ae18d2907ea110445991f9196e03c4a91950f2916540c11b5677acea35929f3c639084247e44b693e6aceb2094aa65673872a1b441cc56718f6216cab37c4ff0a4156fe32595beacdb103c0ca839b00a608aab34d47d006d597e3ca8ce707f24a2c45a91fd1002187ca838cfeaa1b0d84a86554d848e59a4a99811d2a9954cea99965f1a31570e6738d0707f256048fd95c2833306648ff566b872e1b34aa95669aa2a103c9ef53dda7ba04cab2fc3390666339ab2ec96d274d5456a8a8c64ab2f09dc1d7554d86ae42faa8ac6232a9a54548f4965eaa2b091ca9983f72b2e21cc45a95152b03106c220554daa9a091cb248d1919ce10140648333056254041b0958107a2597407580f112a6329ab2ed65d2a29560620083970732096c0b39580accf061c1cc564588525912b32c2b105ad47fe2e891feab03560410f5663880e4f7aa41c08903e9208621488212905596e2f695c18e161fd2aa6d65b2c92091c62b95332b82310420b8c57088222d48fe954cacc34844220565f848e33e2b2ec41f05620ccc43888771132217c44b830b02660a1c16b565bac921e54123958319ce33341fb9533082e1104b2cd2112411595e3ca9582acab1eac3d28734aca7235428d56518c964812b27c84312ed560eac19500ac9b10a44108448ab03560416b53b590f64ed242dc0c910b5592e29695b69ef73e147bd829f1f1159262039476ac8f18342ff8578ac8b208440a564390e2107c8fc9522ac830ac444b82d6abcf579c7b49097052a4322b1fc6f90fd958f690f843e88a3150431b8450ac6b1884b1a563ba596006c95f56398386240ab1bc62107ee58d60b88222ac670a2484b563180e601dc190562f87c60e2c176562d86820cdc68c562ba4ca4f0402a82eaabab103413295d4ac53008c01a819eac4f109c22555af8c7210841b083af2c1a1ec40d495aeac4b1814b11c0d50181588615182a7051a456ab0fc7ad24c958760d68f5aac3710149095619891e146a123c24728323592b0bc54b0f861e94aab5615a8b6584eaa286acab5b108431c95ad28fd58462ee85aeac1f128c7db51f7884247dab06c3610759582e07082eaac13165c03d9200ac0f10340ca80dd045558160509603009608aab01c04901413f7e96a823e9e973d2c7ef812d20555806afe8db3054a3712affc5f90bfa1482816d34f0a4140a67a5902d205157f66d78eb905523b1279fcf4b1e7e048c7c9502d855240b2afdceb91d2a0a446d755f9a5264b2c17855f7891a57d63218516abe70f8c17555f1855242d2af7c049014554de3219536ab3f1be4acf55ed80e6028400e811aabd7154430a485b8f8e216c09955e99c86392c1498e669ec73d8c14e829120f53d8e7b282851ec5579eaf3829305223dcaaf3d09f05523d92af2c38907dd57760e295dd1d4d578e0b3820aabc3457c7c5829d224956d632585972b6a4802aefc29f20f557761d886f924e601f411f55db90124d2c4b855d986c21f2c1d755d78bba0832aeac04905d520363d8880caba701ec94951f785760c8491780eb0e5247dc6ed553f84fe0c8a8fbd1f728fd53de2ae8800a9df0d1c15d925497c71c94a77424786820fe45f183470576091c10a840d0162574c9ff94f7083657542209555116a094c8fe953eabab0efc4f354f7a8c653daae9cbe3068e091c10a8eb9242d54fe176871b2a7e200a92ac43124a948662dc9218aba31f440ec83b0ab9f06a42cb5567926a24a25f1c3f9048e103405883412a2a106c22088b5117222dc8fe889110de4ffcab3836107f22f8c6978089077e187c4008795072e0e6412d8167055607d40fd8277035216e499f8d32aacf10341fc841b088222dc43788b9112222d48fe88b312da47e41b095232ace0e5c1cc825304b609940b381832b9e02241df82ab03ea09dc0d483b3267e0eb43d8842d101218d465f55cf93ce2f2496a8954ab9b4de42d555bd90322052123c341048d55561b09385242e1fe4ade4247848e54541b0841b016210341fc8441116622d48fc91fd269655345da8c41072e548caaa82d918460efc10b842d1c960fbaae5c0891ed1572629680a8873b) (ReplayFast.packedGroup 6 0x328485a8f670552110abc2c633047a1064bbc5783968a0cecba55633ac6641fabc0d3650f4f15e41c985768ad7180427b848f0ad658543d38398ae3341f4b8c90b4aeff007400d811aaefb0bbc5ac973eaebb1494bae577baef60d0419b8d10aef72e0c19a8b6c902f192440b84350b4e165aa45d48b2e7a3a6cbbcc41d1a25522e63d8c8919420cc4a455777a39647742588fc0a6634cc428b57758042039aaa1d0f50dba438a16ec40d05ba0994aa1551d8d965472ba8c7270d461542aacc04b2ab2029ab9fd09520fa0a1c7b3500dae7e5d426efc12502423cf22ccc5010b32125c6f880388e5f42dc85a900d217242bc36c870d00d612b43978ddf26b95dce1fc92e5169d5daebb597711fde047c7b757718246049c79e576f80f25db602680a4aed7403c7ee812d1e915a36806968d216152e631994b904755da60648c1ca6db0134ad050258fee0d84812515b8c5e196288fd36d081a0d5a7bfd3652e2a13da7bdcf7f22b6447c14482a11ef5456e7bf82a905263dea88fcf7d052a446a7bfcf7f223e0a1414e8f7aa23f456c1438fa69eff44cc88f82911efd5d9e0c7817f25a953ee206805500b253eabaecb8516de105cb30512ba2565d72a94d5291fde04ac7b75529825e04c479e5155a16254a47b3514faece453c8aa82a91f055d9ebb38f9705263e32bb3c295052245eab88c6ad2ba25c426fed0f721663fc487582d31bf95d9603d807d2c195d26b9e9748aec70a1483e57338666345a5accb592e655d8684e90c7052643d2aa1d54307dd5d7e458865aa4234844221575d98ee32141998b4aae675ccc662833d16d55d6e2218b5986822d62bacc3f9087d5d5e3ca966187f25984ae35755811a04daba9d75506825d4abaacb47066a2d2aba9c33719095d46642832f18ed4666198833f29b544ae8958c7306722d12895c331067e2d1a7ffd1991ffe0b54895574fa4be13daba6c633083221f632d887d04795d2e63b833d16955d2619d8b44ae8f3dc485982a721e95d1620e8e9aae87149468e57418a6a036c0aa573f866a0cec639573d8c661064a5d573b8c1614825acc33506762d62b9cc5c317215cde1ab877c8b2718bc2c9573588063312b99c337065e2d72b98c62927d95cbe08494caad2f1e8cb4b572d885a3bb2b95c41b0832330ab94c41d1df54c462f3924d041d1c46202887323fa1f1c38880c326213b7632584271db95c9e2a294e2ae4b072413e83b2ae474b9c9f4822aa00340047cf5721831a08caa5bc629296d5c46a0e97110d590e961d283eeae3f18a42bc571d81ba5c6e0c4822aae330a847b357179fd63d9c08f900cae2b01340505713805a009c08d57119b7200c408d450d8a2a143427655cf8c96573ab87c7ad282555ae323956aad8f0f6c9e943cf80920812113c2112d8e0f3c11354378c52104406e9436aa47107ca9156e382de5b8ab55c42b2d555c3612e9092ae171f440ee570984ba41f2b83c42308915c164599502ae07190ca715701838a082295cc1d925715bfe1fc8802adfb1f0c2a585a8adf71f0c3e6945aac734b54b1c8036a54b1bdc95254a782e6529ab7cc2b107f6224ab7bc5f31005565e43f8883112622741ac959706155bd61dd952d24615bce18d887ead4741fc909d6a324255076017802902350f361e68359283a0c2a988c71b05dd1f563ea9310ade355341d856ef80a20672b76c369075d4df62fc937cab63106cad856eb89a2028a2a7c54f0f255ba6b6e880aadcf1b6470e56e5805a007c0705257a3f225b492b41bb8f3e187c0b98384836f06ec00581b68ef71e0c286877aad93484c90481672d915b8e0b98c68adc35a7c9169446adbb1014b6e56df877658f491856dd92e225e4b6dc31b2a255b662ee87d10fe55b5e2e8930eadab5abc45956d38bce082ab68c2cd114d5b3e0bc8fe4ad9b179c10456cb8dda1ab21e7c37906e20f3c16b56c787f65b1ab64c79523fd5a9e855831b880a5a9a05ec31b01795b1e4388877114e225c1b7c3cd06de0b5a41dc16b02ea20eab62c41908755b0e20c8440ad830bacb5fc6cd2d595af613e8320ad770e8419056b98576488cb5bc2ed00a65ad63638272ad670da4b58c7a30a8d5abe8fc8236ad5b013413956aba3f225b49f383e324ad56363e881cd2b195aa60e6864326215a9e43991fd24265a961be9208ad470dfc90456a18f521fd2b4fc3fd0c4205e4111522b880a188c43991fd2455495e2109256a4571f1c9158802ad3b490c7d4569b90e6088a827c37f209d4e0602d9380870321d44528380ad33007c01380a0ad2f1ea435653b58c4610149da87c6ad2b0bc4176805327555a4e017802101c158ceb1990c8ad23118c22e8576ad1f014c0288394ad1b049c7b35689892a1bf2b2ed65d11651d360b88f528e8f1d1c3a656858036067ab3cc39900ae0e5aaccc0250036038a92dc639084208ea6edc049127908de2108dda816308dc12280b09e9717b427b4247ab8601341ca40b1846e518c0589689046e10ac1b082472cf2362cacc8cb7046e0d842158d8b048e59e4b468403081e08541239679046e10ac1b0811d2b5e4f9c13e88b32c0a56047a58f671b46496aaccd68f1902329cacc84032d095a3eb4693e7080621c445995012b02315ab46cce71a0e0fe420c844127ce22ca058d68901623592b45c18b27a651eab44c2372d0f))) (q (ReplayFast.packedGroup 6 0x3e12b00c40d0eca1fa418ec20d041e01ec0c5939f2bf10b76b288243904a08e420682e70486580416e876b2be20c743ef96e7273e08547c39216adcf57e4b17c07b00fa0eca18ec6cf2be21034ba397b705764e7c17682152dce58bc1c994f30bfe0fbc18e95e6adcf08549e5d6e7242d0b76b00824305ce03ac40c861b2be20b742da92491ede0a9c87642ddac021df438d860905ce209412182392be2186c40c97c52172045c08895e725da3e1c18e93cb0d3e0b72b00c825048608e417388190ee21f743f187650fd2273c74482652c02186c9cf97c581d65edcbd8560181d6085430d97b12f6e045c08897a10c02181c90b4243904a0b9c327811904861dc4af8977b2c025f0cba356f1a4e6579a121c115021e0464325823905ce193c30082432de25f0ea6685eeade35f0c3eb838ba5da094c132838b085a5bc2be1c7f10d12579a121c115021e1c0c3ee87e30eca3a2413297a104855edebbd96018b8e1704596833717bd3e1eb0082a3054e3b7a6fccf871bf15ed6aa08444a29f211411b4f859f0a453abd8d24921d54e7e206811105764e7c176805301c1427684e90b2af070fdc1125621ac42471c25291d2ae97095c176574989463ee2b10c4b1097a46e2af5c6191ac108e64129621104a03ac40c82390a46142c3b885090a06186cbda9581abd657c4a3cd74b06825e0a4c5c3f92b0108e611c882505ce03ac40c861b13161d94ba494790b6a1f94be591552f7151e6107818f28f24bb2ba4c6a719ae192c08a97b1041e17743f2849b073647944cdc6cd0e4d262e17382390d9e186c41280eb10321df43f187e92f960834107947b22aa057c0c797b316b20464bdc899d26b6266c19d898a933b26742e089aaa13743b484d82951edd42e612992eca16f1c1c381845f1236585cb0983d12e21273e8588f67217242f485d90b3215642dc26086e10d6e1e140f9870d13a62ffc4e788dd0b6e23e43de567f904a2d6446a90ab1ece0a4484a55eb8c665d3432d8905296a359a924d2492f6d2ee62e18d748473186c41282e701d62064af585230eee1dc428497b52be259fc2da8bb92e962fdc11c81a9267159fe5ac865d2e8e5d24482836108561f7c1a091f907625d2ca57967eaf6b04645ac95f0abd70b9c30d882501d62064bda97c32bd61df4af892ed1b4a4554be49748af872094367861b01d61dcc3f187e92f865f14be591552f915f3686282a31edd5f2e7fe92c6af932d8419d97c7964e170c5c357c5a1d64924ba457c3a1563d9c85990bb215a07cc2ac8c00af6b0b9c412864b0232043c08a860106ae2d64bda877d19ae49cc8a757b58fc65ed4b3697a097735d345dc9528af8316ec59756e79cde399c6d18e512dce39c2b8cd77f16b251e4b8c57bf8c624a12b09c7030e0e1f8c3b2955304b20f8cb0957bd8e361822bdcd66b0c62196448291f92f714e762a6939caf6f2d3cbdb8b9ca493149465597b71af504d67b390b5249204d42588b8eaf771a2442441358cba242c42f8137026a023467557b9969e08dc5ce41358cba242c42f8137011a04d462d5749acd65d2465097b788423a6abdad2752f6703948aa90ad21623d9c25b8b8eaf63192c3009766af5f431487682a91edd5eb61a095f1a15657c47b346cfa4ba11dc41886cf07353e261528f888d871b0c3638396a2db14946ba85c317f93e1e14682a722d937e67c3828f1f9535a66fc847897ef2fdc5fa85bd1ad12fde2e185b717ed5eae20d9660af5303947f857a78a26117c96a81cf1c415e965b38b7506622e3292fc61d0c323182173c52d05ce592c38587e509e2497c20693c12f470d841cb579f8c62106c1fc9284a9f7016ca7d525f85ce14b438584f12c961f94412936507360164af5925eac5f1034b17566b96ae5cf45c64243881a043cad393850732067c2a7824285cf0b9cb3583472e9f2354ba742438486067c1ee80332c295d46189974f8ee6579ab35c82505ce58863b995eb86ae0c4caf35529963e170c5a84ba3974616f45984ed78c623b5a6fcc40f032a015411542e78a261444296864f2e9e0b9c2f6870b09ee1df4365871b0c1237e49325155aa5245527c2d6211f120a3c1528f849f1358847c4828b1f4d0b9eba7848f0a26144422f852d0c9e1c2c3be871b0c1237e4af584f70fbe1f941b0966b07a20b9c1cd928f076159aeb35839707324e143918253033e153c35655eb8a5a1c2c92fd25f0ef937e6246852d003e5d443f295eb2cf20f64206862b0c2a154434a8df8abd7007c31595eaaea3007c38584f70d9618acbcf83d9081a5d4430a579f803e016402d862b072a57ae1f383652bd55d3eba7818b0bda083aba7c48d00fe117cbcf974f0fbe1f94bd0802d021e04440ee88d507655e8620795a707320e5c1299540ae9f5e7c296870b2e9e1df2bcfd79f0fca59b2bcfc195081e14b4385877d09ee5474115579d87f253b2bcdc1a929715e6652a80c9141108e6319884504712ee6ba6833f1772171c63c579786622db2bcac0e5216a3fac8588f67098604b45c75793af26263c1988988af270cfc19c8a4aaf235a3c073578fa16a425414990aa8d4f1a64353578d8d9a4f5a9cec3632739335e3498cd6a13b3dc4146909caf170bbc17692c307c65a3a3d3d25d0f4d5e26b46812502523dbabc3c65d122222f448291f901d65dfcad097852ea6) (q (ReplayFast.packedGroup 6 0x1e9e041849a8e5f1bec3564511970e16dc5c4447f8c6621c443991f9120e08f4094865a833704d4412819b0eb21d7c3a1876108fe1444a83973e8a23273cb25447f9fa2144416e8f7121d643d485984c316be5e5c5c1419b826a11fca83872f24d6066c296877701ca5d1c6ef87d11725066e23f872f0f5a04d428d937d0b963f547a4857b030e066c2bb845f2a0e1e9c072847b2ab65dac34c947d29522e4a7a4c1350a361cbc4e7c4911efe4bb2397c47f0f5a04d43b887730a364df42e597812ab64e7c193967e88ff209409a881908fe148c29687770ed61dc436789cf05ba1cbc0728ddfae2e377c7a4812b1fb91cbe36789cf05ba186c20787172052148431686430cb62fdc482890712da47f4ae387950fe21ec4a2b872f067e2f5c2e38cf2a053103c38b900f065240a48aa900f092a42e4af3909b88be49ccad9842b06c255b4b3c952ea053103c115845f21725504a3e82c11faf2354af349cf9ee2404487a90b321ae049496b447f826a11fc7eb89cf1faa0b74072976aa01f2474af349cf9fae04d428d845f0b9620943b987dd0fc61d9480789cf07a20f541938b589faf1c2c288c51109ed3f567b890c7055243d223fc1350b96146c22f840f201e11fc7eb86fb1faa5d82807c7dd0fc6555cb09447fa6fa103ca79870b09ee11fc17297a29faf4df4118851b0e2e56645d1d4f109352e4e5d18b290b7a2e4a7ead09b22da0b7616e8fd38b8e17046004fd1ad1a5e247a48131201d3e6e07293c111aa5df27ccc7a72e313d3ea7d85ef0ffb5854ba446e38a3658642649615280500463fe8f99002203ec152966681f73e842518fa280233e5c7eb8fd51fa63d3c7d88fd11f760c0c3c286b70e1a115403586e3126e25049918859002203ea7cccf99054e0aa425e91729f332b6c1519187094a463256dd1ab094a46b23fed77b22fa40a43fe8f971f363e647c88aadaa4253723fec2a9233a468c8c3919f231a46843c284550d721c346f788cd264629b45568adb0ffa105cbdf5751826a25528bfc42d240145f68bd917d1f1a45fc8b9917529ba4c4c6f7574bac2e16a43e69402ae93585c24a9402ac2b1eacb0a5739aaae500aa7dd4fb08f1585613386d4a8071ab415f96149ccb1c94206951d27824994a0180591cc95c66206978aae2318c494352939f5e5d247e54df99bf24a4ab78c0811f09599e7c784a31f2158be349849aac03182c2fe857aabfb100411155f1848a0d5a768ced10cb556061fc8441250e22d4318862f10e6479c637557faf4a0ce419f8ccea83b0cec1a08b66a79713fc28c539f87b60f441cb538d8316083a96bc4bd171d4afe86b8ff1202243d48598f7121ee12f489e52939f2a465c14a9152a49322042215155805a007c07150b782c2067a09ac56b02693e1e129974a9b7b1034176957f05e115ae3b087590a1514469e092ec8a170c7c7c242398bda13d209ac2390a1614443bb876b026a541c9cf45139f0e57f209ac50b0a221ddc3b8876b081a04d4afc807d1f09144611c850b026a03ac40c87ad216e541c8aa87650c36144c94985108a273ff495f45118472142c85b81352a0e45543b2861b068e1c6c304872317c60aec3d6840d01d62064a0182f304ca14449c693cb2f61144620684f51b7a144428983db07c215aa8aac347273d42de4128239026a206485b87650eda186c8aa926b2b3e3e128aac0eb0b6a178c9249786a16f42dc3b9915500fa579a8aac2390a1604d430d90b70ee603ac40c9155252716d42f19600a2ab4a4caa2977f2a0e4afcabe811b00625074a7a926aa16f142c09a840d0efa57e43ee962e9747171cbe04b538c0e184428b450b826a03ac40c8b530a461ddc28587710a12140c412861b2b012d4e5d19751047204d44128ba30f5a541c96b915501d6206430d97b90b6a481c85b926b0f621f445a950b7822e1eb438587030e0e1f743b295b3216e4b14b4883610856151cb884ba3904a0d5c11c8135104a541cbbf95f10eca5c625a9cba3280e2c7c2de8b52abe31df4385870708f62d64bd955bf8c86180209ac2390c96046408a87ad026a56fc34f86010ee25bc2adfc40d2be20e5c1cd8259033656faaf8c40d022a043c129826525aa569cb3341358472209408c95f10a4614b43bb87710c36541c0758b592e7216d409a5739a4d6567cbc755f18472209408a81192be20d5c41295072e725cfe5ac9794ae7320943818b5924e65ecc92e973eabe308e441281190e16178c27a84f708e60d5c3be86a72f4d574e2928c5aaa1b064cb69540384a6095c179511f81c20994a01968e9b7b13d46de807f091e4a4ca939710863b123c37e42e7897a46fa121c2172a1908e6075881905ce08e441282430ee61ddc1a3831d2be25ce4106820f00f6447c1c995d2abe303acaf897398b6a186cb00d2492f5d57c6ae987952e260cb4075861b2f62579c976807d11aa0e4c96d97af0c8645b4bae81dd25c62ca2ae9c7f12b3e579a18ec64b240a0b9c32797c304861ddc3258601021e08e41a3877306390e2eb308bf6863b579cacf838b0fe10b76b9c8b288487209411c82e704860b74b0095d30a461dac18e85b50fca57c49cf9786abe30d849d9431d881a0c72ae9c23904860b74b0082e701d6206430d95d30b6a57c492497ccaba71034106820f2ba6062c0c792bf05e65b9e1c987f10756) (ReplayFast.packedGroup 6 0x522a744c0110ffa387e1a687730a6a3f5c28d4df987f24b92307c60f0cb1377ea3280108ffb00443fe840d1bf23a243b285a70e161c0c3f18f870216041408092732b0a56346ef8e1f006e4274371c6e315ae16dc5694e899bf200443fe853502a6042c082810102aa083c06c817f05023e1270fc17f037e082a6fcc0110a6a1f943f4877d02a6042c08281551b4a0e6c9cf81ff2f763e123fec0110a6a1ff43b28cd702a6042c0828df1a4e63e126efc1930f5a5434adc857d037e498a3fec0110a6a1df43f487e302aa054c10780b71ffa4d12371c5bb0b822c02288cf7b29be083c7bd818f1c3d0d5eb1e8224865305fc9ce419b8c6218cc3178cc0826b186c32c4011826a00443b087770b96066c327876d0a36209419487df0fca555c22f899d26fa1dcc3fe8215081e541c11894f32cda3f7c0c185110bde123c37184c901c602e4aa286ad0daa0e241f783570622579a3fec13500221d843bb85cb0336193c3b6851b104a0ca43ef87e52aae5d4422f8773065a16d43fe8ddf081a3f7c3718f4e9bbf186c072976b2ee62e123fec5e30ba2403a194c13500221d843bb851b0ee6066c2f685dd201d0046008875f0e52066c2da9751026a20647e880e10c361964482896d06511c5e078974486532d3ca3f8b9c81c318c43198b568023066c3f28011081e3f7cb369507104a37e43ef87fd0b6a04d4327861b0652146c9be85cb0efa3f4422f94f32aae1c6c0c185110bde123ca2d87170a3a18b4070432983361f94008840f1fbe59b4a8388251bf21ff42da81350c9e148c296876b0cba17bc4888643117a3a3c6f882311bbe17f4aff83291e9e5e845c28b2b2cbe0efcbad4df1826a193c6fc819b0022541c29685ef0c861dac3f2840f1fbe59b43ef87fd1be21c5cacc91550a42168424a909b076537c62f786431d1e585c2078fdf1d1203541338f4f2f42500c9b180810df900460cd813500225d444128fd10ffa1df42da871b169e186c31980e18cb2241c8fe96ff17090046ba888251bf2066c2da8523002203822a3c4191df5088604092d081c3197448888bd120e21cc48291f916562cfc5a78b852f3a197c0f191e680230d840cd85b5104a37e4291865d120e21cc30d876b0a5a1f7c3f287fd026a20643278ddf01865a4c6f880e51ffa03847a4840d2e32099c23d8025005a00c415e85ef0732256caaa95450a8e059c1d983b10d5a088448e84150dae004474d94b901e230fc0d68ba89e93190c747969301ca3ff4070971904ce5d24b374df983361ff409a85ed0bba37e428d8f39923a3e126fcc19b0bda179c3ef87e5104a1ff42da9751026a2064291876b0c361b3c32e8905120e24448fc8873117a3ce41b093b30b6a37e4206839902ce07fc1d883dd08560bc40618221166e2cec7a1c335251537e66fc8b4f170a10ac31993e707f21064a0e92849e730d849d985e70bda1b3c30d85dd0b6a377c06196931be203947fe80e1081a009401883992aaa059c0ff82210766247493986d700225e1407897ad186d39969a587c707c647d26fec419254537e65ac80e5216a3d9c8568ddf25ad2e26181823696bf247428d49ad81e2563a3fec7e9033516ae79f8125024204a47a1451188be53c424b934e833720940cd8511068e1d8409a87772e9e146a288c5110eb21d0c39d85ab041a55847c245ab833614443ac840d0eaa3e1c3a1875f026a3f443fe89ad0b564dd416e8b930f5a585c744969104ce1cd24d6c74311aa3e123fecf7121d643d48598df909862354b25977a8a23066c20681350b4e26b43b58511041e08340c7818b2dce4b0a288c19b081a26b43b58f870a5a04d42d397470a220b745c9950724d6190cb0b87cd2e323a3c13394028a235d1c6ef87fd2bfe273c28895071f3114462068f870d9e585428897ad17ed1ff62068f8708be1ff4a83926b2e32447c37b8267004a5d2424d47fd88be10347c386cf0ffa403a4d6c19b026a169c28d877d0e4a2d7c4d6820f031e499427b97471712585c80749ad826a066c2d3877d16be146c7e889ad2e8d2d7e3be87250e46146c22f840d0f5a49ac7ef94f4935b066c391845f05ba123c73284f68b4f10343b887650b4e172c7c3845f0dda1c1c3ee87e32e71267630386110a39169e3b885a68b5714b427a85a78eb2146a288c9cf0c863a3cba543938c8616aa172c131025e3ce20cdc8250336083c0c582e501ca481c29686cf0ee21dac3af87770a4605fc0c7820d2ea204d440c864f1bbe4afc4ce862b0726144432181cb1d1e40b2288c20f031603946ef820d2de2481c4d6899d041e062c0bf818f02ce00dc1b0851101ca497c27f947d2cbe14841ee94db0c5a105c32d9581120a44ac9f3957e8727117c041900f006e00e4a3e83eb0a090b9641282e50ec21d0c5af819b041e062c0bf818f041a481c09a8fd107263f544ce85a71bfa190c0e593669bfb1444bca919916c1169e22f85a72caa1fc21c9c19b041e062c17287610e861d545af920709ea3e6c27b42e5826a146c5af819b041e083417285a70fe20e4c9764b898a36117c7e8900f133a190c52f42e5841a146c041845f041e062c0bf818f240e13dc9e0926501ca0b9434c955b2cd12d7e09a87590a361bb40cd820d0106117c3b28773041e062c0bf818f240e3f44385849b29e213fc0728037133a37f24e7c6032e75))))) (q (q (q (ReplayFast.packedGroup 6 0x4d3c026805700a609ac6e08dc71b96366c6e48d9d0afe08cc6cb838b0b3e1b64386855f015e367c6e68c611a962b84033878510761a429a7c6930a121b3424d8da3268b117c1f5861107b2094cbb78e19014e052406082f1006e0ca41364157a662399a034c24d06da029c0ef845507d618441f3860d0282051c7058df3018201a401b955902ae0594712817b2612156c792533184a61b1c8ec4eab9d562472967c03d25311cbe3fd87f908be1cba8f0c5890909476e30d909ca3b31fec3fc845f2d95475e02982e123ab04ec96351d185263ab28e2d1c51df212d478e51c99db612b476a51c5897212fc77a51bd8f9a16a28d1d1a3095212d477751a39e16128c77a516fa2de128c2568ef8a2df3c3c25c8eeea2cb17642d451638ff61fe4129845d0da61ab28acc6b70ab2119a781c6b50d663c0a89fc0772ed9400e205822a8913162437287bc8003127c35c8489000211aa7e7c70d05aa1c82746c04b1d193efe1f196ba9f6b10241a8844c861b11041e2830c9f3f106431992869f1722d445d88c990e647f44588719889e482235fc1712c3648ec95d424b8c82109c2cb404380861afc125458180ea012c2c046eba3ae3e7c7df45c9893a1c1c3ec86eb0fc21f742e48023003600844648059009e3e2c8d192731f6a53d43b3875b05861c64b0092749f171f7496b85c91192013c02d8f8a9f6b3ed47e791d5095647827e7c4af098247427dacfcf1f92129c7df4f8babc20a441428f8091931f843ee88c91f6a3e2c3e893329f1745948e891bd09664752464c5c9093a4b5c3f087dd0eea23240268f8b234644fc14b91589f17172446480490eea1d9c02682ef0fc2008401192d70fba3e2c801913ea2b3466c8c784a123113e2e38386eb0eb61dd43b392d70fba4ccc28487c3064a14d428086ad0e320f741ea844916b24564142912e919312743ba92d70fc21f748eb8f8a8b931c1c24e87dd0fc223242e48fb50eea4b5c8ec8f8b9f163e7c8d19163097645bc146919aa2c7458c14591889f3f46f425d91d49f171dd496b87dd1f7e3e7c14591a31f153ed68e28fb51f9e12cc7e451c5a392130425d91c4a393472425b91e0a3b3127423d91d7a3ae3f3c25291c8a3af12842578fb491931f843ee85c9119243fc25090dea2cb45948e4849f23c1459624084a7259d44fe89f9148a0070a1414b916522a523262e487e10fba23248748e19266123262e487d90fc21f749a291bd23aa476c80186bd0966156402092cf0eea1d9c3ad918f23ae47649a688c912614d1688e85350b921f843ee9331a1fe437c25990f2a62314d40a845c98e0e127423d41e983d2162c2e452e385c254c295ac6e725694b5e3ee90d09b6b01046da934ca59f471425091d0a58741fc84b82871ed14afeaba91e6a57716dc79152a3883618d4a48898aa4f721ccb0d5165a2ca12848b1526782ce15f2903c60b0bfa15da464c8c908dd47d6ad08520911b22342e44ed18c623b428d6c07724e5468e3e8891ca28b009cb42513fa28a128489f519f884e55aa8cec6230caa23cc9045199904a596a00ec01d00360274988517d8bd64b3a8b6d61b263e08ea8aad231263e3bea88fd6d50885427631883f90cb62414483896d23fa515c400909b8f621e543f8502d86c2504a814d4470f3e517a811c3fd0445403e03e926e97472e8c28d4ffd883e3b5a7efc94f0f793f5e31494969bb705146ed4fd58816589a7ccc61b2a951d261fe94d28a9f0444b2f436b86d6153a304c7492b650f5e1f486090e360f5c178446988aa11a274bd5d11d2d3dfe31c94b49e9301ac933467b893e19ea747c07b2045245e22a89169c3f107ca0d4df1810652022d3c5b719650d5e63185b718c10ba61748d5f0b862fc2174c5c70b822fd2162c3f706ad0a06162801106a614d495d8011058a0d4c14087590e761d0c6f84281858a004429a828106a6055420682e90eca169c3ee87e30e063e1c084810b020a49cca1f85350766057c0ee95bf28850ba616280110a6a0d4c0aa877d05d24bb25e0c7d10b51142e20b9410858b0b143b08759002214d428581528c2718c493d8658871716843d342c59e92004470f810502120d343b982810a6a0b147eb84f509e21f943ef85d926ca4e7c1cd92d110910b160088f49069a1dcc7eb8f490ee6579c008853516a6186c7a48e1f020a0424075835510320d343b9832d050209dc30992732b3e0d84349869b058a3dfc93587f107160e3e321933087171b3c0cd92ed0f2a09c402b838f003e0fbc0ee841525c60e2ca5d8e8f17813dfe30d85b52915387e0088e1f1e93004429a8153020204140aa8f7f08be3e6420780d72f42569c3f1877d1e924f4a7ccc0110a6a054c08081551faa1d947cc4fd58efa1f8c7fe80e69eff004429a81550a3604040828f7f0eca4b143538f9929e655047cdc6970d4a1c9a7ccc0e700a64bb27bfc0110a6a055428d810502161df438387dd0fc649bc7fe82711e9f4e7c9344f498d4e5504bc84e8fac425ddc744cfaf096a3f2a489c39712260e526efc40310011ff620082248ad7073499c451187a20ec2140c5110ad60a02288c2810ec2377a140c0110ffa1dcc1a683531d1204140808e8f041e063c0bf8281041e05fc0c785109d1f00443fe8e8902120d4c1a688250fca1f7c30d8e8f06c20ecc93481ff2b453a3e2da80eb04ee) (ReplayFast.packedGroup 6 0x381444588d3124e367475d8d9f1ff63bfa6cfc7fb0d9a0b8c3934d9d854a3b4a556c00b09023b4c1498e9d063e2d4a445c06b26b9218e18f8518906f1ba45a945b1a5622d4a1d4c2e1028a4bc217ac00b1cb509ae020846a83d31d4c5a941579242247c91f929f000104f638595248017055c2da813d090200b400584f304d63bf46e2806503d24f1cb238e25111607bc2ad820b106e3b7c799829107563aa20f4c13d04d63bf40058dc502ae00b479885590b622304463929f24b20ea40f48f331c6e0eac382426b8dba002c0ab802d04d636dc14a82a71d3a3aec3b1876f1e023bfca6e891f253e0ea42458f05075638d2135c26b0dba04f40ab85b50902002c2798db305ea387477242f58b6a00b49e3964705ea386a135c6dd027a055c2da8481001613cc01682a9052636dc6d5826b278e591c6ce82f58ab635d2135cdb70b6a372c2ac82631b3e0eac3f8400b827a00b402682f50da24f1c1388e6704d61ad40058e1b05260a9470a8e170ede0c541708e271c52375ca6e8041277509ae016813d02ae399c36e8ed304d60a4c1528e9d1d760c5478094dd123e4a7c2458e3507564784782400b805a04f40ab82f51cce1b7445f88c1253e002c43187d71dd1218e8f08ee6801700b409e8157009a0bd49d5836d1cce22fc460929f118e218c0f8934900164d7217ac13d1cce0bd472182931c950bd60ab85b51e060bd409e87f085eb1b740ab802d0df20eac556848b1c660a94718831505ea38e49828dfe955b1b74016931484d73b4c77f82a504d5098e0f592a682af00b413181571b6a3b6c79682a905260a946e08ea51d821be43b7831505ea3c9c7948aad1c0d36d60ab82631cf21f7c77382a905260a946e68eb309ce44fc0a48e469b53230c4b74da392425372131c2631cc111266da8df284c7055c6d1813d0d6a1b940168da905521c0448f929f04c6112444785129b533ba435a802d0ed61ddc3af8ee11d72144c7718db5051e139c6f48e99028e44fa224c4491c5d368e7698f07027a3bf43bb82a51d751c1675482911dbd112602684e72611055e09e8e6682871dbc735413d8e1604f43ba87710e061b1c01687fb0ff20f641f082530d5a267c2248ab106823b3a09ec3eb0e0a050c3ad83e1027a36a4377832302ae368c7234da98d8e1fec1f587f907b2094c356876700460bc41384da3a01e35f61468e4282af1d9c6be81571b8d35f624086110c0e13a49ec875b04ce4db429047058c0e12043ad8e1284cf0fac1ec8e9e82af36dc35c815704ce37343ee8dd084cf372c6db86c7090200b43fd87f90c0e17fc30682530f6237443f485771b8216a42ac85891afa2c0438286ac82af36dc01693c70fce36746e087d91b6637342c49234805b099c7519381093a4ef401681571b524c7472b8da3095e3982751c02d02ae395c6d184a51ca136a61ec83e705ff1eb41cc42679cce055c0168e570962368a016c157009a00b413396b505fe36a47894e9f828e0524178494587163b1217fc26727020134b5a802d00ee0bfc2518e6685ff3bf474e82931da5099e01680730c0e055c308851902ae12741f583d904ce02a40a381491cae25142518e5126ca0bfc178494582ae00b4039802b0c0e1fec30887f904a625147334267805a01cc303802b02ae1fec30887f904a6099c74f8f13128b1b1c4a286ac9d3f00b40ab8da980ee3a7c1498ed484cf00b403b8267095a128c6d4829307b20f9c7528e9d04063a8a6d4c3d907ce36a41018ed31d4715b41cc4da982ae4722133c2671b52399a709c6110a4136a6016807302ae18443038e1284cf00b4039860702ae18441338e67128b1ba4290438b9d520a2c76f426787c20fac016807300ee0c84049802b0ff61fe412986ad0d8e099c76291f316b100b60268157093a0fac1ec80a5005a117434b827104e625146f5814905e20e2c8b787671e4a3c4c2508efc871712741ec83e707161f9c7338da90946395a6d4c45d1ca1251624e83d907ce3bbc8d1838b0fce3c4c77e849f1e4100b624e804d014a0fac30883d907ce3bd477c802d1d8625149c0402d8c220fac24e804d014a3bd477c802d02ae0f641f382531dde4cec6d4944327a609b26d4c04d093a055c30883eb014a3bd477c8eef26120f84060813f01fe36a4bdd8ea31ca2127c72b4ea39d7e3b641458ea29df337ac0a080c09deb013424e80a7014a0f9c3068253006e368477a8ec31bd636a4aac81bf02c93b0e24e804d014e055c2ff860d1dde4e0476193bc9deb055c24e814924ba3bbe7778ef51e1e127c78e4ef5896612847854eef9dde3bd42538ef89b530fac1ec826d04e61b341784da1a6124cec0b2415782ae368472849458ada0e2a4a1d33104a61b4c397892f9d520a347624013928a252441688510026033a2cfc7bd0e1a250c4a84499925e1e146d4426b8ede3aea0abc45f0ff61fe4129826b0d5a1264129826b0e5e055c25a84b9097a12742cf8dbf9b560a4c6d9488f8eee374241dcdab051e36ba2cfc25308be1cbc1f583e70c1a0134bb782710b3e4c2499d8165006e510ca20459f9e3a0524760828f1d490e2e99d839884d7055c25a84b9097a119424e83e107ce09ac6df91c5009a4c247558ed905263a8a135c3e107ce09ac0418085075909ee447827a84d71a4c28486d10d9a1ad422a846507b217fc306849b0a0e)) (q (ReplayFast.packedGroup 6 0x50c178852300160bd400091632702016c22e86110c0e0f9c30682530a321d3c0398139016e046c05092632ece0ae40b2400b80160bd600082a7899a4972133c0010a46099c8b141438a4600048b1814304cf4cc441b41438002148c9e0925d0c22181c0a182670bc639b427a4267828600049c085232782497402d83d907ce178c27a970f226e57a20f4c6f116a5050e00093c124ba4e04369845d0ff618441f686070bfe094c95284c924d501a603480010a4649740a191630da6094c0f493310dd2002a0f4c08709ea1cbc382414380061bfc03480870a4600048b1848f09e901a604385230002000c26f84c91bc64f02005c52316a5000e92e800180d2148c0a1800311aa0214233814326620004003c0870a25000e00081432662000c49782951c85000e001814326620004034802d000e3bf401e86b908d62314471852902864cc40008069024e04b470591d71be5001e0008007052a3a72003c0690006000401692cf247e248414a8ffb0db20e2c757400382864cc400080071e5e000c14a8eac8007001c0a1800b1e6e021494b80028017000c00380690286002c75688d50e52148c189400b800e050c9988f2f052a0002003cd9f0007000c0a193310002094c7628ec9052a1b343978e948007050c998845f00021fe412982a7051a3cbc75481e90df6516a000c0690a4600b412980010d8e4cc45a987fb0ff2000a000c0011cae001c0058266851f0a3c6d5400b801639ac22f87fb0ff2094c3668d9f0e5e1ab437983a88017094c17a8eff0d9a367c397800b1d750bd601686d900d21ad43808921247e147c1298e6b1b4a1b346cf872f10c5099e00382531e5e1b346cf872f1289001e00382671cce394403480790a460bd446a844908cf4a5c189c3131339112617a80690e36148c3be874311a90bd603486b10e36117c291802d0ff61fe42ff860d04a60bd41d486f30d5a1b446de8e951d62119c752857722b2156422488c50d0624b43c188250e420cec6b044679d6201e42ff860d09aa4cec70a857f2715112633d915887533abc1478eca85eb1ac417a8e4287171d8475a42f58dbe0a4c034802d05ea452c94c42f5805a011402082f5229600b42338edb0ab22ab217ac07909aa4cecbb781451bad099e0038069005a37146e482671ff6248c4718dbf010a4a5c18f8daf1b3604a429442679b8a1b7c6d58085252e144a003c069005a001c6e28db70db2099c6d782f51b2e19ec28f42f580d21ca429191d71339099e03487290e36099a005c28f1d39001e03487290a460e2c34984490016001c728400b80f21844bb7849b027e53c2003c02d00d20e2c368844900161b6426a82f5005a01a4003888d0d6201341f3892b247e4c0c28f82c71bf609b41d4814527660392446c8e122b1001e03486d90d6200b4795800708ce19ee91f82f4800f115436c86b10e1a00b4a6e8921247e53e4003929888931ca438d85230ef90e2e005804d04e20b1c36c86b1005a4c0c49582f592423fea005c04d0e1a1c6c0168efd0d720bd4762838b04e24cf4163800b1be50e2e38d82f51d8a01e4026845f07d60f9c30682530da20e2c26a8da12ede00dc0a2944087173cc40348efd0d720134394871b0a4600b42ff860d1e4a15dc2ac9159118a231c3bc892d12964c0c163826d06da1e843fb85591b0a1e144128edf1ac20efc951888c85eb1ca403482678a460cb43be4069800200b472d80690e360bd46ca82671e263bf46e286b907163864224888e84cf4cc46dd84e927b21d6c133867b1e2d365617a8e5b0002365478980011daa1dd41518ebc9b2b4cc417a8e66933701d49c9488f8a0e39ba17ace5b0dfe0bd44cd888f0a252ab67698edb1dca22fc9e38e1a911f396c17a899b111e0aa4725499b80020e2c75e87771e31238691f8da28cf7013439486110c0e47d21c5c2e11c8d0bd672d80690e36050c17a804d00f21344bb7814104ce4d14b17827085eb0cb4135c6ff0a25050e0008e5680d300040348f150ed63c62034c25308be4cc40a18efd1e5e1b343b7872f1d8a3aa41468dc5009a01e4268976f00d209ca0a1c14304d50b8626881492edd09ae1f583e11b82494446a41e98ff6266a005d23d04d5000617a802d0ff61fe41298db500021b1c001c6e9155a1ab2000cdb5001636540008da51b3e37cc6ce8dc71ba500066da81e9005a0b843b08dcb1e5e3b140008e0b063e0e2a000c6b900d604a4294867b11c2237c001892b247e4a7c42a800101ee1a0c19787209b9736d417087610016120430886070a32371e18f8dc19b7a3a541528e989b7b0a3c1498eb890c737941478de085c336546da800b09021844303878310c60b846ce8dbd23ae37841498de89b7b38041498e029b3b120430886071bcd0b8624086110c0e37cc02982e123aa14626cacdb503d2002c240802d0c22181c6ce88631b2a3cbc75486b9118609aa6cac1e9005a36526cec1e91b6a00b43aa8f351b2b1b7435a8d94924b01ac0918924955b1c2c56641e9801612045568efd1b3a07a477f4d9d9b3a36d6240800b16a536766ce871b155a3bf436387fb07d61fe41ec82530dd21ab401182711b6a1d741784db5955a3bf436382530ff21fec37486ad004609cc138831f1d3a36e41f585ff267a3aec1468db702725c549078dbc9b3b002c240861125992ab601686dd155a) (q (ReplayFast.packedGroup 6 0x464424f918490a311743318851093e421414b91ae90a344e414b91a88cc71274011802b0cc6119a41bc2ef14b11bae37591bf09464772375c4a9093e471a331c535014918069af856288cf117c22e84670c02198c3b886ea8cc7588425784c5097646ea300c4670c021dc441b845f08ba198c25084ad1f61180622f845d0dd5119e2338600906f117c22e92928ccb117c23191288cc73eac25c8fba8c03117c22e86011f5e3ee424f8fc08c03117c22e8601095612dc8dc460188be11748df84a5239513ce22f845d0e1617b404f84f28aff196426cc8f32b8d131e22f8463178111be21892008137026c01694550c4e4b7450241438c7a180204dc45f08ba026a016c45f08ba1364016809b813611bc0a18dcf1caa127c289446f88be395c251849f08a6399a0a1c46f0136118423184c70286198c33486148287117c46384530285131e23084630cca19ac30a446f8136117c874888d0942144c87f409b898e117c22e8e5121be434c72784a7106e435a016c4d9093a1a7c34b845f0056008c22e88e108a6026c2378e5121a6435486c84b11ed643041499099014a4e0c0a49081005a42b2237c4d911c2114c24e802b11c6129425084a321da43d47b990c908de030c0a387c7268621cc43d9045120e25ac32e920906fa19ea237c4d911c6128c4708453093a128487a84a51ee6432401a802b004600c47f9804110a24d0c94d80a3208a41840ef8159125e15fc18d924108dd214626c88e108a6238c2518ff3094a3dcc88390ed029242d442882d31245214626c88e30946238422984a51ee643b40a09013029242d47f98041094200d40158023006237d442888c508de24be483865d27fd11be8fe857f24121af423749238ed64402471c4d9093a117c47090e108a6439425e8f6d08be00ac01190c3014a052415290ae88a7117c22990e10ee243a2229c8e3093a114c0158023094a128449190f321fe3de42e487e7222e445435e87850eb61d9c05280a726124444886814103be419480c80670b220052491c8e309421fa43b890ea91c7117486f877121a9238626c845f08ba223446187e9118e434c25390d6918f12cc24f90e29187117c22e88c321a612a486c48c3893e12d4872488d88be117486f849f21d1119e233845f08ba2232447c4bd2c1d22364468fab094e3eb2446c4b309423eda233c4bb08cd162e2c5961a8def103481646f1849e094444945b1936e545c56444d9959a1bc437b85b1111a223c58396e109b219ec46388c3160e087422f803500461174277809f13ce067c0b89052918f22342d8888f0de22b3410e88c3118e41042f69628918f2c1c0b885ed13cd230e2d8888f111a2c1cb70867b0a5e2b32447c6f1111e144e2898e591cb620dc879488f911a1bdc378888f1186136457348c3a1d619ac87f488f8dee223c26c8e611cbe18f490d488f95ce2236566872f0bc62b32431c40710770d849a5472f8a5a04f235dc52f0e0916c637886230b62196c31686ba8b631bdc566845d120e15fc2d88ae68def2b34296872e8d77117c231865d0cb616d4317863115da1aec57e45b18bc616c2263c6f7098e1174332866b1ca2393c90d472f8de21bde22e90d48de32b3420286230dd21bc437b85b50bb217a42f685e31622279c58385410e5d20de334866324351c1622f84610c961c12397d63502e221d447585628e0b042428c46f78dd216d43118705120e176437b47058dd221cc39787048e9f101c226472fa65617b44ee46f1959a1ba437887058bc62b9a378cacd0dd216d4311857f120e1bc42ec8af50def19c432c46f18bd21ba6291813c8d731c2c27646b3883610fa341c3bf087d19ee4d980b1154919c6318862f0c5a148c22f84610a3e2c5a2d8c87323fa5444b0d458ba45a25722bfc87323fa586c2af92088ab71e540b395888a3f1cfc28b45138cda39dc33686610cce39e490d44df9c8a257226cc5590ab65622263c45d21bd119e22f845d098212bc8db44498abe11ba1d4c51f096a452a1c5c40b28dd0c4e320867285eb42cc7b881252021050e0a190f521d612a4871428f851e416c2c690e6851f162c2c4906284d709ac81e8559208d09ae2ae855b21b5002e14d800a83d3179c2be4143828643b425690e0828712fc25390e480d31894338402d85360a5c864400b800e0a7c8bb4007a3620a5c8c94003893e230c0234001800e396c000938100061b4c02d961e800700049e0800b0002458c9c0836d005a154c00184dd09b6131c0a18db31dbe3b6c7728ed50d6601940348ee70df20a5474c41438002000c26d84dd22c6050c37c8e6705520a4c6d541438002000c26d938124d6002e00580071cb5002e00084d924b9001e00080070016138492e400b8002458c00586f70a4607a2005c14300161bfc000926b2701099e202922112b9050e9e0800080d31e1498d89470f41002e00380010006138c7334007800e00043698253001601a46dd933105e901a60058007000201a44a18ebd05463b52034c26b0017001c00580010da6094c6d88f151dc24cc439791d11e5d001e0a184810a461fec000845d0ff21b4c2d895fb0002458c0038d7d0902148c41b8dc4800f1bfc003883a8017148c00091630da61844303825300d2050c133800b1b8a36bc17a85170dea0a3a17acdaf1b8a1cbc147400b80024d9438d83eb07b2) (ReplayFast.packedGroup 6 0x119c21085b50c36184a231ca391b2e18c43b1872908be118422e846328fe10844bb8885047a03ac28c86431622184c30c89e715da2b9c77d89dc861b269c6cb86310ec61ca422f84610e8629dc20f880b12ea25dc4bc889d110a22f4a918a390c9614640758da315720ce41864da39b2e1d0c53b87290c62107c4058977110a548c51c864b1b421d8c506840b084e165ca07845f0056008c22e875d09e24eb42764da1934e14945664d9f8bb204f26cec1a30465366ea8f85469b2f00c457e4d95877e49223b1c0310a461d7c3b1852d08a62b7a3b1c7630c36148c535c729263229ac93e47638ebe1d8c0554d7d8b621d225a9c0eb280911be083846e962316d409e4a6b883e1d0c5354b078186053a57ac41708812b6e00082ec95b3027c0a94a0d805a28324eecfd713b92b5e20082d304492926318863314912ab600083eb07b20d0c1764aab8c525a42552c40b088d13be05084ee953f151c8fd94ec95032a044ea48c39186117c22e90d521c2128c8764a8da3f64a2a540c5bd15ad299630e83f71f3d298630d83f91f3d114e22e845321bd289e2148a2693eb00b44fa48cf88be117446794ad094629662588fac944f2074a384031903200c2467c45f08ba46dc44791cc806319240184657919e195a50dc25d0009147e19d95028063525422f802b08c200c428f4a17910210fa28fc73f0a42147c750811a801710d494640078016001a28fc5350a3d284e1ea964c93f310748aa451f88be1184324851e93cf187450649b38f5a179ca824945831a179c4a2499d84ba0cec89348edad3e23b42b24997811e07ea07dc0fb15b63e9a1c2c38512d60f24a8949918f3e411a4c0c79f211d00d601a802b004600c49ff494786aa4faa135c26b20850bfe1ed82fe928b1174231971e9283101ca1f48f3886a531a470c361085e41a207dc0fb096212f48d2444b8bda112a397c3ff243a511a374d21f04451b8e1b086a988460eb234fc70b0f05114e22f90e908a6128c88345b1a47619722b5c41f0c2513ce7bc82872151112e27988f30b620db4a28869f0d2e00ac01186a908ba118c2b58273089600b450d8fd7160e1ebc3cf90cd211e0a5c142825d21764294530834324e5112e2d886e308522074a38844b08121a5c011836d04e600b4849825d13f11b8e30d856b0b620ffc371872f0c621ba432d890723fa200441bc79523311cbe0168a1e8dc716c434b836d0ad61aa4231845d1fae1ebc8cc467183521ec42d7456b8b620db4a2884670d2e117c3548ad90ce2539c56987af0f3e43ec2b586e28d732584a23467188ce23822d8c4670e5e238423384f30e5e2ac454684070d2e062ca3d882528e202ac1ed933d072915fe7b192c289e715fc2d88467151a514455286710c360fe422f845d0e1613cc27689970a460d04a8b909d1f3e29945558f1f144d16c62d886b907f200b433883b9087e53b420d89f52af6287a2d8d45108ce11742318ad9005a250450288370c3616c4569892f920e47f4a2346b98afe19c434b86a908ba118c7eb87af08c611747eb83f90772110ca7683410d7213cc4c346b987720fe421f841b2af643343cf8b0c8ce315fca28846708ba118c45a91fd0ce21ae456c8aa51fae511c58346b98ce222ec45888b523fa15fc4a084630c36571c3ca92f90cf618bc5809447153d19ee32c86b90cb519c645d88b1128200b4a28846708be11745028a1b142e186c317867b0cb515fe4a0802d28a211743388a1b142e186c317857f116a22ec8fe88b12b8e19643ca85b72a0a284a35cc6e90dc519ee29186b88ce3250423192710cf6251c3ca818b0c3611744a2892f0c5e19c4580826b0cb925164a28910925f117432c826b15cd19ee1b6945108ce2b64497867a928f186cae3896b128b22f42bf45b195ae1b8c8ad457f805a0d842d8898b0afe25141a084f3130125161b0836d086e51440118215081e062c9d983952b865c043ca80012472485c33d97531c3e0d044c8457f928200b4a28846708c62b64502861b0c6249c49d986e30f2a15fa2d8c361005a119c34f86970056008c2d88a0515be0854207818b0fee250c9c183948b6313cc1fc8437005a16c450f89812af60d04b6189f48b630d8434f86970056008c10a840f0316570c1ca80012706485c4a185b11501250e21795d89283117c2b5492f813e4e32332d4570f621992491c63128ad23ce233872f1561238e1a1923691c300b450248c7814a3dea462c7af0fe9216621393ce906f0634b8f466386aa2592233c467118e129c462866308a620da07bc94110b203da463c45d118a117c86948c588ce128425c84b308be114c87248518c82189c339483788be117441b91bb097e46da41bc4ad094e4702375c5f90889119e42880230056119c24e80a50a6a008c01586eb106e1a5c34f88c5093e000422f845d1c1246bc9c1828b22cd231634b80230d3e0004015845d1dee46a49c1828b22c1214622f90e2906f008c34b86eb04e200ac233849d014a117c22e8353231614d446246eb88be438c011802b093a119c052845d10a220dc3758149232e128c8c2483790a2008c015849d08ce029434f846108ba2384463849d004600ac23380a51bd605243b3883691c3127442880230056119c05288e11bd605243b38ffe91c3119c24e869f0056118422e88c7918a04fc3ae8ba2918b)))) (q (q (ReplayFast.packedGroup 6 0xb3e1678665053e392a303d229274d0b3e7338e790ee6399c73c82cf0fd239e430387e30bfe183433d86c50aee1fec7608ecd0c2236bc75d85590976350a3fdc001118636cc14b8da68cf700043fd8255119e19ec4618da6919f0954afd47fb80461fe43fd87030d59230e000829905463a12303c00107b20f9c30342cf9cce39e400083d907ce0b3c303c7e3072d0b3e73c8e670c0e1fa47fc802307b21fe446180010ff60fac2ff87650ee21c1c38182ed119e160435682cf088a00bcbba46079cf225143ee8606928b1fa473c48c38fd20db43f188c3009617fc30687dd0c0e07f40af81a31ff215da308c0011d723a041bd8ecc8c0f183430385ad266618443ac87710a2d230e00088c31d0a3a4c1be8e10919f334c52691d91ddd230e715837b06fe386a167c001059e3a046f282d51d91228e2018c7a8e2b317c6a496e11afd1c4e60d8c950d775b84656467b852e0a0c74c462da43e262a168c0770d2649ca167c001059e18b474842cf85a20b3c6fb4665800238fa316c2d31bb916460a395ee8a270f4422244ef88320fdc30e822510e611fcad4446787762a7a231d51723f6548a10dc02308560aec1b092172b16086c1eb968f006e5d94b5e4461892a4d8a22fc3e307aa0e52225c02301ae4c32186d0571ed2078481d414380463a3401b80d1033900d65fb8034827b008c36687148073008c4d880388137007c98040359ad635bc2dc8bf8806314bc27b402d87720cec22140238062118c18689050046026c01a8143149204f40168a05128a2b4c30c865b1b7e19ea186c02d027a112c22f813d136e026c01a8afd12da248c3d891f908c2197c0d496110836050c524823d01d6008c502894515a6186433d8911117a36844cf9523061a29bc52883472d55118e225813c88c3008c0a1813d089628c2011c023028628e2011c023136e026c01a8afd08c624140a1841b23f229242304463827a119c2f385dd013600d40a18a490c3619ea186c9b7011b106c015c33f2a05008e23385b5013600d44db8143061a117c01185230a4a261c30d851b01d65cf2011c1430046261c57e809b006a26dc23385b51459008e04d8035136e2bf423385b50cba24144b691f90836050c5248213047a197c4d3952301da008c30c8462804706a44db809b006a2bf449187b1027a119c2f385dd093a117c0158023160229ec2c893a9014a2a6404683b91f45118e09e84670bba2bb457e809b006a26dc0a1813d08ce177420d85b50cba24144b6846312461b8452485411232131e3898731114624da230cdb504791176291975e88a7041ca654143aca204f609e803528a2144c09e8035061a050a09ec02d12fa16d42338461027a28140188a1f0c361c2c22e413d92fa16d42298aab0c3604f222ec45f08ba131c276413d92fa00c4461897508c216d409e870b098f148c84e44538f2a00c4230897d0b6a186cae3896112d225b445884530c5a131c566445388c225f42da846708a6117c015802308ba196c291866509de2a02332c5230062119c3328d9f15bd11864be85b5005a233c4e68a030b7a170c0188ac5157e2b240cc8aab0c622a1c3ca83ff0c3620044b0896923f222c432d830d08be118429186bb0a2d25f64be89b7919e2ae235dc6430c961aea4bec97d08a600c44db89ef0c360d046ca89dc92fb114c20d8a2d12fa186c586c3f9156349e4341c911117a1a0a516c34113eb186cbcf49dd861a117c23089dc9103187493c88811b79277632c865d0c5a148c28b48c393de170c586488da03e241a382c2bb068a0c9a352c3f30d4919c68fc896d0cbe19c4a2b46bb919e27345648a2d1b2e2b12352c3bb087d1a5eb9e92e50606184a237c64708dd114e34b846708a61fa429a88c28d2f2774467869715621aec4678031159228b421089cd061a117c230852f2bee146c562861b01d616f474d46978e0a1a5c518830d08be118429a8da10a2e03ac3218a810c365cf234bc30d08be1a5c29792c48d2f186c18686a50d2e117c22e852f0a3622349f687270e1613c409f877c911b117c186852f0a3603ac4fa8b112e7919ee32c85b50cf51c1629a87048287148c0a14453911a114a6dfc30d08be118429195f49b7b0fdc3594dbb884621226dbc425068648ba6dac0eb1b430c3422f8da09b63109c7da4dab81b60baa467d419119d368e29d8a769b4314d428d49758b6a119c4ba4d9788423bea279c4f321252c5e4128ae78e161fca56dc285219d2a963f49116919f2a94467882501561dd434b802304e200ac29680a525d92b36318862f162d0c960858324954b14d44674a778e161e02520c40b2899233e35286970e4e026c01a8adb119e368418688251481233e56d830d08be00ac011845d119e3e6c8e791c3104a29040528acd094a3f12467caa515b600ac0118acd14ee0d5405288ce954b1c6c1868aa5104a1dfa552c0230d2e09c4842802b15b60d540528aa495b70c3435286970e4e2094a9e4aa586961dcc9378fc9050e45aa53bc30d0d4a1a5c9544a6b87d62b6a520c3550efd283625484c31f55279e4118674861b0c344eec09b0069275630f854102e640a2231d47f101618d4520430d8c36118c6cb830d14d5118e50684631faa109c3b08aa4827b16d4233813d12eb2b4c2e189d48ec720941c5430d8ec60c3438284639b2e1ca42318acd1472) (q (ReplayFast.packedGroup 6 0x4542083c25504ae10c4083497b8c62202a486c71b29ad087e064821e8d53170c56946798c365982135c67904d6277a33cce0713562a522d5c96d114e0bf440545518c36377a29cc6331359041e083832088fb095c12c84091f0e0d3ebde83ee84d7270c0bc89b881bf0e7c41380df25ea0e7c06f847d069e514c34c802100661aac129819d0a721ebc13589c3138226044ef453988fa1a6401086250bbe4fd4301847b88f615e2135c0330042067434c86ab0f5e09ac4e8447d8a724b7a135c699004200a424e808f014e11f454440df869e0e7ca298699004200a401986ab0aa2102c0ce826b0bbe17a43d780a313a211f454480df0116264206fc021005e037c019819d138625ec4dc85ab2d9e277a135c03328a600841cf85510816067441386990d561aa43208de327ea19cc33c826b138626e44ef8179121909ae1358a95142205bc48646a9873e514c3544551873e209c9ef434f873e209c1a7942b0aa10d3e1cf834f0812008412b8253005e0d44b05434f873e209c1a780aa873f514c567839f1332512c4e48a830d32008401986ab0f5e068c70f8aba873f514c34c802100661aac548839f0f5e068c48689d902e62b8a486cdf7208d0e7e548890d0c4e0fe456794530bbe51a451a897b136a0e7c1dd94ed08ce22cc4c989ae946b24343139448932718ecb93490da8a61a6401080330d56067448687af1c12264c4ff8a9502e2208c8254993932605cc4d5c16f1421264e823879f161215a640d85689323264c4bf89ab02de2642486cacf28a618942ef94692896264c4bd897f1b2a26d21cfc0210066514c1cf85df0346189c2228411004200cc486802f01c6189c22283d11dda28d2712c82325e90e7e313839f1306208c4284acfa5ba1a64010945328a2177c23e803303461aac3d7811d0052028c411825313a22a2404592eb13852a261298f6b1ea64ba47ba855f15292746010803303461a6435587af13a22a245678e1f82e626422a8c63d0c4e4fe410a9453004200cc35593f1034624342a8844507b21044940861484d7381c1354e09a8a638244ef4e1d84aa094c84990a905120a0c8838775217d386e43991fd06365a8a70cc25504b24dca6fdd50b24b51aa612a8029006609642118dfb0d51385e002820a94ef47f443983ff0636484c89a466f8e7e19ba29bc53714ed1aa612a82590d512c265088d951611002e40d800a9c2b106420d8a449c27095412c842d03b21f441db4e118836382e70094469c13270cb7089b89c0f05c40b989fe9c0b073499f4e0387fa5b7a700c96b117a1a926ffc021006609641298397072a1eb40cf4df384aa09643e883ae9633291432f8b1894bb297408e8021005e038c6ff4de99bd237ca6ffc25504a63f9c7f482851fd937eeb8583ae9bef2a443cf8ae294bb030c08e869904aa008401486ab04a637dc7b19799014251eca4f87af14ba2a44571898184ba260252ec6990d561ebc10a8a4d14ba0ee43cf8a4f1ce2108c20592249bef37cc6fb825504a641fcb1982d50ed2432a6fbc0c3023a1a6412a802100521aac12992c32f320284a3d949f149a1ebc52e879f219937ce12a825320fe425c14190aa9bd309541299763212916ae4dc80c9138104f621582bb064e085420883ef06ce0da409e80d501ba00da172cf3f0b560b947a6812b1fc1218609b88610cb5379e0588b9491eb23d411d4de593664974adc4de3a7ea1eba6f0c61f1151377620c83392ae226b26ecc4312281375e2dd85250cb9374e0d685bd2971240e08489029ba31ca428d4dcfab9a146c0d487292b5937362de86589b97192c6e4d2012c1227726e3c62f15a537162a681d10b5937062de8f229b7f0fe4a1c84409b6b0fdc06495930ff920fe31887058c3220fca23413d857604f21a2c2bb0e0a0d1409ec321244604f41754db385760354088947c9b5f03dc39846e987ee1ba46de4da782ce49ea6d0c57b1bb215da6cfd1f90cbd203e322880e9b2b106c6a4c3f30c465b7a669c41b1dad23b6310817911d92fde04e8097006d2c469bc92fc96031f440e6961088db1b7435a84a30e010106020846c8a4f12a429392ad26b9008e05b805100452bf690089a787a208c234dc69b06c21a7434989a695db0cfca9694b08ad31f2c993435fa52a15a43d74127a1e2405c0938f7682bb05741af886703712b7e38780b5025214a445088de95a7186432c417bac3605ec3e347458a8218bc2ca43e787ce0f6400083950f5d192632484fd0e8a1472011c02324052b36011919e803b008c00e4ac980465ed2562c0232f412afe01194029573008cad34aab8046556254cc0232a812a1e01196969503008caa64a7b804658e215cc023057129be01196fa94bf008ca974a51804655b23a3c0230e8d29260118a5e8e6b008c39a4a39804656d2518c02326b5287e01192d4821b008c08646538046194a502c0232ab9280e0118e3c93df008caaa49dd804653824e6c0231d2d26de0118e489363008ca2d49a7804653f239bc0230e6d267e01194f483af008c0eb4987804649324bec023249d1eee01187ba92eb008ca2149458046509a467c0231d1d230e01192bc8d5b008c3564037804600da440c6451d05004e00987a082830504ad0485780ae4e3a3fdc56f03fe215a307c61b0c62183a362c3bf110119ee2a086658c3e40a2308c04f08f1) (ReplayFast.packedGroup 6 0x94c3e3887110f625ac904837306f6229c17c907a834b046c17e410781be1f6c55a832d0e36095c129810713b2282408d825914fa137c06182eb081a069212cc257065a094c4ec825885fb069453e4259882e28241fb82110e360954129895d04ce25844b488430ab6586c548837106f2229c17c82fd224a1d548904107866a0d044c740df81be2ad43ed82551b6e0d0c31f8aac81bf1f6c12a832d020e096421c8699141210447c3871b060a037c4b091f912da0efc4f58993075a26f234cc2590ab60ee4548425984b20cb434c83d1082a3e1c38d82668d33095412b832d285d0966350869904aa095c3558259065a282410a84111f0e10ac19186530c7f1d5473c4107820e1f6a017c021005200cc01782c50c3a4ffa1d6c25724a9037e010802900660964129802f0ffe5bfc3ca861b072e037c9ff410784ae0cb41a08107060a26d41fc897f24aa260a083c25704a60cb44ec810707ee0eb2083c32d04a6095c4ec8107131227c4182863f148a1c4452189710c62515c3d88e1893130cb4129825713b251144bf8253065a262450e94ed0e2222d24ecc4111b55262612a825305160a5c1dc8e7d1cf6485c553497f84aa094c19689d912fe0f4414582971f0e4a743b291248fb70cb44b28a4f0fb60cd44c48a4b020e0c145108a63085627624bfc97f29d9276612a825706460c843948b52860708dc181947e93870954854825321260c0418490bf203204fc1438f7893830954854825321260a0c85f499187ee10643198a650882048cab7430584aa095c182447d84aa094ca9a8fe6868710941a1847c90370fdc95f481388365c423edc341067a293a3adc48d16211a4620d841714fd19be2b3859a8867095412990a3211a0a24881430588662642179c79d0f321a420d2ca090c3a2a4412a80210066094c0d281df02de5bd40ce9035050640da0d2c66f152228241fb8253034a0bcc70a8e1b116a1f6a179c42f1be5069612a8259034a1f2c21783ae834b19bc5048a91034a046c1fb8e1505e627ac2f3875b148a066c70a861d07ee094c45988b5117647e443991fd11622c6411e91e72426196c0d480eb02ce148c70b42f3952228243378e152dba066c1fb821104aa095c12c82531246202c3d887db116622d48fc887323fa0c6c8f387c7242626bc4ae83770186229c16683af0766386453b911b07a206a417983050cbe31ca3edc3f70eb70ee421f466f952228243ad842d1c2654ac33787b10fb627ac20d96dd12451f6e6ca874916261afe43989071b8119be12a8259075d0e7e40c8ec684d716ec79141a58d321aac3d78a09073e00cc01081a50cde2a543ed826b1386479c35f88731536241c35486331c26288a3edc7db0eb6288a3edc3f704aa094c20c86331f1610fc220828b052e0cec891904d149a15744ef466f806600840d2866e8eb7095412c8ea68cdf0ee4337903b0772094c83f83b906fe0a0c90889ae8cdf0954129911b209e45721cfc6990d561ebc0198021034a046c5048aa116061e7c0bc83b920a1046e504866f086e0e7c31f8dff081a0f4408d825310464a343ad8a63077e28523adca09023618fc21b839f1bfe0f444118437073e094c9468af9067628f2337c9d90c7f046c2eb94508ab710342ad411b886e0e7c3ed83d1023617ac6ff411b8eb627fc014802f138218fc08d881b0cdd1f6e3ad881b102918fe3ad8437073e523c40d863f004200cc12c825327e2505c0cf87db10260f441ca47db8fb60e6a4e0ca110eb728d421b839f14321d6c6ff840d1412094c51e83bf0676270251ec6232f56262c3ca88b51b4e0e6a51aca190eb60efc4f5475b95f2282451a841b086e0e7c129855b15061e541cd81672c3621c4439896d116a262c3ad87b11012502c31a8a3c950710dc1cf855b081a188cbd5948f281651e23adc32d086e0e7c20683d10bd6095412b948f10465e4c3f986770eb60c8a51ac437146a0e7a2adc25904a60e5c2ad8394946b18e420d862307ee095412c95af146a0f443d895da946b095412c825307660ebc0d483d104760e5443f81672d35286657c8437073e28241298a1588360fdc31189ab282a1ba2508c81f1d4127fe31f949893f715144fbc7d125f927463d892fc92ff22cc8fc896d1325159649b8730875b0fe421b825504b2094c7028ea7142a27c420c83ad14320e7c2b295b912fe28421d6c2551c0a285412c8ea713e218dc20c83f904a6274450895b913fe0eb40d48a34875b186c12a8259075a4b4c1e8842f13f627dc50e850b0e365bfa51ac419077223d24fbc25504b20eb496983b3085e27ec3d88a1d25460cb41988f8713ed277e30d841907f2095412c92850cb252e41968907035247f41d696ff07a21c6c7c349d18c3618dc12a825904a616dc32c94b9120e06a48fe83ad1002511c1e88795072e27fa2b2c2551c0a285412c8ea713e218dc129839f081a250cadc8395072e287450881670f2a187c2a0880112c2259c8fc896d11d64e9c2b2858d047525fe4fb825504b23a9c4f886370832187c1fc897f143226e62db833b250925fe4fb8255086e0e7c4a18a1d137225ac45e808d291e25fa4dcc255086e0e7c4a18a1d13ee096475389f104a6377c3ca939f2b5d06ee70583c9037526be30d95c69357596421f499987ee58f4b1b4993846e59dca3f49918e820c8a4c0c3090606))) (q (ReplayFast.packedGroup 6 0x42443608077007a412486793d521ce127c031820121fa011c9ca406391fe0292030c03b21ba127c4b7804791820a5c94f90bd260a0c54887403d84aa00ec7398e75008e160c031803d1eee260c03b804b266643f4937842b051e057c0fe899b27b60e8401b88cf24020b0430185f90c0a0fbc060822902860e44947403d80c643c401d90dd1ce6021c01e84b700d6418c030806f2122215c9e390cf00fa444c0f381270d7a0244425923f08d501ae377806a80c7011c37780631eee09c427284cf01fe43f2138c4d500c63ddc0238583123a1bbc07fc28f00d701acab04063808e160c4c184e9266643f42c0828e808f1bbc86780471eee03fc80b827121e2049c031803b21ba12dc02f803d11aa5584873906303ce2132138c0471eee433c15181e18eea42f207fc0471eee433c031900e815b1f8c88b406ba19e018e7398e75053a0a8c84890bd00ae4e5cb5a831107124852023c25500ee012c93782f7008e16040af899b093a135c01b811d01fe439c056901700d64cdc243404780ee49bc2158e7312fe424483193a90762018c24e84d721ce01b402340a5852e42f2023c03b21ba121c466923f008d018e025825500ee0d9c01b83e324de10ac739897f2122260c87e803b21ba39d449e80a701fe0d1403190e726665aa43dd944080c7120425085af1a8a0974677403b80c63ddc01d8ff9220900ee01d909100c63ddc052829b217a0a240ab90a6807700ec0f093c722250786052849d03c2439c36e80631eee138487e827120c6122c4698927203509c636980631eee00ec02c8e731cea057c03a81fd126a429c13882732792230c1c483a707dd07860318f771c1e1334052910480c700ec0f7910503c242448678e7300b2018c83189b303e70a448534063807607bc882931d21fa078484890cf03e6021c73981a9041a0a44853885700fa018c126c2a3217907860f7910500df0a6403790bc814b433c01d805905520a7c1498f772122429c51086d3277a064c139403b807644140f090bd014a433c12682a9053e0a4c7bb9091214e013c2b68a210da64ef4138827305be40b2126d0cf014a00ec88284e1075102960528f77007644140f7c2a9219d02960529091007644140a0c29f219d029687e81e1217a00ec88280a5095a12fc87382e121e1029687e80a5054e439a052c1e1217a388c88586d3009e09c4163803b220a029487890cf0dba1ac43808921123e24ac94f93031116443c80b831f0526429a052c03b220a1b7436981e1217a4cf47fa804f209213740a48141227e029480b90a700ea09347a4906283c300ec882805b854a433a01dc06f217a00ec8738e0f1eee016c0f0403b80de42f401d90f109b63fe492e8f7703c30a64848403b83de00ea08fc92d129100ee01d8523061d01be3b9911680c7006c04390fd202e4b8c7fa811f099616bc1478b2f0eea053201dd04900de01ec039807f00fa418c7bb90e7214e078401d84d121220a3485e8aa521fa290c257806311964ad2037c06f09ab2a9487e41ef8eb2445a037ce7309c6424402d90e7136a429c82484d51eee00ec0f784af117e42f40378063a5c63fd40318091025a1dd4878405b80b6132a45fc4e3212213547bb8e73136a0a3485344d59ce626d485384d5217a0a2c86744e78f5a1fba271c4d1214e139c99690bd09c60a648a38f7689c74cb485e84e305323dda273c10b201d134614190bd09a21356039813f20a913461438f7688db1f9c88943a985523dda0abc315221e1b64867829f2122388c88583a909c2135427390dd21ce43c40ab846c87530a7c8488e232216127418a910f07524d94a6e82c7124224ac4f543a9a1fa1bfc24e90dd0752439c27686dd029224d48538315221e433c14f90911c46442ca6e8921123e48fc94f88bf091641244cd90628753127426890f10752292685389358526433a1d4c6b5062a235488782f70db20ea43808ff5123e24d4398870d2216433c6d28a45853e4242521c07b00fe0a3a51ec7c506d20ec251ac7072d4117263f785c90fe9288e1a39222934f090411f85f9134d28860269368943b511c60f43d7843225d41eb46bf8d7e1d2250cc41b0c625ba2003c00721090d1621583d306ce0da44ba8344942f03ac0d495cc942b0fdc94247d58252262a322c6450fa928463e896a894131eb4b2d8de4940b20642f3959b0f961ccc39c8a870fdd280e1fb88b3116a47e4439865f03ca088a34cc42b0d3114de411853687cf1fe41f347458b6e1d12233c3f308cd215e000885693e3101cb134449808a11224f5c6b12605223e25a888e93bf0f6c7df49bd80ee580a3eac1cd0fa926d600093b6936700049d8499b8096266a4c7c6471b8926262119268930713ac9b7488b8952222a021c37f00850de61ee837892ff00049cc47ff8d8e5ab23edc3d914d5089e20082268d571014b6443cd87920f32234c04508d11a861fe92128d33574452f463f885629422adc643149110a693094fa8787103c56443ad8e6a2afa1b7c3c306dd0deea838d6886f30fac50243439032280a182c3690f250bf6b5588b285f31064015425991661a9212bc429103a4a320d2d5b926ca26ca083ca170cb1037e1e88eec805f1f6c017832d08125132017c0df0fb6095c129832d020e3e1c17791f107e2104455a8a910186282408d81a5082e00bc10880c304aa) (q (ReplayFast.packedGroup 6 0x1ab201bc003006d00be38d95a48007000c093802f1bd1049e70c800304aa094c94e87dd028100be0018965005e049a0a2c22b045a0f440a1c5f90b2d050600189c0805f0cec017412794d20cbc017411b8c4636fa067d107051242a2043c28522e100ce8da915f051244d2001c003069a29cc019800304aa094c854909313860a24888875d220d00ce019800306a60d3412a82530ec21db43b9811b028a11f4219900914e6033c184808720f5046e3b990b8810f0b5452a406b9e8e0b547ed4033800604fc12a825300d500a63198ddc804325b48fc8639010e08ea001c021104a000a010c0330007094c84982552152008401484f31c3a0a248799107223a4154874800321bd00ce0198af1156a1ddc3b9825504a6402c4d18a5d134614941fc88190c361dcc1968249058e0d1c3488dbf088259844598af912da1adc318880b12461b8438693030f0a24a4495882d1242116422d87011cc6235a08bc627024d00ce0199467023500cea2989a328a2045c51489c9004200a401992dd0baa028c5578ac103ba022cb0e4117822e189c320853113cd049e960877710a1045ea2989a314022724010802900664b74a2880a3155e177c045819f0e9a2aea088c1a92ce103fe0648ff6819f0954129908b21424054144830922021d7488440cd8c3636fa056d1f912da496c043d43b274d01862a285cd0b59017e03785d10c861d0c02f834d00c2021c38587750ed2147428d8609015a2a1c903890f2c0102b6129802104aa44742bf405b950e016a043c74300be018404385d1068e0d3403780cd0f86033c51a87f50f5a4f4407f852d0ede18246dc80ad150d03fe3bc86a70ab5033e06680870ba215143bb87d70a364df48ff8577091a125c9b28059118d033604385d10a8a190c2d492fd24d61fcc3f884970eee1e8c3d493d10ab602b601088c6810f1744321825500c60eac1d087f30fe25ac43bb87a90ab5018e2e887d1261d018602f83171be6017c1a6806f00c2123404387a3150e018c30487690eda0294b6c80a8814b424c88382a11ef1021e02f87d10ba2021a048d36500ae15f2043c7f10ee61fba035cf7b0ee613ca030c5d10a8a190c5e0405f8e8601bc321805f00d6042c030406b8ba21f44215930f064e277c1ea83e907d601aa037c5450ba2190c24a91bc80c31f44b54806080d70b0cb588653150e1c1c3f840618a8a17443e892fd059e01ac18c86430ba21f4498783a10a8a16a428484950856045c088805f00c22594043937b00de0d3a043d6b10e0e021c35683ef2f7a1822043c7070d5a0eb430484130eca139a037d37b0fe249ac36487a3075a104a035c5d10a8a1f4497e80a90c8616a424a805f08561d0c19183e305862a1c3c983790e0e3e12031c7a90f5a0eb49e840618a8a174432182150c52016c4be92c926a615e427e85a9237a23ea02fc7430066008434c405b8c5225f48ff404384a600dc16088c3274649ca020c067015e20ca01ec6eb0b2d00ee01e910500b600f48828a49007600f488290cf02ae0ea201dc03d220a00ec0f78f76807700f488280610086439c02090a7007a441402d913f009a00ec86e8ddb120205247fa9017124a43c2021c03d220a010c02dc05b2179010e02090a7123a56ec03b8255007a44146ed88d50a9e010c022805f009a01860a0909080bf01dc12a9369006e0734023c367291101160258581006e05842d640439bb623542a78311123a01dc12a803d220a16848678eab06ce00dc0268a44808300f449a9104807b00f4853804115b64242020c0431eee010487e93af007a0eca020c0431eee011c87393d904a6011401e90a7007643742da806120924f1c02f91130b0616bc35e8559256a01d40af899b119a25d491f804080c302b4022803b21ba433c88986bd246a160c030404180823fd2030c0431eee00f4853804721ce011401d90dd00be41240568da92225017e867803d214e010c7bb804721ce1b9c9ec87ff081a011401d90dd1cea4f1c889855904c6418c9ed93870485011e3ff93d90d8e094c99986ed2c2e0eb2022c0431eee00ec86e849d154a43f425984a121e2439c02290910a6a5dba022c03b21ba2a9487e84b321e200f4853828303c1010e86781f3007b00f43ba90bd00863ddc15190ce807b010c7bb90cf049a00f4824803b21ba010c7bb90f1096e0184867829d2122011c022932d25c6405c7fa805f015e0244425923f109e11ac066868108d101868788f770262049c99690bc808f010c7bb803d209207b486740438076437401e9049008a39cc4bf9091008e3fd40319017015e010c878812300c242f418a910f00de033c16a806a80df1b0442989311f9e01ae3b4910a808700ec86e80450ece442c16a8775217a37d4021885321ce24c4283934d221d010e16a803b21ba011489e8df50942214c87e88890fce010c88940639ce625fc848932d217a018614b90ce808f00ec86e8e7312fe4244360807724de10ac01e904900920184023932d063e0c6409c89cd223a24f405090e7093a13ac0df90fd20c601b4031406189d237aa023d017009201dc01e90f1008e0184873933309ae4d040534061a0c6019c01d90dd1ce625fc84886c100ee00f48248481093e018c87e84eb00c2029a031c28f122d0186739897f212200f482490cf041201842364047809200ec86e8e7312fe) (ReplayFast.packedGroup 6 0x116432b83cb123219641e3890723fa20047268e5d1ca613241bd925d1c764ee41878e0d06fe28921e5c3cb0afe154c30d863108b6116448c860102ce1d1c542840f08aa115c7268e5d1ca608ac26493c28e8f186c31883bf0e6d0f2e55b861b08b611643188919078e196448391fd10020f2c76b868d0d0e19fc3a3894d0f41180622a845b0c32180456946ed8f6211a2187c64708aa115c42c8427200602dc2cb830f00aa435c2d090d28d8315142e894d48ccb581c131448182861994286848129362c3a240c481293654ac51f466582862c542868b1b09025334523465788b6116410986331231185e2a681d103064cd2302c7391101120631986c0836b21ac4ab87b88287282c30284810c2e050c36e862f036a1bb4b288984836b185c0ef8ab70c5e005c006845b0cfe1a2c22b83f90dda1d3409a8905120e23bc8fe8595100606d4433892b0e4115661a3937a828714345798665134a185c0a185251596591457d85590f62139e2f68b16828718bc22d84590286195c51b4143a73617e4801845508ae050c21392012c1206a40de80b709ce00dc02a8ef10a123baa332c18b031a1434332818d0312185c22a845b08ae116431789191cba39343dd8e528ccb20cc58246578426195a2f9c411045512063028481293e17cc30bc50d0c362bca2f9c50d15e618bc37687c28ac306fc0e48310890318143d185610c2e17c42f9861b241e12022b0c56102fa06240b3845508b6205c2b188e711de1f0c0c5850d0cca20ce2bf8aa28ccb062c0be818902ce115c3a281a90cca1db44d348178ede28ea2b0cae50a1a2bcc317845b08ae1f0ca3d856111e216540d481450afe28922b0c45508b623a42b0879f15251f0e06b80d1146e0a6448147a38f4618123ddc4c908f11e8e31b850d0f46483c30b86ed15e51e8e31b82130d8212062868b0509022a8a3b7d4cb0edb040c07e80368ccb116c51d866514491b0610986c08e9b186c22d8459067e24641e592848d83116422d861b123108fe218810d047d15fe30f857e8903115422d84590c3e1e7c24046058a1a1b044f289bb0c3614344f2862f08b6115c30287b10b262104484850d0cb22792302c50d13ca18bc22a845b08ae18144f0857f138a103c3a681a90e8a23c447485630ac2059c3acc795287d1d361b0850d13ca0ec421686ed137d181628689e50c5e541c4e2873513960ee43a643c3820610b4314823f2402073c302831107861baa081c10329891bb622d8459042624622acc62f08b6115c2c9855910820f2c4b946c18dda06b436089f3085a573a3a6c61b0e6f0fe439b46c18b061b7431786ed035a1cd43a6845508b6116430d83f912321cdc3608e4d1cba078c2b78e0c8e9b06a4515842d21051d1e1f983bb0e6f116c22c81070796246239ac40b28ed1bbe43781fa8ddb1b7422b845b0c5e1654420890902691bae0ab93288dcf10b41a143158816109c18a46dd8a1a2bca360c50d08aa115c72e8e530d823932364c82513e1050e213814327351b0626485ee8d630d5492246ad835223822acc45b08ae1562353c63d0d37208c9f84691ac36188c456468195ca539c4ed46758c4e50c2329ca3729ca276a273c45b08ae139a31fc95f0a2a205a030c63b00c101a62ef80688c1313842fac58d274d17363e884688b630b3c30a4589917a36f22bfc45508b6511c3cf92aa8aeb435c3088f708a1b1434a28456d8c4e50ca286c5df25ba1754411850c8ab722f4a8b455988964f12286c45508ae43a486f850788f211dc00d962e89e705f414d44eb87ee0eec2b9923089d30d84a364475891a0e4ca9b95cd0a9615343ac850d050611d413144e7889623c42ca44e58c82189c33a44e389fe13b427a804f03ad1386109845b08b217dc443823a89bb123499095f689b70efc4cc44d7a4b608ec20c8ac689ab163495144d1813e081a267c68d0d0e25c43de93a6899b084c22d84590c72373c6f080eb099721fc11b448b891a373a240d3fb11b111f6323941e83f702241de81fa85b71e546ef40e385b6038a236d1b51fb20a448b8405385760f4c1b382ed1446014c01b446b943a305a181d1f912da0c0a001c06f0c520854246800288d301bc3218629042a17442a285a925fa000e24b82cf259213f427f80028897116422d88a88867170ca23866512d217d445886a887d301fc48d43d7a73e58321e1c311203a03021d6c6410542165a1d5c6310c6632f21d4d32b0b8616c21d3c339250d0e861fa8812872316342c4906c8713379c6a3434f882208c2189c5eb06250d161a2834f175e05e45ff434f82de05cc62e4345988e2fa40b88d4282731e142ba405b8272580a001c00300b5011600180448687000c6e5432780060f5a191c0031409008e00180228633000c5fb413d800604f218bc0030d350c560018dc88437000c10d43118006112a187c00315990076001801c85c3000c1e142c380060eb215cc00315550a9e0018a988547000c54342a180062a0214dc00314f50a6600182b8852f000c537428f800618fa146c0030e8d0a26001855a8507000c39a4273800628e2138c0031461098e0018a1e821b000c086425580060d0a129c00313dd093600189dc8493000c4db41f3800626c20f7c0030e6d0786001899e83af000c0eb419f8006261a0abc00312f9052600189748283000c4a241278006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7430e8633115625a4a1180bb0dba1874319845908b608442da857d115625a42a9895d01761b7430e863308b2116c10885f710f60894061825900122adc009841d14ea238c4a0827514ae0b5440e9092802702ec36e861d0c66116422d82110bee21ec11185b509c206a40f2820913b5002605d821108b2116c36e861d0c6622ac4b492090896241c2fb887b044a088c45e88870d1e1a3400486870cfe1a2c20c830f087e004cb614259802e2bea120c5b501bd02fe0b384cc802f005c36e86310176187422d8459042224642da850d10f602fc111816704825c0451b42418176084422c845b0dba187431880bf002e143443d822302ce534448c85b510fe37ea05fc4050175005e4ed86dd0176187422d8459042218c448c85c30a1a21ec9188017017e10841208a3b04b22a5c0ec84ce848302ec36e861d0a1a21ec1e0822302ce005c2bf8a92817f116c22c86dd017653444b8863110121ec430e8211115625a4a2c86dd0176187422d8459042218c448c80170b6a20943f740178dba18c405d861d08b61164a688907042224642da837b002e0f844e580bf1b82090456143e18dba18c405d861d08b61164a6889070cb6084445589690a1a21ec45a868f0d1a0024343867f0d160fdc20d843f23ce5e0c220812f2412200c227801386fa2b5c009401786f6143443d845b08b21b7405d94d1116a18741088631123219341fb841b087e479c0f88017137d0dee30086090c99005e36e845b08b202ec30e82110c6224641f0801710da0dea326c6dd0c6202ec30e845b08b25344483865b0a46084448c85b510fe25c4515947f07c208dc92d93a70e522b0c07581a90c7f1ec406f46098dba18c405d861d08b61164a688211123222ac4b4887f12e2248c3d886090352073432f8a3f0b7628bc90487952a9d182622d84590dba02ec318850d10f6479c0b3861d042224642da82088c035cb421681c5156e1b7431880bb0c3a116c22c94d1120e196c10888ab12d2143443d88b512e20fdc20d8923087e479cbc184410f6204bc424899506fa26ba2bfc7ad1281143605d86dd0c3a084422d84590c6217da151c2a30fda1c1cb59812689bb1514b8144d7839a4cfc58095bb00c5133e3e88dba899b02ec108845b08b21a42240c40b27bd11f62a6803684831514a6a41978822036c11940238452065c1208023049a01fc23e40bb8a1a02ec57944559c025bfa05dc0bb14150f1e2468b00873f3dec7c2835326c9096612c85c3073d09664f085bd15fd050e29180dfa97a53c205fcabd0b86272a001c469000652cc1c940bb828602fc06f80bb04b20f1c2e185bd1616095c57f43c793da278412b839f8b6e278a12cc0bb0c361a34343825913da272c4f085b713c61f241cf89bf0c6600ec3db886d002d0e7e3e4839e84b3170c2de8b0b157a2bfc3e48259073e28ea12cc61b08b6116410986330832235c27088b304ab07acbce40bb8176102c12c85bd04aa173458a4259881627b412ac81d27bd02ee2da845504b20f1c4f680bb13c616ec12a89d2878f16d422a85c70b7a0f1c05d8ad504ab206412a847121bd02ee32680bb0f92151431f85a8878f2b7405d8b1484b3541c30d845b08b20f1c52389ed158e2aa410986330832235c12c43c7aa0e0f1c30d845b08b21324109863311ae112c459887f0902272c4f1865f0b1a1f2c01d44c9937e16f451f44818b7a2b0c54e83bb2f390f1e3e48468870b0fe430d8385135d0c3e319861b07f2106432d8441025208f206fc143017e2bec06f8ae50b6e2bac06f830f0b6e186c346868711e61f2401d87b712b24d1c1e38633146d0f1e0ef8a37002f005c006841903721382187c30f15f6095c55b430f878e289c58a85b71615037ea738ab7031a186c2da80df0c661064a8584e081bf154c06f811d293e494c22a8afb146e257c963881900aa437a05fc61b0286115431880bf15d616f42db848107c22b9434080df2a0e494c0c68ab7061e2a4c52b841b1c9a383419f82750cf20dfc71d40df95ca28dc4d280df045d12062de89da87c3116c22c821327fa108430443cb947e16dc51d43c7958616dc55e430f87f2106c318861b08b61a1c33f868b08b2235c45488b312c225c44c595171006202c19f87312ace4c0a05fc0bf0c62186c22d8459061e08bc49983d107e21e54a63880112c2235c1098a36861f02fc0a18ae5299a0c3a103c0b7040e22540248036861f17040ef86310c3616d4187818b078e08240d48653084213821e3d20f0bf217ec51b8631100e186c22d845904261084454897110fe20243d885ad0352135a187c6310c360c3c22d8459151628bca23821328790c3e318861b061e24144b0865b288e148c512848d09990c3e22d845708b20c3a1bdc45b08b2084c45484ce817f18c430d81430b6a116c22c89db0b8e170c2e68ad1299a28ec109842111ae2414318861b08b6116432d8523017e22a44b8835f9012202c3d8872909b902fe22b80be861f235c05fc48d1ca502ee32395070a8a18a410a80bf23fe11142bc822d0f520f441ec847306be165c05d81d6817f191c2a28185032e090405f81d7006e124c23e42418c8e151431482150482480457e81d707c24d620a1c1431416120436e861b15d60c3c1bd94cd0cae26fa1bdc6310c36116c22c89190bba3972187caeb0c3618c422a845b08ae) (ReplayFast.packedGroup 6 0x8dc9d3925b01d61ec40d4851b06564b7448e474f8e6224e436e474d8f42252c346474b8ff249b23a3c8232abd1cde20d8419198113363c287bd11f21a321f0c92d0db901061728b9902720f84266864d10e622d4a8b8d268013002402042f380120bca0bdc00902f51c9e00494f88033002400c46e7801220aa00ac00900291b7600488da8d230024472468f80124c8a346c00911b91a2e004882c8a6f002441c44cd82720b945cc8823099a349c65a84630ad23622266c53109ca318a1f0c4cd1732208c1f085368c5b0af415045378d4e349c6c48d81067218b4b1b44cd904651cc63143f18832105c64642ff88220142172cc03099a358c09c8c6305fe0d2c4148b992832039431e85310e8614dc3c0877f01521c1c172872707d2479217fcb990c46349c3458cb501e259146c4823710fe21cc918932b2c3619346a68d8102ce102417f83f08d1720a45cc84270d163ed4346468b9052190421389f11f6a4fc407281a10d163f92346c0c919ed1a2e0b781711aa51a1e3d287ab05051a060b8916c8caf1ca47344653825e3f8a2cad3c3106244b2266d4670271126620780508743188c91841398272361a1a1c42d08220d0a09ccc030932133409c8b990b2a0e8429185250ca6186c325811929de1d0c9be85cb0a3635dc67b851d09220cfc27f86571b125eac4fa87950b6a170c6c081570af5195e40386568ca72e64329952b17320cfc16385250a46349c6c48d77082e545c31880cd11661c6c4b6867f90161c2c39497368ca7194c19c8d268ca754ac004861b1a4e362457484172a2e18c4bd580cd11661adc4b6880b10121cb439593030f0a47ba1d0cb990742194a32bc7431e3636221d0c33f0c360e84a958d888ca7194c1fc8b990c3653bc1a088131e3e3412329c3f91732186ca9586571a0a194c665465797320d0420883f91732186c4098d352a2e22ec458865d0b861b9c6c746538672204a2cac4cd1ac5138627f9622899f0cfc1d04499980613345cc8139099e54ac63182c71ac60d046c4861b2dea1014318841b2f5627d44c592bf019a170c45981f10d6e25b4ad893030932248a267d52b18c6091430d8cf7099e34d48f48d70899f54044398907116a21dc44b8e870e3a560c35b8871099e032420282110c62262c35482d71a2d133632985951a661cd45cc8c0d18da02c46ab8623246221dc44b84cd080a032419982b109c116562ca8653848a04e2326d50119ed1656b22813918065064412848117321b242ca863118c608442028cf72a02560c74380c9298221c443b86b70e3a170c44b8d2705af00244b68333083e0ac4453880b10120b5c128878b0e5a0dd4a8c45959a6a31bc6828d5906661014a8080c9056221dc44b84e184ba0b5a1f8c82506a21d3a09ccb9907e204e46068cbf294a35bc0588d5707760fe420c8d930c72118cad888f50d4a34cc39481a9116622e421591f912da224411b93a701d61ec4195827706820224155825d1a060aec1a3925682730fc427094630272300a046c0090c36106419f808d1b7e598445986b70e3a25b4491947f0f0a1b8448a413997320fc42708cb50b2a066c09c83471b120b1c5cc86010a461824354864d01d604a47e89291131622cc8fc896d137a264a326c4190c3608dca03887f23f222148fe88b312ee26bcb7f86a528fe1e1435b811fa606047c3d041399b12186c20c82f70c02182409a8cf7067e02346df966111661c748fc896d24b6248ca3f86e10e6224ec09c4609920a24448fc88bd0faa08da300c34114c116561f88d628aff002420184210c36196c93e8905120e25b48fe93a71bbe200c3c286e10d6e1c7448a44e1a94a13821e5c819079513865cc819b196a15fc270459387f200a2270cd7107f213822bfcd2708c6358a286c4ef13220484097974c89c334d46ee8d70899f0cfcb9943f187e2361a266d4191a050fc61f884c98696259222cd22b120d0fc6b228b990e6a25941a88cb507e22ecc5f08c0f17a6590ca8043f192ca0d4465a832d07e234d46378d0501e2022442d43f18c36209421193df08b20f4c1f8840727ce115c4388c3f2462343222dc70b1aed11662108631199603c404494071e1a3a6c3d885250b6a2c5c67744578842084ca9180f10562501c3d8959680a3189c9f0844500a20eb621683ad016e4502227c1f300a50c4e411831288970cd44c5402f8c36183c017861287c314c41e5d2b70e7e1f043a581f305861c1c3bc43c1866a11021c5c3312515004e20383612696004a048c26d27a202421bdc2bb0856485c8fb95270fb609fc0f942598c4621c44b08ad712b906d6004863908420fcc22088b312da202c40486e10cf203343cc879d26a102fe414838a81770f54b83401787a24f9a009c87f12e24e9c92d87b1035236ea006c3112e35002600b8afb2a56002436e800d00260f2c26480170646291a009c00900250036004800d147e004e00b949b148d003605d8009002628ac00b86dd0c3a1a34006845b0d0e115c3178f230e6e241448388ef10e616542c991e7036a3a2a009c0172c8a2bea004c0bb0dba187432b82590dba18cc05d861d0422116c22c8013080a17dc455844b10f625a448392091006113c00496451579004e36e863301761874108845b08b222ac4b480bf28b2004a05fc6dd0c6602fa009c0bb080a02ec108845908b6)) (q (ReplayFast.packedGroup 6 0x47f445e90f511f603ac1708b8d135e1b6c3e8803a85c31c2c2ec82e1005e23ca170c5d92c0e1f4417081db03a6222a170c5af11ce124c170834e91f7038432c8911117a24148fc966b046e00bc5a5484587722112017c41b13160fe48ed832d0a4600ba479cb87288e2dda376c6ed25f923c6117834e91cb2394a5b48e78bf64e92472d435126510ce5988ba1170205cc5988ba108662e02471c41b0d490b7e16f846c8253238c09481212009238ea8d9194885353ac21448dd8fca0e6246dc0012bc92366a56888f14b246da22ec45d12ed037606a80dc919f098c2a69353072523362928d7a919717ec2a68d9c918f12543e685ae917f05cc21948ad8b82197206ec0dd03ad18363069165059d22062928d5c8bfb17f406045a992ee214a2cfc1cd27510e9ea23830f92c225a44b591f9116222f4187435987e60e9a0e0c1cb038109862e0883e845f0354130413d8c860e4ca5985a880231734008402987f200a402f8be480230d6411780111ace09543198215180e04f448291f90a72167a338c1f305861c1cb0a459f84a634aa12ac4190c66301c09e8911117a1a946a8413d8d523612008c3590022000e2e88545000500460088359084218cc2c1861b027a16d4b9e86591dae184c078890723fa1b844d796ff0f0a167a09ec359045e004409e9607042a22b430d863308c6095430486a904a6349212ac6332e9a196c482891101d647e433888bd0cbe095444048ad8c3610442c18463112a2f74291852505762ff41a38be3091a1c2cb1584ec827b186c2108633058e160c23186ed10ae16d42ec94b92e7a196476b8613059e06a407589110f621ca445e9363092e22b43528d0b027a0cb44c548ad8c3618cc32c890723fa2414b9e80ef0842222430948578c861084319860129c622cc48286a50d52352a376c4110bf615341a7844501ba068a300c61b08c618041f08bea8c03160c30d889480230d64008861b0ba2180444289770dda4e9a300c23701d61804291852509163572300c6330cb613744824011845e0d64af58857120a47e44b68539046e496c9d3947f01d61ec439480a30022148c292851b091a3572051d5eb10ae21ac4834011835208bc10a96072c2e22b42ec860126c6125c05188bf011600447bc48bf84a63442456c5af110212341744881a1fe43ac3bb82f500f25baa300cbd908c22f8c161422f86b208bc44086010a4a0f1c6bd48819ace08be1ac88810822212c163822f0c36118c2ee81df0b062254291852507c23504685848d0e864b14b25953703fa11121f0c42107c204a433c81b50f3e2b821f0c237280e21fc44291fd12ee26bcb7f944728fe1e143ce870d26062b8437083e0912b18cc98c865b2e9a241448380ef23fa2222445c8c309c200da444c96d274e47e432f89af2dfe1e1435b801491030d6442585dd0f6e104411788810a7208dc0758d1305761384443c7d12e4a213c01b488190fe21ae8fe88699ac2511c69d435990b60d64a668cb910d21514a8385d1083618c45e18c970c360fe435283bb1166041c4b685c71246274465548698c6208545e188671966325c3548253122222f4ba9898a90cf210420d863107e60eec08385c31965216ea668ca090b30fe440948578c6219646b085c317e5214e2ec8664908318646594359882208bc42588412b1a0aec2ee87b710a632a465e8c9d07f2511c3cf834712ce22943e8842b2e4a37b41ac8e4090a7212c64b8411045e32841a0861b2f5621463cf8cb2870f125c2d7435986b20e1a0e0c1c1006d0e1e208816702fa0e1c01b825b01aa0baa427c1c102fa0822425d6071095213696d81cb2a6d212e0c5832928f6035401b81cb2681008e20886290ba20d3c011844485c3035417046658a5a0d7a30bc6170cc9211619a8b6890831edc41c40b78bba1edca6481c72c22263c97d807f0bf600dc05b834e9073531c1ed94c9038e043c14d84f3291111d62968474906718cc4228538905b009c00d81a2905714e407893dc902f5714a9145378a9e00da130c0dd006d097e12f82610a6d201e0dc87f990d200623eac2c128ba2b123e1c61d18c51f0604483bd03f11626020858908ff0cb44b2412f8c66186c210847f0f8e04bc090914e8f470fe418d94ec8b1301045cc83411ac510c635b87a0821b241c488831b0b1100f621882bb08221edc01e823f021a0a64b129200807b06f40be803c8adb2094a3844ef932213ba172c5eb0ad901061729453008106460c8820885cb361c17283f90f460bdc3e087c303361cdc0668679088222cc6c4896d1246202c3c286e10b3d1f0ea3187a28f8309143d147bb847e180c0be91188f732064b2d47a39b0e0b9402096510f451ede208971c8f472e641fc83f1088222cc8fc8cb50a72349a3d0c3e126051e2e06a85fb05360a640b242e585ca13246b1464d913e1a4229bc5370d2111364398e6488171a4c3d7963e86574c7ca6142df85525a0216cc2d905be0fba172c0411ac62e64172832b0816361c6938c63196a14e498f864c881720945cc840906a211341ed8d871a4e318c65a853910fe46049a5831b1a990cae412840b28e202ac1ed83512d165c8c8498cf704ba3532172c825173236c47ea80e5104a3fdc67b80c918c501066018b9905ca0d041728139008227fc6c4824508360fe422088b323f225b42988743196a) (q (ReplayFast.packedGroup 6 0x2cca1d3cb2516920a1e2e394b8826f2d5c20c83e08053017c2e8949b005218c420d82870a46149409b85cf06be3074b6e8c96850f18c430d8286805317442a28d51090e00a44fb8d7b119a0e9a014c0291795121e6218593184911d6360802e88bb2ca459e8d9516f10f865988b431c062e021d3c5c71af90a1e32d8911117a09a61a0898a826f186c1fc81372e86316c5fe8d41067213aa09bc6310cb6204c483833910e62f6c61c92311a1100ee20d8631007604dcb708f8b192a04bc2204137988e0e9c60d403b98ba32b409784ee805f004409b803b0bba526c163843304d200bc3f187dd0e0e1c0c161854b060909a6167864f0c56177430d949b0c860a1ca57888104d235842e08e5f21d639743bb876b0ee21d7c85990f721ea43e438685590db2438c28085090c2a404429f80f9123224fc05a889e850f1774a4d82870c360f84292845c87c308d420d861b07f2110419c845d19560f846a0445d8c62177432d890512da248c3d894a1039a121a143c2871b0910ce2ee8643091a14b4385964b09da027417a83470ec20372143c715119a17048758777068242ca134cd5f189e5b8469c42619ada34fcb708c58826f00ec21985dd038e11d4167949b0022193c315802f026e1ddc3b5875f0e7a231c23a82170c865bf42d7839305861f5c4e788cf04d20bbc9e186d4805f20bc0db802f16ee09845c3402f8c62186c36d8659122222f401741b7908a2e8209bc0110c9e18ac01d84330bba071c23a82cf118e53bc10b861b036e18c422e88811a26196c20f8905121649f44b6885f0e522024a9b87b125f6037c2a580eb119e07cc16182690efa4214196813711aa1224143916689130a1c8b484c51ab9117611a85dd29de0b848ed44338bba071c46387dd0e0e4bec2a582c285c3545cba142358c62186c45d88b10cb6149462d84051f1635d20dbc011007617740e3847529361c544668d850b82071c2ee9077046a17740ef8583036e1f448ef41b78d0a21b40db403ba99a00ec2ec82cf0fca1fa43ef85b50022526c321864f0c560b8429187770ed61d7c32e8905120e47e4439859900da16cc9b1860b01d610cc7bf845c8867186c219973d180e34fc6be8c58886710cc65e406d835201b492d845d994209565e18867192d01b6036843304aa301c9958c588867327445f8bca85c316d40d0861b0b06122417085250aea1172170c61b08660b845c245758b42160c292904121de431482e837d03c634ec5de889517dd12260d0861b105e1c541a286312082196444086091955117687090ed08ba128c23c90d488bb438487684a3096243540278f6e8077190c008803b091a14b4385964b09da013c0eb80a181420bd69e092650e4a0bd2050c761014254dc03d851a85eb4dec177963b0aed075e296848d0c8611d40eb810f27950ba629285c10b8e302c44a8bc4807700442d194cd0c36526c16382f505d200ec30087b1052e1f7438a84890c621174a2b42f58342410c43e83450eee1dc485990f50ab2438c24b850920220bd409085911fe1156625184b10ae900ee00885a3299a526c32182c705d2180438a803b118e16b42a581f305861c1c244852323b512262ac888a80770b1c2d18601068a00ec0d0858310ae40fc372848511a2234c47c8927091219f43c28701208e1f8c82248578b4a215a300c5c10b8e302c3008bc490af1c5442b8caa91170ba40d08fd30e2a0d141fc863120825d0c6ee8caa90fb068482190eb109b14941a2484b8a8a17444fb484596865b845c0482f967a2e44b708b788e7b1424a6446ed84325452243c20d105e0822036ccbd0cbe35b2011c583090a121c372806d0045168e0d082dd0aaa410a2bbd3910a3115566d68b41165a05bc5be43a3882200dc11781890465015e17882ef00ae230a0ccc63310f90046a4d801081bb14b4246884c810b076c0e98036804700ec2d19064802300445ce819901ba004430d855500460214a1b88e50ba218a42a283a300062d342e38b1e874749e466989070f6247f4ae387950aee44ec3f840858c36160c17085dd0fa207345808e0511ce0214a5088f085c3106c16e927919a6184c482890712221b848fe88bd13160fe430795c705c20cb4181870d0d6e1e143de96ab129e263434740238046191c2aa819901ba004430d841107f20e8c3e88f11240a53540ec9339131e0b742fd807f13ea183c117832d0e36232c177805704650e8e1fc84110b6a334c4fa860f0f620cb438d8f1103b251b41d9807d07c60d9c11782f0833300445ce80dd0332004430d82150b0613a42aa825310960b741d146db972e17045c743a3a4f2241c8fe841b0c26334c37095c713ea5bfc3c2870d0f7a5d4c4a883a31d3515560088b8481bb0f1c06e42e196a2511c5a440dd8b9a176424e80110c360b84be381d101ba54a42aa87b10e7a185e92d887f23fa26bc3ca870b0fe11556109841b0c620fe4a0393a725fe25c44bb897923fa22c445e96ff135e196c4c5843f15be07ac45485551659074659885c31741037630b85d90dda185c00882e12f8e106c31883f90bb2186c20887b1101225c44bc91fd117a5bfc4d7898b087e1c6c3ca832d0db611d406e81d104560bbc02b81a28db70cb43fa96b91089185e30b8f10892725c48fe89af0f2a5702170c5d9093a004430d94cd01c2196448389110e16) (ReplayFast.packedGroup 6 0x12245e586310cb6244445e844a89c30efcbce44d98c66124e32d8911117a11b2244c4190c66196c48291f90476244445e890723fa5d3407a821314c20fe4400979d05f622bc3c3837302b9121e29795aa88f7042478843a98c360ea46b38631083e49f432d8729120e4df443991fd0d5631421d4cc510752358223ac619180111c6196812888db0cd4a7f445f8a761a7a0cac40f032a08aa22ec61b10b1113e90083dd0bfa2bf2226d6170f56049a0ebc5d90e16075cb254039857600e2094d1fd025101be026804b08be5752031c64300de018a1cec04f24c904a6a11844c80c75584031412182425724094839d0ca640ba01cc27d089e00e41f7444f86d209fc22744598632067c10744399f0a235427a416587c6059446144338a9610ca204c4091b09011e0e9804688671f4c18244099aa222fc60342f5ad6e0bc2170c01105c2102417a9706874f45e48cb829322a50e760949030810f58cc04382932bbd021e8448285213d00ce019808705260a7c89242df88da0b7c7d4829522bd021e043914c870f3de47fb812d21e50bd61a8801085d3079c7a942e1904a0042138d2ef1ea63da40f88f7084c321fc8fc887323fa241438c42558f5211ea11ac6430bb21c2c296848d0f021e0cb7e873b03e504963c688c4824340040908f5102563f8a090d001024a04847a3407ba59601ec1c341a3ae265dfc0d141cb85e21b34175419384fa076c99f40c1806e08bc0604137857a1382050c4c509723eb2014c5d109b9008e20280a0802300a4011801104c200a2008c271002102864b888c912ed004605080290022064cace9617026d004601480a1002217740e585dd046a1b3a050c029014201bc17040e18d5248ec99540a1802200a407085d90e16190c140852d091a0954276804f01410386070802885bb13b402784f4850f1e043bf870303e509c6014801117c6585c0f783470576193c321805f05020b0c31595d500461f3424a860d264214843768270805f00a40178023ac2e17442ee85d9085219c436b8703092a038486f910721d21ad425187012626008a130c2692c2e0a1c13042698f561c1c3fa41d1866a206a017c02f0052585c0e882690e16596c3f987ab050f1f341614269ac2e379436782690f9a19c2134d61704c31fbc3f987ab0e060b0a0e8c029005e00440e882358e160954143870b04aa10ca0e8c029005e379436781cbac2e10343218671118e1cec24a91bd038e072c96d89cf0ed61ddcafc402f8052098401787d10f5a585c11a402f84c243fc01782dd15ce1ec43e481d084c300a413087cd04d20b86b0b8281026e19c423880a884d309843e680292c2e004414082c30ce25a64959959c84c300a4130854525fa0382130d4cd00520044070870b0c86123429693210eb613b428b977f0ec20bd20e8c2dd03a2124c4914255891a0a040ebc52d26ee075a11ac7eb0e0e04da070c0a9050100be017805f01c104de03782c281c300bca4d801104d2186c0708631083604dc1fb850d074e09846444137a93604da017c02f04d208d4014840d068e0b8422c861d0a1a187465c8cb30c62106c93c922b0cb616d42e089710a460d7c655402f84d208d430e850d07ee00a4170802f01ba324420d8254805f00a411a82690022187445d88b1116a0b84286802f19650b86b0b87c910324a34407860507b61ccc9c2812684ab00a411a801107ee0954aa4891084ab0fdc30e8255005e22d4aa3402f8c3a103443991fd2f06479c061816705c2148c01785d90e161234b2584ed2782013c93287ab073a55f2170c65d0aba26ba12acd850c6249e432d85b51a4a148c12a802e846b004411a80292c2e0b845f1874305861f34381849504fe1bf2170cc3b0ab6244211ac01104d208d460e8c610c6612343548b01176109a6274802884ab09541af426190a609568f69516846b004462d8c610a4a22b206ec33915e9028e30e850c80db187430c8c528077176c06e402f919a08d41704029805e17442a2801129aa00a2017c011005e00ec134806d0e165b62036c02f002200ec13485dd0db643fa01dc011005e526c01d82611ac2028c2ee90ff0b820f1c6ae403b80da0f1c0178011299a01b42ee847524be08d48688255068e42fc21c863124be00ec29285c90cb61e5426c42558bba18c4170865b120a241c4b691fd12461ec4067c7ef0f2a571a036c02f00da123429685d90e1613d4276804f2782424c89b80ce80db193c00894cd005e068482584750c6218ac92f8e771cf2526c321858308ba0d1429182e90cb643fc6698905120e1ec48fc887300da16742d9860b1efe095223ad49b01c20d1caaf445d834243cc426904a84d306842aa904a805f0044017847500531744a4d8029170a52bc30d85450c86359c134890529c63282134c65b1102173c65040298c361744a4d8029050e09a45ce8b3f16f62d3c26e8871116625848f38dbd06fa571a1f0c907122222f43d142698c36017ca4d80e104d20fdc28683a7991232ac19c852510250a1e02f85d10c861234296870b01ba5bf42768471050509a6a4d805f026f03842e88c1d09ba22cc13440e18c36121c2868cb88053186c2e8949b0c8600a4070813708360a1c29685cf06be2cccb6e8b48850f186c09b841b01c2174422e87d1261e06a41d383f3050e380c58f865f2de623d2143cb1d050e)))) (q (q (ReplayFast.packedGroup 6 0x479c1fb859103e253b2073c15102a613fc073442780060d3408587430a6a054c0a8842729560124053431588560c52213c10b090d0e1e679810b0e86121a1a4c349084a042c3a18535299e0d7e0a8815301cf012407343158576527216bc5d90eb50a26197970883b3176424540ff842221e4a584011846a585c21482870e7619c2001c1d90022000cb228d2a800707645ee801101fe190c0018c89062a349436488bf1a15000e3188003084234943548289120903fe0088825084e0b840ec8cc716de039407f8c3a83b3186c21382e103b22f4459580112c8a301c20f882505ae2ec41af8fd517850d7e20f86311066548c29288850b522ff216bc63129625304a5f88710b6a148c292896d06be2ff20ecc643084e0044b2282d703b22e74242871719720c54364840883b30b5c3218427002213b40ec85b50b8e170c1c38521062a075c6ba45219966212c6554387883e18c441995230006148c4428d7512ee0d7a0ecc4ed05c2160c7fe87b108d207643188659120e47f420f86130e5a1cac38b8ffd18f628cc65988a30aa21e5c1c3860e89db13b42e385c3171e212c5cb44ed8926100c4d0841f0c62160c7fe86590c26183c3d889070e561cb423491fd172e15443cb83878a423f7a16bc0112c8a109c41282d7070d138607280fe899b48c466a438785c203945ce8cfb18ce1214a5880c910e6401c48385d9119a197216bc011084e209417080e5083e138427682d7070e13342e38c5b03af14b40eb44cd85ae281c201841f0c62160c7fe86590c26183c483872b0e5a1c7c8fe84cd0aa10e1e60e883301e2148c80c95ed070d0b5e2018631042252c4ac18e870192038416b44ed8c6200442138825167e03845cb884b0ba22e3c2e390fe89c318c441282e1092630b40708cf51096174467585250b8e467476887950f621fba16bc87110ee1adc38e889705ad122e3e88b16890b171c2e18d7b10963612213c6630021102e401871b08bd0766213882503b213a47888a3d267e0454205927288fb1234017439d8a5e59ea180c6432dad0a26010813d91aa00ba088c98120560c04813402f92da47e43218f7f24b64e9c3058110802300bc1ce949b299a04f4144861b08c2004423e85c70b8632ac0018d7488fb160c93c86131dae241c37091fd13ea571cb7f86b70f0a1c343de894f12561a3c981833114e100466958d7b19720fe42e392e52e7a0cc4075801119f50a2609e94cd073a526c230802f0c362f746038bc317fa0fe40018fd30d2d04f6a66839d2936118401782890a46123430d85d9027a11f4318835f12ee25e444288b1117a49e435486a5090a15149388003192d12162428cb288fb32e427085c30b9a361209ed49b299a176424682890a460e745ee8c071786164c385964b091604f459582dd012a040423e449d8b8e2ee2017c39d07f2186c144802f29361184a6683bf075111ee0f1888c875310fc45988bb12da22c41d4847b1af632e42e38633020d11ee31892790d5216d42e38d7509ba32aa1d4c5230b061274246884b0e16176427682dd24ca1abc1d486510b860d7c6c2402f873a0fe430d82890a462f745d884172936301c0178bc30d2e090428585b510e6200411187950aba059c600857d09ba173c92e88b3071611045e8832d0e2100be30d8bb108f62f741ce802f165647a45e84599919a2e72060c8c30181003600f800c89e7062427945918c3a280a0ddc3bb03750e361c688da8aef189ca4245758b6e371a2adc819141115662dc89d48aab0b842c4405b80e6016a18bc42b062d112635e84488a7f101470d45218d6e1c9a28bc3f71355143620c88f489fb10147c5421b881a086a24ac41708323222236c8b508d90e3e39d87cd092a0e3a271c3bb020d1386b9e8a172971136620b841b08323242249c2e116c11216bce81eb0cbd118620b841b1a55113630e83f7020d0e7614485230c360e7444084930c86344c5f98ca1170a357420e85c72936359c7fe861304823a6ca5c87b10e5221cc8fe80eb03524df4a55851d08c2037c24284fd09fe17446288869081e0a9c226943e848318cc4b8887f120e4e9ca3f925b046e19643d88729035203ac120449385120e74440847b1709121699586ab1ac10e7624e82890a46160c24685d917e61c2cb2589fb09da0e7435783a90b8635821d4d0e32a8643d498a848483af1764246870b2c9627ec1d481d709da0b7447e839d0d961dea225c421091a190c8fc896d047a08ec07581a92b564de4394880d0b650ea6323848d0bb21c2c28c84e32cf50a26a66858329360a241d4861b0926136430d844a89b3186c648841b0c620fe4341865a89272f945dd841b0c624c64ba6865b120a241c8fc91fd0476019c444444b8c66196c48888bd09c10ea668982898c360a2422583a90c62124a1d4c2890896526ca6684d919710046008835301b64c42144d49b299a0a2430e95eb1942359c0018c5085135334a4d94af0cb6241448391f923fa145c20f927d1da21ca43d8885b033220cc92d80eb03522e14144853501be17444344289a99a526ca57885b10662e1428b865b120a47e492d81a9083e49f40cc830901d63b443d887290896585c9b184970a6a1434a7880df05121f9427f83a92cea2b1228bd49b1acd143629a88d522d513be14182888913011c188444ba93653345f9861b0b06) (q (ReplayFast.packedGroup 6 0x4841f6849d192e244445e88e28243106c318858915d2353465a811d07f20eec4718455020e56c428688b311761c342e381e512da22c41c289230cb61e743cc86e10d160ed2021c0431ace1cd40894043822604842078215000606bc2de849d07da241c48491fd10de07ec3648ab306c210b4a838d612e5a2e140218ce10806377c30787950d6e1e5c38e943f072e059c1c6967904421f5468942218b7a150424e890711d2158c484886f120a23bc7fe87b10f6a212434881a911a61d146f781f683f7000c65096872832322463d8ffd1bbe1ec43ca8dbb131208844a041af8b12251c6b14121800604840d787351a7506be24e890723fa0fb41bf845b0e6a21a4670873501fa2e14559849d121221bc4858891120e47f42de83ff0c1e200435b87990e3a0ef40d78ab3093a242c44885bd0c62107c7fe86130f6a1a2c48f833304ba07ea0d7c25d067a02243e082ab055a06bc36f827b05e507ee04481fb055a1494380445b994231ec21188250d620ef412e8b4f226a0224b4e437fa83232841a18868824316242348d628227186c090800307f20dfc631811318cd0dfe1fc845b093a241c488887323fa22f4bc1923108be3544b7f837f19f60b4ca7f445f8b7a1b1222dcd891b2a353431880e11b021eb420d81eb196a0c8467b808d12da248c3d881930b6a171c22d926a8327106c318928524f2183c483887315ad048630d812082d315c4438412188be127448391fd10e624442de819302420db43648ab31ace314410884052c361f1c4ae920902d21adc3ca842d10760c841ea8ce12a020b3438e8b8508de5274689446f883e3ff445787b30f6a0e52090c45f093a241c8fe88730b7a064c23788250afa319c624883f07fe318430788010cc6506438d87950b22039426685af0f623ff461d834b023204822d7c0e50fde1fb42f193e518b602a4045806b1f0115f633194190b225404266446f8b5e314222fc193000636246b1800318c618c422f92310d92353222fc82510e621ec483896b0cb2171c6bb858906aa508c22f419388de186c24e85b3120a241c8fc8873246215f40c988631941064e24e890523f2365c0c98d672d0e34aa2bec57d1b2e35422d9cc6707da3072237c0031ac6198c23745ad87760fcc21d457191de4862290c5711286558c47042a386c210bc3e5959b24fe20443998739054617bc13e43c3865e5902126c32f2cc9055e509875081fb040c1e180fd049a1bac0ab83d301ae0c44150942c89db09747f344e38f3e529a01cc347085a104410b82bb00710c862068217085a0d84a1f9679072e528c9c2838d03c20c8224ec62f1b99122e39c8126890f14d41e543ef882a56f2121c0db0822581c1a7822b020617fc0c188c304850f9e1f183d507310e5641a868c864318b481040538b7a014a132c795135d044e2de811283df16f420d8b0c80a70fe402941858c52036c20883530309044e20d8ab080a70efc083403980721d2c39281f303de54fa01cc347057610b4208821514460bb43ed80d500720fbc190811300a507560d48e20808710b41b09385081a085ca5181e11092073c0ea81a924d202240fb8167287e0e543d683e704ca010c121437f881a20ea0fdc655121221bc485889101120cdc0fd83bd10c20dfc184c309055511be0018588830b50dc119818508de055c461944088df041404a814e88d30d545204429820a14821f6c4211ba50c5e3da874c84fb1fcc1d883af04b31c0cab041f18a6a594a0c9c41d1ba5000e24581f10006301a046c8b304b2540a001c4ed03e22fcc4eb800305ee064c1708b2b17a2023495c8bc2832707c42768bf313ae000c17b827d17a20c5c60083ed176211bc0c98bc317d6109e19d81b487db13b40f88bf3083618c427e851e84fb000c1a681f103962ec413e8c012dc22fac1d4c25306030fb410d427d80060aec21584ed03e22fcc2a285d129aa2f0c92b91f7116609f46de83270772094c5f541f180064d5c00192b9084e0c5c00183010326102420d86310c3607c41708469077e10fc1d48eb6862f017c00141f180064d5c001834d084e0c0423782c103260fe4085805f0e86121c30d8409093a18c427181f08583106c20c8cb883271f442158215081e0c5c1b096172752064c3df812703a60a3cb399675006e0e5c160838c83e318c43e8846f192e186c2d192790d5216d42e38d4b1a8207c4214446987ea0fcc66a442780064ae400184ed0fa2328418093571ace186c210842708d23582213c5c3117e52e42d68d3a860316cc21385cf167e0b8461680030602091460e43018c660be445988bb0fa247e4458865f0d5206a41808c608b9f109c2d9800303d6091430e82e1169e31ec6da841b26ae32e22d9c4ed084e0b840018b8519c2314430e94b110e609146508633297e4d5c291847b8482359a0f5c3f70c3a18cc20c81eb0cb2041c23d94b88b5f48c469d45ad83524ea22d1d6ab120916761fa83f7185902ee412834b084a02eca4e4591967e48c45bd457d983a48c464b44cd899a30b2290c09502a513b6264800289174d5c0014489865a5aaa0e5c34d0856085420882bb01b6488c0e5874b03e607bca9c4001800200e20f8c42b0c5247e44b6925713260f54160827d02ae122411941eb87ee07c42c894ed10e207ac6cf4485877e5d62214c3f91166185c0f594ec83e3) (ReplayFast.packedGroup 6 0x5e0a16cd20f0bfe062c10a840708460d8452082d90f1118b631986178c361964306c83b120d182e0f7823c88e318c4b228c9088c310341fc86330c3619649728471120d07be03381ef0445038e20087fd018e088c01f846081735a3c05c80e28c13044c5ee46058c9e014e40c938900a5180630d8df88273594409c45ef8192335209cc5ef02721804089964517cd18062f7860080fb01f4a62460180722faa2f7d6510bdd17f62db8d608bdf04e436485db82262fca2a1c41f0c3a184c7fe872b0e5a1ecc31894c1064111be01c8c0688631a3436e854309f62462190c6310c3a196448391fd0c260844202860f10021bc4218429b8f5a0c820e1c5bd0b6e302a0dec41f0562100430e82111e46184c3078905120e2444395871f114e21cc378846f02b6088a006c1090c963bb448183d1037a070c188800d089e0a6a2e8c42d06c2577209cd72d0271173e30d8259250a0fd459a45c78c6213f22e1c61d083636d208fc41b0c3627d42db811e8b5f18c430d9661019a262c22e87950d6e22cc292896d1016248c38687b10dc21e14398954f126e29b4347453b8f8a5aca293c90708e24a12274c40d086b1eb4816411f87f218bc2209661019a22cc4b686b72546202c3d9811e8273594409c42598c3a285209cc11317ba09645928139120e24448fe88bd135e4a2c3ca8321086904e632784e9027254ac598861b24f215d42da8b93165a1c2c3d687f106421ec421a92a284b3105c19c9517116625b45f580cd0e3619e43ca952b085a10dc32784e9064204e431792890a46301c40589230e521ec4b9b884904b249a221ac339164103a620c8d9a817b085c3fb843501d23b1c4af80bd262d13aeac893e6890b188c27543cd90321d043c042c58a763d2a133c623011a099cb6882c4847314ec11c42df890a449c37f924327c63e12137c42b27cd03ee07583cc80cb5cb41a9806527ca1dcc1aa80fb1a9e170c89a406586aa03ec03283532486353c2e1907e80cb0d5403280fb9aca0ee46a74065869a0d4c6a785c300ca1ddc16f93e3226901961a9834d1a9e170c032827504de09b49f1869305be006c07d80110a4e35e40478fa51f4e12d47d0452789ee1f7c2ec85ae81f756347a5849b01f635e2032c34d1ef623548998f7d210a44c403285268b6702842d943a587a6419a05ec0bd0749092640c864904924ada2e1c25d19f102862e180a103f5170e25984bf09823ec2256cfc32eee12b47db45b39d123f022d7c09b07651646640825d193515f60af92b28ae3027c6ea45638716188420088b3116a47e4439823724b65e0c11180670196031c2304247848e0812192c34d0e860c9227cc367030250b2266d65d1b7912168bd93e5224d0b2616488a688d305640bb800888c305b4403445f960e089214cc3772df1052e14c80990295116e04f958685fb0bf421f4455820a00da214c093041910262978ad885333bb448183dd037a070c14c814928810f2e0e695d68297240c08481bd038605240a541438e52050a1dac5e7293e06342b08208873b024c01b418f8a5e10a20bfc17f031e00da1cbc1a92bc50af615e944084a3176c1ce424f849e0944453438d880a100c5d3434987fe10145d540bf904602fa19ec835003109ee41184e4817f1754a274011802250640088c0504f60d2c05f834901ca2f445958bb101920cf47f5434984f602fc1a4427b84f62f445ee8b2b281a03945d89645019254ec603887f2a462f0c36486a703422facb678c0084f70d549854011980a09ec0088bf3062a2cac1a38746870b0ee45d5437b881a0dea008cc05002209ea156c7070e4a1e0a008cbf317ba14c40088b2b06720f2c3538c071802118c30f8bc32f561e543cf832117d500462988bf3082e0d4ca158bb110460f2c3538c0718025b845f5840d0022300c31a812912e2202ca2b87290f620ab4143437f8f3e23b2156c36105590bce1418286855b1e94aab943f2cf242da151c41b10e221cc18195a884f7301413d89ff05462fcc5e88b2b180e106c1568bb10c4636d2156c82317e627fc6038b2b067e189c4c588b3117222ec8fc896d10be0ab45e184e51bb24b7429180eb2eaa2ff2156c2130c724e9c92d823728fe03ac394863d0a621a9ca19851d1802175427c861f0b12163c45542a397e62f444ff8c0727e62f0c160834d1c4a2ec4b55808c8463103ca798183062208c213dcc0504f62fcc5e88bdd1656519cabc8bb084f730145f98bd117ba0cc494588b510e647f441186a725ea30045d887c72c36257490482d50abe424c121d36521bd08860758dd082a314cc084815083f747048ee84bb1f8507be0ac817a83cb106cb6e947f07f21e8c220887f171106561dc979c82e70cd49514157832a1db2090c121189205cc630412182de05c46a54113a94a00e2029c8190545010e1a581568073186c08982150006010c0298d89093a2414483891123f247f445e8547135e32e43ca842d0072103c1b08321287e59e41cb8cfb071a0e2c3ea8d2a8073044c6a8840907761a9407e844308c22e7401c833f19f5014e02181130006048402981ef0b12090ca838cf71b02170c0d7c33b13e9014e090841b0c62000c029841b0c6232d41fc95071b02170c56992e50d2e241419696ab1a4d048620d8121093a244445e84848243000c09085891a9a06ec07e8d808243))) (q (ReplayFast.packedGroup 6 0x9143548c132d0e306419f89f528c63092354d68702521aa406494c10c5e16242ee97a8851b1c2414646a9848a31dca3c89f528c6320a34fcb3b0d1b106428f4685867e4b92332cf230aea30ba2a7c31901ca153a2b5d2091bbe304a1c6d76918f50a568ab8f9d052a4682094c12906da015c0bdc347075104a61b6805728c6044c603856b2a0e124c33285bb0b6a04a40898bc304260d841b680570856154c21093e710e20e345fe870b24d61ec497f93a7280e06cc0d889710de205ec5d846658252044c2b595071786186c1b680572d0e154c34f86648ad70db402b94630226000c094836d00ae5a1c2b58685179515ae0948113000611d434f868d06da015c215836127ce124c482856a8d3f0db402b80030252066c0898659120a25b45e1842129724e9c349c1a90d231ec49d4468d978a16dc5e3468598162fec607867d17ad13ee1098659120a47e448384210c263b5c11b925b0de21c3437087b30b1e1b7448c80b509f5199630d8bfb13d22edc20c86168ca31b848fe92090f0a0e568fe840512ba482437888a70d6e1c341ca464f984a2d5ca588c82855345d47c882a92319181630e8bb08ad7044c2ba8c008927000c32842e98956474a147c7bf051d074636195528387078c1744187809a4f320b9c4010c3a088a094c36d048a015eb24805681c316dc60040578252044c01d8435092605cc3d686050c360fe42c980e10b76541c0e1840d287e059c0c381d10a160a8cb7f961b0e362c745d78353031e052402b41d1882e07445db41c38c5e070c5e884d5882e0cc41c584d52b29070e30d89e917ae182c5db41738c0a186c07085b50b6e16ec0e18bff0a161c2cae387950fe21ec40b94493822604e45e14129886a044c09c8bbf083a271c01d862f0b06193c30d81290b6a16dc2dd803517e21c2c0298bfb24d6541c3d88bad10124bfca03840504d3593c0f74129883a186c317864f0cb23a6c38b890501d62c9c29a805317f615ac01087292ca5038619a8600807704a401d89470b1100ee0948663000610d4332812902720b840d286850c360b8420e86332c2e177441282690d1a1a4424989a1172e190c1418261007608f411d8b8f01ea170407046918c6626b443f88732986098467a468d967e20cc32182830076574a342c2e1061d199609484350272000c33186648d0702641ce46658bba095c1708b4f197231ec318841f061e069460e8cb32982008c2e086498cca32aa094c139086a19246b18589196a2ba432881df0d061f0c631860b19ee10341a98129116a3d0a305c3f70c66105c1c5808d116a13f48fc88730c16197a341c6510cbb48e407c46518226300a324d58d000516a620e8b85135a20cc44285a91101173e20e86330cb2173c48283032f4918b620e869725ca0cc467d4617880a18cc74d94b90cb248ec0f741f1881a04a448340e18c66038430d865903e2241a130c40504c1171e18189f48adb170465885c71835158663e85c118f111c6806928a82bb057445344618d861fc21cbc96112d247e4421823b072e586a21ac0f71a15038e03380e283e321cc07140f78c1204e407b81f12832198c18784350c66118423881a516e233246988a790afe560c29287952332347a238ccc7061e10d423086330cc620942038471084218b401188090b6a17043d88b170fde595c5b64471861e10d423086330cc62dd4a5f95830a4a1e548cc8d2288c30c3c61d44358cc631cc2388b47182a52fcac185250f2a4664643430f880e062c2b696c7200507c641080f78c1204e407b840d0c8e344c26c843503e20c3c91c83532b1a0d84b878d31187a34b4230812912e221fc9d3858d0cbd0c3e0f8840d061e0d84b878c3d01462dc2187c40d0316541ca1f8b710f2a0c3c4d741f18c66103430d856124720d4c0f88461025216d42db85c1120e196c291958d1a4216be04f84398e1610e20f8cc432b1a30fc2db85752e7a184c48280eb0e5207c4010456187f2186c2aa85b70aea0d8423092e5120e47f44d7879527660d0459b44358c8e04e430480f71a2613642068c910ac210d464545618c62158491c8c150a4e16dcac68c8c8ac32d1cba985ae8a4f0fe4206861b0a4e04d207bc609034a194430486470c921064319865d2b1a03dc6648d311a5a0d8407c8c3d011a47e44b693e70cbe4e9c1e8858d0c2d03e61b0840f031651ec2b0824681ef047420c83f90c66084c30d86831996333c2db85412e7a4b94a5c860f19a6184c48c80670e1a1ed405a80f701f11a0e319860903be19f469a86550b6a1704690809f0e164e3461f8023274e1ec414087f28cfb0fe430d85b70ce30cec972465d8c12191c328864908320fe430d865d2b1a16242db8b5925c919766648d3116e20cfc2d7465588320fe4319861b026a5cf4a5c860f19a6184c48380670e3e47f400a8797135d192668d864908425cd46628a670c66084c30d958d1a2e16dc2ba85410c1e3b5c74d890511ae1c7c38e87b30f6a02d432646538c3618cc21082130b6e15043078ed71d36246438f871d0f661ed4076864c8ca304e43048647190a31cc64884d90ca2069464546518c620fe409c861b0c1256344dc8c8c885f20641b088e10f9610bc0d4827d0b6a52e2324c1a51a29191e40c852088d3187420c8633120a241c8fc88730cbe08f423491e68bff1c2c11c446988d2) (q (ReplayFast.packedGroup 6 0x77c1c392090f2a0f043dc8d5e8657004c140c36d004603dc20e86ad297106f68cc8b9081972084009c24306da008c07b803b0c5e04a40ef8013037a032c2db828106561354633432b82520694629428186da008c01d85b70b7603dc20e862f0252077c202838724121e541e08129034a357cb2d809f0501032e3178659122222f41c580cb18b2100c079c60f0e3e13ea065c62f0cb2241c8fe8873120a1074a5c81b11d3603cc15884051cfe153c06592090f2e0b2a0dec01304860db401180f7025200ec0de81a50b6e107431784072a1e0cac19991f92e0a314a203cba109aa2e1a0dec7170b9e2cec0de8b8c87830e2c90f84688027090c1b68129004600ec07b840706c2108cb8783c10b6e198c0098c6b1682100c22b4013880e04a41b0970f0656004c5d043c188460d84203836d01ee1074094803b0c5e1c5ca5c8659035224144838dbb0dc64f9c1e0883b16850f069ef87df08521a22121c36d004603dc20e8129007618bc2c1824311c206a4a5c823b23f222cc290856b07f20f02290c81d0a41090e1b6802301ee1074094803b0c5e160c2af85610b7616dc2b683f9034a16d40ef826f19da155c6178a5b048609a22b6c36d004600ec2b0855f0252160c2b5c1a504a115862af836d004603dc20e803b0c5e19642b083f9066a4a122b0c907120a0d846148ce9002f005c41d455f86c20db409480230076160c203970f0abe19942ba826f002630ba2afc423080e0d84482890727ce20ec61a455784a22d8c0518c2e8a9f10140f7432b8656543a22bc33308ad0e1e4b0896923f2210c1c344698c361064319808d03de367a1c3c23b03df47e4109823d049e07ba011c129034a008a190c20f040a16d4bcd402380460a3409442d38c662204559857e851f0d0408f428d8316103c10a836108560a3ca1f426f9a0216dc682425199c616dc672415d968631bc1288c5e8047091430d828d02ba09bc63e8c13168a51ac63b9463190618c420d80231016515c37082d30b6e1aac2b042d38c62304c011880b080a196430789070e1a47f42b58797064109be0ae828d0c3604a4319946304de2cd46178c35069a168c93c865b0aea17042918c311856027c346426fa8c618cc0ae828d0c360bdc1b6812903be10141378419032616d4169838714b6340413487b1072e33b42dd859f19f90e1e169836d0252077c17b861b051a0574a31826f032618cc01182610b6e170432f81a9070e1a449d34387870e3412169c36d0252077c17b861b051a0574a31826f03262d8c2db854e84df18cc137946b19d2338c0118261274e1a4c92d426fad0e2d72121c7b1072d06be202887323fa53dc11141938832101431982130cb25cf4a5c890710e61bc423481ee82bb0a34122826f02ba064c599946b1832518c0d78c2483270574137861b048a518c0c9824324f232e2121c401048a241c43991fd0ffa200c16989f51971064e0c9946b02ba0914650419388020574137828d0c360914b438b4b28c6064c5ab415d84de186c121840302ba51ac3388c5082bb09bc30d86330cb2241c8fe828d0486100c4018ddf120a47e4109836d0252077c5a096870f2e057459d424384de186c3198659120e47f4439890523f2084c1b684010ffa57f44018ad7059a4b94121946b28c6359c2108ed70c26496c0ac8650859718cc32c8907120a084ca5c8e9b0de2229c033833c8487186c13784010c661964483887323fa200c56b92e50ffa0b346ef87952bfa059c4828213051a0db4b43839b170e05b42af82430aae2e32121c8190485057620c92e52e7a197c33e82cb00ce05722abc4211dae1944309426f851a0914094826f0aae307c59985b70b82308411c8c1a8aaf09bc1468245196616dc2e0855728d617f43558c9f0ada32c419d898a8d5704a41a6946b013e1aac0cd8cc1194a1cdc011880b0e520a046d146ab847204a2346c48d2b6d17f61a6874110324d5c6d18cae8aaf16dc094854f8b3e2e62137c26f0252167c1ab44fd98aa08e4627426f851a518c13742398e16027c246823884df5a1c2da84fd04de0d342a78419011a155cb5581291afe16ec2cf8d8e8aaf106404691f90cbe06a4094809f0416059c19d881a8a9f5a1c6b04397813e553c1cb945884d34bfca038269274d09be5c38ba1083209bc04644fd825218cc2db84fd0d1a5a1c2cf8d6288f717f46b1428d8c360a3423d854f2d0e155c61483f906824b922abc6330cb2241c8fe8873120a084c05184051cfe338c1118801100603143cd855711ae1c3c39088a112511aa635b84fa8a9f0a34319861b08f6196448888bd29820be4b438c5088f716d4146811d025211ec3548c2f0b6e17046188c2b065212342a7964a8d53047405186a926ae16242db924719c51aa60518633023a5a1c6718ce90b6e170401184210b12214c66f447ba8c60a3423d9687023a1aa42c485b718d6314c17c826f11651aa630d8c5118ce112e17c88b30c66133c29185250896316a23dc28d2d0e186ca58887110e618cca5f9463120e148c051811d0d5211ec2c446a9a57635b4137c36104dd0a3608e86a92d0e0a32354d687023a1aa41229463183a047409486ab0b6e16242cfc7d10b3d1aae65185c319790a3612286a90b6a31f4609856118ee16dc2028589051a320c318841b09fa51e4220428dac2e1f2414692768d53) (ReplayFast.packedGroup 6 0x59441c680e51fee004c40c80a30c3a2bb42e183b9193900260078b61001e09d420c863304ce18740098b7b01f2196c29180090676206c0bc80e3172d00260098b7b06762e7420c863307ee187410892e51036110407a800884eb59440078b4e84cf594413a8c1d04ce30b431983f51bba518c61d4267801e594413a8c1d185a319c30d826684eb003c59f4267867e18cc1fa8419250a0be445991f90cbe25b4491844b0b1a162207cc0a3120a241c8fc88730cbe479cb4f81a902ce5b345cb402186ee099a007c00f01f2003c010835f04923144018cd6719c200c45088d62806310042f384210c3a14d4b2894af01e6357404f95b70e160e5c24880310d120e7a124d651194103ce2dd80f28043003c01080f98a6a038e39f937d0b96179c40c82490e0e53643bc402186be008404f853500261c2c16295b704ea123c24892731ef500861af800f01f2167429a80210c3a038c31685b52ca2077c0098363085203d467585bb19ee13744598332885335ec2dd839d942236221b1c61d151e182c66a40e39a3a331c21a8a1101c616ec6934021aca213646168c3b18ce0e2c459896d124651fc3d887292d52146c48e802081f30d7c0079651191232ac60e8c7b01f209ac5088cb486bf0d34204834d0a6a0c943a1835f0a36009427f86fb174507260e4820a80db0fdc286858d0999002645988b502ea05ac8fc88730cbe08f4bc186f10011003e0078d61001e004c036836310f625ac434406d80da16dc2e0800f09f901b6007839d0c6601b40098659120e21cc214800f073a18cc0368659120e21cc009836318a10e76b288013073910a6629845919c50d8e22c846886bb47e44b6815d8bea496a007c42902ba003c1ae836319ea10be30e817907721ba21b1d6e1294a34021aec01319a9003e0ae800f2dc2038c0dc80f51a4a0fdc1abc34d05931064111c3b905f906e6a528d8481eb0fdc30e84190c66084c1c58331054622cc40d822523f225b4127817502d6031c32f823d1012163407a87f926a9038e1fb861d083218cc1098259089a1964482890710e6088c11283710591003e0ae80131a96077c00981b90b8216dc1ab80e3001e2a3c2b1400f8c3a18cc32d8435069a148c1fb861d023a077c6a0800f013e21c422f43578026353411fd49b1aa1003e8fc800e81c70fdc30e84190c66084c482890723f2093c439865f01c608f20dcc3f70c3a1064319823f04b1057692f815d185e06e42e085b7185608e461841b980260d8c613415d98c210bc1fa925f083218cc109811d03be14a41c58331056222cc97291f912da17042db865f047a06a4033835702ba202c40481b9114e1cb41ae435787ea497c19892e529360d5a294c42f0a5247e42a14529885e14a42a1c8b3005914a661d865f035218cc20c823d085e0fd492f811d03be150c32c85750b8214a4a31815c8a5325b40338213101620243708529114e06e41aec35d264914a615982b51b5d0d6e1c58434801f1064319865f001e08f20dcc213114e0d6c0dc400f80ce14a446f885510ca003a2a1c911117a00b2290d49b191911c622c8ce308d35a7c668445982e635840bc8d3a88af0cd421a423f8cb2241c8fe8873047d10be0098c48885359441e083cf080f5b8465943cfaca230721e0c013192d0e7660c8c932dc2328a1b1c4190c660fcc1dc8106866700b41dc979d0d66320a08ac5e7031a18a497c85790f524cba087c5e5038a532c27c810f022a1162195c3f30682204a190c26b16d908fe56b8802830308fc0c08208840f179c06bc45301ad051600f8189040e0512187d205038a0c3c2fc8189079e08b2187d205038a1eea140c58904df24bc2ba4251882e106c62140d7885a035a123d4cd0b11090e12e824c81af071410695dd01320d9c3b740cb8b6e19ea011c525169d004e30d801306da008c01d8139019616dc65980d70ab604a2065d64906da008c07b80cb002600ec31781390485035eb2480cb00260db40948023007604e407b8247034a16dc651833101ad091e31782438cb203e648888bd0716328206bc5bb0b6a328c65e8cad082e4a8cb30870b2135032e009836d004600ec09c80f70252032c63b80d7034a31f206bc575122222f423840cb8cc6004c1b68023007618bc09c80f70252032c63b912b082e035c64183f9250a16dc2ad8c7c81af0db401180130272032c63b912b023e00ea065c01306da008c09c8b450196208464140cb80260db40948023007604e407b81a5061e31f460985b70a85004e094801318e2032c011836d01ee107421740cb81ae032c1b681290026062c2078023007603dc12181a501f216dc31784072a1e21fc8fe87591bbd090e06b836d0252004c0c5840f004600ec3178659120e47f43ac855081af032c009836d0252008c01d80d70b6a16ec2db82431e124e3404f8cec84870db4011803b0b6e04a42c180f7034a09442c98b6281af0a04009812901f20db4011803b01ae16dc06580130b0603dca83826f04a2118c5b140d781960db409480130316103c01180f7083a00ec3178717297219640d48905048651ec12380d101ae0c841b1839c84872d9c2e38b5c819704a418780138c360db401180f7083a04a401d82430026032c19585bb0b6e0ccc0d28c5318ba0cc4b3087950f710cce1b68023007616dc2dd80f7025218bc20281a5083a))))) (q (q (q (ReplayFast.packedGroup 6 0x2094068852518ba05b4b2d40cb8c36326460f94c32b0621cc3ca9645120e46641d5865b0a4a032a0a1c61b16a2209411285dd04ae06dc0a18ddf0f2a17240de41438c6625844b491f912da22c411b925b274e51fc32d80eb03521ec40a1422596fa0fec30d8589044a59140db42258c6603cc5c881bd02db139c3ca87b1047d04960028825090205b400291990bda2094009870b024a1b443ca84e70f6218641339651080620044b0896912da210c112858904ae09d4a618c1d05034e9c63342758c32100c8cc8795100225a4421896112da139c3d88b7b169e4e9cb4f8b42844b16dc8d991e3053e45220bbd44708fa25820b6c0050e6a59440b685c10b6e16d40028267002620942c482570e2a1c4c0bb86b923f225b492d93a703521ec43f787f30e0e1ebc3c7936082ef004c6a0417398be1664a5f416d800a1cd4002882504ce05b42c485dd21fd05b613386192ca2004c3178575120e21cc8fe827508025304b4f8173044a2d245bc816d02ee03cc063895d24121e5c0db82cd28c60b2c20e843484eb15d448391fd04ce5944009846b04de186459c89fd08061c5c329843528c63132107d3e92486083a133c663000908fe3038800847318cc38240cb8d76306a004c17901950016002800919c100c638582c480130014b288ca10c6600c45c2861b001207343e8949b1ace16a4ab482d280130014b288ca10c66186c0098d3b07f600246b1826f1ac206341918d6701e63574296823903525b4c11f924301d6286a11fc4211d361634a034239884218cc11d92ff10fe1ec48fe82db2a9d034631988330afd00c600980051a7600240188d6304de0ed46b040318bba38141e5884f00ee563404c83110a6d00160688031000a004c5b08cd514a6164c663946319f60d040da40d181a208e406880e38bba07343e88e05160252f4add94612b19034600980050012335467b826f076a33d2018c00501c50056394863e801f18c400740058012001400a89330f2a004cb2880310832099a00ac0d1002659440048005006218cc2c183f503be08fc5cb8ddd002a34949ab8d84847f004c0ef80052ca2002401880d1047e004cb288009000a09d4018423f8c66160c1fa8b7b1bba005421a93571aa10346002800901a20014a4d823e84eb10643cf8267867619e211fc005002659440048031047e186c1fa82671b0a0d5cac642678b0608e4319819904ce1704a23879f12c2142cbd584891a39099e0ef8654833335eca2385c1033225a211fc0131a9608fc009858303be19542e082391a8100c630d8031169e09d42e9864504cd09d619f8c9719661e7cbd5867919724d5c24a4031806203460c685d3296e4ca402a80d111ca07042684031992e32cc0188967114a1e7c1fa833b04ba0ee41c183c90e5d099e5a782c1197200ac31884cf1166008c4b68648833322c409a4005a94a0012077c26f16a100160779651033604742c4826705f222cc45d88b1000a0d7409a400581de004cb288009033604742c4819904ce106417c88b323f208f4075865f035206346a896d3248609741dc899d000a1ddc89a4267867e32e420d802b116622ec4b688b11246375c3d88cab0c365d5caa7419981de04742c4833f2ca2066c1fa801303320be46ee88bb116215d46c28ae1036a352a0ccc11d0b12066c0cc8841067e0fd420d85a72509066608e8c9d050232f2077c0ef0b1206645ce861b0492004c5bd89a1084d0666b288b4e81df03bc1da800881df59440cd801301de186c0cc8d891a9a36043cf833b2f55092620c83f50716041c34b41998c360fd400981990492352c1ab8d2509aa18b2124c419042615d42a085b7120a235c316973d0c26334c05a86e1098d066633e8d84820f0d7445940efaca2004c65a8c9704de32ca018c9af10a2325a010c62f1706186c2dd8658802b0cfc20c80cd0e3e0be445986790c6647e411e80ef0cbe25b4491897b0f0a0052007c41b020d002600780210c3a00c4124800901d6003c01080312ca232840cc863310e247e41f7823c833318740cc8249849233820ccc19910e10926a588b84833347e411b8d66806300c400480eb001e0084085819906460922018c00901d6003c010810b033200c4124c633002611c443891f92ef208f20ccc00f04910656319861d0332196c20e890710e600b207cc421083a346a016c4352d3e3452010cc51001f03e4007802d0c6600240758419047a47e44598dfd0146008400983b916b503e6016800f0c6600240758419047a47e4046402daca231ecb28800f0042187400980f910e622d401640f9a9622d3a016c02d192d00860078009004218cc0758419047a21fc8fc88b307ee042c3d1841923f222cc22b844080430084071d65118f50086b28800f0012042c1e080e306460082071d651001e002408583c109b2084464483310716206c45a82990cf1008601088b5120e0e2c2908575191500861fb821110e60c6c8f3969f1916105c19880210cf102760df84f8801f00240759651001e30743198419047a47e4459809d1859003e00480eb079e18cc20c823d23f222cc0858195001d027617c869e801f004c1ad8c26801300246709651001e002407180e5002632843198b85019252fc7ee88812ee234ec04e826d09d903d64b8887f120e057432c40e398a20026b28800f04ce00240518c7b0146) (ReplayFast.packedGroup 6 0xb4237415d805a02945f9815d05ee00b4094814b014a2fac4eb83f3036a0cb4164415d805a0294603802d014a2fcc01680a501ee0574094814b00062f745f58c0307e60924137809717a230042dd817317f9057601680a5180e00b40528bf3005a124c01681250252052c0528bdd17d62ec41fc80ae82b30ffc04b835d116608920a5d72d005a04460528bc2805b198c016406784120834049819e805b001418a802c806310d4b708d14805b00b404f80310e1617fc247849124e60e7a016c19302ba019c0bb814b0c3a00b42c185dd00760444291886b0481044632184210c66187432d819524fa2414075872929c614d42e5402d82ba019c0a5863302ee00b429181590c3a241423d8658805b052c210815d00ce18cc0bb861d000a196c0ca927d120e03ac439802d0e520d4c29a8b5f022105760ae819380ce00142438d6682bb05dc0a580670a6a18cc30e8a1102b22414130865882b310848fc896d015a08f4a3f891d0441019e0cd8066820f106430e85bb04d60f8430b406780ce052a057c097020e0792033c0670a4600141a980af013e17b421c40af815e001424383530c6605dc0ac815d032636146a881f10b822b4a0c9c4190c66087438a8d7f007616dc293415d833236120acc0af00ce05dc1fb861d02b2025c0ae8193007616dc2dd8d748327352c2e08d4082bb05dc30e83f7012e00141a9842f1aea079425988b3116a0c0c18d8711278245ca0acc435085e3492057c0670a4600141a985e70b5e0014243835300ce10640bb811d1bca02bc0ac8d7b1aa2095c135839c82b3379400283530a4605dc1fb861d012e05646a081e90b7609046a6415983d222d40f240af9a56077c0578193142209ac69340af886a1064319861d03be07a40c996dd142221fc32c815d1a41019e20c817707ee18cc30e821103be0474ba68a650cb6241448391f910e647f432f978323ce019c0ac803f015e064c17d8185241207bc12788a70f2e0cf20c9c90710e6479c48291f90cbe47f420c83f70c66187412b9209032615740f741938832187412b8192829700141a9814a83370c54002414b800a0c54002814b1942066c0bb80050296121c113862f0c620eac01d96e11939089e002814b090e13640bb83f7044e027c018870b0bfe4f0424784910e2249cc45a843f1f121102113c407086a325c01d82510b7616dc656419b800a052c24382271422066a113c177000a052c24380cb044e027c01885ff08e6124404e8036844f13641fb81e91bca22d421f8441191232e464b83f70422099c113887112c25a948f3426786e20dccac441e9800a21cc8fe871123ce482492e81670f2a07a2130cd5d0b76358a12bc3fd120e5b6c4884251882e149a11fc40504d105de002835302ee08e60a09740844f107c2d5422587e60cd44b14177800a121c00283530a6a089404f8031081215c40bb85ed0e1613d428a877d013a5472112c66318a200141a9814b062a319c128861b18760fe462d8c1d066a025c22085b50b7617044598c6309ba31820dec3b9075231320d7c17d031f032c22a41858c361064319821307e65d347cf865b05f6241c488889323fa22f4ae3837329d905de2b8818f029105ce297818480a715a402940a18b6a02820b6c61f09c503e620c80f8828711d40084125814a1812089c4530ba103de30d801081a710d46874023858e008a02bc36d00ad00ee1b6803a81a30db407b403983be00e2065c0d3057902960ef8112812f105c34b4045a6760112019c8372411001606580970bca008cb288c7b0c660014a738c2d04ce2d84019870b23322c5c3ca87b1241225844b491f912da22c44d693a70cb6331c67d852306960f3204bc0232ca231ec31980050196539c61682670066025c675865b0bce209448395770b91025e5b0852519d500ce30e8c2c8047032c0198023000a025c30e86632332139c3ca87b12b06377c4b0896d274e0c8c5ce4097800a032c019802329ce466427387950f62591430d8ddf12c225b41404033812e008c01982670c66001406594e70bce0294a61958310e21e544b688250fde1ec49d3964502e502961338b8f012f001413380330c3a032c2f388250b921e546ef8969116209ac26b8588806700cc00280cb0026179c41294e7188e0244b8640338c36099c0118633000a032ca7388250bce17243ca8ddf12d222c432d8525167d008e00280cb0046034400985e50122209438584e704ba00cc0529135229a1be404b82a524e60d2c89740d1aca20f02011c0232c8a0012011c00512ca004c06585e701220014a7396510c36209413380d1065a0d2c0118c1b169a32c464380c904ba502415882272269008e00280cb04ce186c2f388250b921e5401189691bbd008e00280cb29ce594430d884311620494011865a81a3305c64e8c9501a22d22092c5f10c62193a068c5250c6252fa065c0d1019633d2068c0cb01a2099c0028735000a04940a185c10b6e162412b816d2dc205dc615416dadc230d20a1c239024b18cc30c800500262d6c61382610a7210d4212968306960f540928ad30cb615d40d7852319b259141208cfa824b241492b946319b903460658005104a1204b28801318ea5b8460940cb800a1cd40928267000a59440098143019618cc06894bf0a4a560c3ca91991ae9034630d80d12c8a31aa068c403141e)) (q (ReplayFast.packedGroup 6 0x16ec08f96dd10121ec40e283b311aa0ee41c8411f821e2cf2083c91101f322f411240f5805a2e12079c02d000a1554004813904de2e5a018c73500120094079811d00e2107c31881390006162430d83ff04de03d41a18bf301ba0ce401888b31b7e148c292896d0e3619fc5fe40f5823a000c2c48bf502860fcc19c823c81e7002401280c582962caa038d4a50072002409c83ff0c3603d4a5280f30006099c2c480230c5e03e407b8417020e037419c8031116622d445e8dbf0cf24a1463388730f321e7457b821110361f1c0ba816b06ee03140968123114e0adc39089290dce1a2c4508279090617dc2c38070820f52940798b9c81f3002441281c681ef52946b340f581ea090413340f5801204e4a5280f3000616241378d848063105c1ac40098296002464480090062044201dd4a5007502be6da806c80672efc35f8c92806300c40048033015e00142aa8023283230740368ca0815f00245a7406d8422107c31783392a2e4a8c12c811f116a1ecc3da858514325344395806c806300240888033083e18c40188009000a10440578629031a07bc2f380f50672545c33c845d11661e54291896d0af6580440586030cad03d6a738ca0815f00142aa8005196615d448888bd2a2e5064650403b80722f2a019c009294a32e2018c009294a00c401c8b1e80630024018824116a100c60028555082215d41378907169247f40c59419287e09945a540098012182400484930076002401882690a7222144bb8633083a202c39580f1280e1b8443f82130f66186c38b83ed0b0a22a40368bb08063002413482490c360fb459540098076001400480311876028ca0c8d12806300240028555007600c4109841d0a7221fc002855501e2501c3da87b3110a25dc319880b0e56186c38b8585115201b42c987b123f224146eb803280db47f443984050f8e48244ae86f1020d00ce62d84e718a100c629c91f9120a375c29c887f23fa52946338031006635ea004c0050aaa00ec0048633294a186c0578435166e2dd4070831b0bce50645b5806d218d038631980f4815f002401d8097000a02bc30d8005083a077c2a9863301c210141c392090f2a1bdc5bd40e189d22ce2057c555167e02bca0c8b84812f52945ce403b801200ec30484350c5218cca52800529ce06342aa84110c3603e411980d50bce025c06880e10cb6027411781c906325d0a070c3ff0c66084c482890712da0d7412791fd1016202430788010f6a1ecc386879d0e9d0346a528d2a812f001420885e70c52063411980d50aaa18cca528b75013a08bc0e4831900ee2db405685bb246500ee12480090076001404b853901e247e44828dd704d2501c3d88005014a2ff42f18593162e2fca04bc03b000a015e0528b2a8077506400480a50076015c2ed80f704d2118c0ac8b248077104420e863303de030c04b853901e200c444191f9113a24146eb803b0672377488f882b078a0a44185403b882207bc06a85e7031a00ec6ae40978c36034401080e107f2107404b835d0b7622ccbbd844081c310440f780d50bce0634314870b0a160fe48ed88010a461e542bd8549045e0c6410580832b6d008620881ef01aa179c0c6809d045e072418c8077004202b448240d1a94a2e3406884e91701034620881ef01aa179c0c694a5030a166401dc09d045e0c640e44031a94a164c6b34009844e00ec070843501a2002461e80a30062506400281a117be05bc412904a801310d40048555000a22fcb708ba8801310d4004826081c3038401d4107818a1adc326403b844e00ec21a8b712dc22cda01dc2270076186c0db8281168226a40ef80050aaa50645c380af020e142c4d7823f17221e54b3e41b7844e00ec0db8005050106de210861b042615542ba85b7120a241c4888e9b29723ff43098303117a06c43da87b3060e09bc945839528322cea01dd4a5036e2e845a18013081a00ec3068574844f09ac001858901c23494137843481c3000c2c4853901c247e400288b3120a545ca0c822684d7000c2c4826b04ea0a04002941904e50a060018589014a015c596826f164909d621a826f16e109ce5cb80030b1215d42db8905060618045c2426b80061624a52826917420014137857508222e04483818b23fa0b64a1f826517190386052814301c21c5a134c0a504cf5294603426387e60372130c43504de30f2057c3ff0c3602ba128c7b30f6a1cac40088030f3a1e82124c0030b1109069298004847b03849424025804a0012116c26f170d089e00185890aea3582001c00305c20012110c005179e53045d6420d8aaa00120e3cdb100090096106817d09e6071c012822e841b1edc13983db082208ac3c58444838f192c0c4817d09e6098c2274145a99220e40e3814481f703eca6541f1878621da0f7c6292e4107a63778874835f1e549da40ff856203fa0ccc3fd06da096c9c092670331067e1a3922e83374b9c9f4822c83330e04811401581d600520cac3d30a21064e2a0837e82ef050406d84110f6e05340d7822a822b0454a4f4173869a14d4192810b0e86146c204891c808703ac021415d8b7a18bc32c8911117a1afc1f688e31831052e079964502b903ce016849302ba0d5452080a5005a301c0ae882506aa00b409480a501ee052c3198423283251341a48bd107a603cc9f38bfd12c2102a0aed4a502ba) (q (ReplayFast.packedGroup 6 0x96001803305f2362c6c188b30f3e187c0124033800633e2012c4892f55003e1728003001e00940698b73005b000c05840258e6a5944001800f004a103c0c59507287e1e5401680b100062d545c58ba5173e0fe430f850b100100b6207818b06c21e2410a9025017251ea012c00316fe326c69e8339151a543a00ec6270625003eb289467000632dc0078025003a008e0018d28803b003c00e8023004b208c96e85770c060452011c63707fe3774010c0031735003e1ff801d0042003c20c8341088222d48fe94471a4900861728003003a2e7c5b9944701f225aa00ed4670e6a004e0018d64801f18dc6ee40098bce0102002c347060200b2001c003001205ec00940038296529401c800500062faa002c009000a489c0078005003a000c0048d3b014653bc64b401d80062dea007c009000a489c001802116725294626802500460a3c6224003829600cc00e800f0012029400185890b7600ec01e8bfd0e16015c5e885c31d0e2fcc38d8743104a069a02bc0a500ae50645f940578012028ca778110807b007402b403b814a00845d8403384d200760028009244e00cc01d803d001e00942dd85b7001200141a3806d0146286439494ef001232cc655809d003a1a62036c005001200cc01d803d068e53bc30e80251942038409796a6807b00140049227001e00942dd8b8f000a00241a3800f006600ec30e8211004a18bc2da82f70e162e1420d8a1923b65b7440487290a461b842c2877d0e36257426f896111ae02cc263403b8066001400480970076489c07b403b800a0024a5280a329de32e2019c00f000a002491385b5004a16ec019803b07fe008430d803d189e574c195403d8e1600140048347004a0084a77852d26f61c6c401896106ba307201dc0050042002459e803b244e2cea01dc70b000a00241a3841b23b6148c9bd83b9121900ce01094a518cd003e0a5800e8063179c0cc9086801f003c2648008801f00ec3188031001e187432c810d0c3a18c432c890710e61d248fe802107fe002459382210c1e48242aa879d09f60914019400f806200ec01e861b001d00f601d803101a2008431883ff00e2154c30d8bad0c1e196448391fd10021e743cc80d50b1200f4a668c18806301c4036803b006228b4038803b0bce002400286310042186c32c8905068e5aac60c8041838a06440c04031807600841ff861b00622cea01dc041018a033407685550b1202bca6680a3007503b6a5286bf1e462fec4838911063622f4a8440cda94a2cc45c680cd0d7e091a062c071008201b60128f23120e179c18d90c6808300841ff94a51686316430d80ef176e03b461a80c5067e5334036804081db186ca52802118b22d0c0048555068e127448888bd01d903bea52802118b22d0c0048005004a18bc09a8911117a0d1c076c021001252940de950881ab0084004824502b90346010861b001e2cea066d4a5166207ac5ab400f87e6008400783bb07090316a528b43186a1a1461240af8042529462c8b8d19d2530400494a5048a52ba038c0210006497c2c480af00e20fcc0184071819a01c406240cd80061624052826f18010316001858904de3582057c26f03710086a528039004101b630d83bb294a127448888bd283a110a01ec6310cb224144b691f90426108411b925b28fe4e9c12780ed03561b84386843080430084036812917d500860368493004201b4057803d018a186c20d863100120bdc4eb8bd1067e00acbd580cd254622cc3ce87990e3a1ed44b6868f0aca202a062c06d00121d8c5f940afa94a01b4603400188220854000406d800a00f62088215001200066d98743068e0aec215874b033e09fc00081f305d900860a58021165500c61dc800e804308540048005007a489c010803104a62d22018c241004a00c40048215000a489c010806d04a6186c07091fd0c5e2df41fc8803100216dc354406d84a62dda018c009000a489c0108215294a094c5c0402180620024002803d0042090401280ef0c36009420d83f300120bdc10980e10de206d41968222804300c40048005007a00941168021169500c60128009000a0aec20894a504de2e84314818d03de179c06a8347085602741d19631039100b61a3837a804b001401685548013529401c8031001200940368edd000659445f04025806200940388608804b02bc06280d10062002409c8609004a344c20d82571bae043c68e4025804a00c461d40d180620342062c009029602bc0128031027252945b58b3716462dd420d810f04ae0c82057c0250062002409c965117525b845ef406d804a00c400494a500da04742aa9651015e2f92036c14b00d90096a528039001200940188bdc815f59445e68ba90b862f62036c031041a2c8a018d4a5007202bc062806d006203cc412811d283213845e840f3815e00c45d840c580da002476e8b2b015f01b4038d419000901b6038841f018a03cc0368031024a124c0578bb081e72fcc036c0c5023a00c4038841f0c62002409c8023000a155430d80f30672098cbd58dbf254622cc3cc879d0f6a25b4036880b0e564c0c4948a070d1503ce06280710c36002409c811d000a155413780230c62358455980f31bae043c6ae40f387fe107c482890712da47f440582511011031601880c5005a186c002855500e2107c3188009027203cc07a810724f2) (ReplayFast.packedGroup 6 0x60e0b684a91f9505b6087814d097e129c7dd414d89861304174410f895a5ddc26284af239902f62b7857c81634c241d94087810e23644478a0c8123581c20680db0456060c0c7814d081a032c9f6822b054e01e49ba408791b2021c25b849f1f75021e7d884ab237501f6311841b1b7a145c45a879523fa02c43fa4043819a04bc0838d950321005e1b088b3002e22d2005c00b008630b403e80870b6a17542ef8c7f032631f2043d2dd00fa31e44118c2d02de0db40ef9417168a03941c68fe51fe206842df93ef18fd01f696e882306da077c03e85df0c4a4fc49f794170c0616240d68087013636849708254810f417c2df8cea80fb30b41b681df034201f4411944f0ad2340431c842102de175467e81ad22d901f60b792dd2d3e21c443a91f910de15a403e90430baa021c6798d9719dd01f641185b5289d010e0058c2d02de043402180f92d3e21d4437807d01721714043407dad3e21d447581bd02da02440ae93890199010e0b7862300fa586c43891f901220334a4d815d13f2151ca10818d0086041a048c16f2c3621c48fc8d971b2a05740ec810680fb02e40b7961b10ea21bc03e8087877a265a03ec16f2c3621c48fc80b90b6a16fc0ae949b019a496c0d49339036a4cfa005c10f0016021c03e80b8810f16fca66815c80fb30b40df80f9037a16d41b6870b017a02440558b17010e0d2c03e8688837f077c2dc85c502ba075c05c400b821e16d4a0b86410d36071c08781c10b12002c96e8c2d19d617140df8ce2838f190408785b506da077c9fa81a125ba02a413841c18b7216fc96e8cec821f30b408781c119c23b740e38b60838305bc1dd903a837f3654680410f837e0db40ef8c2d0342177c0e081c71dba043a0e3c16f03d2586a0e0cc2d037a02f6083836d185a104c6ca80bd019906fe616816f06da077c82181a1037e190434d41bf985a43fc0dec819104a03346ca8106836f209c4f840939c0a0f2c1e38093127905fe1a5802282cb032461d4141861a3d6c0f69032813303246334093809601248014067a832004a017c663005e0d4c11c80250a6a0d4c03380cb02a60554082814902fe06fc102406781961a0c04c81410126027c017866306a614d4012840d05722ae41cc81b70d0e0a1c46e81bf041100be0658643039a116c1e5868306520194065809903824d040658683013207040a080670c5600bc2a68093064e01141018393052e1f6c30a850f0efe1f743be402f81961a0c2a680990382059410183930a021bb41ec83eb005e1f6a0b2c1470a9a0264049948902ca0f4c01782f080cf174c03341b987a657ca0dbc365107906d648e805f11a906ce31b81ad0d0106c61ee96c100d9000e00196e280cb000c0324011800600420d5c0030711069e001972a833f000cb16419980062f220c8c00317a906360018ccc8317000c6474189800636320c2c0031b0506060018cba82fb000c604417b800635aa0bac0031a5d05ae0018d9082bb000c68141598006361a0a5c0031add05160018d928287000c61141398006326a09bc003194d04d60018bf8825f000c66d412d80062fb2094c0031aa904960018d568247000c69e411f8006356a08ac003182104460018bb4821f000c5b2410d80063202083c00319cd03e60018cfe81ef000c62b40f580063192079c003189503be0018c6881db000c29540e1800634ca06fc0031a3103760018d7281ab000c66140d18006362a067c0031a6d03360018d06818b000c6bc40c180062e5205cc00319e102de200821e816b1c6c40240b38c4e483c00a40b1a5ae033a057c3f9066a0efcb6240a587ee15ccb1b406d87a24dfa012c013294a000ca478d4f0006523cb97972b004a01b40128003291e5b846c1406d800631a41dc872f06760cd4619831518810096a4782070006362c0b9803b0006361c6328f991a52009465b40318c6a106c1088623011a47e44b6925b046e4e9ca3f87b50b1e235c05a84c6805f051cb60402587ee142c15181e524121a84b0d88b30f2a0ddc1be835d0061005600a80390b1217740368012802b005401c85890bba01b200ac0390b1217740a2949b0072162400a85451096045200ac04100721624001972b0bba00ac0128015015e22cc45a91f923fa029411b80572d561ddcb6c402b800632da012c00307f200ac06e8cdb004a333200ac643116622d48fc896d23fa029401793a728fe08dca7185a5002902bea4d864307f21c0c3838341088222cc45a91f912da47f4052802f274e51fc11b94e30b4a1ec439480eb00ae152c06f8379024e1d9caa240a58006356ca238d908147000c66d872f19fd02862d980a1014607ec25b91c68147130c173409d8006339c12e8d3c80f701ec0019532812f000c2c8407b80062e2c5b2833116e501c620888c3045e0baa020c041007216243db85dd1b6600e4443858880db18ec33a4041807216243e880390b12177405b804100f60d3c0e688e6808300e42c487b70bba104409b81c12c2252f44738445092e010202bc00301e234a2020c18902fa030201cc039051a003a01cc2e5007100f63e28304807300e401dc0031a9d00e600787630006003c187801328c65cac0108001196e000ca3180250bce18dc109842b07fe00cc19f82f915de362c45992a323f213ac3da87b304760ad415981b30362024412f83b920fd)))) (q (q (ReplayFast.packedGroup 6 0x84a068b6f01ca14c4b228b9d16c22cfc20f800f00a61a9c8be8065172e00440d08171011e024c23293651062022416a8f54812700848be80110142021c2ea8515173253a40d98b4e80a70d540058021281a14c40078b3f0e761a9c8be8b97002206840b8808f1f963d5c2ea8831228a014a007c00f004102267a28f4127723cea032c7570e520d5400580210a621a9c03282070436089c1048fcd1f663ef42ea850680cb0d54005802122fa02a4008808f1f8e1d5c7e2400fa2fa02a2005c0650016003c008806506a21cd4019818301ea100402f816f04ba07c405b400f80ca0d44044802d006600ec12e83fb2c8a034400781832ca202e4015400f86aa003c2c48355012502260058065869605fc032940d1875019610e80ae8017503429888292c8a4bdca468625011202d41a8835501ca002c04c80ac8017107c1a8835501ca20a496e85d500ca16240648141001606cc08789f118f50226a06964518ce14c404480b5a2fa0042044d40d011252342da882925ee189420f853106a20d2c1aa832d01d2092c0d480b5113621bc0fb81b7024102d6a7480eb049620a497b8625281a31841a88c2d291a14c41aa832d25b21ca40eb94cd2cc6134c2c48c49016a1de2074c08903be30b420f8c1d01e2548c441889d25b21ca49be96632bda068c0908f52815f05fc0579475002102be1a8834b02ca0d54072817f015b4b74032c1df0152022c79e40538936021a014c34d00ca00a432e811302ae0cb4323802b004603440c780f480530d340088029015e055c21b8065065a014c0e680ad0206136c07a40ad886e07341fa83bf087a00ac45980e901a2056409e80ac815f055c21b802900ca0d4c196834d031a105c32380cd01de00441df8999185a02bc081810c815f0efc0c683f9015e03a445980ad027a0572077c65d01de30b20abc3550025051637987a681df041c0ec86470226033408680172d8500a61aa80ef030a5334a4d80d100560cb42108029116623dc00940ef80ca0d4c1968355069a055cb9680130c8e07341fc8145034a03bc220414587f2191c0e68441116647e407a8181028a035406797290229060600b802a81df03bc0b580170301055e0328353065a541c32e810302f605f40ec83bf02f606040748188820710b408182310bf2165c90081cf0276055a0f5c3dd07a207aa000c4bb000108ce25e8000845f12e4000422d896e0002113c4b5000108962608000844716fc00042218962000210fc4ab0001086e2548000842b1294000421389460002106c4a10001082e24f80008413130c0004207897e0002102c361122507fe1df9482817b07fc05e400f85ee003a00ac11d0029080e1a989d883f7108417e41e5896600020a1c139033235240a141c38c3e188c07741b586760cd40c641ab8f5611820d0c5c50001067e9c39269075e0f4c17a41798d8e55420b4c5df0cce19849df408b811600020b2c165198d026604c8cfa821f05e4624402780ea079200fc01f004e029a050c0a109ee0002062d3651225023e0478000818303cc0da8134815713d40878000810f13c40438000800b05a4b1a40018002357405580051a8102ae05588272cc502ce0d0904a800b0304059801101560db405980050342070c1de903a81831a9c05540bfadca5bba05cc817049902cea3a80ab800a316c33180c101662094a808877112e03240d584010156090c0bf40b3a83202e203ec1ad2b5900060628569000101861df80a480831c8c399877e800335ec0008c5b000b519c0624001800a000420d86231b6a33aa002c203171d0006062800118b607ec10180a9002200141df808910463ea2000c001081a0fe41678203083610dc41d88b508820cb410d977a800335040008005086e031410180b318b617ac41183b900f9000602080bf18b6004406281bb00021a9c656400187e6001410180c50c72377403080011a3d02fe6ca80108083031420d82ff18b6188c7018010800b080c06283f9000a01045948d950376316c5c8841100c201445a6406188361a94459896d077618e423393a700c21432020c005040603140208c5b2dc21a9c5c84005818a080c5bc80bf2926316c20683f9083610dca058361169a4d2c002977b2b5102fe10180c5165202fc1018b79081a03140cf8b4d040a014462d4205842e103410182cf242e20ec2368b6c8407080c00883bf018a208c8684203a91e0312030c1a90f6201842c441c382ce4fdc1a2419f877e0fe454f8d7682f317bc5bd414198c2032467a4129861a070c0a041118342000c008903b01e70efc1de81228007000c088812d02f205f2001c003025203ca02bc05700bf00b401d405780ae04741dd83f3068203a42c4805f0376061202bc437033e080c1dd83f3023a10642d680e9116616248fc949b040a033c02b8236840b10642d688b323f2548c0684203805a034c01694a508c6047a0fdd42b008107be016802083d750a403641d987f2100c08340f781ee048c1fb80f281ef0fcc1fe80f6830704740ec803282db002c097414d868e492a087c10f02da05340c18fb883d309b4973804d02a9079604d80a683b3008406480f4813302645ce41d78a624b1497b41cd8392037c20f80dc8393106c20b80ce838f3844008412982e204a20e0c3d12d2906fe15682f2837b05bc2c541b5877204b20c7c0172515) (q (ReplayFast.packedGroup 6 0x121402f40398012015414d8039004203f407a801100ca1c6c07281bd0245019601c80210a6a00e4010800500ca03641778109030d019601c802100ca032c15040658072240c010403980260154360811d0b120a6c0048011023a0154216864b29de0d0c0e680f50142017c2cb961b077606a443a887310de22d405b81f50b5a14b409581310131002600480550bce035c360803901ca019a004c0550bce035c0f786c1007203dc07a80210012060c0e68071038a10b431187c710e221cc44c88b500ca262c06f810701f603fa032c7c710e622d443b88970c46073408f80dd019e033421d836f01fd0026004805480b705ec2ac812280ab03bc08e80350017002c4b240358042017c02d805500ca00340bd80f5299a162401a819280b70154032805b02fa52940b58d95001a03d202dc055294a071c0dd811480ab02240f78021002a03d402a862100fe048c06991e900b5015607a817b02ea070c8f4805480ff07bc010801500fd0226ab9806583de0084032818500be01feb7080f480cb004c010801500ca04e402b812c80cb52940328cb30332384406a40658042015c008405b81ca04ba02ac0e501f1000e00180b280830104245828680a307841db401d825a09740c8400d80a20074028873501120034010405180a203c424c805180220434049805b0116047408186410e6a01fc0618f67085a01441d691410b2e0f4c114811700aa03ac0d485b502662174437806503f1016e008873501e6043408e80932b96016ca629602821b5cb4a33802080cb09c4a6686270a2617a44118df109ca01943ba8f6703da40e2049c7352e5a024c8f5810d01265cb4087852304f5043e08785312161043e8f587352be1022e96e808a81271cd4b96802100fe0044079810f08220d3c11585f90026059c122952b039a024c45b886f03aa07fa087c7352e5a57c439a972d004201fc00880f3215504361228b588207040c03a899b2c0644b2081c6412742165c03983d12c0903860da800505bd02fe1dc825d0145029612e803a813b041c06f832f0246027483e93e503364f4492193e30c520a543cf817a814302fc07a408da312463c106919a80d30f44a0040298cd616c2002c0290c7a14cc03480291c4a001405083bf0119001600280e106aa358a046c34d02060234070800507e2028419680a518c5040e07080051b0103860709417005103b67b582271ee503a6820904504123d4a073c0e901ce08b41138fa681d3469c7d282332361039e7d08209235503862ea802880c341e41169074800b00141a680a1011a00a419680e90d4e208c0708cb301ce018420a881509b1039e0708c1c800b00a4a0b81030b6a03b4073834d01420d541a980291c4a06b431b8005083a359c40f92b70f6211446b04005986e331468d8d150802001440f920c820703a41aa8c510142039c21080ed06aa06cc6b040eda89600a2074ce250051039e0468355194103862a383f923f222ccb6140c79ef2437c10a90e881430044a478028811b00a4320808d027645fa046c08d005214f4779408d8052190409f917e80bb437c879820b21d100060009185232208b47ca403f8fa249a2018c0a10062436410590e48063089c10d90d2803306d406f832f020d005e07a94a501ca03c400c80d103de14d4014802d034e0db41fb8031021a06d400b8440806303d401f833101c200c40c5403f81ea0fdc108808d0c461104b308dbf116a21ccb0d87c7059a229c0ad8787108e237c07690b0803307bc014802d294a03c40d3836d01ea0fdc00c803e808f0fdc0148019811a006445a851e807f07bc07a94a501e20394066803f10e222cc4b0961b131648240b3879507ce50fc1e8949d036900fea5280cd021a190c0f7802923f225b411b947f01d61ca429a80e70a39006629a8211049e188c43991fd2c361f1c904880302ce00fc06382d5059a1e5456b804720fa229c219815b0f0e211c41a88c111be006422480ed00ba460c93186d3020213ba019c02300660fdc22088b510e658d410888b3049e188cb3086b70e3a0ac40ac88a725461e1c18b40e581d20392078d72d03dd03beb96802081d35cb407a8623294a00844aa8119039259440088e0300bd0396072802b294a069c07a802308560aec074949d004103a61fb83410e86053422080eb11665abc06840e580565294074802101ca00bc1df801081cb5294072802101d3118c06840e581ea0fdca5281a7087e188c01780111c06034400b803a819337f445a8873153e0e8409240bf82de017a05cc13501be048c4fc814a816f088c04581f8816b47f4b7b8892815f4a543f6400f801e2592056c25d065e0b7a050d0e121aa084c8764099a08202fc7f7409387f210ea044c02d002901fe1228341066e344a038c47f00d70d04009403980721622032c0651ed63dcc1098f6c80cb019486c821521c90196110823321a50006000822503ca3e3a000cf930002460a029c7e703a1012e025815f00ea07f4038819c801f0d5400580210a6220a433b8355001600842f4835500160084a06882906a20394007876900a602a4008808f167e2d8403580210d4e2e5c0b88f5902f23e02029c75d06aa002c010853110524bdc33b81d726fa175c1f4400f86aa002c01088290a62003c3bc835119ae4bdc33b81d726fa01fc2ea849a801f0d541a583510016) (ReplayFast.packedGroup 6 0xc7c04380ab0efa370c9b840078006002c0108535000a054a000c00b004200bc00040038002002c01080030066004c007800b0042001429a8001000600340e680070012005400b80c10022006407a80f71f32006c06481428037005c0078013001202e409b4019800e005400b80010016008400780192e62010a00cc007002a005c008800f01820fe401a40178002003c00580210a6a006200ac0010026002c01087d1002a1d54957800507664e1c0ed81d302920bc40368038802b001c00987d10016008400285350002005403b926f0efa5afc00b841101b606c40dc83b1009608aa00bc007002656340078063022100563e880030002002c0108535000a0ecc0ed81d3029200540f9877d00da067a00ac7d10e065a22001c0070002004c00580210d3a46b400a80032b1a005c3e280051b46007c02a83b307a2076c0a481b08007005c001401982ee009200bc0170eca001cb5f800b00420014009869d235a4a7200bc01500261a748d687c5000e000400580210a6a00143be819f0ffe01a200ac00f0016008400294a500261a748d68001000e1ca401780150eaa005c219803d008a17ec9f680e4802f1a5402a801703810056000800b00420014009802f0d3a46b400c8003046a029c06c804d05de1d4c94e40038002002c010802f00261a748d687c506d21a8c34a80070012001400180d901360e940d8805080070004005802100261a748d683690a761a8c34a80070a6a001400a800301b607ac028804b0be5000e000800b004200bc00140198002002c010802f000a14ec009869d235a1f141b486a30d2a001c29a801b00ea01cc03c882d002a0e94028937526f201a40d881970f261c6c06181af01e9003640c82ad0081001e000800b004200140378007001a027c04a801900020d849c2800b0042032c01b801d05061a1c3e2836a803b1c2c0008361270a103400580210a6a0024002877d0e4607841d9831d25a220f40934019801600840068095001e004c3238001081a14d400491ad24165864075809101ea039441d813709960372006c0070002002c010800500de0d849c2802f0002002401380a700ee0ecc3e787c50585001e000800b0042001403780132b1a001c053930700ee4cfa003d61700020d849c2800b004214d42ec838f0585000600780130016008429a800500320074006802300022354015800700ae0aa405585d90436087c7cb402b8a6a0014381900f235a054a000c361267e4a7401f870b07a21e2402980c50b020002011c7d12b1a0d84016933f007600fc7c283d127ae013498385d90355003600e800f0026529400c800b004214d4004800500464d94016803b1f0a5e34026877d0f061ca4006809f008a0344023802a801b3e1400683a70fbe02c201dd36506c21c2c9ec800100a61f841e89268805b4d9446a802d010e4e5c00d926e805b0b449eb4023801e004c00c800b004214d4002907d00460a7c14e803b005a3e5c02bd1ad0dea335c3be402d802600ec0058021000a14d4016900f02a500ee00780130032002c010800520fa008c142829d253a3e0c016c013003a0d84004870b0e064ccc8d6802d00761f9c3ec827d00ae0f441024057801e004c00c800b00420014046403b87364f6c1eb402d8fba1f8c7a74023801e004c00c800b00420014855401da94a003c00980190016008429a8005039a0074ac68025076a02740f4907d017e00ea00ec00f03b2004c00c80090016008400280c100b600b4011805f20fa025c00e8a9f00ad017e00780c100b6004c005802104b6038202dc00f0026002c010800501be041c0568122805b003c00980190059015e0ae8289024900e61e995650329004e0098039001600840b9801380160084a318009000a004c06883f9002200ac1df81fa8027002c01080bb002501563e296ec808f51fc4bb88850022151c0ac4045801204dc06e813500fa052a021c13500b6052a01ac00900562a7c0ac402d80220344021800b004200d407a80e51b2a011c01640358016173401a80230fa20efc32180210a6a001402b8101020a017c047805501b610447c680450455017e3e8848d2ad2176438582dd0109015e2e687d105ae002c01183f9077e10f445a91fd0042001404780550196036c208805720fa080c17782af0e3602d495083750075015e002814f03625afc0c38a2105e202148a1405587f20efc21e88b9112222cc4b680090056028c88f947f014a0c2201ac3f9077e10f445c88910016008429a810b064a1d0c0e582772b5600ec04780bf055500ce0028535037d00b60b68190802b5094b5a87828017002c009811d005a015400a80f701ea00d42f3806b0066110401d80e5116a083c29f40558012004402b802a8067010c20c841728c600ca021c009034d00e61e380e30086175c58080390795010e1e5804300aa56342158dec80ab015432183e306ce1a0c27f81012882051c28c946111aa3812021c0430846111c1e98dec80870f2c002804280ab284401a40439602177401cc497290e3902019c0090315005e15f81e1270d003600681e5045e464a006d183040e461a004d4a5001e0154004803900260914006807b01fa03d40198017008500ce1988022801b09140e680090022004c01c80550d82003401080fd01ea12140688033023500360098009002209140e6800d01ea))) (q (ReplayFast.packedGroup 4 0x8c019800b004649d4006800b004600a40278059004d00a6005802308f1009610c83df07ca085c010800d005207740408025075d00a61ef83e5076200963ef8e76803b001c6cc801c800b008c00293c300460034002802526d600bc013c0110d9e04840744025a77a02f43fd840f040900160128027010e16840028f38804f00940028201260e012401a8201004e16840184025a506021c2d08145123a1e9c00d87810ef2335c1718f7a803f00e40308233041241ca00bc00f0056185400b866f0d2a11da00ec00f0106007400081df0051000600f850100010076007802b25e614040008011004a166a001c0030151005e00e802b0ace00060008615000e005a01dd0c52192089c86040399ebe3d741138f608053058c284850512b5006600d8018800300a4000403782d2000201ac151000100ce2ca8000805f44b4000402da5ee0002015c661000100962f080008047177c00040218baa000200fc63d0001007631280008037208c00040198cee000200bc673000100563368000802719a4000400f8cce0002006c5eb0001002e2f48000801314c40004007800217a416740038a6600060058021000a004c0018001000e0044004870b201e023c7b38f6505163da2004c00b004200140018f8500160084002853500060554003801311aa) (q (ReplayFast.packedGroup 3 0x3c0098003002a01e499d803b03c640f4883822721e5005607381e701da3dba003c01b005900160058025001a0074269800480030004001c00b0042009448e87e107650006012800d0022005c0058003003e04a47168007001e00ac00a800b0042008c2808001006e05843c880ae8007002c0068003001600940108027123a00a4837822720e100a6005802920f20a4c8354029844e4182013c01720b1009600b800b004a009c00a80c6804f00340058002804b005c00580310fd2017200bc00b0042003401193b9002e009400886110251009604d8478802f009c0158025001610b42cb8953000e140c00b40278016) (ReplayFast.packedGroup 0 0x90032005c005800d002200940028001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37654 : (runProg 6 (evenMask 217) (s37654,get4 s37654 0) p37654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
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
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h38 h56 h62 h64 h80 h84 h91 h92 h102 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s37654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6981 u64 64),(R u1 Z3 1)⟩,⟨Z600,Z4146,Z600,Z600⟩,⟨(R u29 Z1508 29),(R (R Z5022 u38 38) u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),Z6120,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3463,(R (R Z7401 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z985 u84 84),Z4420,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1765,Z5217,Z1765,Z1765⟩,⟨(R u49 Z2494 49),Z6356,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3741,(R (R Z7474 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1155,Z4652,Z1155,Z1155⟩,⟨(R u103 Z2004 103),Z5493,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6556,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z489,Z3980,(R (R Z7642 u64 64) u92 92),Z489⟩,⟨Z1328,Z4837,Z1328,Z1328⟩,⟨Z2188,(R (R Z5796 u38 38) u102 102),Z2188,Z2188⟩,⟨(R u120 Z2891 120),(R Z6805 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u120 Z3299 120),Z7085,(R u65 Z22 65)⟩,⟨(R Z693 u16 16),Z4194,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1569 29),Z5067,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2336 45),Z6206,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3555,(R (R Z7418 u16 16) u80 80),(R Z188 u84 84)⟩,⟨(R u20 Z1005 20),Z4450,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1820,(R (R Z5259 u38 38) u102 102),Z1820,Z1820⟩,⟨(R u113 Z2514 113),Z6418,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z356,Z3794,Z7497,Z356⟩,⟨Z1195,Z4736,Z1195,Z1195⟩,⟨(R u103 Z2029 103),Z5545,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6608,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z508,(R (R Z4013 u38 38) u102 102),Z7675,Z508⟩,⟨(R u91 Z1400 91),Z4888,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2224,(R (R Z5970 u16 16) u80 80),Z2224,Z2224⟩,⟨(R Z2970 u60 60),(R Z6829 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,(R (R Z7194 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),Z4232,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5110,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2412 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z244,Z3632,(R (R (R Z7434 u16 16) u80 80) u92 92),Z244⟩,⟨(R u93 Z1082 93),Z4530,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,Z5302,Z1836,Z1836⟩,⟨(R u49 Z2532 49),Z6468,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z386,Z3825,Z7532,Z386⟩,⟨(R u20 Z1218 20),Z4761,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u45 Z2084 45),(R (R Z5608 u38 38) u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2822 120),Z6721,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z542,Z4062,Z7742,Z542⟩,⟨(R u29 Z1468 29),Z4927,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2253,Z6004,Z2253,Z2253⟩,⟨(R u124 Z3026 124),Z6856,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3399,(R (R Z7301 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z901,Z4352,Z901,Z901⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5158 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2466,(R (R Z6324 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R Z295 u102 102),Z3690,(R (R Z7453 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1133,(R (R Z4593 u38 38) u102 102),Z1133,Z1133⟩,⟨Z1859,(R (R Z5455 u38 38) u102 102),Z1859,Z1859⟩,⟨(R u49 Z2586 49),(R Z6516 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,Z7590,(R u65 Z441 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z4804 u38 38) u102 102),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2157,(R (R Z5718 u38 38) u102 102),Z2157,Z2157⟩,⟨(R u120 Z2875 120),Z6773,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z567,Z4095,(R Z7802 u64 64),Z567⟩,⟨(R u93 Z1492 93),Z4973,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2281,Z6052,Z2281,Z2281⟩,⟨(R u124 Z3086 124),Z6893,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3234 u61 61) u64 64),(R (R Z7068 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R (R Z614 u80 80) u92 92),(R (R Z4154 u38 38) u102 102),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1528 93),Z5037,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z6146,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u20 Z158 20),Z3495,(R (R Z7405 u16 16) u80 80),(R u20 Z158 20)⟩,⟨(R u20 Z993 20),Z4430,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1788 u39 39),(R (R Z5226 u38 38) u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2499 49),Z6366,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3760,(R (R Z7479 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1167,Z4670,Z1167,Z1167⟩,⟨(R u103 Z2010 103),Z5511,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z2668 124),Z6570,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z496,Z3990,(R Z7651 u64 64),Z496⟩,⟨Z1341,Z4853,Z1341,Z1341⟩,⟨Z2197,(R (R Z5806 u38 38) u102 102),Z2197,Z2197⟩,⟨(R u49 Z2907 49),Z6812,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z3310 120),(R Z7107 u92 92),(R u65 Z26 65)⟩,⟨Z714,Z4210,Z714,Z714⟩,⟨(R u93 Z1583 93),Z5091,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2362 109),Z6220,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3591,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z192 u84 84)⟩,⟨(R u20 Z1009 20),Z4467,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1824,Z5267,Z1824,Z1824⟩,⟨(R u113 Z2518 113),Z6428,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z363,Z3810,Z7503,Z363⟩,⟨Z1199,Z4741,Z1199,Z1199⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R Z5554 u38 38) u102 102),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨Z2787,Z6640,Z2787,Z2787⟩⟩,⟨⟨Z512,Z4021,(R Z7690 u92 92),Z512⟩,⟨(R u91 Z1404 91),Z4907,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2236,Z5978,Z2236,Z2236⟩,⟨(R u124 Z2986 124),(R (R Z6838 u64 64) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,(R (R Z7200 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z830,Z4252,Z830,Z830⟩,⟨(R Z1654 u92 92),(R (R Z5118 u38 38) u102 102),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z261,Z3639,(R (R (R Z7438 u16 16) u80 80) u92 92),Z261⟩,⟨Z1098,Z4552,Z1098,Z1098⟩,⟨Z1846,Z5424,Z1846,Z1846⟩,⟨(R u113 Z2553 113),Z6476,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z398,Z3845,(R Z7551 u64 64),Z398⟩,⟨Z1235,Z4771,Z1235,Z1235⟩,⟨(R u109 Z2116 109),Z5616,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2829 103),(R (R Z6733 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u91 Z546 91),Z4078,(R Z7753 u64 64),(R u91 Z546 91)⟩,⟨(R u29 Z1473 29),Z4932,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2266 u60 60),Z6016,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3031 124),(R Z6862 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3427,Z7314,(R u1 Z100 1)⟩,⟨Z928,Z4378,Z928,Z928⟩,⟨(R Z1734 u38 38),Z5173,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2473,(R (R Z6330 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R Z299 u102 102),Z3708,(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z299 u102 102)⟩,⟨Z1140,(R (R Z4597 u38 38) u102 102),Z1140,Z1140⟩,⟨Z1863,Z5463,Z1863,Z1863⟩,⟨(R u113 Z2602 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z460,Z3878,Z7606,Z460⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4813,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2170,Z5732,Z2170,Z2170⟩,⟨(R u120 Z2879 120),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z574,Z4117,Z574,Z574⟩,⟨(R u93 Z1496 93),Z4981,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2285 124),(R Z6060 u92 92),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3095 124),(R (R Z6933 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3259,(R (R Z7075 u16 16) u80 80),(R u1 Z13 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4162,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5050,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),Z6180,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z163,Z3512,(R (R Z7409 u16 16) u80 80),Z163⟩,⟨(R u20 Z997 20),(R (R Z4434 u38 38) u102 102),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u103 Z1798 103),Z5234,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2505 49),Z6384,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3764,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u103 Z342 103)⟩,⟨Z1179,Z4676,Z1179,Z1179⟩,⟨(R u103 Z2016 103),Z5532,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2688 49),Z6578,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z500,Z3996,Z7660,Z500⟩,⟨Z1352,Z4861,Z1352,Z1352⟩,⟨Z2209,Z5846,Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z6820,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3320,(R Z7151 u64 64),(R u65 Z30 65)⟩,⟨(R Z721 u80 80),Z4216,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),Z5096,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2385 45),Z6248,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R (R Z7426 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u29 Z1044 29),Z4516,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5276,Z1828,Z1828⟩,⟨(R u49 Z2523 49),Z6440,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z372,Z3816,(R Z7513 u92 92),Z372⟩,⟨Z1203,Z4750,Z1203,Z1203⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5571,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6664,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z525,Z4028,(R Z7706 u92 92),Z525⟩,⟨(R (R u91 Z1409 91) u92 92),(R (R Z4912 u38 38) u102 102),(R (R u91 Z1409 91) u92 92),(R (R u91 Z1409 91) u92 92)⟩,⟨Z2240,(R Z5986 u92 92),Z2240,Z2240⟩,⟨Z2999,Z6842,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R Z7245 u92 92),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4332,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z5139 u38 38) u102 102),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨Z2440,(R (R Z6312 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨Z275,Z3647,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z275⟩,⟨Z1108,Z4563,Z1108,Z1108⟩,⟨Z1851,Z5432,Z1851,Z1851⟩,⟨(R u113 Z2557 113),(R Z6494 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3853,Z7570,(R Z403 u80 80)⟩,⟨(R u120 Z1242 120),Z4777,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2133,(R (R Z5624 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u103 Z2833 103),(R Z6747 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z551,Z4082,(R Z7775 u64 64),Z551⟩,⟨(R u93 Z1484 93),(R (R Z4957 u38 38) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2271 124),(R Z6028 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 (R u91 Z3035 91) 124),Z6869,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩⟩,⟨⟨⟨Z113,Z3451,(R Z7347 u92 92),Z113⟩,⟨(R Z932 u84 84),(R (R Z4385 u38 38) u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1752,Z5186,Z1752,Z1752⟩,⟨(R Z2483 u80 80),(R (R Z6340 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z308,Z3718,(R (R Z7466 u16 16) u80 80),Z308⟩,⟨Z1145,(R (R Z4602 u38 38) u102 102),Z1145,Z1145⟩,⟨Z1867,Z5468,Z1867,Z1867⟩,⟨(R u113 Z2612 113),Z6537,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z472,Z3882,(R Z7622 u64 64),Z472⟩,⟨Z1310,Z4819,Z1310,Z1310⟩,⟨Z2179,Z5742,Z2179,Z2179⟩,⟨(R u120 Z2883 120),(R (R Z6786 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z581,Z4122,Z581,Z581⟩,⟨Z1500,Z5002,Z1500,Z1500⟩,⟨(R u45 Z2297 45),Z6078,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z6939 u16 16) u80 80),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 (R u120 Z3295 120) 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4170,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z5062,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2330 45),(R Z6190 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z178,Z3536,(R (R Z7413 u16 16) u80 80),Z178⟩,⟨(R u20 Z1001 20),Z4444,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u103 Z1810 103),Z5240,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2510 113),(R Z6408 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3771,Z7489,(R u103 Z346 103)⟩,⟨Z1186,Z4706,Z1186,Z1186⟩,⟨(R u103 Z2025 103),Z5537,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2731,(R Z6600 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z504,Z4006,Z7668,Z504⟩,⟨(R Z1356 u92 92),(R (R Z4870 u38 38) u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2217,Z5958,Z2217,Z2217⟩,⟨(R u62 Z2953 62),Z6824,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨Z35,Z3325,(R (R Z7190 u16 16) u80 80),Z35⟩,⟨(R Z746 u16 16),(R (R Z4220 u38 38) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1617,Z5105,Z1617,Z1617⟩,⟨(R u45 Z2398 45),Z6280,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3617,(R (R Z7430 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1065,(R (R Z4520 u38 38) u102 102),Z1065,Z1065⟩,⟨Z1832,(R (R Z5284 u38 38) u102 102),Z1832,Z1832⟩,⟨(R u49 Z2528 49),(R Z6452 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z380,Z3821,Z7524,Z380⟩,⟨Z1209,Z4755,Z1209,Z1209⟩,⟨Z2074,Z5598,Z2074,Z2074⟩,⟨(R u120 Z2818 120),Z6713,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z536 u27 27),Z4050,Z7734,(R Z536 u27 27)⟩,⟨(R u20 Z1424 20),Z4922,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2246,Z5994,Z2246,Z2246⟩,⟨(R (R Z3021 u27 27) u60 60),Z6849,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,(R (R Z7297 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4336 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5147,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6318 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z285,Z3663,(R (R Z7447 u16 16) u80 80),Z285⟩,⟨Z1122,Z4572,Z1122,Z1122⟩,⟨Z1855,Z5437,Z1855,Z1855⟩,⟨(R u49 Z2576 49),(R Z6504 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3857,(R Z7577 u64 64),(R u1 Z408 1)⟩,⟨Z1254,Z4799,Z1254,Z1254⟩,⟨Z2150,Z5642,Z2150,Z2150⟩,⟨(R u120 Z2871 120),(R Z6763 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4086 u38 38) u102 102),(R Z7793 u64 64),(R u91 Z557 91)⟩,⟨(R u93 Z1488 93),Z4968,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 Z2276 124),(R (R Z6042 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3080 124),(R Z6873 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,Z7371,(R u65 Z118 65)⟩,⟨Z955,Z4393,Z955,Z955⟩,⟨(R Z1760 u102 102),Z5212,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2487 u80 80),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z325 u39 39),Z3733,(R (R Z7470 u16 16) u80 80),(R Z325 u39 39)⟩,⟨Z1149,(R (R Z4618 u38 38) u102 102),Z1149,Z1149⟩,⟨Z1871,(R (R Z5476 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z6544,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z478,Z3886,(R Z7636 u92 92),Z478⟩,⟨Z1321,Z4828,Z1321,Z1321⟩,⟨Z2184,(R (R Z5756 u38 38) u102 102),Z2184,Z2184⟩,⟨(R u120 Z2887 120),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4132,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5007,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2313 109),Z6090,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6949,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7008 u64 64),(R u1 Z4 1)⟩,⟨Z606,Z4148,Z606,Z606⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5023 u38 38) u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2318 109),(R Z6128 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3464,(R (R Z7402 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u20 Z990 20),Z4426,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1785,Z5221,Z1785,Z1785⟩,⟨(R u49 Z2495 49),(R Z6358 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z331,Z3756,(R (R Z7475 u16 16) u80 80),Z331⟩,⟨Z1158,Z4654,Z1158,Z1158⟩,⟨(R u103 Z2007 103),Z5494,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6560,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z491,Z3982,Z7644,Z491⟩,⟨Z1329,Z4849,Z1329,Z1329⟩,⟨Z2189,(R (R Z5797 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u120 Z2892 120),Z6806,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u124 (R u120 Z3307 120) 124),Z7086,(R u65 Z23 65)⟩,⟨(R Z694 u16 16),Z4202,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5068,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6210,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z189,Z3559,(R (R Z7419 u16 16) u80 80),Z189⟩,⟨(R u20 Z1006 20),Z4451,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1821,Z5261,Z1821,Z1821⟩,⟨(R u113 Z2515 113),Z6420,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z357,Z3795,Z7498,Z357⟩,⟨Z1196,Z4737,Z1196,Z1196⟩,⟨Z2030,Z5550,Z2030,Z2030⟩,⟨(R u120 Z2764 120),Z6630,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z509,(R (R Z4014 u38 38) u102 102),Z7676,Z509⟩,⟨(R u91 Z1401 91),Z4893,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2225,(R (R Z5972 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u124 Z2975 124),(R Z6830 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R (R Z7195 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),Z4234,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5114,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6300 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z247,Z3633,(R (R (R Z7435 u16 16) u80 80) u92 92),Z247⟩,⟨(R u93 Z1083 93),Z4531,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5306,Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z6470,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z389,Z3830,Z7533,Z389⟩,⟨Z1229,Z4767,Z1229,Z1229⟩,⟨Z2107,Z5610,Z2107,Z2107⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6723,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z543,Z4070,Z7743,Z543⟩,⟨(R u29 Z1469 29),(R (R Z4928 u38 38) u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2255,Z6006,Z2255,Z2255⟩,⟨(R u124 Z3028 124),Z6857,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R (R Z7305 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z908,Z4366,Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5159 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2467,(R (R Z6325 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R Z296 u102 102),Z3691,(R (R Z7454 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1134,(R (R Z4594 u38 38) u102 102),Z1134,Z1134⟩,⟨Z1860,Z5457,Z1860,Z1860⟩,⟨(R u49 Z2587 49),(R Z6520 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R Z7596 u64 64),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),Z4806,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,(R (R Z5719 u38 38) u102 102),Z2158,Z2158⟩,⟨(R u120 Z2876 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z568,Z4099,(R Z7822 u64 64),Z568⟩,⟨(R u93 Z1493 93),Z4974,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2282 124),Z6054,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3089 124),(R Z6900 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3235 u61 61) u64 64),(R (R Z7069 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z615 u92 92),(R (R Z4155 u38 38) u102 102),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1529 93),Z5041,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),Z6148,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z159,Z3496,(R (R Z7406 u16 16) u80 80),Z159⟩,⟨(R u20 Z994 20),Z4431,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1789,Z5228,Z1789,Z1789⟩,⟨(R u49 Z2500 49),Z6368,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3761,(R (R Z7481 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1169,Z4671,Z1169,Z1169⟩,⟨(R u103 Z2012 103),(R (R Z5512 u38 38) u102 102),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6572,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z497,Z3992,Z7653,Z497⟩,⟨Z1342,Z4854,Z1342,Z1342⟩,⟨Z2198,(R (R Z5810 u38 38) u102 102),Z2198,Z2198⟩,⟨(R u49 Z2908 49),(R Z6817 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3317,Z7110,(R u65 Z27 65)⟩,⟨(R Z718 u80 80),Z4211,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5092,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6224,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩⟩,⟨⟨(R Z193 u84 84),Z3594,(R (R (R Z7423 u16 16) u80 80) u92 92),(R Z193 u84 84)⟩,⟨(R u20 Z1010 20),Z4468,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1825,(R (R Z5268 u38 38) u102 102),Z1825,Z1825⟩,⟨(R u113 Z2519 113),Z6430,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z365,Z3811,Z7505,Z365⟩,⟨Z1200,(R (R Z4742 u38 38) u102 102),Z1200,Z1200⟩,⟨(R (R (R Z2054 u38 38) u39 39) u56 56),(R (R Z5558 u38 38) u102 102),(R (R (R Z2054 u38 38) u39 39) u56 56),(R (R (R Z2054 u38 38) u39 39) u56 56)⟩,⟨Z2802,Z6644,Z2802,Z2802⟩⟩,⟨⟨Z513,Z4022,(R Z7691 u92 92),Z513⟩,⟨(R u91 Z1406 91),Z4908,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2237,Z5980,Z2237,Z2237⟩,⟨(R u124 Z2987 124),Z6839,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4314,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5122,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z264,Z3642,(R (R (R Z7439 u16 16) u80 80) u92 92),Z264⟩,⟨Z1099,(R (R Z4555 u38 38) u102 102),Z1099,Z1099⟩,⟨Z1847,Z5425,Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z6480,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3847,Z7553,(R Z400 u80 80)⟩,⟨(R u120 Z1236 120),Z4773,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u109 Z2121 109),(R (R Z5618 u38 38) u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),Z6736,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z547,Z4079,Z7769,Z547⟩,⟨(R u29 Z1475 29),Z4936,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2267 u60 60),Z6020,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u91 Z3032 91) 124),Z6863,(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3428,Z7324,(R u1 Z101 1)⟩,⟨Z929,Z4380,Z929,Z929⟩,⟨(R Z1735 u38 38),Z5177,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2475,(R (R Z6332 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z300,Z3710,(R (R Z7461 u16 16) u80 80),Z300⟩,⟨Z1142,(R (R Z4599 u38 38) u102 102),Z1142,Z1142⟩,⟨Z1864,(R (R Z5464 u38 38) u102 102),Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z6533,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z465,Z3879,(R Z7611 u64 64),Z465⟩,⟨(R u93 Z1299 93),Z4815,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,Z5733,Z2171,Z2171⟩,⟨(R u120 Z2880 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z575,Z4118,Z575,Z575⟩,⟨(R u93 Z1497 93),(R (R Z4982 u38 38) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2287 124),Z6062,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3099 124),(R (R Z6934 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3260,(R (R Z7076 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4164,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1552 u126 126),Z5058,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z172,Z3525,(R (R (R Z7410 u16 16) u64 64) u80 80),Z172⟩,⟨(R u20 Z998 20),(R (R Z4435 u38 38) u102 102),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1800,Z5236,Z1800,Z1800⟩,⟨(R u113 Z2506 113),Z6392,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z343,Z3765,(R (R Z7486 u16 16) u80 80),Z343⟩,⟨Z1180,Z4690,Z1180,Z1180⟩,⟨(R u103 Z2021 103),(R (R Z5533 u38 38) u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2693 49),Z6580,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z501,Z3998,Z7661,Z501⟩,⟨Z1353,Z4862,Z1353,Z1353⟩,⟨Z2210,Z5856,Z2210,Z2210⟩,⟨Z2942,Z6821,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,(R (R Z7173 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z722,(R (R Z4217 u38 38) u102 102),Z722,Z722⟩,⟨(R u93 Z1594 93),Z5097,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2386 45),(R Z6252 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3614,(R (R Z7427 u16 16) u80 80),(R u1 Z201 1)⟩,⟨(R u29 Z1050 29),(R (R Z4517 u38 38) u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1829,(R (R Z5278 u38 38) u102 102),Z1829,Z1829⟩,⟨(R u49 Z2524 49),Z6444,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3817,(R Z7516 u92 92),(R Z374 u16 16)⟩,⟨Z1204,Z4751,Z1204,Z1204⟩,⟨(R u103 Z2065 103),Z5572,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u120 Z2815 120),Z6668,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z530,Z4032,(R (R Z7717 u64 64) u92 92),Z530⟩,⟨(R (R u91 Z1410 91) u92 92),Z4915,(R (R u91 Z1410 91) u92 92),(R (R u91 Z1410 91) u92 92)⟩,⟨Z2241,(R Z5988 u92 92),Z2241,Z2241⟩,⟨Z3011,Z6843,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,Z7265,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4333 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z5141,Z1659,Z1659⟩,⟨Z2446,(R (R Z6313 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z276,Z3649,(R (R Z7444 u16 16) u80 80),Z276⟩,⟨Z1111,Z4564,Z1111,Z1111⟩,⟨Z1852,Z5433,Z1852,Z1852⟩,⟨(R u113 Z2558 113),(R Z6496 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3854,Z7571,(R Z404 u80 80)⟩,⟨(R u120 Z1243 120),Z4778,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2136,Z5632,Z2136,Z2136⟩,⟨(R u120 Z2867 120),(R (R Z6749 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4083,Z7776,(R u91 Z554 91)⟩,⟨(R u93 Z1485 93),Z4960,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2272,Z6032,Z2272,Z2272⟩,⟨(R u91 Z3041 91),Z6870,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,Z7354,(R u65 Z115 65)⟩,⟨(R Z933 u84 84),(R (R Z4386 u38 38) u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1753,Z5208,Z1753,Z1753⟩,⟨(R Z2484 u80 80),(R (R Z6342 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z314,Z3719,(R (R (R Z7467 u16 16) u64 64) u80 80),Z314⟩,⟨Z1146,(R (R Z4603 u38 38) u102 102),Z1146,Z1146⟩,⟨Z1868,Z5472,Z1868,Z1868⟩,⟨(R u113 Z2613 113),Z6538,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z475,Z3883,(R Z7633 u92 92),Z475⟩,⟨Z1311,Z4821,Z1311,Z1311⟩,⟨Z2180,Z5746,Z2180,Z2180⟩,⟨(R u120 Z2884 120),(R (R Z6787 u16 16) u80 80),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z585,Z4123,Z585,Z585⟩,⟨(R u29 Z1501 29),(R (R Z5003 u38 38) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2301 45),Z6080,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R (R Z6940 u16 16) u80 80),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3296 124),Z7082,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4172,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),Z5063,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6192 u92 92),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z180,Z3539,(R (R Z7415 u16 16) u80 80),Z180⟩,⟨(R u20 Z1002 20),Z4446,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1815,Z5242,Z1815,Z1815⟩,⟨(R u113 Z2511 113),Z6410,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z347,Z3773,(R Z7490 u92 92),Z347⟩,⟨Z1190,Z4707,Z1190,Z1190⟩,⟨(R u103 Z2026 103),Z5541,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2734,Z6602,Z2734,Z2734⟩⟩,⟨⟨Z505,Z4008,(R Z7672 u64 64),Z505⟩,⟨(R Z1357 u92 92),(R (R Z4871 u38 38) u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2219,Z5960,Z2219,Z2219⟩,⟨(R u62 Z2963 62),Z6825,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,(R (R (R Z7191 u16 16) u80 80) u92 92),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z4227,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1627 u16 16),(R (R Z5106 u38 38) u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2409 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3618,(R (R Z7431 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z4526,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z5293,Z1833,Z1833⟩,⟨(R u49 Z2529 49),Z6456,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z382,Z3822,Z7525,Z382⟩,⟨(R u20 Z1212 20),Z4757,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u120 Z2075 120),(R (R Z5599 u38 38) u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6714,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z537 u27 27),Z4051,Z7735,(R Z537 u27 27)⟩,⟨Z1425,Z4923,Z1425,Z1425⟩,⟨Z2247,Z5996,Z2247,Z2247⟩,⟨(R (R Z3022 u27 27) u60 60),Z6850,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3393,(R (R Z7298 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z883,Z4341,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5148 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6320 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z287,Z3665,(R (R Z7450 u16 16) u80 80),Z287⟩,⟨Z1127,Z4585,Z1127,Z1127⟩,⟨Z1856,Z5438,Z1856,Z1856⟩,⟨(R u49 Z2577 49),(R Z6508 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R Z7582 u92 92),(R u1 Z414 1)⟩,⟨(R u29 Z1260 29),Z4800,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2151,Z5646,Z2151,Z2151⟩,⟨(R u120 Z2872 120),(R (R Z6764 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4087 u38 38) u102 102),(R Z7795 u64 64),(R u91 Z558 91)⟩,⟨(R u93 Z1489 93),Z4969,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2277,Z6046,Z2277,Z2277⟩,⟨(R u124 Z3081 124),(R Z6877 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,(R (R Z7398 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z962 u27 27),Z4396,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1761 u102 102),(R (R Z5213 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2490 49),Z6350,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3735,(R (R Z7471 u16 16) u80 80),(R Z326 u39 39)⟩,⟨Z1151,(R (R Z4619 u38 38) u102 102),Z1151,Z1151⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5480 u38 38) u102 102),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u113 Z2617 113),Z6546,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z483,Z3974,(R Z7637 u92 92),Z483⟩,⟨Z1322,(R (R Z4829 u38 38) u102 102),Z1322,Z1322⟩,⟨Z2185,(R (R Z5760 u38 38) u102 102),Z2185,Z2185⟩,⟨(R u120 Z2888 120),Z6793,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4134,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1505 29),Z5011,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z6092,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6953,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u62 (R Z3183 u61 61) 62),(R Z7015 u64 64),(R u1 Z5 1)⟩,⟨(R (R Z612 u80 80) u92 92),Z4152,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5024 u38 38) u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2319 109),Z6132,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3465,(R (R Z7403 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u20 Z991 20),Z4427,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1786 u39 39),Z5224,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2496 49),(R Z6360 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3758,(R (R Z7477 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1161,Z4655,Z1161,Z1161⟩,⟨(R u103 Z2008 103),Z5498,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z2662 124),Z6564,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z492,Z3983,Z7645,Z492⟩,⟨Z1330,(R (R Z4850 u38 38) u102 102),Z1330,Z1330⟩,⟨Z2192,(R (R Z5801 u38 38) u102 102),Z2192,Z2192⟩,⟨(R u49 Z2895 49),(R Z6807 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u124 (R u120 Z3308 120) 124),Z7089,(R u65 Z24 65)⟩,⟨(R Z695 u16 16),Z4203,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),Z5072,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),Z6212,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3566,(R (R Z7420 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R u20 Z1007 20),Z4452,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1822,Z5262,Z1822,Z1822⟩,⟨(R u113 Z2516 113),Z6424,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z359,Z3797,(R Z7500 u64 64),Z359⟩,⟨Z1197,Z4738,Z1197,Z1197⟩,⟨Z2048,(R (R Z5552 u38 38) u102 102),Z2048,Z2048⟩,⟨(R u120 Z2773 120),Z6632,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z510,(R (R Z4015 u38 38) u102 102),(R Z7688 u92 92),Z510⟩,⟨(R u91 Z1402 91),Z4897,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨Z2230,Z5974,Z2230,Z2230⟩,⟨(R u124 Z2976 124),(R Z6831 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,(R (R Z7196 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),Z4250,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5116,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2420 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z249,Z3635,(R (R (R Z7436 u16 16) u80 80) u92 92),Z249⟩,⟨Z1091,Z4532,Z1091,Z1091⟩,⟨Z1838,Z5420,Z1838,Z1838⟩,⟨(R u113 Z2551 113),Z6472,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z391,Z3842,(R Z7538 u64 64),Z391⟩,⟨Z1230,Z4769,Z1230,Z1230⟩,⟨(R u109 Z2110 109),Z5611,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2827 103),Z6724,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u91 Z544 91),Z4071,(R Z7747 u64 64),(R u91 Z544 91)⟩,⟨(R u29 Z1470 29),Z4930,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2257,Z6008,Z2257,Z2257⟩,⟨(R u124 (R u91 Z3029 91) 124),Z6858,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3422,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z926,Z4372,Z926,Z926⟩,⟨Z1712,(R (R Z5160 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2469,(R (R Z6326 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R Z297 u102 102),Z3703,(R (R Z7455 u16 16) u80 80),(R Z297 u102 102)⟩,⟨Z1137,(R (R Z4595 u38 38) u102 102),Z1137,Z1137⟩,⟨Z1861,Z5458,Z1861,Z1861⟩,⟨(R u49 Z2589 49),(R Z6524 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z455,Z3875,(R Z7604 u64 64),Z455⟩,⟨(R u93 Z1287 93),Z4808,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,(R (R Z5720 u38 38) u102 102),Z2159,Z2159⟩,⟨(R u120 Z2877 120),(R (R Z6780 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z569,Z4103,Z569,Z569⟩,⟨(R u93 Z1494 93),Z4978,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2283,Z6056,Z2283,Z2283⟩,⟨(R u124 Z3090 124),(R (R Z6902 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3237 u61 61),(R (R Z7070 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R (R Z616 u80 80) u92 92),(R (R Z4156 u38 38) u102 102),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1531 93),Z5042,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3501,(R (R Z7407 u16 16) u80 80),(R u20 Z160 20)⟩,⟨(R u20 Z995 20),Z4432,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u103 Z1796 103),Z5229,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2502 49),Z6378,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z340,Z3762,(R (R (R Z7482 u16 16) u64 64) u80 80),Z340⟩,⟨Z1172,Z4672,Z1172,Z1172⟩,⟨(R u103 Z2013 103),Z5515,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u49 Z2682 49),Z6574,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z498,Z3993,Z7654,Z498⟩,⟨Z1350,Z4858,Z1350,Z1350⟩,⟨Z2199,Z5838,Z2199,Z2199⟩,⟨(R u113 Z2921 113),(R Z6818 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3318,Z7112,(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z4212,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5093 u38 38) u102 102),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2382,(R (R Z6234 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z194,Z3595,(R (R Z7424 u16 16) u80 80),Z194⟩,⟨(R u20 Z1015 20),Z4513,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1826,Z5270,Z1826,Z1826⟩,⟨(R u113 Z2521 113),Z6432,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z366,Z3813,Z7506,Z366⟩,⟨Z1201,Z4744,Z1201,Z1201⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5566,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨Z2805,Z6648,Z2805,Z2805⟩⟩,⟨⟨Z519,Z4024,(R Z7699 u92 92),Z519⟩,⟨(R (R u91 Z1407 91) u92 92),Z4910,(R (R u91 Z1407 91) u92 92),(R (R u91 Z1407 91) u92 92)⟩,⟨Z2238,Z5982,Z2238,Z2238⟩,⟨(R u124 Z2988 124),Z6840,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,Z7202,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4318,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1656 u80 80),Z5126,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2424 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z269 u38 38),Z3644,(R (R (R Z7441 u16 16) u80 80) u92 92),(R Z269 u38 38)⟩,⟨Z1105,(R (R Z4556 u38 38) u102 102),Z1105,Z1105⟩,⟨Z1848,Z5426,Z1848,Z1848⟩,⟨(R u113 Z2555 113),Z6484,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3850,(R Z7556 u64 64),(R Z401 u80 80)⟩,⟨(R u120 Z1237 120),Z4774,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u109 Z2122 109),(R (R Z5619 u38 38) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,Z6740,Z2831,Z2831⟩⟩,⟨⟨(R u91 Z548 91),Z4080,Z7770,(R u91 Z548 91)⟩,⟨(R u29 Z1477 29),Z4952,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2269,Z6024,Z2269,Z2269⟩,⟨(R u124 Z3033 124),Z6864,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3430,(R Z7344 u92 92),(R u1 Z103 1)⟩,⟨(R Z930 u84 84),Z4381,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,Z5178,Z1736,Z1736⟩,⟨Z2478,(R (R Z6334 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z302,Z3715,(R (R Z7462 u16 16) u80 80),Z302⟩,⟨Z1143,(R (R Z4600 u38 38) u102 102),Z1143,Z1143⟩,⟨Z1865,Z5466,Z1865,Z1865⟩,⟨(R u113 Z2604 113),Z6534,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z466,Z3880,Z7612,Z466⟩,⟨Z1307,Z4816,Z1307,Z1307⟩,⟨Z2176,Z5737,Z2176,Z2176⟩,⟨(R u120 Z2881 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z579,Z4119,Z579,Z579⟩,⟨(R u93 Z1498 93),Z4986,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 Z2288 124),Z6066,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3261,(R (R Z7077 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4166,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,Z5059,Z1553,Z1553⟩,⟨(R u109 Z2328 109),Z6184,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z174,Z3528,(R (R Z7411 u16 16) u80 80),Z174⟩,⟨(R u20 Z999 20),Z4442,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u103 Z1808 103),Z5237,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2508 113),Z6404,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3767,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u103 Z344 103)⟩,⟨Z1181,Z4691,Z1181,Z1181⟩,⟨(R u103 Z2022 103),Z5535,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2708 113),Z6584,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z3999,(R Z7666 u64 64),Z502⟩,⟨(R Z1354 u92 92),Z4863,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2211,Z5954,Z2211,Z2211⟩,⟨Z2946,Z6822,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,(R (R Z7188 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z724,(R (R Z4218 u38 38) u102 102),Z724,Z724⟩,⟨(R u93 Z1595 93),Z5101,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2394 45),Z6256,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3615,(R (R Z7428 u16 16) u80 80),(R u1 Z207 1)⟩,⟨(R u29 Z1051 29),(R (R Z4518 u38 38) u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1830,(R (R Z5279 u38 38) u102 102),Z1830,Z1830⟩,⟨(R u49 Z2525 49),(R Z6448 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3818,(R (R Z7521 u64 64) u92 92),(R Z377 u16 16)⟩,⟨(R u20 Z1206 20),Z4753,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z5576,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6672 u64 64),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R Z533 u27 27),Z4046,(R (R Z7722 u64 64) u92 92),(R Z533 u27 27)⟩,⟨(R (R u91 Z1411 91) u92 92),Z4916,(R (R u91 Z1411 91) u92 92),(R (R u91 Z1411 91) u92 92)⟩,⟨Z2242,Z5990,Z2242,Z2242⟩,⟨Z3016,(R Z6847 u64 64),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,(R (R Z7293 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4334 u38 38) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5142,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2456 u64 64),(R (R Z6314 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z281,Z3651,(R (R Z7445 u16 16) u80 80),Z281⟩,⟨Z1114,Z4567,Z1114,Z1114⟩,⟨Z1853,(R (R Z5434 u38 38) u102 102),Z1853,Z1853⟩,⟨Z2574,(R Z6500 u92 92),Z2574,Z2574⟩⟩,⟨⟨(R Z405 u80 80),Z3855,Z7572,(R Z405 u80 80)⟩,⟨(R u120 Z1247 120),Z4779,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2139,Z5633,Z2139,Z2139⟩,⟨(R u120 Z2868 120),Z6750,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4084,(R Z7781 u64 64),(R u91 Z555 91)⟩,⟨(R u93 Z1486 93),Z4961,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2274 124),Z6034,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u91 Z3044 91),Z6871,(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,Z7356,(R u65 Z116 65)⟩,⟨Z934,(R (R Z4387 u38 38) u102 102),Z934,Z934⟩,⟨Z1754,Z5209,Z1754,Z1754⟩,⟨(R Z2485 u80 80),(R (R Z6344 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z317,Z3726,(R (R Z7468 u16 16) u80 80),Z317⟩,⟨Z1147,(R (R Z4604 u38 38) u102 102),Z1147,Z1147⟩,⟨Z1869,(R (R Z5474 u38 38) u102 102),Z1869,Z1869⟩,⟨(R u113 Z2614 113),Z6540,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z476,Z3884,(R Z7634 u92 92),Z476⟩,⟨Z1316,Z4825,Z1316,Z1316⟩,⟨Z2182,(R (R Z5754 u38 38) u102 102),Z2182,Z2182⟩,⟨(R u120 Z2885 120),(R (R Z6790 u16 16) u80 80),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4124,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1502 29),Z5005,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),Z6082,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R (R Z6944 u16 16) u80 80),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3297 124),Z7083,(R u65 Z20 65)⟩,⟨Z671,Z4186,Z671,Z671⟩,⟨(R u29 Z1567 29),(R (R Z5064 u38 38) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2333 45),Z6198,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z182,Z3540,(R (R Z7416 u16 16) u80 80),Z182⟩,⟨(R u20 Z1003 20),Z4447,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1818,Z5246,Z1818,Z1818⟩,⟨(R u113 Z2512 113),Z6412,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z353,Z3774,Z7491,Z353⟩,⟨Z1191,Z4733,Z1191,Z1191⟩,⟨(R u103 Z2027 103),(R (R Z5542 u38 38) u102 102),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u62 Z2743 62),Z6604,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z506,Z4010,Z7673,Z506⟩,⟨Z1358,(R (R Z4875 u38 38) u102 102),Z1358,Z1358⟩,⟨Z2220,Z5964,Z2220,Z2220⟩,⟨(R u62 Z2964 62),Z6826,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,(R (R Z7192 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z748 u16 16),Z4230,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1628 u64 64),Z5108,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3619,(R (R Z7432 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),Z4527,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5297,Z1834,Z1834⟩,⟨(R u49 Z2530 49),Z6460,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z383,Z3823,Z7527,Z383⟩,⟨(R u20 Z1213 20),Z4758,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u120 Z2076 120),Z5603,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2820 120),(R (R Z6716 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z539,Z4054,(R Z7740 u64 64),Z539⟩,⟨(R u20 Z1427 20),Z4924,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2249,Z5998,Z2249,Z2249⟩,⟨(R (R Z3023 u27 27) u60 60),Z6851,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3394,(R (R Z7299 u16 16) u80 80),Z88⟩,⟨(R u20 Z894 20),Z4342,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5150,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6321 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z290,Z3668,(R (R Z7451 u16 16) u80 80),Z290⟩,⟨Z1128,Z4587,Z1128,Z1128⟩,⟨Z1857,Z5442,Z1857,Z1857⟩,⟨(R u49 Z2578 49),(R Z6510 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3866,(R Z7585 u92 92),(R u1 Z420 1)⟩,⟨(R u29 Z1261 29),Z4802,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2152,(R (R Z5708 u38 38) u102 102),Z2152,Z2152⟩,⟨(R u120 Z2873 120),Z6769,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z560,(R (R Z4088 u38 38) u102 102),Z7797,Z560⟩,⟨(R u93 Z1490 93),(R (R Z4970 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2278 124),Z6048,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3083 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R (R Z7399 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u91 Z979 91),Z4402,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1762,Z5215,Z1762,Z1762⟩,⟨(R u49 Z2492 49),Z6352,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z328,Z3737,(R (R Z7472 u16 16) u80 80),Z328⟩,⟨Z1152,(R (R Z4620 u38 38) u102 102),Z1152,Z1152⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5488,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2626,Z6548,Z2626,Z2626⟩⟩,⟨⟨Z486,Z3976,(R Z7638 u92 92),Z486⟩,⟨Z1323,Z4831,Z1323,Z1323⟩,⟨Z2186,Z5768,Z2186,Z2186⟩,⟨(R u120 Z2889 120),(R Z6795 u92 92),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z593,Z4137,Z593,Z593⟩,⟨(R u29 Z1506 29),(R (R Z5012 u38 38) u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),(R Z6098 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 Z3176 62),Z6974,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3211,(R Z7021 u64 64),(R u1 Z6 1)⟩,⟨(R Z613 u80 80),(R (R Z4153 u38 38) u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5028 u38 38) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),Z6144,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z141,Z3467,(R (R Z7404 u16 16) u80 80),Z141⟩,⟨(R u20 Z992 20),Z4428,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1787 u39 39),Z5225,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2497 49),Z6362,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z334,Z3759,(R (R (R Z7478 u16 16) u64 64) u80 80),Z334⟩,⟨Z1164,Z4656,Z1164,Z1164⟩,⟨(R u103 Z2009 103),Z5502,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6568 u64 64),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z495,Z3984,Z7646,Z495⟩,⟨Z1332,Z4852,Z1332,Z1332⟩,⟨Z2193,(R (R Z5802 u38 38) u102 102),Z2193,Z2193⟩,⟨(R u49 Z2902 49),Z6811,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u124 Z3309 124),Z7099,(R u65 Z25 65)⟩,⟨Z696,Z4204,Z696,Z696⟩,⟨(R u93 Z1582 93),Z5089,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),Z6216,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3589,(R (R Z7421 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R u20 Z1008 20),Z4466,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1823,Z5263,Z1823,Z1823⟩,⟨(R u113 Z2517 113),Z6426,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z360,Z3799,(R Z7501 u92 92),Z360⟩,⟨Z1198,Z4740,Z1198,Z1198⟩,⟨(R (R (R Z2051 u38 38) u39 39) u56 56),(R (R Z5553 u38 38) u102 102),(R (R (R Z2051 u38 38) u39 39) u56 56),(R (R (R Z2051 u38 38) u39 39) u56 56)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6636,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z511,(R (R Z4016 u38 38) u102 102),(R Z7689 u92 92),Z511⟩,⟨(R u91 Z1403 91),Z4906,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2235,Z5976,Z2235,Z2235⟩,⟨Z2982,(R Z6833 u92 92),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3340,(R (R Z7199 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z776,Z4251,Z776,Z776⟩,⟨(R (R Z1653 u80 80) u92 92),Z5117,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u109 Z2421 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z255,Z3637,(R (R (R Z7437 u16 16) u80 80) u92 92),Z255⟩,⟨Z1095,Z4551,Z1095,Z1095⟩,⟨Z1845,(R (R Z5422 u38 38) u102 102),Z1845,Z1845⟩,⟨(R u113 Z2552 113),Z6474,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z392,Z3843,Z7546,Z392⟩,⟨(R u120 Z1231 120),Z4770,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z2115 109),Z5612,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2828,(R Z6730 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z545,Z4077,Z7748,Z545⟩,⟨(R u29 Z1471 29),Z4931,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2260,Z6012,Z2260,Z2260⟩,⟨(R u124 Z3030 124),Z6859,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3424,Z7310,(R u1 Z99 1)⟩,⟨Z927,Z4377,Z927,Z927⟩,⟨(R Z1733 u38 38),(R (R Z5164 u38 38) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2472,(R (R Z6328 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R Z298 u102 102),Z3707,(R (R Z7459 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1139,(R (R Z4596 u38 38) u102 102),Z1139,Z1139⟩,⟨Z1862,Z5459,Z1862,Z1862⟩,⟨(R u49 Z2591 49),(R Z6528 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z3876,Z7605,Z459⟩,⟨(R u93 (R u91 Z1292 91) 93),Z4812,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2164,(R (R Z5724 u38 38) u102 102),Z2164,Z2164⟩,⟨(R u120 Z2878 120),(R (R Z6781 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z573,Z4104,Z573,Z573⟩,⟨(R u93 Z1495 93),Z4980,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2284 124),(R Z6058 u92 92),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3092 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3258,(R (R Z7074 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z617 u80 80) u92 92),Z4161,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1532 93),Z5046,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z6178,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3506,(R (R Z7408 u16 16) u80 80),(R u20 Z161 20)⟩,⟨(R u20 Z996 20),(R (R Z4433 u38 38) u102 102),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u103 Z1797 103),Z5230,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2504 49),Z6382,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3763,(R (R Z7484 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1175,Z4675,Z1175,Z1175⟩,⟨(R u103 Z2015 103),Z5516,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2687 49),Z6576,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z499,Z3994,(R Z7659 u64 64),Z499⟩,⟨Z1351,(R (R Z4859 u38 38) u102 102),Z1351,Z1351⟩,⟨Z2205,Z5842,Z2205,Z2205⟩,⟨(R u113 Z2927 113),Z6819,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,(R Z7117 u64 64),(R u65 Z29 65)⟩,⟨(R Z720 u80 80),Z4215,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5095,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u45 Z2383 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3596,(R (R Z7425 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1042,Z4514,Z1042,Z1042⟩,⟨Z1827,Z5271,Z1827,Z1827⟩,⟨Z2522,Z6436,Z2522,Z2522⟩⟩,⟨⟨Z369,Z3814,(R Z7511 u64 64),Z369⟩,⟨(R u20 Z1202 20),Z4745,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2063 103),Z5567,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6656,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z521,Z4026,(R Z7705 u92 92),Z521⟩,⟨(R (R u91 Z1408 91) u92 92),Z4911,(R (R u91 Z1408 91) u92 92),(R (R u91 Z1408 91) u92 92)⟩,⟨Z2239,Z5984,Z2239,Z2239⟩,⟨(R Z2997 u126 126),Z6841,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R Z7216 u92 92),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4326,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5138,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨Z2435,(R (R Z6310 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z270 u38 38),Z3645,(R (R (R Z7442 u16 16) u80 80) u92 92),(R Z270 u38 38)⟩,⟨Z1107,Z4562,Z1107,Z1107⟩,⟨Z1850,Z5430,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z6492 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z402,Z3852,(R Z7567 u92 92),Z402⟩,⟨Z1241,(R (R Z4775 u38 38) u102 102),Z1241,Z1241⟩,⟨(R u109 Z2128 109),(R (R Z5620 u38 38) u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2832 103),Z6742,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u91 Z550 91),Z4081,Z7771,(R u91 Z550 91)⟩,⟨(R (R u29 Z1483 29) u61 61),Z4955,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2270,(R Z6026 u64 64),Z2270,Z2270⟩,⟨(R u124 (R u91 Z3034 91) 124),(R Z6868 u64 64),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,(R Z7345 u92 92),(R u1 Z104 1)⟩,⟨(R Z931 u84 84),Z4384,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1737 u38 38),Z5182,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2482,(R (R Z6336 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z305,Z3716,(R (R Z7465 u16 16) u80 80),Z305⟩,⟨Z1144,(R (R Z4601 u38 38) u102 102),Z1144,Z1144⟩,⟨Z1866,Z5467,Z1866,Z1866⟩,⟨(R u113 Z2605 113),Z6536,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z471,Z3881,(R Z7617 u64 64),Z471⟩,⟨Z1309,(R (R Z4817 u38 38) u102 102),Z1309,Z1309⟩,⟨Z2177,Z5738,Z2177,Z2177⟩,⟨(R u120 Z2882 120),(R (R Z6785 u16 16) u80 80),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z580,Z4120,Z580,Z580⟩,⟨(R u93 Z1499 93),Z4990,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2290,Z6070,Z2290,Z2290⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (R Z6938 u16 16) u80 80),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3263,(R (R Z7080 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4168,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z5060,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,Z6188,Z2329,Z2329⟩⟩,⟨⟨Z176,Z3531,(R (R (R Z7412 u16 16) u80 80) u92 92),Z176⟩,⟨(R u20 Z1000 20),Z4443,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u103 Z1809 103),(R (R Z5238 u38 38) u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2509 113),(R Z6406 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3769,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u103 Z345 103)⟩,⟨Z1182,Z4692,Z1182,Z1182⟩,⟨(R u103 Z2024 103),Z5536,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2720 113),Z6588,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z503,Z4000,Z7667,Z503⟩,⟨(R Z1355 u92 92),(R (R Z4869 u38 38) u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2212,Z5956,Z2212,Z2212⟩,⟨(R u62 Z2952 62),Z6823,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,(R (R Z7189 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z745 u16 16),(R (R Z4219 u38 38) u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,Z5104,Z1606,Z1606⟩,⟨(R u45 Z2395 45),Z6272,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,(R (R Z7429 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),(R (R Z4519 u38 38) u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1831,(R (R Z5280 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u49 Z2527 49),(R Z6450 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3820,Z7522,(R Z378 u16 16)⟩,⟨(R u20 Z1207 20),Z4754,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u120 Z2073 120),Z5580,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2817 120),Z6676,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z535 u27 27),Z4048,Z7733,(R Z535 u27 27)⟩,⟨(R u91 Z1412 91),Z4920,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2243,Z5992,Z2243,Z2243⟩,⟨(R Z3020 u60 60),Z6848,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,(R (R (R Z7296 u16 16) u80 80) u92 92),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4335 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5143,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2457 u16 16),(R (R Z6316 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z284,Z3661,(R (R Z7446 u16 16) u80 80),Z284⟩,⟨Z1116,Z4568,Z1116,Z1116⟩,⟨Z1854,Z5436,Z1854,Z1854⟩,⟨Z2575,(R Z6502 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z406,Z3856,Z7575,Z406⟩,⟨(R Z1248 u84 84),Z4783,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2146,Z5638,Z2146,Z2146⟩,⟨(R u120 Z2870 120),Z6758,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z556,(R (R Z4085 u38 38) u102 102),(R Z7790 u64 64),Z556⟩,⟨(R u93 Z1487 93),Z4965,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2275,Z6036,Z2275,Z2275⟩,⟨(R u124 Z3079 124),Z6872,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,Z7370,(R u65 Z117 65)⟩,⟨Z936,(R (R Z4388 u38 38) u102 102),Z936,Z936⟩,⟨(R Z1759 u102 102),Z5211,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2486 u80 80),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z323 u39 39),Z3729,(R (R Z7469 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1148,(R (R Z4617 u38 38) u102 102),Z1148,Z1148⟩,⟨Z1870,(R (R Z5475 u38 38) u102 102),Z1870,Z1870⟩,⟨(R u113 Z2615 113),Z6542,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z477,Z3885,(R Z7635 u92 92),Z477⟩,⟨Z1317,Z4827,Z1317,Z1317⟩,⟨Z2183,(R (R Z5755 u38 38) u102 102),Z2183,Z2183⟩,⟨(R u120 Z2886 120),(R (R Z6791 u16 16) u80 80),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4130,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1503 29),Z5006,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6084,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3298 120),(R Z7084 u92 92),(R u65 Z21 65)⟩,⟨(R Z692 u16 16),Z4188,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1568 29),Z5066,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6202,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z185,Z3553,(R (R Z7417 u16 16) u80 80),Z185⟩,⟨(R u20 Z1004 20),Z4448,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1819,Z5258,Z1819,Z1819⟩,⟨(R u113 Z2513 113),Z6416,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z354,Z3793,Z7495,Z354⟩,⟨Z1193,Z4734,Z1193,Z1193⟩,⟨(R u103 Z2028 103),Z5544,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u62 Z2752 62),Z6606,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z507,Z4012,Z7674,Z507⟩,⟨(R Z1359 u92 92),Z4884,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2223,Z5968,Z2223,Z2223⟩,⟨(R u62 Z2965 62),(R Z6828 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3331,(R (R Z7193 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),Z4231,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5109,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2411 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),Z4528,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,Z5298,Z1835,Z1835⟩,⟨(R u49 Z2531 49),Z6464,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z385,Z3824,(R Z7530 u64 64),Z385⟩,⟨Z1215,(R (R Z4759 u38 38) u102 102),Z1215,Z1215⟩,⟨Z2083,Z5607,Z2083,Z2083⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6719,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4055,Z7741,(R u91 Z541 91)⟩,⟨(R u20 Z1430 20),Z4926,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2251,Z6000,Z2251,Z2251⟩,⟨(R (R Z3024 u27 27) u60 60),(R Z6855 u64 64),(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3395,(R (R Z7300 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z900,Z4350,Z900,Z900⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6322 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z294,Z3689,(R (R (R Z7452 u16 16) u64 64) u80 80),Z294⟩,⟨Z1132,Z4588,Z1132,Z1132⟩,⟨Z1858,Z5454,Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R Z6512 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R (R Z7587 u64 64) u92 92),(R u65 Z434 65)⟩,⟨(R Z1278 u27 27),Z4803,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2156,Z5710,Z2156,Z2156⟩,⟨(R u120 Z2874 120),Z6771,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z565,Z4094,Z7801,Z565⟩,⟨(R u93 Z1491 93),Z4972,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2280 124),Z6050,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3084 124),Z6889,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R (R (R Z7400 u16 16) u80 80) u92 92),(R u65 Z127 65)⟩,⟨(R u91 Z980 91),Z4418,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1763 u102 102),Z5216,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2493 49),Z6354,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z329,Z3739,(R (R (R Z7473 u16 16) u64 64) u80 80),Z329⟩,⟨Z1154,Z4651,Z1154,Z1154⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5489,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2628,Z6552,Z2628,Z2628⟩⟩,⟨⟨Z488,Z3978,(R Z7639 u92 92),Z488⟩,⟨Z1327,Z4833,Z1327,Z1327⟩,⟨Z2187,Z5773,Z2187,Z2187⟩,⟨(R u120 Z2890 120),Z6800,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z595,Z4138,Z595,Z595⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5014,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2316 109),Z6108,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6975,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37654 ok37654)
