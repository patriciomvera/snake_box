import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s35200 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211639) (lf 1153012775078117412) (lf 57349)) (node (lf 1351717) (lf 7379562404179991855128) (lf 1351717) (lf 1351717)) (node (lf 6778691653) (lf 1130493676490096662) (lf 6778691653) (lf 6778691653)) (node (lf 7986864231) (lf 129751499603976) (lf 7986864231) (lf 7986864231))) (node (node (lf 1122313) (lf 10940022812) (lf 1153055656837546032) (lf 1122313)) (node (lf 130303739125925) (lf 139650057355316) (lf 130303739125925) (lf 130303739125925)) (node (lf 614411) (lf 1071946881670430756) (lf 614411) (lf 614411)) (node (lf 9224480056519836713138) (lf 747675609374965774) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 900815593925050414) (lf 140753058463832) (lf 11745222795)) (node (lf 16308953267) (lf 9371954894725486215220) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 891820488761327684) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249067201) (lf 135249997512726) (lf 17249067201) (lf 17249067201))) (node (node (lf 6641530511650192507012) (lf 6641602564839673528336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564827) (lf 85221547114508) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 140753461534830) (lf 8523620447) (lf 8523620447)) (node (lf 3473723) (lf 107763951239216) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3383707) (lf 9076590809066900946982) (lf 1204363)) (node (lf 10846928735012479320070) (lf 123155772080156) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736542807803314182) (lf 140754333909014) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432581) (lf 1008913529384468508) (lf 129757942186040) (lf 84122371432581)) (node (lf 8707709976289488437388) (lf 123159530176596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966988943) (lf 936839992360697894) (lf 14966988943) (lf 14966988943)) (node (lf 13798732086116386258998) (lf 82473304375316) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10035389090457605734408) (lf 954863187500105782) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103915996881045) (lf 7896161332227578953792) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 140754334285892) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 9076590800270807924758) (lf 3211529) (lf 3211529))) (node (node (lf 118209782145159) (lf 7822230214356251344912) (lf 118209782145159) (lf 118209782145159)) (node (lf 499765) (lf 1130493675953225742) (lf 499765) (lf 499765)) (node (lf 1153045214564942032) (lf 675614716802023432) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260743) (lf 15972810808) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 878296495001272336) (lf 1153055656166457382) (lf 4630814725)) (node (lf 11879637129) (lf 9371765730346996776988) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745223) (lf 13959299099) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307833233580) (lf 1062946278478315532) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13624270987) (lf 12886237248) (lf 1107993268392230980) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 7896161321232462676012) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 794705) (lf 1130512369932877872) (lf 794705) (lf 794705)) (node (lf 17249001717) (lf 17181081620) (lf 17249001717) (lf 17249001717))) (node (node (lf 936845489248239752) (lf 1144030864524427348) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93696104730989123407855638) (lf 1130494775062216712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 114359611883600) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375389) (lf 1062963871335710742) (lf 3375389) (lf 3375389))) (node (node (lf 48932092846101) (lf 9371900831738748370960) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523341871) (lf 1071941932995690510) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 1153011673687425032) (lf 1925351) (lf 1925351)) (node (lf 3490135) (lf 15839313990) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1543626759) (lf 774708756306296856) (lf 1062958375522320432) (lf 1543626759)) (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 2097307) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144045712696983726) (lf 90169483231246) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 702640716170477700) (lf 17047249022) (lf 140753327669318) (lf 702640716170477700)) (node (lf 106114751783085) (lf 8265042160611307880494) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 108862053597240) (lf 14430134419) (lf 14430134419)) (node (lf 3113020) (lf 9076680871163843870740) (lf 3113020) (lf 3113020))) (node (node (lf 83418980840614172431630340) (lf 6641530507245635469328) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1405158271937314840) (lf 698136016963354636) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827027) (lf 138005219033176) (lf 1827027) (lf 1827027)) (node (lf 3375405) (lf 127554355527716) (lf 3375405) (lf 3375405))) (node (node (lf 10478020865789331144716) (lf 123155503644696) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115624304816) (lf 137998641856532) (lf 106115624304816) (lf 106115624304816)) (node (lf 6778560549) (lf 7674728314962298044424) (lf 6778560549) (lf 6778560549)) (node (lf 3309923) (lf 2097240) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 548871) (lf 3342711) (lf 7305793448880598712356) (lf 548871)) (node (lf 10773348927598900822020) (lf 9371810764144247308312) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111478853765) (lf 137998776074262) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798631) (lf 1153049057083326472) (lf 7986798631) (lf 7986798631))) (node (node (lf 9739988966106397196292) (lf 878296495806578716) (lf 107758045659192) (lf 9739988966106397196292)) (node (lf 103915728511117) (lf 117659958689846) (lf 103915728511117) (lf 103915728511117)) (node (lf 5033730061) (lf 1107975678689460260) (lf 5033730061) (lf 5033730061)) (node (lf 7852433461) (lf 882783598196326414) (lf 7852433461) (lf 7852433461))) (node (node (lf 9346855575561) (lf 1144009973803499566) (lf 140753461166168) (lf 9346855575561)) (node (lf 31339638579237) (lf 8265006136212335362102) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364884) (lf 107762542116932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 738672808166719510) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957683957892) (lf 8264916043329066860560) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056371) (lf 1071941932861472780) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 1152998479547695112) (lf 17114603743) (lf 17114603743)) (node (lf 3408193) (lf 127555160834096) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3506559) (lf 7674728331454972461094) (lf 1597587)) (node (lf 12282355879) (lf 9371720694350722990108) (lf 12282355879) (lf 12282355879)) (node (lf 118210990497927) (lf 16845684774) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 107761535320076) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490004101) (lf 11544059948) (lf 8560181070686570725444) (lf 13490004101)) (node (lf 61026184060967) (lf 139653010145376) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966907023) (lf 1044926383417786406) (lf 14966907023) (lf 14966907023)) (node (lf 16577880279) (lf 90169885884436) (lf 16577880279) (lf 16577880279))) (node (node (lf 97316511015049) (lf 954868679756505152) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098981675319574692) (lf 9371909865326282195008) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553951430) (lf 138001997561926) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195149) (lf 936831191234314262) (lf 3195149) (lf 3195149))) (node (node (lf 7896026202252887867526) (lf 7379517363785671557136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559221) (lf 1130500273023090702) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668560) (lf 96766150443016) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375437) (lf 108864805060676) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 864770297587589136) (lf 96762929283120) (lf 13221568645)) (node (lf 15637815461) (lf 7822320292945868685340) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874309) (lf 1269848) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 936825694213242892) (lf 1957999) (lf 1957999))) (node (node (lf 1946296333) (lf 13422362691) (lf 1153049061109858372) (lf 1946296333)) (node (lf 1450033) (lf 9371954890327439704108) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 138000521166896) (lf 5436416017) (lf 5436416017)) (node (lf 140753999134952) (lf 9002758786880050085908) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12013707411) (lf 1144031966183538774) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 891797947497889800) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691792317210438565912) (lf 138004548681808) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3522845) (lf 140747555405846) (lf 3522845) (lf 3522845))) (node (node (lf 84122707067016) (lf 7084252369413516525592) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819292335) (lf 1130538755930636302) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 7305703361494888349704) (lf 1990891) (lf 1990891)) (node (lf 3391835) (lf 13959364688) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764917767) (lf 810731500307120152) (lf 1062963873080541232) (lf 4764917767)) (node (lf 15771984011) (lf 105564793733166) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035269) (lf 792723704772952100) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047094321) (lf 107761669537806) (lf 7047094321) (lf 7047094321))) (node (node (lf 774704907479523460) (lf 819749701120606252) (lf 1098992666073038928) (lf 774704907479523460)) (node (lf 106114751783057) (lf 9371954891426951331886) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327403610181) (lf 10402594872) (lf 64327403610181) (lf 64327403610181)) (node (lf 1720444884563640382) (lf 129752304910356) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 99516339626131) (lf 9371648630159615164432) (lf 99516339626131) (lf 99516339626131)) (node (lf 499739) (lf 10403020812) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 1130534363923857512) (lf 1728715) (lf 1728715)) (node (lf 3359023) (lf 17181212708) (lf 3359023) (lf 3359023))) (node (node (lf 121506572181645) (lf 9371720692151699734552) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441922736) (lf 1130512368053829652) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638241445) (lf 1153029265873731592) (lf 15638241445) (lf 15638241445)) (node (lf 3260777) (lf 17181769832) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 8560181053094384680996) (lf 1138821)) (node (lf 15369347237) (lf 94568469331996) (lf 15369347237) (lf 15369347237)) (node (lf 954873085387358340) (lf 85222218203158) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257863) (lf 78074720927756) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205143287027277830) (lf 864780749122306076) (lf 140750642249784) (lf 9740205143287027277830)) (node (lf 130304812884133) (lf 116561118134336) (lf 130304812884133) (lf 130304812884133)) (node (lf 182523896823820) (lf 792724804284579878) (lf 182523896823820) (lf 182523896823820)) (node (lf 16443547861) (lf 9002947934765865107470) (lf 16443547861) (lf 16443547861))) (node (node (lf 44531361898505) (lf 900818892459933748) (lf 140753327947880) (lf 44531361898505)) (node (lf 31339638464533) (lf 8265096208204882935862) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 138004548583492) (lf 65426915254343) (lf 65426915254343)) (node (lf 3285391) (lf 6494001593950499291158) (lf 3285391) (lf 3285391))) (node (node (lf 10256777027746147745798) (lf 7084333429808762830864) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150015983770) (lf 140747891376140) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 7674512142180183867400) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 135251742343216) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 684626312694005776) (lf 1153029267886997542) (lf 1409359877)) (node (lf 15503646887) (lf 7822203199355556839452) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 1269816) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 127552744914956) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490135177) (lf 13087653934) (lf 936856480538820676) (lf 13490135177)) (node (lf 91277957943850287122169870) (lf 7084360466799689891884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074081079438) (lf 1130534359494672422) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114783927) (lf 107762072190996) (lf 17114783927) (lf 17114783927))) (node (node (lf 114908697043081) (lf 1008911880586788928) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098981675319459988) (lf 9371909876321398472788) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108007568553853078) (lf 1071965573368102982) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326223) (lf 7674728322658879438870) (lf 3326223) (lf 3326223))) (node (node (lf 13745439023113) (lf 9371765723749927010320) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 1130511268139532302) (lf 12685058205) (lf 12685058205)) (node (lf 827427) (lf 114358336749576) (lf 827427) (lf 827427)) (node (lf 3490125) (lf 15839297604) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 1008895936393117712) (lf 7305793455477668479024) (lf 11074183301)) (node (lf 127555161342116) (lf 9371954881531346681884) (lf 127555161342116) (lf 127555161342116)) (node (lf 57729259970569) (lf 1933467) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735087) (lf 129751768039436) (lf 8523735087) (lf 8523735087))) (node (node (lf 86321394720907) (lf 14362632278) (lf 936857580050448454) (lf 86321394720907)) (node (lf 35737416622097) (lf 7379517380278345973806) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101206673) (lf 138004548419632) (lf 15101206673) (lf 15101206673)) (node (lf 17181884648) (lf 7305703368091958116372) (lf 17181884648) (lf 17181884648))) (node (node (lf 14161436819) (lf 6641512492847125954576) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974220062870) (lf 1130531058946473992) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778267) (lf 1130537660848177232) (lf 778267) (lf 778267)) (node (lf 3309861) (lf 1153055655092715542) (lf 3309861) (lf 3309861))) (node (node (lf 10268885128) (lf 94568200896536) (lf 10268885128) (lf 10268885128)) (node (lf 1581121) (lf 738675560972320788) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1153018270757289992) (lf 1990819) (lf 1990819)) (node (lf 3408225) (lf 134154378182736) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208302727) (lf 900827138058944536) (lf 129754183958576) (lf 11208302727)) (node (lf 26941055082509) (lf 123156980039726) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249747652) (lf 882795697320525860) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 202317119488048) (lf 127552879132686) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1215997189231337482) (lf 963864884029186092) (lf 9003056057440805912656) (lf 1215997189231337482)) (node (lf 12953460881) (lf 8265006135112823734324) (lf 12953460881) (lf 12953460881)) (node (lf 12544308436063486623812) (lf 16846258232) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141304358953151) (lf 96767089967126) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 99516339658901) (lf 100065222246416) (lf 99516339658901) (lf 99516339658901)) (node (lf 11584834534455200006170) (lf 1130494775330652172) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1663131) (lf 130857722298395) (lf 1663131) (lf 1663131)) (node (lf 3359031) (lf 108862791794726) (lf 3359031) (lf 3359031))) (node (node (lf 990895282651873420) (lf 8264925054926368129048) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 614467) (lf 137998642118676) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1062958372837965832) (lf 16443547845) (lf 16443547845)) (node (lf 3375473) (lf 2097388) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 140748494929956) (lf 1138823)) (node (lf 99517413499013) (lf 105563585773596) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 138004548206614) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 82472767504396) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499207) (lf 954852741669879836) (lf 129756331376696) (lf 110510650499207)) (node (lf 8707709976289488486564) (lf 116561655005256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966988999) (lf 882796796832153638) (lf 14966988999) (lf 14966988999)) (node (lf 2023543) (lf 1107963581578280974) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398541) (lf 1144021519816441908) (lf 44533509398541) (lf 44533509398541)) (node (lf 93091568025198314593337380) (lf 7822320312737077985344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 1130537660042870852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3482023) (lf 7231916392896497319958) (lf 3482023) (lf 3482023))) (node (node (lf 100615582834823) (lf 9371729694952907980816) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575901) (lf 1130485979371716622) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818512) (lf 675614714654539784) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342661) (lf 13959299128) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 10939924496) (lf 1044926379995103270) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 7379508363183486566428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 16845930564) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 17181016076) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 12215148598) (lf 9076734940747651481668) (lf 9597722763)) (node (lf 131404458762415) (lf 7896071249239915102252) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 138000520904752) (lf 1712209) (lf 1712209)) (node (lf 140204310421687) (lf 127553281785876) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 936828446616682632) (lf 1008916274136809539) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508503) (lf 698139315229851656) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603545) (lf 1107994370387132486) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277077) (lf 891795195497594902) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346057) (lf 9371810759746200797200) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592303) (lf 137998239465486) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 134149546344456) (lf 1925349) (lf 1925349)) (node (lf 3424597) (lf 17181474884) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1006706695) (lf 734172511369134104) (lf 1062957276010676272) (lf 1006706695)) (node (lf 127555161325704) (lf 105564659515436) (lf 127555161325704) (lf 127555161325704)) (node (lf 57730333745161) (lf 16846323828) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718439) (lf 81373390077966) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743109) (lf 15033172035) (lf 1044943972181147718) (lf 95117487743109)) (node (lf 4362477613) (lf 7379562416274619760686) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 1130537658700693552) (lf 14430150867) (lf 14430150867)) (node (lf 2056427) (lf 936830091722686484) (lf 2056427) (lf 2056427))) (node (node (lf 29139004497941) (lf 8264825971336519286800) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558553) (lf 1098963530357309448) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 16846258264) (lf 1810643) (lf 1810643)) (node (lf 3227943) (lf 107763145932836) (lf 3227943) (lf 3227943))) (node (node (lf 1286299) (lf 105563317338136) (lf 1286299) (lf 1286299)) (node (lf 1441187619047669808) (lf 792714901499109396) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 74772696727560) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 1933400) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 963877532842246168) (lf 1071986465498316848) (lf 13355835527)) (node (lf 11068316686594672508940) (lf 109963242962996) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1044949476249747592) (lf 90170356072484) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443662515) (lf 17181032462) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 810743601377476654) (lf 9003083079038570184784) (lf 9731956875)) (node (lf 12282405043) (lf 9371846808334429126708) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 138005084799032) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445881521099733975230) (lf 114359276273686) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117110136316053) (lf 117657408552976) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548443) (lf 882790748511567884) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 1099009161364930670) (lf 14832803997) (lf 14832803997)) (node (lf 3211577) (lf 130853024677926) (lf 3211577) (lf 3211577))) (node (node (lf 1351843) (lf 7822230218754297856024) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 1130537656821645332) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1062963870396186632) (lf 7449944167) (lf 7449944167)) (node (lf 3539313) (lf 17181868148) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 1062946280088928292) (lf 155653)) (node (lf 10773132750418740527108) (lf 7822284261949826400280) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5704818693) (lf 792718756635082774) (lf 5704818693) (lf 5704818693)) (node (lf 7449927751) (lf 1107960283043397640) (lf 7449927751) (lf 7449927751))) (node (node (lf 13745036271623) (lf 10469531676) (lf 1153056756349190192) (lf 13745036271623)) (node (lf 103915728511141) (lf 105565330604086) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925323) (lf 1130534359360454692) (lf 1925323) (lf 1925323)) (node (lf 2007157) (lf 1153012773601722382) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 900827139535339566) (lf 130857722298456) (lf 11745222791)) (node (lf 16308920467) (lf 7379562420672666271798) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 1130512371275055172) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358772929) (lf 17181098006) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7822122132367603810436) (lf 7084324422609508073488) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056383) (lf 137998105247756) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 1130538762775740532) (lf 8523604055) (lf 8523604055)) (node (lf 3522875) (lf 108863462883376) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1153018272770555942) (lf 1335435)) (node (lf 10847144912193109418018) (lf 139648446742556) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 11007123492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 91268860657676) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731907717) (lf 1144003926019784732) (lf 130857722298424) (lf 9731907717)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (node (lf 16040730767) (lf 1130517866820010022) (lf 16040730767) (lf 16040730767)) (node (lf 13798700558169410289718) (lf 6493929535256949604372) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 79724190736521) (lf 1144021519950659638) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460757) (lf 8265096213702441074752) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164759) (lf 936857584546742342) (lf 135804116164759) (lf 135804116164759)) (node (lf 3260681) (lf 1153018271696814102) (lf 3260681) (lf 3260681))) (node (node (lf 819738705199775878) (lf 8264952072126085890064) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094009373) (lf 747682759824424974) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095056) (lf 1062931984558505992) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293511) (lf 16375513144) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 783715955024183312) (lf 882802288551723056) (lf 9463472261)) (node (lf 15637815463) (lf 7896071240443822080028) (lf 15637815463) (lf 15637815463)) (node (lf 48933166964745) (lf 13959913552) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906717868) (lf 1153018271025725452) (lf 15906717868) (lf 15906717868))) (node (node (lf 7453250302387237781643) (lf 12885450816) (lf 140750642413636) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 8265096202707324796972) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223377) (lf 936845489918836784) (lf 6510223377) (lf 6510223377)) (node (lf 16577896681) (lf 7231862348601457147924) (lf 16577896681) (lf 16577896681))) (node (node (lf 1543675923) (lf 1144030866671910996) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 137997836550152) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287332377) (lf 138002668650576) (lf 53332287332377) (lf 53332287332377)) (node (lf 3391773) (lf 1153035863883120662) (lf 3391773) (lf 3391773))) (node (node (lf 48932092846089) (lf 9371954874934276915216) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575607) (lf 1130534357884059662) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 1062940780651659272) (lf 1990887) (lf 1990887)) (node (lf 3211609) (lf 134153707094086) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2617368583) (lf 774702703288090648) (lf 9076689893756261417008) (lf 2617368583)) (node (lf 15772000427) (lf 139649520484396) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 2097403) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944145) (lf 91268994875406) (lf 7449944145) (lf 7449944145))) (node (node (lf 774698310208405636) (lf 783720904101576748) (lf 1153055658313941062) (lf 774698310208405636)) (node (lf 97318524526737) (lf 8265096203806836424750) (lf 97318524526737) (lf 97318524526737)) (node (lf 16309182611) (lf 138001997414456) (lf 16309182611) (lf 16309182611)) (node (lf 25502318652) (lf 936830092259754004) (lf 25502318652) (lf 25502318652))) (node (node (lf 86321931657363) (lf 7084252365015470014480) (lf 86321931657363) (lf 86321931657363)) (node (lf 516157) (lf 698139315498287116) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 17181925464) (lf 1827019) (lf 1827019)) (node (lf 3391789) (lf 15839035428) (lf 3391789) (lf 3391789))) (node (node (lf 1279055281468424212) (lf 139648178307096) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1153027620231151792) (lf 882790749048438804) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 882780299661443080) (lf 15906709733) (lf 15906709733)) (node (lf 3342691) (lf 15839592552) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 882795692824231972) (lf 155659)) (node (lf 88255274414894044026257412) (lf 7822320290746845429784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907571875973) (lf 882790749182656534) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 1099008060578234376) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760533807327459983364) (lf 783715955829489692) (lf 1044942872669356088) (lf 79791760533807327459983364)) (node (lf 130304812916909) (lf 123157516910646) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436383245) (lf 1130538757407031332) (lf 5436383245) (lf 5436383245)) (node (lf 13724904574675183108148) (lf 1153029266276384782) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 26939175854093) (lf 819754099167117364) (lf 140753863868504) (lf 26939175854093)) (node (lf 64325255864371) (lf 9371810780636921724982) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098995421161226388) (lf 138001863344196) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 9002749780780306956310) (lf 3195139) (lf 3195139))) (node (node (lf 7822230220957885309060) (lf 9371720687753653223440) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1400987) (lf 1098963530625744908) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 78074452492296) (lf 1827031) (lf 1827031)) (node (lf 3473729) (lf 15839133744) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 882796792335859750) (lf 7158066364012550996100)) (node (lf 11745419399) (lf 6715398554930970476572) (lf 11745419399) (lf 11745419399)) (node (lf 15503909063) (lf 11811553307) (lf 15503909063) (lf 15503909063)) (node (lf 1908965) (lf 108861046964236) (lf 1908965) (lf 1908965))) (node (node (lf 10268844169) (lf 11543273516) (lf 1062958376864497732) (lf 10268844169)) (node (lf 61026184060943) (lf 7084333445201925619756) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040648847) (lf 1130531060959739942) (lf 16040648847) (lf 16040648847)) (node (lf 16577880247) (lf 91269397528596) (lf 16577880247) (lf 16577880247))) (node (node (lf 114908697059465) (lf 954870336271843392) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098981675319574676) (lf 9371954901322555981888) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 999917328870719638) (lf 1044943975603830854) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162383) (lf 82469278122006) (lf 3162383) (lf 3162383))) (node (node (lf 963870386017198214) (lf 7822239221555506102288) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953559213) (lf 85221681070094) (lf 12953559213) (lf 12953559213)) (node (lf 140752589652176) (lf 9127264264) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391821) (lf 114362363281476) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 864780748316999696) (lf 129754183696432) (lf 10000375941)) (node (lf 15637717129) (lf 8265042150715703230492) (lf 15637717129) (lf 15637717129)) (node (lf 44535120437257) (lf 2056280) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960495) (lf 8560226075896518934540) (lf 7449960495) (lf 7449960495))) (node (node (lf 3020038157) (lf 13423370312) (lf 1071986466840494148) (lf 3020038157)) (node (lf 35737416622125) (lf 7379508373079091216430) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223377) (lf 1044931880975925296) (lf 6510223377) (lf 6510223377)) (node (lf 140753999134952) (lf 1153012774004375572) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 14161191059) (lf 5756068777307456864272) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 1130512367248523272) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691760790363645214744) (lf 1071971070926241872) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178789) (lf 1062977065475440662) (lf 3178789) (lf 3178789))) (node (node (lf 84122707067016) (lf 7379400274593406222360) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114325175) (lf 698140415546802196) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 792708307113869320) (lf 1925315) (lf 1925315)) (node (lf 3490139) (lf 127557308317776) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4765048839) (lf 819744752580083736) (lf 9002947953457562779696) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 109962840309806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 1130500274499485732) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317522337840) (lf 108861181181966) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1171471) (lf 864785697394393132) (lf 1107999865461997648) (lf 1171471)) (node (lf 12953460909) (lf 7379517383576880857140) (lf 12953460909) (lf 12953460909)) (node (lf 48933972254741) (lf 16845045816) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563509310) (lf 140747421188116) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117108525670547) (lf 94567664025616) (lf 117108525670547) (lf 117108525670547)) (node (lf 516147) (lf 16845471756) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 1099005862830047336) (lf 2056403) (lf 2056403)) (node (lf 3457327) (lf 96768163708966) (lf 3457327) (lf 3457327))) (node (node (lf 846763051944411276) (lf 6641611576436974796824) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441906352) (lf 936833944576983060) (lf 140750441906352) (lf 140750441906352)) (node (lf 16443613413) (lf 7674737322161552801800) (lf 16443613413) (lf 16443613413)) (node (lf 3309929) (lf 15973843054) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1153030367264423972) (lf 1204357)) (node (lf 12148056197) (lf 95667980976156) (lf 12148056197) (lf 12148056197)) (node (lf 1026930679425286276) (lf 137998776336406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 1152999579327774732) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740205143287027277828) (lf 864776894858919964) (lf 108857557303352) (lf 9740205143287027277828)) (node (lf 130303739076749) (lf 117660629778496) (lf 130303739076749) (lf 130303739076749)) (node (lf 182524299477004) (lf 1130500274633703462) (lf 182524299477004) (lf 182524299477004)) (node (lf 16443547829) (lf 9076734911060837531662) (lf 16443547829) (lf 16443547829))) (node (node (lf 44533509398543) (lf 954862087988478004) (lf 140753462198382) (lf 44533509398543)) (node (lf 64325255864357) (lf 8265105215404137693238) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 1071964473856475204) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 747680007421476886) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546404981246148614) (lf 7379481334988652527632) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 698139315632504846) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315920) (lf 1062930885046861832) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178821) (lf 17181311024) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 878285499884830736) (lf 1153030367398641702) (lf 2483101701)) (node (lf 15503515783) (lf 7895990175650529263644) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453701) (lf 2056248) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 15838838796) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379382255801213173892) (lf 12080930868) (lf 8560226106682844512324) (lf 7379382255801213173892)) (node (lf 105015240155303) (lf 8264952087519248678956) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065159822) (lf 1130537658029604902) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577781975) (lf 108861583835156) (lf 16577781975) (lf 16577781975))) (node (node (lf 114910844559501) (lf 1144019866924638272) (lf 114910844559501) (lf 114910844559501)) (node (lf 1499191) (lf 9371954912317672259668) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1130534361642156102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3457297) (lf 882787996242837526) (lf 3457297) (lf 3457297))) (node (node (lf 31337759301653) (lf 7379562399781945344016) (lf 31337759301653) (lf 31337759301653)) (node (lf 12684992669) (lf 891797947900542990) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 9127526408) (lf 942183) (lf 942183)) (node (lf 3539277) (lf 130855037943876) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221666949) (lf 1008913528579162128) (lf 7674728336952530599984) (lf 13221666949)) (node (lf 1044931881714614408) (lf 95669054717996) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57730333810761) (lf 2056428) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718443) (lf 140746884317196) (lf 17114718443) (lf 17114718443))) (node (node (lf 95117487743115) (lf 14362001475) (lf 8560226107782356140102) (lf 95117487743115)) (node (lf 4362477615) (lf 7822239238048180518958) (lf 4362477615) (lf 4362477615)) (node (lf 123709085524113) (lf 1071953478740197424) (lf 123709085524113) (lf 123709085524113)) (node (lf 17181868264) (lf 792714904183635988) (lf 17181868264) (lf 17181868264))) (node (node (lf 7748434236364146507923) (lf 7084234350616960499728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 138004548091912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1130538760359821392) (lf 680011) (lf 680011)) (node (lf 3326245) (lf 91270471270436) (lf 3326245) (lf 3326245))) (node (node (lf 10268868744) (lf 95667712540696) (lf 10268868744) (lf 10268868744)) (node (lf 11806208975238779568176) (lf 1130493676355878932) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 882780298319167496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440993) (lf 135253889826896) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355786375) (lf 954852741401444376) (lf 1107982273275953200) (lf 13355786375)) (node (lf 90671650296583557193433100) (lf 139649654702126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 936859236700815496) (lf 1130511269615927332) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986913395) (lf 15838855182) (lf 7986913395) (lf 7986913395))) (node (node (lf 1215997189231337478) (lf 1008900885470511148) (lf 1071986467645800528) (lf 1215997189231337478)) (node (lf 864788446912544912) (lf 9371810779537410097204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544182333624451366932) (lf 130852286480440) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 141304358887615) (lf 10066788374) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 117108525703317) (lf 105562780467216) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564861) (lf 792718755963994124) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 138004683128942) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424567) (lf 114360350015526) (lf 3424567) (lf 3424567))) (node (node (lf 8117414155484147122316) (lf 9371729699350954491928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 138004548190228) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1153030365385375752) (lf 16443547813) (lf 16443547813)) (node (lf 3408241) (lf 135255903092846) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1062977066414964772) (lf 1204359)) (node (lf 125906229502117) (lf 109961632350236) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 1130534358420930582) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 675616915825278988) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268778631) (lf 963859940924637212) (lf 127550328864824) (lf 10268778631)) (node (lf 8707655931444491223180) (lf 123158724870216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730823) (lf 1130511269750145062) (lf 16040730823) (lf 16040730823)) (node (lf 69826975031351) (lf 140747018534926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 44533509398537) (lf 864791194952532022) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025198314593337364) (lf 7896107289032050409536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 1107993270875504708) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3514795) (lf 7305703369191469744150) (lf 3514795) (lf 3514795))) (node (node (lf 118207768879239) (lf 6715425569931664982032) (lf 118207768879239) (lf 118207768879239)) (node (lf 532541) (lf 10403037198) (lf 532541) (lf 532541)) (node (lf 193520556769360) (lf 7231799291609604079624) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162439) (lf 720952) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 9664225296) (lf 129753512869926) (lf 4630618117)) (node (lf 11879637157) (lf 8264952078723155656732) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852103) (lf 13288128539) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234301610) (lf 1153011673955860492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 12214362166) (lf 1153035866970128452) (lf 11476770955)) (node (lf 131403384938639) (lf 8265006130714777223212) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 882802294390292528) (lf 6510223433) (lf 6510223433)) (node (lf 140204310323383) (lf 15838904340) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7674638247921714299016) (lf 1144024269602144328) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 65424633258023) (lf 10402988040) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348809) (lf 1130538759688732742) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162391) (lf 1153030366324899862) (lf 3162391) (lf 3162391))) (node (node (lf 48932092846103) (lf 7822320286348798918672) (lf 48932092846103) (lf 48932092846103)) (node (lf 8523358271) (lf 1044920335231418382) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 135249057988616) (lf 1990885) (lf 1990885)) (node (lf 3539285) (lf 114362497499206) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1543577607) (lf 10939990040) (lf 1153029268558086192) (lf 1543577607)) (node (lf 1400875) (lf 109962706092076) (lf 1400875) (lf 1400875)) (node (lf 99135754491495030974873608) (lf 16509747227) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 140203773452463) (lf 82472901722126) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293082253) (lf 15033983072) (lf 129755660353606) (lf 95118293082253)) (node (lf 3288702993) (lf 7822284274044454305838) (lf 3288702993) (lf 3288702993)) (node (lf 16309199059) (lf 1130538758212337712) (lf 16309199059) (lf 16309199059)) (node (lf 3113076) (lf 7674728321559367811092) (lf 3113076) (lf 3113076))) (node (node (lf 46731190542357) (lf 9371630615761105649680) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 1130537656016338952) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 130852286480472) (lf 1810635) (lf 1810635)) (node (lf 3260711) (lf 108862657576996) (lf 3260711) (lf 3260711))) (node (node (lf 1269907) (lf 109961363914776) (lf 1269907) (lf 1269907)) (node (lf 1441187618913452080) (lf 792718756500865044) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258149) (lf 129751499341832) (lf 7047258149) (lf 7047258149)) (node (lf 3539297) (lf 15972810840) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208417415) (lf 1008913529116033048) (lf 1099008063262588976) (lf 11208417415)) (node (lf 11068316686594672459788) (lf 116560312827956) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1044949476249731208) (lf 137999715860516) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577880275) (lf 738668410120208398) (lf 16577880275) (lf 16577880275))) (node (node (lf 96216999387271) (lf 878300895061114926) (lf 1153055658985029712) (lf 96216999387271)) (node (lf 12148170899) (lf 8265096207105371308084) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 135250333057080) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445881521099197104318) (lf 10067050518) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516339626117) (lf 123154966773776) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 1130511268005314572) (lf 2056381) (lf 2056381)) (node (lf 123160135106716) (lf 1130537662861443182) (lf 123160135106716) (lf 123160135106716)) (node (lf 3277113) (lf 135251071254566) (lf 3277113) (lf 3277113))) (node (node (lf 1368227) (lf 8264952076524132401176) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 1130538756333289492) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 9002947931467330224136) (lf 7986815079) (lf 7986815079)) (node (lf 3195253) (lf 17181884534) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 90119) (lf 3277175) (lf 1153018272636338212) (lf 90119)) (node (lf 10773348927599370608674) (lf 7896071238244798824472) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115941660810297348) (lf 1130500273559961622) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 140746615881736) (lf 7449927719) (lf 7449927719))) (node (node (lf 40133315338247) (lf 13087506460) (lf 891820483057057848) (lf 40133315338247)) (node (lf 97318390243469) (lf 109963377180726) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663115) (lf 1098968479434702884) (lf 1663115) (lf 1663115)) (node (lf 7852679253) (lf 936826793187803150) (lf 7852679253) (lf 7852679253))) (node (node (lf 783705509597364358) (lf 1008901984982138926) (lf 134156257230936) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 7822284278442500816950) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364932) (lf 936856485035114564) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248821441) (lf 6125057705276382412822) (lf 17248821441) (lf 17248821441))) (node (node (lf 7822230220957885309074) (lf 7379472327789397770256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466539) (lf 1044920335097200652) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 140754334679156) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 114361021104176) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3441023) (lf 882796790993584166) (lf 1597579)) (node (lf 10847144907794593103878) (lf 6641602571436743295004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430052551) (lf 16845668388) (lf 14430052551) (lf 14430052551)) (node (lf 15638257865) (lf 96766418878476) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268778629) (lf 1144000075715338268) (lf 7674737355146901635140) (lf 10268778629)) (node (lf 26941189349415) (lf 123159664394326) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040681671) (lf 91269867700262) (lf 16040681671) (lf 16040681671)) (node (lf 13798732086115580952630) (lf 7674521155976508391444) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 97316511015053) (lf 900827140743299136) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702322458773) (lf 9371900858127027437632) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 1130517868967493702) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293449) (lf 882787994900561942) (lf 3293449) (lf 3293449))) (node (node (lf 963853893275631750) (lf 9371756716550672252944) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499757) (lf 1130494775464869902) (lf 499757) (lf 499757)) (node (lf 140752589668572) (lf 1153003977105915912) (lf 140752589668572) (lf 140752589668572)) (node (lf 3342663) (lf 16509747256) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 810737552788455440) (lf 891809487940681776) (lf 10000343173)) (node (lf 15637733513) (lf 8265006121918684200988) (lf 15637733513) (lf 15637733513)) (node (lf 57729259986953) (lf 16846028880) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307833233580) (lf 129751767777292) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1155085) (lf 13087801408) (lf 1062977068562448452) (lf 1155085)) (node (lf 8781505959783715618958) (lf 8265105209906579554348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 663569) (lf 1130517867491098672) (lf 663569) (lf 663569)) (node (lf 17249001705) (lf 7231871355800711905300) (lf 17249001705) (lf 17249001705))) (node (node (lf 82814444134824463330082835) (lf 1008923970718318659) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015642742935) (lf 882790748243132424) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972287513) (lf 1044949473161969744) (lf 48933972287513) (lf 48933972287513)) (node (lf 3473693) (lf 129752439128086) (lf 3473693) (lf 3473693))) (node (node (lf 10330573011789929414664) (lf 85772107743256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575599) (lf 1098963530759962638) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 1153012773199069192) (lf 1892547) (lf 1892547)) (node (lf 3277145) (lf 135253218738246) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4764852231) (lf 783715955561054232) (lf 936845485422542896) (lf 4764852231)) (node (lf 11745452171) (lf 98967723868206) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 747687708499165220) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944113) (lf 96766553096206) (lf 7449944113) (lf 7449944113))) (node (node (lf 774704907479523466) (lf 878297596391964716) (lf 1044949469739286608) (lf 774704907479523466)) (node (lf 12953460911) (lf 9371900848231422787630) (lf 12953460911) (lf 12953460911)) (node (lf 8929188018558074372242) (lf 114359611818040) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089087) (lf 8560226080294565445652) (lf 2089087) (lf 2089087))) (node (node (lf 99516071190675) (lf 7379400270195359711248) (lf 99516071190675) (lf 99516071190675)) (node (lf 499763) (lf 1130484879725854732) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 138004548878440) (lf 2056415) (lf 2056415)) (node (lf 3457325) (lf 130852890460196) (lf 3457325) (lf 3457325))) (node (node (lf 1279055281468424204) (lf 6641602569237720039448) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 140750441922748) (lf 1130511268542185492) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 8560172030501967134728) (lf 16443580645) (lf 16443580645)) (node (lf 3178857) (lf 130857453863016) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 8560172045895129923620) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 8265096191712208519192) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182341) (lf 1130511268676403222) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927463) (lf 140753327161352) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205138888510980100) (lf 810737553593761820) (lf 129755525972024) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 139650191573046) (lf 130304007577741) (lf 130304007577741)) (node (lf 182524299526212) (lf 140748495478820) (lf 182524299526212) (lf 182524299526212)) (node (lf 16443662549) (lf 891790797451083790) (lf 16443662549) (lf 16443662549))) (node (node (lf 44531361898509) (lf 864790095440904244) (lf 1071986469256413288) (lf 44531361898509)) (node (lf 29140480991253) (lf 8265042165009354391606) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 1044942876092203076) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3219847) (lf 9076536757075279380502) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 6641611572038928285712) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 1130537656284774412) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 639585917635510280) (lf 17114587351) (lf 17114587351)) (node (lf 3506497) (lf 130853695766576) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 107214463729699) (lf 8560172046994641551398) (lf 1089541)) (node (lf 15503581351) (lf 7084333436405832597532) (lf 15503581351) (lf 15503581351)) (node (lf 14430036103) (lf 11812429872) (lf 14430036103) (lf 14430036103)) (node (lf 1908937) (lf 114358605185036) (lf 1908937) (lf 1908937))) (node (node (lf 110511187435657) (lf 11678277678) (lf 9076689904751377694788) (lf 110511187435657)) (node (lf 61026049777679) (lf 7895990184446622285868) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065159878) (lf 138004548337702) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114783975) (lf 96766955749396) (lf 17114783975) (lf 17114783975))) (node (node (lf 114910844559503) (lf 963875884313002048) (lf 114910844559503) (lf 114910844559503)) (node (lf 1098977826827436180) (lf 9371954905720602493000) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553951382) (lf 1130531063107223622) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244303) (lf 129752438865942) (lf 3244303) (lf 3244303))) (node (node (lf 963870385950048390) (lf 7896026197850478526480) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559197) (lf 137998239203342) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 107761266884616) (lf 843877) (lf 843877)) (node (lf 3440973) (lf 13154058308) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074117765) (lf 878307490117713936) (lf 1107982273275691056) (lf 11074117765)) (node (lf 15637815433) (lf 8265096193911231774748) (lf 15637815433) (lf 15637815433)) (node (lf 57730333745221) (lf 15570526312) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523735143) (lf 1062963870664622092) (lf 8523735143) (lf 8523735143))) (node (node (lf 3020136461) (lf 14228414548) (lf 140753327652932) (lf 3020136461)) (node (lf 26941189365777) (lf 7822230230848925761582) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206729) (lf 1130531061630828592) (lf 15101206729) (lf 15101206729)) (node (lf 17181884660) (lf 792714902036152340) (lf 17181884660) (lf 17181884660))) (node (node (lf 12013723795) (lf 83572547584016) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 936833943771676680) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778323) (lf 1130534362313244752) (lf 778323) (lf 778323)) (node (lf 3195173) (lf 1153049058022850582) (lf 3195173) (lf 3195173))) (node (node (lf 10268885140) (lf 8264843990133075312664) (lf 10268885140) (lf 10268885140)) (node (lf 17114325167) (lf 10403086356) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 8560081958509419560968) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 15839395920) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 864780748853870616) (lf 1153035865627951152) (lf 9597689991)) (node (lf 1417261) (lf 116559910174766) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 90170355810340) (lf 128106595131529) (lf 128106595131529)) (node (lf 202317522141232) (lf 114358739402766) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 9961448974183116652550) (lf 900814494413422636) (lf 140751447720016) (lf 9961448974183116652550)) (node (lf 11879686289) (lf 8264961099116549947444) (lf 11879686289) (lf 11879686289)) (node (lf 64327403610133) (lf 138004279394360) (lf 64327403610133) (lf 64327403610133)) (node (lf 1720444884026638398) (lf 1062977065341222932) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 117110136283283) (lf 95667175669776) (lf 117110136283283) (lf 117110136283283)) (node (lf 516139) (lf 738675560435449868) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 1108013062084804712) (lf 1728667) (lf 1728667)) (node (lf 3391797) (lf 11140530214) (lf 3391797) (lf 3391797))) (node (node (lf 990878240020267148) (lf 6715398552731947221016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 1130517865612050452) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 891787498916200456) (lf 15906676933) (lf 15906676933)) (node (lf 3342697) (lf 16376496244) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1044925280483475492) (lf 1335429)) (node (lf 15369412773) (lf 98966515908636) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 1044920335768289302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 81373255860236) (lf 16577847527) (lf 16577847527))) (node (node (lf 84122371432583) (lf 900805692213452828) (lf 114355115524152) (lf 84122371432583)) (node (lf 130304812884109) (lf 123158187999296) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027415751) (lf 91269867438118) (lf 14027415751) (lf 14027415751)) (node (lf 16443416757) (lf 129751902257166) (lf 16443416757) (lf 16443416757))) (node (node (lf 26939175837705) (lf 963869282075697204) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864341) (lf 9371909859828724056118) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 1130534361507938372) (lf 65426915254295) (lf 65426915254295)) (node (lf 3350935) (lf 1153012774138593302) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834835) (lf 7822203192758487072784) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575925) (lf 1130484879860072462) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315920) (lf 1153002877594271752) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195205) (lf 13153894456) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 734172510832263184) (lf 936839987864404006) (lf 4630585349)) (node (lf 100617059360903) (lf 8264925057125391384604) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 13153894427) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 134149814779916) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 12080144436) (lf 1062963874422718532) (lf 1138699)) (node (lf 97318524477583) (lf 9371756731943835041836) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065127054) (lf 1130538757541249062) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577781943) (lf 114359142055956) (lf 16577781943) (lf 16577781943))) (node (node (lf 114910844559497) (lf 954873085252239432) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339772698647) (lf 698134917183275016) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 1098987171132375110) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522833) (lf 8560172038198548529174) (lf 3522833) (lf 3522833))) (node (node (lf 48929945346069) (lf 7822284257551779889168) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 936833944174329870) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 127552476479496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375445) (lf 134153572876356) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 1144003925214478352) (lf 882802289893998640) (lf 13221798021)) (node (lf 127554490237064) (lf 98967589650476) (lf 127554490237064) (lf 127554490237064)) (node (lf 48933703852041) (lf 15973179502) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773485231) (lf 1062977064804352012) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049483) (lf 14362894422) (lf 1062963874556936262) (lf 95118293049483)) (node (lf 3288719377) (lf 7896026214343152943150) (lf 3288719377) (lf 3288719377)) (node (lf 123159329702032) (lf 1130534360165761072) (lf 123159329702032) (lf 123159329702032)) (node (lf 2089211) (lf 1062946279015186452) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 7379382255796850196496) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1071941932593037320) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558297153620230170) (lf 127553751547992) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3162407) (lf 96768029491236) (lf 3162407) (lf 3162407))) (node (node (lf 237595) (lf 98966247473176) (lf 237595) (lf 237595)) (node (lf 1441187619047702584) (lf 747682760227078164) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 891787497708126216) (lf 1876069) (lf 1876069)) (node (lf 3473761) (lf 17181573200) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134610055) (lf 954846689523949592) (lf 140749300236336) (lf 10134610055)) (node (lf 11068316686594672508964) (lf 100067638165556) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8560226109437932765320) (lf 891802896575283236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986896947) (lf 130851414065166) (lf 7986896947) (lf 7986896947))) (node (node (lf 1215997189164187654) (lf 1008913530458210348) (lf 1099008065410072656) (lf 1215997189164187654)) (node (lf 1466419) (lf 7822320306140008218676) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 138004682096696) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140204310388927) (lf 107762206408726) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99516071190661) (lf 109960827043856) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548467) (lf 85221546852364) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 138005085782132) (lf 15101305045) (lf 15101305045)) (node (lf 3506487) (lf 11140792358) (lf 3506487) (lf 3506487))) (node (node (lf 303139) (lf 7084360455804573614104) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1071941933398343700) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 936823495189987336) (lf 15369543845) (lf 15369543845)) (node (lf 3457393) (lf 17181818990) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 792724797640802342) (lf 1335431)) (node (lf 8412526040113556504708) (lf 116558702215196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504451858498) (lf 1130538756467507222) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781927) (lf 1062931984826941452) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370119) (lf 963856087936163868) (lf 15838412856) (lf 110511187370119)) (node (lf 8707709976289488486540) (lf 139651399532616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027382927) (lf 891803996086911014) (lf 14027382927) (lf 14027382927)) (node (lf 65427854778423) (lf 1062977064938569742) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10035389090457605750796) (lf 900819991971561526) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 99517816152213) (lf 8265042170506912530496) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 1130538759554515012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 792716003695263766) (lf 3547567) (lf 3547567))) (node (node (lf 118209782161559) (lf 7084360451406527102992) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 16845488142) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 7305586267904576503816) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211591) (lf 15570108472) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 13087408144) (lf 140748629147686) (lf 2483200005)) (node (lf 11208532105) (lf 9371756723147742019612) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874311) (lf 13288824902) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906717924) (lf 1153012773467504652) (lf 15906717924) (lf 15906717924))) (node (node (lf 13624254603) (lf 13087719478) (lf 1044942872669519940) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 9371810775139363586092) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 663625) (lf 1130511270421233712) (lf 663625) (lf 663625)) (node (lf 140204310192311) (lf 134150351650836) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 936845489248256140) (lf 963886881576763476) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 65424633159703) (lf 738675560167014408) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348761) (lf 140750777180230) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277079) (lf 936831191771381782) (lf 3277079) (lf 3277079))) (node (node (lf 31337759285257) (lf 7896107262643771342864) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309039) (lf 1130531059349127182) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 17180983304) (lf 1876163) (lf 1876163)) (node (lf 3359063) (lf 13288276038) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617319431) (lf 10201096216) (lf 891809489148756016) (lf 2617319431)) (node (lf 3154485291) (lf 116559775957036) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 16510050422) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 675618015336906766) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049477) (lf 17046986878) (lf 140750776631366) (lf 95118293049477)) (node (lf 4362477585) (lf 8265006131814288850990) (lf 4362477585) (lf 4362477585)) (node (lf 14295916691) (lf 107762541953080) (lf 14295916691) (lf 14295916691)) (node (lf 25502318652) (lf 882786896731209748) (lf 25502318652) (lf 25502318652))) (node (node (lf 46732801155093) (lf 85771570872336) (lf 46732801155093) (lf 46732801155093)) (node (lf 1405154423445291032) (lf 1130538755527983112) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 2056413) (lf 138004682096728) (lf 2056413) (lf 2056413)) (node (lf 3309863) (lf 114360215797796) (lf 3309863) (lf 3309863))) (node (node (lf 1269899) (lf 116558433779736) (lf 1269899) (lf 1269899)) (node (lf 141300197744817) (lf 1130500273425743892) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564549) (lf 140746615619592) (lf 7852564549) (lf 7852564549)) (node (lf 3162467) (lf 16375513176) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355901063) (lf 1144003925751349272) (lf 140753327489072) (lf 13355901063)) (node (lf 97318390292645) (lf 117659824472116) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 1044925283906158628) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 1153011674090078222) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 819750800632234030) (lf 129757942186072) (lf 9731956871)) (node (lf 16308936883) (lf 9371900851529957670964) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319253) (lf 138005219033144) (lf 134704470319253) (lf 134704470319253)) (node (lf 9408965512754617893054) (lf 127553416003606) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117108525670533) (lf 139647641436176) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564851) (lf 891797947766325260) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 1108016360619688046) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 17181229094) (lf 3359035) (lf 3359035))) (node (node (lf 1400995) (lf 9371756720948718764056) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 16845553686) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1153035862943596552) (lf 7047274567) (lf 7047274567)) (node (lf 3277173) (lf 9002758795676143108132) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 286727) (lf 3309943) (lf 1107975676205924388) (lf 286727)) (node (lf 10773348923200854310916) (lf 8265006119719660945432) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377215173) (lf 85222217941014) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798663) (lf 1062977064535916552) (lf 7986798663) (lf 7986798663))) (node (node (lf 40133852274697) (lf 774708756574732316) (lf 936856480001851448) (lf 40133852274697)) (node (lf 130304007577765) (lf 116560447045686) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772246155) (lf 1130537657895387172) (lf 15772246155) (lf 15772246155)) (node (lf 7852564565) (lf 78071231610894) (lf 7852564565) (lf 7852564565))) (node (node (lf 1187857) (lf 1008913530592428078) (lf 17181802584) (lf 1187857)) (node (lf 1482805) (lf 7896071254737473241142) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 1130517868833275972) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304291655872) (lf 738672806019235862) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 7822230218758660702340) (lf 7822194185559232315408) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466523) (lf 138004548124684) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 76974940848136) (lf 1843423) (lf 1843423)) (node (lf 3375425) (lf 11811881008) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3473791) (lf 7305793449980110340134) (lf 1335443)) (node (lf 10847144912192639614982) (lf 8264916049926136627228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512007) (lf 11141341222) (lf 13490512007) (lf 13490512007)) (node (lf 1908967) (lf 9395699724) (lf 1908967) (lf 1908967))) (node (node (lf 110511187370117) (lf 1144021518205829148) (lf 891820484265033796) (lf 110511187370117)) (node (lf 26941189316623) (lf 139652339056726) (lf 26941189316623) (lf 26941189316623)) (node (lf 13624729743) (lf 137999850078246) (lf 13624729743) (lf 13624729743)) (node (lf 17114783987) (lf 1153003977911222292) (lf 17114783987) (lf 17114783987))) (node (node (lf 114908697059469) (lf 954868685058244672) (lf 114908697059469) (lf 114908697059469)) (node (lf 846776247694688404) (lf 8265105220901695832128) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116066455) (lf 108862053744710) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 891795194289520662) (lf 3326217) (lf 3326217))) (node (node (lf 963870386017198226) (lf 7084369458605781860368) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 499741) (lf 792718756098211854) (lf 499741) (lf 499741)) (node (lf 1153045214564942032) (lf 90169080578056) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408201) (lf 2097208) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074084997) (lf 819744752043212816) (lf 936845484885475376) (lf 11074084997)) (node (lf 11879620745) (lf 9371810766343270563868) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852101) (lf 720923) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906668716) (lf 7674728317161321299980) (lf 15906668716) (lf 15906668716))) (node (node (lf 24740957921293) (lf 13423108168) (lf 9076843027138708570180) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 9371909854331165917228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 96767425839152) (lf 6510223433) (lf 6510223433)) (node (lf 17248985321) (lf 747678907909849108) (lf 17248985321) (lf 17248985321))) (node (node (lf 10134659219) (lf 1144031961552699459) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1130511267736879112) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287234073) (lf 1130531063778312272) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490077) (lf 1098960780235833366) (lf 3490077) (lf 3490077))) (node (node (lf 84122774184073) (lf 6420169582758764707864) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114341567) (lf 1130537656418992142) (lf 17114341567) (lf 17114341567)) (node (lf 1892515) (lf 7231916385199915925512) (lf 1892515) (lf 1892515)) (node (lf 3359067) (lf 17181491270) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617434119) (lf 810737553325326360) (lf 8560226095687728234544) (lf 2617434119)) (node (lf 15772016811) (lf 100067235512366) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 1130494776941264932) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449747505) (lf 9529917454) (lf 7449747505) (lf 7449747505))) (node (node (lf 774704907278172292) (lf 810742501865848876) (lf 129756331442256) (lf 774704907278172292)) (node (lf 11879702673) (lf 9371909855430677545006) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 138002668585016) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640414) (lf 1044916484390453268) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117108257235091) (lf 7822122127965194256400) (lf 117108257235091) (lf 117108257235091)) (node (lf 499755) (lf 698140415009931276) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 1071984265065775208) (lf 1826971) (lf 1826971)) (node (lf 3522861) (lf 135250937036836) (lf 3522861) (lf 3522861))) (node (node (lf 103914386137229) (lf 8264916047727113371672) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151792) (lf 891797948303196180) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241477) (lf 1062957273326321672) (lf 15638241477) (lf 15638241477)) (node (lf 3211625) (lf 135255500439656) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1153029267752779812) (lf 1106053)) (node (lf 11611185285) (lf 9371909843336049639448) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276696404162) (lf 1130512368188047382) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577798375) (lf 1153055654153191432) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205143286557491204) (lf 819744752848519196) (lf 1107993268392067128) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 109964048269376) (lf 103915460010125) (lf 103915460010125)) (node (lf 182524299526156) (lf 140754334023716) (lf 182524299526156) (lf 182524299526156)) (node (lf 16443662517) (lf 936826793724870670) (lf 16443662517) (lf 16443662517))) (node (node (lf 26939175854089) (lf 864790088998453300) (lf 1099008067020685416) (lf 26939175854089)) (node (lf 64324987412517) (lf 9371846809433940754486) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 1130531062973005892) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 1153011674626949142) (lf 3260675) (lf 3260675))) (node (node (lf 47832447000599) (lf 6715398548333900709904) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056347) (lf 1107970729880502284) (lf 2056347) (lf 2056347)) (node (lf 2089183) (lf 81372987424776) (lf 2089183) (lf 2089183)) (node (lf 3522881) (lf 134152230699056) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 734170311808974864) (lf 1062957275339587622) (lf 872488965)) (node (lf 12282290311) (lf 7379481341585722294300) (lf 12282290311) (lf 12282290311)) (node (lf 8486466154191170060422) (lf 16845766704) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 9395961868) (lf 1925227) (lf 1925227))) (node (node (lf 13490069641) (lf 11677491246) (lf 1153030369411907652) (lf 13490069641)) (node (lf 91277957943850287122169894) (lf 8264925065921484406828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 999913480043151502) (lf 1071947981182058534) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114783959) (lf 9932570644) (lf 17114783959) (lf 17114783959))) (node (node (lf 97316510998665) (lf 963875879145463872) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002857884217955877012) (lf 8265105231896812109908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 138004548599878) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260687) (lf 140747555143702) (lf 3260687) (lf 3260687))) (node (node (lf 1253401) (lf 8264961079325340647440) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 882790748645785614) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 108860778528776) (lf 942181) (lf 942181)) (node (lf 3457357) (lf 127556503011396) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 954870333050617872) (lf 140749299974192) (lf 13221601413)) (node (lf 96768164659336) (lf 9371909845535072895004) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166948361) (lf 16846225512) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927727) (lf 1153035863212032012) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 14227767363) (lf 1153055658179723332) (lf 80999653353768227677749252)) (node (lf 3288719405) (lf 8264952088618760306734) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 129754183630875) (lf 14027399313) (lf 14027399313)) (node (lf 16510779624) (lf 7231916391796985692180) (lf 16510779624) (lf 16510779624))) (node (node (lf 14161207443) (lf 6420151563962208682000) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 137997836812296) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778315) (lf 1098992668690514000) (lf 778315) (lf 778315)) (node (lf 3260709) (lf 140753327276054) (lf 3260709) (lf 3260709))) (node (node (lf 84122707067016) (lf 9371648634557661675544) (lf 84122707067016) (lf 84122707067016)) (node (lf 1144019871287656622) (lf 16845537300) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990851) (lf 1062946278209880072) (lf 1990851) (lf 1990851)) (node (lf 3375457) (lf 130855843250256) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134560903) (lf 900803493190197272) (lf 1044931877553242160) (lf 10134560903)) (node (lf 24741897609229) (lf 117659421818926) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 137999715598372) (lf 128107132035209) (lf 128107132035209)) (node (lf 1657385142991847472) (lf 9530179598) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 9961448974183116652550) (lf 900827139401121836) (lf 1062977069367754832) (lf 9961448974183116652550)) (node (lf 106114751766673) (lf 7896071253637961613364) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135043605) (lf 15838150683) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304358953199) (lf 90170020102166) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 86321931657349) (lf 98965710602256) (lf 86321931657349) (lf 86321931657349)) (node (lf 516123) (lf 747682759690207244) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 1130538761970434152) (lf 2056395) (lf 2056395)) (node (lf 3424565) (lf 107763280150566) (lf 3424565) (lf 3424565))) (node (node (lf 990895282651873428) (lf 7895990173451506008088) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 581699) (lf 85222083985428) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 8560181037701221892104) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 16510713974) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 129753378652196) (lf 1597573)) (node (lf 15369281669) (lf 100066027552796) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276495052932) (lf 1130531059885998102) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 1153002877862707212) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731907719) (lf 900827138327379996) (lf 1044949469739221048) (lf 9731907719)) (node (lf 6936768500368374268044) (lf 139650862661696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730827) (lf 137999849816102) (lf 16040730827) (lf 16040730827)) (node (lf 1103514964915290292) (lf 1098956382189322254) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 44531361882121) (lf 1008913530995081268) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 9371954895824997842998) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1098986071620747332) (lf 65426780905495) (lf 65426780905495)) (node (lf 3416479) (lf 792716001547780118) (lf 3416479) (lf 3416479))) (node (node (lf 118207768879251) (lf 8264925050528321617936) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575917) (lf 698140415144149006) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818520) (lf 82472499068936) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293509) (lf 13288128568) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 878287698908119056) (lf 1153035864956862502) (lf 1409392645)) (node (lf 127005875364007) (lf 9371729701549977747484) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 13154607172) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 135249326424076) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 13087703092) (lf 9002947964452679057476) (lf 1006739467)) (node (lf 131403519221927) (lf 8264961094718503436332) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978770662473870) (lf 140748629696550) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577650871) (lf 9932832788) (lf 16577650871) (lf 16577650871))) (node (node (lf 792713258540826760) (lf 963880284506996808) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 65424767508519) (lf 698136016694919176) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 1130537660177088582) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522835) (lf 1153029266813255702) (lf 3522835) (lf 3522835))) (node (node (lf 31337759301641) (lf 8265006115321614434320) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592311) (lf 85221681332238) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 15838806024) (lf 1892581) (lf 1892581)) (node (lf 3391829) (lf 135253084520516) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 1144021517400522768) (lf 8560172052492199690288) (lf 1105927)) (node (lf 127555161342088) (lf 100067101294636) (lf 127555161342088) (lf 127555161342088)) (node (lf 57729796874249) (lf 16846274670) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 1153055654421626892) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 15033720928) (lf 1153035867104346182) (lf 86321394720901)) (node (lf 35737416605713) (lf 8264961095818015064110) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 1098975073886666779) (lf 5839167571) (lf 5839167571)) (node (lf 2056435) (lf 882786895388934164) (lf 2056435) (lf 2056435))) (node (node (lf 46731190509587) (lf 7822104113566684741648) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772813337) (lf 1130534357481406472) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 138004279394392) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 11006312484) (lf 3211559) (lf 3211559))) (node (node (lf 221203) (lf 100065759117336) (lf 221203) (lf 221203)) (node (lf 1441187619047702576) (lf 1130494775867523092) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 936823494652919816) (lf 7852597349) (lf 7852597349)) (node (lf 3490145) (lf 15570108504) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208351879) (lf 954870333587488792) (lf 1062977067220271152) (lf 11208351879)) (node (lf 11068262641749675245580) (lf 105565196386356) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1044945627757707400) (lf 1130512369127571492) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577896691) (lf 135249460641806) (lf 16577896691) (lf 16577896691))) (node (node (lf 96216999387275) (lf 1144008874291871788) (lf 140753327751248) (lf 96216999387275)) (node (lf 3691421747) (lf 7896107282434980642868) (lf 3691421747) (lf 3691421747)) (node (lf 12544308434414017740820) (lf 134150821412920) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445881521099734106334) (lf 108861718052886) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 117108257235077) (lf 116557896908816) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548459) (lf 137998104985612) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 17181802523) (lf 15101304989) (lf 15101304989)) (node (lf 3178809) (lf 15839051814) (lf 3178809) (lf 3178809))) (node (node (lf 319523) (lf 7379508360984463310872) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 1130534358286712852) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 8560226073697495678984) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 135256305746036) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 792724799788285990) (lf 1597575)) (node (lf 1368103) (lf 117658213859356) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 140747891458070) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15503777959) (lf 1153003977374351372) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490004103) (lf 1008895937198424092) (lf 17180590136) (lf 13490004103)) (node (lf 8707709974640019669132) (lf 117661971955796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845521) (lf 1130512369261789222) (lf 16040845521) (lf 16040845521)) (node (lf 13798732086116386390102) (lf 1153055654555844622) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10035389090457605750792) (lf 900827140072210486) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322573461) (lf 9371846814931498893376) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 140750642962500) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178761) (lf 1062946279149404182) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 7379508356586416799760) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 738675560569667598) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 7674521149379438624776) (lf 141302345474257) (lf 141302345474257)) (node (lf 3227975) (lf 1933368) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 774708755769425936) (lf 1062977066549182502) (lf 4630683653)) (node (lf 15637733541) (lf 8264961085922410414108) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453641) (lf 16845946950) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307833233580) (lf 7674638245168773726220) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11476787339) (lf 12885426211) (lf 129755526135876) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 8265042159511796252716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436416017) (lf 891809493645049904) (lf 5436416017) (lf 5436416017)) (node (lf 9372058511608756486326) (lf 135249863294996) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 936845489248256136) (lf 1008922877850550356) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93694038668630720082395158) (lf 1130493675550572552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106505241) (lf 140754334302278) (lf 48934106505241) (lf 48934106505241)) (node (lf 3424537) (lf 8560226081394077073430) (lf 3424537) (lf 3424537))) (node (node (lf 48929945329673) (lf 9371846788543219826704) (lf 48929945329673) (lf 48929945329673)) (node (lf 8523341879) (lf 138004548141070) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 1062939681140015112) (lf 1876131) (lf 1876131)) (node (lf 3408215) (lf 127556637229126) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4764803079) (lf 13087473688) (lf 8560181059691454447664) (lf 4764803079)) (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 16846340214) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718383) (lf 1153003977508569102) (lf 17114718383) (lf 17114718383))) (node (node (lf 6346382602072256233604) (lf 17046683715) (lf 1062977068696666182) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 7822320302841473335342) (lf 11879702701) (lf 11879702701)) (node (lf 16309215443) (lf 138001863180344) (lf 16309215443) (lf 16309215443)) (node (lf 25502318652) (lf 8560172037099036901396) (lf 25502318652) (lf 25502318652))) (node (node (lf 46732801187861) (lf 6420169578360718196752) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405158271937331224) (lf 140754333794312) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1810587) (lf 138005084799064) (lf 1810587) (lf 1810587)) (node (lf 3326247) (lf 11006574628) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (node (lf 141300197728433) (lf 85222083723284) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564517) (lf 7305793433487435923464) (lf 7852564517) (lf 7852564517)) (node (lf 3195235) (lf 16509747288) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13356032135) (lf 1144021517937393688) (lf 1153052358302613552) (lf 13356032135)) (node (lf 97318390292621) (lf 123157382692916) (lf 97318390292621) (lf 97318390292621)) (node (lf 876619) (lf 138004548321316) (lf 876619) (lf 876619)) (node (lf 16309182643) (lf 7674593210272011567118) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 864786796906020910) (lf 1108013059601662040) (lf 11745239183)) (node (lf 12282388627) (lf 9371909858729212428340) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 17181139000) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249067233) (lf 134150485868566) (lf 17249067233) (lf 17249067233))) (node (node (lf 117110136348821) (lf 6420241635954756255760) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564843) (lf 936833944040112140) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 1130538762373087342) (lf 6510338135) (lf 6510338135)) (node (lf 3391803) (lf 11811618864) (lf 3391803) (lf 3391803))) (node (node (lf 1466531) (lf 8264961083723387158552) (lf 1466531) (lf 1466531)) (node (lf 5704851525) (lf 738675561106538518) (lf 5704851525) (lf 5704851525)) (node (lf 7047274535) (lf 1044909887320686600) (lf 7047274535) (lf 7047274535)) (node (lf 3162487) (lf 9076545771971115532324) (lf 3162487) (lf 3162487)))))))
set_option maxRecDepth 524288 in
private def p35200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf14330522781720382912c1dd03b20382911c4db0d011fee40787faa44307f4130802aa43f1bbc33051fd80be47f290ec337044d486e38f87098e121e6c2105219803a174a90bc60b08430fbc210521585721bcc330521387de01ac21152118e9e1ff63f787fca41f0be41c8520d86f20e2c14b520b83f618642e95209a26e1c7a903c06d017d4816046874d8e9a480e4078720a40344dc3f251ff823238d28fec3ef084247ee04691f98f36203438f51f784be0af28faccf906222fe28f9c8170f73202c3dc51f18092105233dc5d30dae19ec2b9481387720f4a38bc8130e2e1f442cb51ef87361b728f6c5fb23d70fbc20e51e98e96479e406879a840f07d410351e580de02ca8f1c25104b208ac05951e187421b728efc5870b45477618885db007a08228edc5d9089a188a8ecc35d0eaa20343bb40bf84be02fc08251cda39a04640858e6ca39b38440898e2c81d3051c0c140e581ca00440744e6b9cd6165a8e1c6d50b1a1af437c51a5878e1b5435387010df1462e1dc91cca30b0e943704f83873615fc738c5991cd70f5c3eb87d90f1939862a0859287d70f1c37d41e383aa165c27681e28317120c36c858f0ca61bec1bf863a830b0614009818a87d30fac1b983e88e1b014c208470b801a1c343854b9d817a038a3bdc6d50d4e1be42b086808ea7166439fc6ed0e23449c3e7434585c2459215ac80b0e7d0ace1e691c6810b179c207400780b6017402f8059020e02140418115230a0acc7358ef71f063dc415a83450bee001a37ec5db040d001e1218fbf000e000411d8f5b0dfa3e5a1a2c05704863efc0fd8007000208e47cb823b068e3d6c7e285db0bf60d12159c11700b601641598ef9093a396a159c11700be016415987111cda462c7e747118566016424e849b1ce90ace8c28115022e020c042810700ba0164003800105663e147368f73056a090c7e5823b0bf23e647ae86fd8bb60d1631187e70fd21c34388874d0ef6081c1af826d07a20bca159c05d00b2470c159919d0486127473842b3a3864614041808500ba0164159919d0bf2188432483f700ae187c8c08347068a12745ce8b9b1cce39dc3a9842f092a126428785210dfa15ca159d1c3230a020c042805d00b2467415a8b9b173a0acc30f85f90c4219241fb80571cce1d4c21784950932143c29385210ae639dc37ec6fd234a0d7c1e886d10b3e1c1a3a9c45d1cd21d4c11d8e6089ff0d3429682f909b2062227cc4f909fe15ca8d2c7770ef61c2438887ff0fd21a8c2d786228013002400091a4a3af0c041c851d58d2a1b3a8e9c3f708c6184421751d185f20d2a8e7c053030d47361cd83d6a39746b43bc51c9901a1f923e2c7110f8a152a8e3c6d50df947163f7877aa30b46141998115010a017402f805900ae001c0008e6b1f063dc415a81fb047216dc2e085f70c2608ec7df8f5b0bb6188c3f3870d0e9a081c13686411f81461608b805d00b246147b9919d893a398a8c2c333022a045c02c8057230246147c282b51cd9461602b83332302045408b805d00be01648e2919d230a127416f8e730bda191a8e2c33300ae4604042805923860adc15a8243047639d473887531cc1470e08a811700be01648c251c187ea105a8dfc3f503f2015401551bd8b8a16dc20b51bb89ce152a8dcc5ed081d46de2f68416a36346c431151b5892a12642908572a3672f0c5e08572a36346b43f351af8bea015420947c38f8646b6407874ca35713ac50551a982920e428d3c051064a061a3a9c5f90bb2001c000862301961fb410387158e2a1d4a061c1dd018546962ec862322e610128d1c7ef0f894686107802aa33f127424d82c2a33b39a47c082b51edd466e36a82390c32187437e519983f608e28cbc14703451d1e2bb8746a32b097c16f82c2a3270ecc0f7519182fa05ac015518f82ce05dc01541ef8af207ba8c6c16f0055462e25184ab1f7546263e08598a30f0eac17583e0a30b3e14732849d1f05460e36a858f0cbe1bea8c0c1fb0c3e08e28bcc1d922f11ce63f78738a2ff203c3ca47bd90421ef28bec7430fa145ee40a87628f8344a43e847758f821f643ba5179875a07c23cbc7970f9a1d428bbc62d08f545d612f9154a2e71e5440787e6a2e30b741698992a2df18c431f516d85ca0f823f8c7f10cd945ae3b7880b102d207e12f82be8feb1c6c40d47f1903e20843f847198e321fd28b4c3a30dc1459e8938810a2cb0eac1f05163870a0b1a8b0c1fd03fe0e428afc25f053945760ce81caa2b745141ea51598f121d0e40a8742a2af45141e95155841a0ebc14b476d8f1220543b6515387f20fec2b9515189ae1472895d12b0ce1453e16e83d6a29b0be48a5c25f075e0e428a4c1d503c5451e16c82dd130945168948788a2870ec40b883daa28307c40f683b1030d44fe1dc83b715a144f60bc81d2a27717c420a51398e9644de40687548f1f20ac1e9871d8e3a1e3a3eec7090fba16d2413c8270dd944d604d819903a1209e413876b8fee1daa3b4c8210ed144ce0a3802aa2631364284512f8cda44b6370912b8fe644a640a8812a24f208440f512587c2448e1ba834aa2430ea41f0511f87620ca288ec3af0531446e40f88210f0d1d1e1d981f08e371c6c3a341ef83b205cc0f743db83b207ba1ecc3db06c60f6288cc0b103a5445e1ac83b707b1445631d838b0ae5) (ReplayFast.packedGroup 6 0x16c23e4c3f524fd1e461f7927a8dfb01ac968422183ea1bf2102c1f50409082e0fa820a840707d4101420983ea08220f2c1d503c907860ea81e083ef07dc110442387de108a112c1f70449088e0fb8222828b1e440a247498f221d2239ac7910e691dfe3ec877e8f631f643eb47858fb21ec2398c7850e611c9e3c287268e271f3438947a38f9a1e8a3d7c7f70f5d1cce3fb87328edf202c3b74737902a1cda387c8150e1d1eae40a87aa8aab20842aa477190421dc23e3c7ef10091ca640787288b6b1f8c2da47818fc216d22aac7c70aa91dfe3e585548e6f1f242aa43718f020dc2387c77f06e1051639b8144801b1c3c00647138e26003298bc5c90c7d4b1e0ec92c6a55f0194957529d80d64a721a8c3f706a14aa622192a8a4ab07e492a52238dae488a90bc06b242d1c361fa870c868b0f141a243eb8daa0faa8dcc3f5237146de1fa91b6810b0fd4042474783b21d1a0a9c1db02a51a0636b868084d707f413546f78daa1bda37cc6d50df11bee36a86fa83d707640f541ed83b207b20f9c1d903e508760fc821c88230fd4208463b8db218ea217c3f7085d0c160ff830489cb0fec2725315874e1b7a209c3f50825103e1fa840ea5c3163c97052db8c364b6a8e1c3cb2385460603f9180a35f0fd48d75287870a0dfc1a5441d8bfa0fbc943841ca6271364294527d889a49f2113c5ff03ee4c1411342a1890a15ca14dc29b06ee0a82988c55b09654c3e35b852ca61b155c8e4c55b095d1d562fe87552392495a985c5ed257545361e4914ca6130c1c0c3475f8f0a1d7a3cdc5590a511d560fb83ef0eaa1e6c11384230666143c0d453078b1a0aca93ec03f23b645cc93e5305a402188a921c5d90bfa490a981c5690a654c063e887b7902a1eda93ec3ed0bb249f297fc1fb04a94bae1f792eaa5fb052c2b952538a02494a97dc1f7055a0892202c3ed08094be60fb8226a58307dc2ff92c0a53307dc95782ad25314bde2fe921aa5eb0424046423980f607ec1a38238a5e717f421052f1806206fc04752ef8c420962976c10100554bae2898422a50707dc94152e98bfe4a6a973c5d724ad4b963198572a5c718c431e52e18cbe0aca96fc6a5011d4ac690480888a4b149495852dd895215ca96dc3f700fa149c217526d80ce49b296cc8050fde1d6c04952d780a6104a965c05d25951d4e2c08752896b0f0c1a644b18962158c25a480d866e4764049472b901a1caa3bec8210efa0dc296ac62b0ba54a6e0fb929aa51b144c94652d38bc645ba20fc3ef083d4a361f7860b251a4b4619a929ca59f011405952cd8c5a02ca94ac06b252a4a72965c609012619cc952c6a3254a1d7a286c6b7069d142e28585590a194ae603592b8a52b4a543af52c987560a5a947d28f23e110561fa8414a51b4a34211479f81de1cb43cf52c78af207b2962c5690ac614a2961c37705791cee406873a8b6316c42d692c1866a089a95fc4af257b15a429452bb87ea013c20952b9a5264a3404952b780be4a5e94b808e812707dc04952b58b8a171c015528da51a1e8a959c3f70bc6013c22f8412a563147c2b952af8c061082956c19d03a14aae35385d2a553017c94952a78b1e471a952c78510111ffe40687fe8007000c0c9521d83ee0174049c60924390246048800101254a8e1f680350809480e30591fc8f2b099c1c846a5a4061e52350c6a50b661a82950c03523e14a7e0fb8609067a089a94ec1f70c16089a94dc2a704494a663d1928d04494a5e39392958f0a1e9490b529387de181c2888422a523014c0e7526f8fd6188a144d1d924dd09fe144827f07214a3e8bf879ca51b1f343ae47098e121e4a945c5c90cc14a2614680e2a50f188c942d1e70fc94a0e1548224a3e30fb42ee84e9080914c61fb846123e114be29785610a614a0626c852ca4ff19dc2f885d2a4fb13ac202513b87ea44ea93dc6070a2e108a93cd25700be1fac93bc08f0e4b1f3439243518c3601cc217434f869e0df41a852758086048c91b51dd83ea4772937c1f724dd200e3ac872d90061cb2939c013001e068a938c00f034949be2ff8067044d49b60fb814303660cd411381930eb61cf63f7873ca4d713448ef43318d5e1ac40d3432d86620dd419652698b16109429452678aea49962c285a2a4c705cc2bc85088fbf161c2d3469f8b6a1a7c3ef880f1001460e1e69182a4c30e6c1d28ab0835706ac75781bf1f3506ae0de81c31d6d069e0d5801b034d36e67fc8f69062e3b026d3cd8f1b720c5c6d3525fa4be3adc7cd81b31df5497e92f8eaf03763a8292fc1c1036a3bca323c1470301190e2ba85a28b73191c2dc8642a4bb032c92dd18504f2496640c87658fee1d92060c4b5095a030408247678f221d9a92bc5fd0c4549562fa821ca4a713ec2b952518c621982927c9d913aa0d544eb524d87920d22925c147034949262db85b90cc148d638285a8904f209c1584763a46a1d8a923c5ed22dd49162ff806b2487188c920c7090fc948fe0a38186a47b05fc195523b8172041291cc58b0ae548de05c80e2a46b2054411522d82d648b2919c1fb0473187411c522f8aae48ba918c5870b4648be2ad84ac882f0fd42ba84168b570bac1f445a98b56155c2d4478390560dc43c88782904b0d043b9c82510161dca916c57907b548ae14c82a104c203824fcc4ed13f107c60ec81f0a453)) (q (ReplayFast.packedGroup 6 0x1c048c154a984520afaa53c70107d152961d683e4a9470ba489054a184ba0b3c13c549f8b121bfc2d2549d85ee526e3449428a31b02ac0e8813703a6051c03a80f7231952663dc84f4a8fb1214a3e5497846a4932a4ac3bb0dd5524e1e183e0a92303fc15e548f874250c634486de8fe31fc4336854f28621fcaa46c651225d522e10682fb064d520606c9480a913097c17180ff0cbe0f34161548781fe49e2a42c20d064d520e32886eca903034c015547f8dfe5132a3ec0f9018551ee1769479841a093aa3bc0ab03a551d617c832aa8e7451436f54718bda1052a37c77f103551b68ab86dea8d70f4ca34d1450dc1519e3c2848c8ee70d043b986eaa8cb15dc3a383db009603540b1802aa8530e84a1454638be2104aa30c57707b5517e1d9945e82a713740a947bb8e921eeaa2fc5772805517604d81d0a8b7066c8cc5459874e1b82a2bc171065551561068328a8370eac170941aa8a7136429554518856174aa27c6830655513626885a8a89713443ef544982f20caaa23c57524d5511603b802aa88719443f8544189ca4fa29fdc5bb27f550fe2bb8705287b161c2d2543b898a44baa1cc3e1286f0dfc8aa543590361ec42c95429a8521b821f3c3c70e020f9aa19c07d232d1fc63f886eca8631eac247542fa2d250b692c8274a85705648a45429a2d60c6aa13c385053150961f0942386fe0a62a10c3c70e060f9aa0fc54f091d50760bf83daa8370f141f35419878a0b0aa0bc5772665505634d86eaa8271c14a0554118b0a1692a07c39d019a50360af81e0a81715d42d2540985e20fa2a03c48f0f5e1d123c2c7851035501640c87af091d500e06d81f0a8030a5c9ffc2630c794ff6029931ca7f7172431e53f984520af29fbc57722f14fd62bb81f0a7e70f0c1f251f980ba110c305808f23f2108a9f8c5e1271d4ca62339328a7df4e84189939aa7db01640878088a7d706f49c6874d01211e5e02093a10f2e47c29f4c04b031207640f48572a7cf179c88a513380ea44ca9f2c11b01214f8e3058224a7c34e3c08a9204a7bf1c94048426b84d60e429b0c07726c14f760a5818086e3176c01987210e3e46b489b822104124c8c1ce825d06e14f6e0198115240a4ef29ecc1c30ed7023c003809086e317fc02e932325f20bdc1de82b10ed60dc29ebc03503864b7e96f91f0a4a313bc92853d58bfe188a9e9c5ff23b54f4605b80eca79f1df43b08278a79b00c42279374a7971df440886dca7930f741c853c78622080a9d9c5f527654f162ef831701124f0e3a68208a613178498446798cf20c12391c723238a0d723dfc725011114663df8518a783013c20853bf821e47f29dec5db271d4eee2fa805523814ee61e191208c7300bc8fe426b8c7209aa9dbc035011d4ed60a584e4a5eb00bc02c92f4a767015420a47398e720822937c72524dd4ec61569322a75f117495d53ad8bc24dd29d5c5e1040e09b491b53a98bce11a495d513b80a644ea9d3c5df271d4e962f39394a5bb129c96e52838c0a4a0a9d0c31327414e8e40e86e2a743177c104539f85f20d329cec2092737472c1ae47398e7205829b8c4eb26e14e663028224a72f181402e8111055a02349048224a72b117c209539380b24abc8fc808aa723018c9c3538f807209c4103538d807e4e2e1888208a713019c19a92f8a70f02dc0858802a6f3010421b937904114e169b387e6a7070be41e4834ca703155c296537f832e054a9bec3c522414dee94d920123b54de68d687e724ad48e626c9238a6ef15842d14799808217849ba83110f321c54104537589d610129b9c6950a154dc62f082070f2e10129b7c3ab07c24db61bf829c8f8b4bac28987c50f414dae2ff91b1a3ba176c8d853698b1614a29b3d1ad04111ce639c874ea6cb17fc99f53098082101410484e726114d8e305806b055249ea9b0c2bb26bf18648cc535d83760d7a9a5d34b23d54bae03492ea87c70f0c1f1535b8b2e1cdc3e8479f80ca4abc155879e81e70be419340f184ce174a002c0f3000a03c29acc5670ae212ba9abc5e325c54d5628191c0a6a7170431e53518c7202ec135534f8a0a061a9a6c3cb07214d2e8d187a0a6934c343ef52c180ce4b029a3c28d0b714d162ba8506a68716443835341a3ce485a99fc5d90c454cf631887c8a67717641134fffa0021b047ff533982da054a99bc5d70c4549462ee84048fdb1bbc92847318e621fb299ac049265d200e1538802a6670eb41ed5331866a4a52997c5e708254cb62b185a2a657104c20885f10a113bbe7ad8f5f0a263bba89dc50322754ca6039919aa64f31d463b8572a00f140c3674f079e0e0cf48034f0d866a0cdc786532580de0692974c06325d14c8e2ff8224a643185c2175123a2460f8a98fc6d30cee1b4293fc06524fd49ee93d9216a63b17b4209531b8ac215a4257531987920d2a973c0d100554b5e38283e8a5a344a48b452cb8aee0ec40f852998dfe16a2946c57703d9200e0778803044949fe90b860b054e49ee3d2875f044949e68ef85872621003639c800ca4bb1b1c1f451c98c3e10ba8cdc611085d45068ef8587239144561fa92d69043111493c481583b24502407c6032531202e02e880c900b01ac94647f7874a49723f7c1fb23351f8e36c91148fc30e9413c47d988824b9a3ebc05925d11f3619b92ca8f97017494d45b180ce) (q (ReplayFast.packedGroup 6 0xe2ca9e82971886033c6168c5125622cdcaa7955d11da10f42198d0c91db04640ec88ed12cb02a40518965019a2612476c11903b60774476802aaabb04640ed81dd009200acaae88ed91da558413880af107d55863348c7c91db23b4aafc2711845557621e843b1aa9553e628863106f20e2ca9e82972a894ac620c85710ace19a49588b84aa7f1734322553d819e31440ee81db03f2011c01585cb2a4f17bc31e551987ee30f29ecc419166d4ef6a9f93c6a5634b4c25651fba3f634242258d40a3f7113c22a8d04a37f0a5c2dc4d8199ba070c6844d7d8d6e0d326bcc31113ed353e0469209250534d63338d04969301749589282819f033c5a48c4c97172dbc6578c9d0f3e2e8a5a4c1dd03b60de41c58b49052e07e462885e3041e553c0154b7996f22df45c092a125262e2a68dc02f006a2de265bcc37087230f24c8c99105a60b3c4c1499192fe0b644c84bc59a6a35e49578bc49913180c8fe4b6d96ea338466e8c6d00be17849f04b55899e04125a6cb8f1a364fc4644480380c6200a5a4c5b918a12d16019802f16d92ce602895188e53017c8fd92a8819f31441c581db06f20774067872916722cf48df8297248d2cf624d8b3d08a211145b14b3d969210dc5a24b3998a21ca431880cf0716076c1bc81dd105a17b48df8b35852e1912416c82d08a2115c682482d969a11245a24729985a1c2e3328c548cef54ac0ab40cf819e30b433b86651ab5055e3328d30819f2cd46168cb725de2ce408a802f03ba076c8df8c510bde07e40ec8631167a2d8c1f685d90946126c5d980b700b24bd4390917f0e521014273864104da083c10680cf005606245f3815702be20b43854b3d966a30b465b92ef167204545aa4b3983ba076c8df8c2d16f22ce45c4803509362df4a95953d167934e63348b7e996f4bbc62885ef25c630b433486651a952d56017952a967b043c08a8b60967319946164b378ae2159c2564b35985a2cd43328b548f3f02dc085879e966b2cd45a28c2d166e19a45a64b3789362d24251924300ca2cda59acb35185a076c0ee8b3c8cef30b40ed81dd0cee2ce459a8b45167b46fc59e93bd0cca46b45aa87e703ba076c8df8b3d0bb6495c65b4b39967230da5b1c49b1a012ce66168c510716076c1bc81d903ba46fc14b8b3916da176c0198d4f0fce1fac8d68725041234e418381af037206fc5b38b6300a6191a6a7c1dd03b646fc5b685db0cca495c3348b8916fa126c5bf4b398bda2ce40ee81db237e17b4332916f190134e6a938d3896734ef49ed86650ea2017c39286690c822ce43188d309a7302443b5811b16fd19de616867718a12d6602f84228cef19dc6184b3996722dfc6a592f509562ed259cc49b093a2e2497a8bc08cef17640ed81d90cee188c93e87e70fd645fc8d687251a9e2cd459c803b27e210148f88b3d09ce2d640288325031119de2fc85fd0cee1c8469c8d4f196f2d243348cb68cef45fc33b4d4f806a070c048876b0236549c5bf4d3996aa2e2401a93d88cef17fc2fe85fb0bf219a4aaf867716aa2d2465bc49b169919de9508d390cee35e424d8d4e8cef17ac33b92e31af919de2f586770d82360465b8d3d8c62482a69ccd392aba34f2aafc3f7169234e469e92a12abb1b0469a555b83f207ec1285559899e0502aabc3f507ee11daaaac5d90bb632ec02a8c68aaa717ec31147098e121012aa8cc510b7a553e2e5863caa9b178c31e554b80be551aaa4c5111279551e0e1808eaa8b178c31f554386260cdc48552b583b6077495a55418b821912a9fc74d011154f608d84a316fd54ee22b84ab1a5554e664686c7190954de24e8d4aaa6b0174941552d83ba54b25c5cb8f0d862e2aa99d53305560a9c65755338ae2159c2af856d17460aa48d9553199320a9c5d7552fa4120232a96c12b020954ae2fe91fcaa532e243328b7291cb076c0ee88e511c600aaa93c08f27da017c5b0849d16f9549606681e4aa4708a412b552187f60fdc295551f8bda17ac282551da2b61b8231bc6d90c6e15caa8dc1fd03f60af2a8cc32529ed545e13282c2965315fc2c08b28aa2b54448be859686cf54448be859884f715a42b1852c84ef09ec1b38276aa2703ac25b53038b164c0c25b55118746031c0f2550f8b022a5aa86d0b31bee10e4869550b845e0d3aa84c6890dc647cca815507812e5416173813eaa07135c29c84f4aa031ac41e594ff8b1e1be2a7ec171065953ae1cb82cb29d553ee2f5863f29f3172434b54f78be60872a7ac22b049d0b16357858d0df10b06162837f058153ce2c581970a5953c60b992c6a97b0ec4a5e54ef8d5e4b82a76d435230953ae12e8278a9d3031409c54e784520d3aa37d46f0dc1532635e94c8a9cb05cc28354e384524a1c15f54e183360742a6fc5e9043953762bb9142a9b70f1c38194b6a9b3097416687f6a9af0f148b654d58e0a5042a69c3c5075a534638283e4a99f0b2496b54cd859e09740668278a9974b6c8e4834aa933526440b54c9833a0d32a63c5890b495316184877ca987192489754c1890a030aa5fc3c505d20f82a5ec17103d5513e0aa944ea9470f14a51540f8746503c34493a38e924e8a945c5c3251552ee2bb926aa79f09749e754b9859e510aa5bc3a907c952d63be876104e9512e2bb944aa9670f141f254b18d621be2a57c0cb091d52b62ba9410a957) (ReplayFast.packedGroup 6 0x19de62881d903ba32fc02f86770f3e02343908725235a1fac49280e72aaa495a492cc5104da0a4c1108c688f3f07640ee879e8cef017c0ec81dd020e19dc01680e08cef041c0ec81dd01c2041c4924157846619dc0838157197e017c912802d124b17f40ec804d18d20394136892482af041c0ec815700be17f4332922501ca00b4026826d1902249611091e9084119de1198925170a19da618c26d01cd2dce0ec81dd16e60384073812705263d725c2cc51005a00cc3328b84973f15c40ec85670abe15b40ee8639264d2e160ec81dd0c7232025b9c1d903ba18e45cf4925846631440ec81dd19a61e7e016803318d218e614980e68467033c11980770c721e7c6578c908f3f033c11980770c723144ab6879f124a2dcc017952896e717fc06780570e16023438f913726462dcc15491fd197d2dce2ff870b23fa34c2492c0cf00ae1c2c6658b851952359c0178d4e8f3f24943cf95751a551e7e222879e8c7308cc25180cf046601dcab6870b0c722dcc6958b85195200bc9014b73aada08cc31c870b186217f48fe802f1a722dca618d56d197e19a46914639986235142228d22846755b406780570e16314411985ef0c7234ac65f8bb316fa02dc3cf92f50e3e1cac07782ab17774b8c698479f886211448d78d008c73033c02b870b0f3e11142fe86390bfa11145b0921b2ac52d1630587ca8f3f31446658bbb170a55d43cf8d6704661e462f792e2846755b406780570e1631445a28925011a1c848d682330f21305611582bc8f2334ac65f9569044231d2119c70b168a3144ab689252a56033c0408253046601ec3858057168a3144ab68925011a1c7c8f38721235a00746658c7d170a2eec60a93f127c21e7c3c88d0d0bbe359c6b6933d1ad5249690689252aea34ac2288d01248e055aabac44508863552ab9cb9f255e3202669c925197e332c66985f923f955c622e931caadf332c2288cba974f18149418225055a2e9aab6c0cf00fe55ae0408256aacb11748d740ed976a2dfc6509563016e0a9c0765563a5ea2da28c4d1890dc1557e3e086e0aabb32841538bb497172e2c648554f884e11caa9ec28d01c946ee2f683f518f211640fd857103b6159c2af856d03ba014c9c3802b264e01ec2fe8bff0372144c97587a1234646ec8e0553b833a0732a98c1230252033a59ac1db03ba2cd2978c1db03ba172c2e6802a8d4b1a9497847398bbe0c5c39c40ed81da1c7aa96c2a7036e0cd49f6920903ed4e4621c8420a70f076c0ee81fb00fe00aa902c5e1008246fe90282069afb06dc04840ed8e5603b2618c43f2a752b566618d4b25063282492cccb088a32fa3c5c7650f15058619e8ad4801b00340b048e58d5e14a2426c443100921060dc851323f11c2e0678c2d16d2042c08a8b9b00da2cea067c841019e2394492846f185a2da4385810b09462e6a420c0cf124a02bc0548c2d0716076c1bc81dd108200ac0fc82972a6220fa420c8e5019e24942328c51256202c4057846f08620e2c1bc81d9106620dc5b48c37189a30f42ec884d052e0334420484d86f20e0411e8c2707c230c4035884d06b2089a385c70b1899249662883790716033c4928047237d34d66be8d35086e11346934d7d9a0234342208d089a6b35f4695492583b607744928b358b7a16fc015492598a2033c1c581db06f20774a9e802b0b9624941258b34924b07740ed953d0056172c628864116d207740ed953d00560fdc62880cf11ca4ac4616857107160de42b38381052e08f49c889251a0232642fe806b1a6a4ac464c84a3270e2eba9c8c3f7195234ac305806b2722128c9c38bbaa7230fdc2b8838b0ace0e0469a492587ee0e2c1c08925057e54b4a998903086e055a492c3f707160e0425182bd124a10dc64e8bb30bfe4e42492c3790702240c16983e1124954f6628838b06f207e42e68b34a56317b4024846b082535f621a8d549a6b0afca9684b691cb033c47281fb25622dfc6288d350c6230b41c581db06f2077411e82971afa54f401585bd0c8154f67ae8ce506f207641c3804501462fac1938311144a03244c052b1819e23940fd9563185a4ac4122866909163432a84c02b07ee12ba958c0cf11ca30b412292b09a6b30b4a848d35170a19945c44d35985a033c47295092a7a07ecab1848b1a6954f66a586651a8934d669a8d12aa13033c12288e49afb2dfc1388f5c92cb06746be48ed82ba5422472c0cf185a0e2c1bc838103ba54f414b89652aba23b415f8105020e2394a98d55f16d12396ab288e491db25946168c4311da553ca9855698ae2159c2af856d16fa09c4993555d92ca23b46218c2d2ad2553caae8c2caad354c4ab48caf995219946575569855219a46b3555d984e0aa462a5531895619a4695496586f20e2ca9e8297188630b4628955d12ca54cc923848b2a61559e5dd82a71951558663282a7173d25961c583792a7a0a5c62889652a7f16fca9f551998ca4ba463e4965988630b4aae811907020e2c15e88ed06f254f414b80cf18a2076c0ee956312ca546401595612aca09c4638844918f95596051897eaac315c42b39560aac7076c0ee83f5009200aa4b2cc43185a557408c838b11da0de4a9e8297019e076c0ec81dd2a3225940155561a5a612caaaec38b06f254f414b8c43185a31442b8856709664b4c958c669170923b6aa8841906f2)))) (q (q (ReplayFast.packedGroup 6 0x54b4674472397462f045cb8b49036e2eaa31ccc5107ee08cc9c3808103b207743cf80e681db30b41198c5102ae0e2c0ed81d9070207740768b3d0e5218e41fb938708c6127415e849b2a66240401580570e464894073810704da0a4c5b64723aa661c2c046871f226e1cac3918ba716de4f445d147238ae2159c2af856d17124f448d940ed81da18e63918c3c81db08cc07692f102ae553462840ed81da055c62892b307ee08cc9c38c2d071607641c081dd00ae01e415e87ed0c722b523f6c01d0c220fdc2f187ec95ab2de45b086671a0a2b5401a952e96c307640ee8c811a2630c490240ed81da30b439180cf0e16015c62881570bc62df4017808d0e3e44dc9ac8077193a4a0c5dd40ed846630b439180cf0e1603b402b801f18a2055c2f1938700fa01e49ca8d1b16fe2dbc5b38b612a5a2dd25bfcb7f091632625bfcb8516fe122c6054b85891633725bfd52d09162eba076c057003e348c9c3807901d91fb63188661170a174a391cc2d0466055c628841900be1c8c01787291716033c3858b7f17022dd40e180910e3e479c9498b8f0c1e199c5c487ed17212e2e39180331846314411981d903ba18e2394c033006a07640ee8b3d1a3618e4638472380be08cc0ab8c5103b20774394872317162cf4912812701ce041c1368293011a1c7c8f39573240a2ebc9578d1297171c8c9ec4b7982362e7a5b6cc37240a308a5a6c01f24311ca6067841902ae31445b193d918a2055c20c80cf16c6017c385808d0e3e44dc6168233167a2e4c5c5805f011a1c7c8f3823f2ae61c848d6917f08322db49d08bc50d862de45a693f10e5234225c5c419171654cc9f14b9380be1c2c046871f226e033c03b8c552506309a5b1c01d003e178c1c583810c6218342e98b850cc22d8c2518c14970b159c1c083870ada1a9c37c86c70d012d8e2b8856716c619823f6c5710ace1fb45b1c103095d2cf6234931c8f3f0a4c1274233985a003c067804d0096013c01682330e461e7c59e8b6300be2e145c981bd1766023c5b9871f23ce55ca5d9cd13175e043c9c94b93801e033c025802d17ea2e4c6444b8599e62eac30193be96e7252c0de92770ea12d8e6808be718ea2ecc67085e1021e4faa59ec1d9001e033c027804b04661c8c3cf8b3d01ca09b4026802d18922f346119371186d2cf62b88567024e12b23cfc00f019e013c65b472398a24d5c0ab43798c1649ea119c0810466087c391423382ae003c067804d0096013c1c583790ace0e042af83870ada08cc613879f08c6474c24e919f23021adc193852d0a0e06745b18b3d18e233746c08d7896c7003c067804b17992cf63eb8b3d021e2eda3ebc1bf23551e7e119800f019e0134025804f0fae046c3cf47d782ae003c067804d0466013c01687d7167a06fc048872122fe46b45b18cdd275a31b25b1c00f019e013c026802d16c631c4928953896c7252c9d08d170d8e347a59ecd0918f233a44f5c5e127d5252e2f0938c905b20b44a8815b12c120b60af815d12951f5e00780cf0466012c5f78bdf001e033c026804b17a2013c5f185e117d600b40ab8c510386024439091ad040e09b4969866717e91e7e6828beb1eba33943cc8d408e47003c067804d049d08ce00780cf009a0204119824f089e055c00784312336033c026804b009e0e2c1bc8381070e47ec24d849d233e460435b8327069a2edc63c8bef1ab633a40ce82ab062206f44f54233801e033c025804f17c6326411981bf1a1108ce00780cf009a013c638804b17c600b41c5838123f612748cf8cdd175e460418893ed06661c8a0abc08118a208cc0ab8431261655bc3cf8451105a2cf45b9479f82ae08cc6288431261634342278d548cef07e4026802a82af3134040815707ee19dc016938704ad19de33b815704661e7c3eb8b8507ee10649c3804f16c634123ebc23302ae1e7c1fb87d7270e013c65d8b738cca344a3ebc23302ae19dc3cf8c510fae2dcc6a5866519851f5e65d8c9917b6017465d8baf021e1f5c0464b738bda4eba3ebccbb2a6631f23cfc67702ae08cc62881d903ba2dcc3cf800f00ae01e43eb849b244a039c083826d052602349028c692ac231f23ebccc30fae32823cfcb730cee055c3cf8b858936328402e8b85093612ac3ebcbb5021e54bc3eb479f96e619dc0ab83f7046602043cf8c9100ba32a402682529953076c0ec81dd244a00ac073810703f209b49028c688f3f2f6ca99879f00b231f4642c10f011931f638f9137264632ba5edc0eb0f3f19943cf4b9f821e2ed25c9cbdb021e2e4a5b9c15716e608ca5c2c49b19852dce1fb9387009a249604082588f3f15c42b3855f0ada54dc8d946778cd230b20abc233010231440ab86770f3e00b401a803300622e7c49284b903b20774073829318e211e4985492598a207640ee8b7301ce0a4c6388bd10bda47042818c7923763214a8c92010fb11e7e0ec81dd0f3e249408380e0924b19a43cf952b18a207640ee8d23244a049c0738bb304da0a4c02c8c75011a1d34110479f98a218c43cf804d001e09b406c8925235a08846114925924a1e749798c3c924b077402f805d00b232745d982bb02091e7e026804b009e07640728107124a1c84046805f1a022f9c63a85d90f3d249662891ad124a2f8c63885db0412190418b85eb1a2d24962ec952b17ce31d43cfd3eb19c1) (ReplayFast.packedGroup 6 0x241e16e839b25e20f2c95346efa61246cc377890726754cf610f91d0920f1a4c1cd83af04360ca416e82f925e11bbe55491b32612241c377933b85ba2ece1cd86e1103a1c748c58d67155d1bbe37986ef0daa0b745d99334a5e348f46ad4bb3875e0be41a6834b00f6083463e862d064e1a5434789012aae09040e38bb2920318640fd89010ba6098c1c8829f00964bc25d9c1470c5a10c412c80a9030607641c8922107ea2eca944c62d0d9d241e483862925121ac499ad23d23f70e6c99a4907920e0b748fd49078c5a0e6c48386cb0d6248f499ac2dd1ab5241e34786d10dea31844835323841a0cb2483c615075e1b548b0839b0d06194c2e982dd120e51cc8c5530995520b74983c39b25c21ac41c5d27b1ab503c61c28377071603c2959c38506ee0ca247ac2fd0d0123ce47988f50ba51dee17e868f0ef54aae3579306a543120c31d529b85f600aa944c6930d951aee1d7914b22c20bf42e946b98d761ae292ac3db24aa07c2078d16101e20e4293dc3b7151549de16882d7155d48f61dc923c8a3b063c28e52558096038a928c1f107b6012c91b524da2b20f62921c2d71acd47368e68e251f0a0434732523d876e2b5a90dc1171c49486617e83909a6334c4197520d8722458413185d2a40b013c8e052018b1e1bda8fdc2f31f2547a610c829aa3c305fc0f951d38cb6174a8d9d1b315514726168918a8d731ae42e94be78af22f9a8d9caf107360b748d98acf237751a48c551b395e20b741cd86e1103a1c741eb83b715da46ae35892e0a2af0edc8ad4d818e3a0f526bcd13925f135b63a18b489ad70b7c7c94d67873646143fb881d06da1c741eb4d5ba8d20f5a6aac76529d5308e1d88c229a9f131489586e09a9705e42854d4585f208a41a54d41a2521b8269cd1690fea544269ac3591f4d08de2e986b5046e0d2a698c385053d34ae17c8c7c9a4f18b43694d238d061b7a68fc20104ed1ad635586b50ba5346e06582789a2f0ec41ed4d13841a0962684c58b09653416212852e9a030f04a5c4cf3874e50ba674c03d278933962ff937a901f10dc40747d7889e1f5a670c05d2a59334e1cd951c99970174aa34cc78886552a661c5e126f132fe226933a997710dc9214bdb8d2a2f6a65bc5f1081d32be1e09482971f15fc5c747238bbe1c8a654c05f272132961e594c891db0e844764ca189c253ca64ec4d929c9326607d950699230ec4a2b4c81873e50aa3b5c02f0ed531f61d7945498f300f49e34c7580ba4ec201fc03f26e931c6027928883af018c94d414583ae0512634c3a32a492ede1df8bb696f3163c5bc4c55826654f2626c06b27c530f622792a0986300fc9284c278766500a611c579283930568ab91e0937b0eb40f7431f8bde26f20a4c31f02911e7e2f8879e98230fdc9c34c0b88da4cd2601c07f23912fd602a925497df13042cc4beba35e4c2c14b4be787b607c405c919097c705f40f94bdb85f248f25e8c3a70e8644a48a4944f26292f160ad8bc1874e45225ddc22924992ede2c19414976b16241e586f897673e4c7aa8f810d821b1c2f087ed1f223e243f39552975f16042cb4bab876651925d3c2fb17092e8e06d94bc973f1ac41a64b838afe165a5c0cb83170215ca5cdc2f9075e521219dd1270dda1ba42a8833b0ef92e5e259855b0b4102de1d881ee801b02dc01b800c9727165c5c8c7110dd52e3e29a915097170f249fc4b89870a0dd41068298970b0afc16180b928892df61d78b7c96ff0ebc1068b7da84e51525bcc6590d5a1bda5bac749103a1b825b7c6af0ded2db603b9232966f2cdc2594b67878e2a3a5b1c6530ba52d861d381e4969303240f24b37a47601e42564ad58d5a4aaa4dec04d05260872480c5eb1a79203e01a85d9104217f42ec9257006a1f9c3f2917f23ce101429c8b588cf300cc2ed88208293052433c47eda2fe46b4984479f80a64d52233c467266906a60378147038e06a233bc1db03ba19da391c317041115c619a822682af01d40d640ed81da2cec0ab85710c7301b4a98457198a2055c2b8809708621e7c0ed85670abe077406786392616168c39183f7270e00ac6218c3707020e2c15e8447198e2edc65282a7098e2412391c7231a4e348c2238d008e471c8c684843b1a091c8e21a84331a811c2e61b8c49086a30f22b8c1570f3e15c40ed856703ba025c0678639015e54246168b9b070207eca8d8901054e309a0abc79f02ae48940674157813e31441c58567070215b43f680cf0e1601cc038806d00de0af4295815712da203c6658cbf1806331c39185131379203e3f680cf0e160e04038838b00da0af44b6815700e63144ab389750e4734d49588723087a114c69341578fda033c0398c5116c601cc0ab47eda44a1e7e0078043019d0de603583788e5301ac4074723aaba330a31cc131244908ce02085e1040d055e2b8856700da12da076cc51046618e40ab80ed26ae178c2b885670e4601dc25b4723a5e218f2076cc5102ae18e404080ed16c64b4c3cf80ce81db18e459b8c51046603b431c8157167a32da31cc23302ae31442b8838b0ace0e041fb93870c72033c03c82bd0fda12cc1fb8233270e31440ab80ed167a1c8c64c844f19491c8e0ab8c2d01da0fdc11993870c721c2c067807d00f231441c0838b057a1fb459e87290e46015c56a844f1a2636045a44ad59822)) (q (ReplayFast.packedGroup 6 0x15e468f42af85621bbc3838a6114e21da41e18aa9074a09741668651055d1da65458aa9074a0974166865127b21da292cd18524b256f2a58c3cb2961567e2dc8f8a85630ac4377810705e6289c7c9533d84f249de92c86e2944f49dcadb8adc8563289c1d8935f0561348e19483910402096c13a42b18dde289c1d88a6105620e9453882cd04ba2aa43288d23055f0abc3b4c8110dc10abeacc91270ed24f6437482af15161a6499e4d238ca209741d2837d07860ca4545820127b21d849f54d1f82fe44c2158ca2707624d7c3778a6114e22aa4166825d2b320e943288d23102220643b487650e320ac4acf8d1eab7b032c13b55bb8a8a0ffc2788553091956e6128825900e24662adbc2d1059a2aeaadad35504f156ce2f7916e944f56b43778a3529b2289a9ecc3c10ed24f62ad8c3bb07ad56be03a81a2ab5b0e9cad5cb492b530e9c5ba55a7877a1df2ad2c3c72b471c04a5b55a18e0e3e4aacfc10d0cd9566e063825d05aa566a25ac2f909695676408912728ad566ea8887450eca1f82accc3c11551565e2b5855d0a0d56563a2876504ed4dd606a828d26ea00aaa89c7ab0e66123c08e847d2a25564e8ac83d4ab2313547ea558f84be0b7c14c47f1898a0b541e086510fe1563691d800f244d562e1cc958982b64522ac3c285064d55ee03680710579525e0cc9496aa3b186433046efaa3a1bbc1e2957aab0b44a436d558381aa030aac0c3a7169155f634183288ddf1bbc54a951d07860dfc1be83af05d655f41068c7d053217ac1f486c704b201c49a99198aaff137c354868f11e955f6175951d06fa083463e925d04a155ee3778a94aaf3197c16355779efa0cdc7d35575886e37aaab9c3a71a8155be17c8348aadb0ffc8585569898a123aab3c0bf0721558e0da8d9482f70ebc0bd80dd03d55586408955da24e2edaaaacf6b1cca0ab47c6554d8aae156c25b554b80de068aaa3c5eb053554f605f923b053954e621295378b1612b2a98c385052d5476377951d2a6154ce1069445875e01140219444aa630ebc1f08a94aa5f010c059552d80220412a95c4e50ae50036276800c96c7163c5bc8b630df50c7618e8390a543098c9505529875e08640bd8326aa3b1bbc1758a94aa330be4358834a8ff3208c37447358c5a095208fc11f0cde1cd43fc535f878e0f9299ac0ed2299478e10d8b7ca29701c49194ba780e24d7a377c3d10ddd1aee1e686ba8ddf542437749018e0e3e9a377c1070dba0c1c377933504be24040ec83af041a0b7c14c915501ba478c2f1863d0db2172c2e68631174e452c1e68aa8a8af160c65753358736515c99a55098736515e16e944ea66b24041d786dd060e041c377820d266a0be463e832702aa05fc16e839b1a46205c40e82b50e3a47241eb89f115d22b8457183b5010e15143589457038953f61cd946aa8ab037414b51518a724542a22d155070a0c9a8f0c57923c1240616e8900a85f0be49f1914d0dae53f29d8c3b706b20f52480c90127621b7448083bb0dca54643c487070dba0e6c7d394452a114ec617c83bb07360f5c3c49129276135ae908868a92032404a1787071ad550be48086d5079a50bc17c914d28aa159c35882b3056e0d2aa17c6dd24f6509ca8c4901875e1b74a1786d5041a547417c86b107964f8c63e8327069a0d2c34a868f028e01ec0c181a5002e163448091c6aa3b241c36e95190f120e6ca228a20aa370bec0a38326aa330f641eb83992a1327341ac8a3eaa0f1af48e354fd85f245341e486d9046d53ce2c58c02a9d71a5419654b98d2a05e419646bb8cb6195435d54738d260854196426784ce4a829dfc42508e54a9e9538b48a60f031c7124c91818a0792596c39916911b761cd82dd29d61b7417c8c910d062cb41dd8d67a8e60f5a596c6dd05f24efc1e4930705ba08a41a586b11593359c56446dd85ba0e6ca278107060e1bbca75817107624c1c16e93bf073649ec1eb878922f61eac89494f3165a2b24a5c86dca9e705c41e691830cbe4b84a7786c1192253f41c282fb29e60b0c15f8103047a06b40e754f38476091c16381cf020606b2a75d30714c234e451054e5884a12c2a64c19b085214baa5cc5791666032c25f948587fe124a5d3c37d070a2e9aa41c1ff25354c1e16e93070dca1c1c6b593bea8ab30bca2a5307a77e0c1c08386ef260e2cb438384c905ba135416f906ca60f0b7498354658fea2d82983d307277d515e0c6834ca8ab30b48a6544f8776356aa22d1290e86452498a81550d064c8aa17cae92857462ca13c789283b44a4a0ac39b0dc1500e0b89484a7f31b641318390a7c70ebc10d869306514ec69d886dea7b30cec15753bfa7c64cd417c82dd0736241c1eb878922524f649df4d1f8fc2298236ec6dd03e61a0c0628d1f29f94fae12e8274a7c74cd416e82f9120e0ebc1cd83d70f1244a45e88a2127b3348c64853d18d060834a7e53c78736356a9e2c21b0d260cb29dfc7890e864eb29d8c68318f94eb6530951114414e5626c9262a7271bbc54a539184ba1fda976c10325d94e360ed82fb22954dc61d3937122914e1e314937b8d261b3a9bcc21902ea0cb29bac25100e209629b8c7f526294d563b28744a67748ec0079236a61315ec2b952f182d205ec01552a7a2b20f5a483c3b914e11bbe9848aa90dde0e6c16e89070d624bc28d9c23903a1) (q (ReplayFast.packedGroup 6 0x37d26c3c5ed2409042e087810b1b0d04369d6810d1c5a04246d8410d821a04446c353ad9cda384408b8d8a9ccb39949d68f84a69b1b5417c934cad4f019c2b84d31875e013c0298d30ad4b5a9471681151b615a9608c811b1b0d486e7c2921b1b515a8e21785c309c95a8626c9239092a14aa94dc3b103b2458494d8390ad3f0aac1538f78ad3b1ec42cc569b86fa471ab4cc6831acf0e6c6b35697ad2e294c168896aad2f0b2c16b896cad2b25cca6c8a58ad2715a425b56918f62166a4ddc5431375546e106951aad1f15e461355d585da02ac09b84a302811a3634695d4a2b331a48ac82b08ec752843b18caeaa0b02aca825595819a5654634568d87762aa2186c0cd06195a2e1d09166ad13463c0e95687819a09dab42d167195d5a06b4083e8a7d74fac4115683845252428b3d1670dc15a0656482f112f559fe2f594f9a9f218f2b3ec199046a0d3aae2d5c5151532762bc8c9c96e700d45b9567b8af207c2b35d6352cd6174aa96c06d2a5a02cab3cc229250e2e2ab3bc5ef0439598e03d9198ab57189c36843e7875a0f9a564cac9230656aab28c4d50961055eb368156ab5756acb319650ab5f59b4ad75651855e3e9c54a96512bfb0e6cafe55abab562b24b3ac3ad26bd5716ae289e084d7008417f826aa8ab083ca2a567381ba0d0e0b781ea829b0d0c0a656719c4a36a40848e64acdf010c913566d8042006c082566b969a009408256698956128c238435383fe009c00e81a506a5599e2f88696accb087402881d2829b053433e5663aa022b2233ec67d0609598608182c0a81b0e7ca06565f8ab249a2b2ec3a11a9d596e2f58696abeb0654afa478f8f1e2edab2cc39b06aa523cb2bd1451025593634a9448ac7f066c03681d097c715e41d980dd17c5582e1d593f2a7970564b05426f873a09bc18983092795568635b81a486370e5418d4ac9ac7e59341e882dd2b420abc580839515920b7cafe8ae895930b74564565580a20a5ab29c395072e2acab28cacf06aa2b5ab27d46907b15936a84963eac970b741dd83951ab5513e1cd944eac931aa426f85289b9b372c6e684411b91591e1c5952e8cf7186c33d44bf897e0482387c25d073a1c3ab22c5b70bde56e29c9c58b27263422b21c357063559060088021030d58fe54a85ab2b9d0c3e8bd870f061e09d26a0c3a51a814fae12e83a522f61c3c18493eaac7b1adc366524d86b6493464055f9855e57e493d8cd2abd33d5caf4914896eb2dd4640563b84220942b1cc3b90732356a3c8c791052d58de0ac81811d5958d6011801d020958a61e5858f2c52194c8e356338d5e4a02b18c6b1238d2dd61cf8b74ac5f0b84b16c3ab07cd0d061ab8340ac570eac17583e6ac53163c2e986b90cb2471ab13c6bd25015896ab98788ac4719fc2708304ac430c041a5431985ee0c62988c5572621207e16f82290792207ab0fc4650165138e2718680ac3b389c7cc81191efd393e727811902363622966d2cd049d393e72781151bf9586e36b830307215866010801301c1585e01080e0a8531a240ae9428ac2b13542575613873257f2ad5c2af14fe28841cf95aaac230eacb07c2eb29254a9e1cc92a6ac1b109423c560b82ba2932b04c3a10dc12cb63a18b2c8feb57943fa948e90570e9c4154d8186b6564c640482b904620acaf58d80ac0f1adc368560580860382b01c5b70cc120960c78824ac030bfc1a655f38d7a4b82a92c2512be6095aa83c3cb2a0d4d5630885d2861b52849aa952484e70c3413955ff8c5a095a5ddcbbb171557f6a3491c8abf70f2c35887010df157e653f95f786aa2a2a5ddc385177553fe1e586b10e0253faaf5c3a72bd557d617f8bbaabe7011ca7b4825877e1a6c4128bb6a4471a349114b4987422d22af8c5e9053557be0ce95ed8b164a02af5c7432252452418a9314abd30c5c98a55e78d221b4aaf2c39f02be4522a4dc15f2935578e3c495e1876e0f52aefc0450301577630786beabab1a442e953a3874e4e8c5b055c78046005407055a387f60fd428253ad822236a28e9c65523a54e4e25b842509a909e61cb8278920318cc25b46ef801e060a36ec32b00a20ca21c5c019001e038a157c2af071646ac554838b055e0f24aea86ef152a0e6c3838c6318c2571c17c86dd2b6229841d887890f2a45ec7f895c31a451b765308a95275a0e948ac95b087171bbcad195c70dba2adc58483a507151b7637795a32b8e1b7448083a5152a278493d835928d524063778a608dbb568c48086e50dde0c1c08386dd27262c7426485b92bb713547e655d989261e148c255a3855e24041e695a2ab9b069c7794901ab9a57545458a9513c20d6448055d7a32e0f6aaeac2af2ba70ea4a6b55cd8dde5734ae8c7072b9f16e47f855cdab9a0ec4a6b82aeab9b1bbcae695cf055e0b9489055cf855e1bbc1e295cd8dba2aec69c8a44ab9714fc59355c98bd2179419655c785ba0b6c55d55c5831e2a92ae1c5eb0c7d570603d82c0ab7f0994a6055bd83fa07ec15f55b7890648e299ec3a505b64cf2a28c5ef0c7d08de17c86930d1e08da3cac6d90f294e4632b865d0ba5486636b9218809b012c026832c976713842b942b1872e0f5a157c2af05620b549c886ef05aa50ac55d42b18dde2abc16d82af17662b72157c2af0e020ac268fc68302aa540a3b4c4b30962120ca2842cd8d2a) (ReplayFast.packedGroup 6 0x3d24b8e83352e424fbc12490188e77092c126901920ea01049d0874b226e1cec96d90dd0c1601ac0eb92832e511cee9d0874b226e3d2437e833500ce43749f781f7093a0a9cb934003886212e485d971104960934122932925b6143c3df80032186442c80c90751e92010419a806727421d2c89b928303ee442415384ab1d35000e22390cf201e424479b8777066a019c0dd873b00064fba3dfd031088e40f2030c4312e261b0c36280610ff61efc4fc910b207a091411f824321ae381480c907525b6387c9d281b70236016c0298ce91dd527e63df8431087611546ca8e3b1bfa4b6c70f81bb13f137f6125823f1b89365686b8245206527e62338455086237146e08c03274a0c4cb6380531c2e36540e7951f13f11efe21890ed21f640dc122823f0486435c6fe946f1eba41b496d93a503864e8470f804f0ea2016c72787be8ff7018436287fb1fa916c60dd85b08ff71b147f086c50ff610ec7e347fb8d8a1b0c0308e3b1c2610c496d8e1f2e26119c3fd8e05203206dc9d984e70b620c549f38eea8ff71b1436180611c76384c21892db1c3e5c4c0dd87fb08aa46bc7ae47fb88ce1b1436180611c76384c21892db1c3e5c4c6e093b309ce16c418a93e71b2916c619a835d0eee1fec89b85b09c77442c87d845508ce383a709c6c500c210c496d8e131c3d1fee3bc87770ff644dcb874e1f9e863d2422a84671b49384eb8983351c25385eb9181cf098e27ea709d713086218ac3628467082600b4029972327dd362600a841280c310c4b9292db2e261b0c30786c508ce4cbc00796c700a60154030842f2e46073c10f86b7049e0214a8f84d505e2493a030d72508ce0184218849d25b64ea4b8986c30c1e1b1400796c700a601542179723039e0214a8f84d51b123714820903d1e2a3a0c765900100b60c540a181f510d200326c4c243026d0186b92849d08624b6c9d497130d861b147298e571c3e384c23381bb00c23624b958e3d047e090c9d28e3b1c86014c0878ce91c2d5cae9d486c51ca65c4c218972525b6387c0dd86c31cae0cd4997802d00aa4fbc71d572598165c92b93ce9b0376397ab92d7272e495ca674d84a322115c9e3628fe108863f1ab92c6c51b7947668ec929ca1af5c9486b90dd087e43b286bc44308aa435ab92ce051bfa10ec6f95723ae4638140e08d94ae47070c0de8eeaae235c4486b90af088e4372b90c44f006a40f483a8ce11e915c7e857844f21b95c7674d844f1d1542ee85d8de91c0a111c6fe50bbae3a115422790baae3b430c22590ecae375c6c702843921855c6e21a84431bd15c46b8890c3086643b2b88c41908765c42809d01320315c6689c86fcae2f01b4059571580660232b89c6c51f4d484e3059212ae2342ec21a90d6a1234244867900f1e6e40c40dd833506260d72b87c68b0b664e22b86c041274148469088208ae170c5c76c420b8082082ab84c53517055a76b4e94949b9315d42824dc79b8e10d46e45707875a59eab82c58528a52e462c08b908ddf006c3774ddd9bba070c22790909bbb37a46ee8435037637cc96d8da4aa0710e40db90dd25b63d221f2c3a92dd60f92809d013086a403a980c57f2a064c042ca4c15872a0b6460a57038aee07caa8fc57522614b96a8f863d0db24b92412c2f710495c0626691de85630b6415856ff8b020e6c2cc87cf0fa2449c89494950dbe1a6434186cea8930be4a2456fd87360b64a3482b0ab7f0b641e955bd86aa0f4a3c1c25d0f0632baa65d48f0d125262663c033198d2f6e1d88bda8e4700f439144e3820256fa181c30309c5099e32b8266a8df00cc7ae475580d61d529d5c04127552e16ade8b8486770efc19d4b19873651ba082c0750209280e03e94ca9403280c58c85431401280e2a38541140507961cc81e4ac37076cb0d51e38bca478ab7dc6b70a511cfe2c0873f0b2d5be66f184491bfd5bde89d8326ab272a0c5db8a9683cb564c0f2537f82ca4dfab7ac5810afe2a9ab79c5f123815b5e2c0897cad5b162c29556938f3e4aca2b0c5612d2559c603e842e9b17187c2e9410bace2042c6c581151c2126eeb6b89ba9ccb3994b568d8b023639b2b78c2690c7534c66988410addf160473856ed8b6e10ba8a4c3a322915a76b4e882897232e442cc56eb86fa0dcc19456e982e2074a95ed2bd096d5b9e010801301c55b960a58182adb707e4b6d56e38a221072256c5650ade12b2b70c1c327dd47861d891e0a673137499c56df88a242c24ddc9bb12a95b761cc81e4adb707f414c56d9a5b61b3aad8c39b2b615b5e2a3854112ad5b564ec96d38a8e2a3a026c04d246d5b4691b81eaa6ff13849bf56cf98d21d2440e91849c9b09c472656cda30a25aab65d1af081e1c342f8832cad93179c20a56c78426014c19656c5948e03244dc4a05940a280c29e8b20940b150c29a8a04ad870eec6b356c187860f148c04d3180aa34c2b5fc94d0a8625da5c9c58117255af602781eaa4375a9490d56bb8762520c195832903f24bc2b5cc2390a514bfe0fc92fead6f5adc4b553ad83f24eb2b5bcc6912b95ad60648a10ad675acc42182cb107d5ace16b82d111c55ac652c8c6914314ce617d9338a6ff0bec9bf55418b6e5502b57c0e102195ab6732810f022636c2b55c011001e0412906c3af24195aa67c38fc90cd23f5a9d6c1fb049d481686890e5088a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c0fc86cf0be6174c30b8bb1089a2e625d8cdc1197914c64fc82ab048e371430b8531173333243328d5c8a630e3412389f91b8a185c0498431008e17d429892db0556092c1bd845317624ac495d829d17312ec666286651a992e668ea821c93f3024c4fc82aa961f1acc29449f988ca10c402385f50825263e22087fd887a1ff2232c465086e110468544659a52113468142ab8496313a049c24b055611940498d2c88cb0aac1258ddd047a4d0465540938556092c6ee913719da08f46558247199a119460b86d70daa263c5de82a700c6075c0fb80930bee0ccc5e18d6e931f092c11e8247055633341fb8ddd226e33b465586d90ade0e3c2b2855d03f212ac6b486050552088c4c783370cf635ba4c7c5ef1ac9119603386fd066a4a0c69681f719d235a2155cddd23ce44dc123823d07060e2458782ab069211942ff92e9131e019c9c49283175a33d467592eb0956338a4c7c6d70aca1b542b58c091732263c60e89f9181e14ac03586bf2506185460d49f98db215bc1c785650aba07e41fb867b0bde30624c7cc13066e4ae41118c0f055212ac60d4465847a30a2155c23d048e377458789f90fce45fc15585f70bfe11946ca42ab847a091c6ee8b0f226e1b5c36a82ab131e4ba497c833317622efc30d8bc38a4e1afa5dfd1e7226e4a0c97c83330dae1b545df86bf0c2a485c6994bbf8a1e108c61f4bb19bba44dc9418bb1175a33d4255934119c52ec66ee91372506479c0498bc91afe12ac90b8d3a931f0aac11e8ddd23ce263c2108c9e931f08f41238ddd161e27e43f3917f08ca185c5df4465847a0fdc02386d90dae15742b581f91b8a174c64d85f3042a32cc6188bd7038e051c9a742ab849608f41238ddd161e27e43f3917f226e1b642b786d7071e15942ae86d503f20004155846507ee186c29392db0cf6371435f85f30666263c6538c9b23e232ca4c7d2e904460aa44c78bb9176247c45e3498facd2315a232c23d08c90aae11e82ab08cb30fc0358c28855708f41238ddd161e0aac4c78464977f1994658498f893a323c24e898f175319a4673498f866e19a46a94465855608f41238ddd161e44dc61492e917920cdc5d642ab87ee0e241c1823d0696091c6ee8b0f226e1b641c686d703f22ea415e846505564ba41548bc30c2e174c2f78bbe85570fdc36c86d703f22e941558cb10c2e174c2f78cac88cb088c5688ba508ca02bc6518113131d2ea611e8ddd226e2ea41118c289753092c11e82a307120e0c1a583f70db21b5c0fc86cf0be6174c21581a70156055a587d13707060e246498cb90bfe4b046028df30fce45fc707834b19b60cdc049929d0446018c6608ba90daa33245ee8cbd08c212ac587865119a92f76000804724fa00248f88bdd09ce336419281c7247d383e8f386d90ade0e3c2b2855d03f2485c6608dfd87ee19ec2f78cd09be707e46f94ddd848e08f412581f90fca37746668c93197237ce6f98cdb199217fc99b8cd90db24f4c65e87c919a218549588cd50cc633126f9c5ff0c4617646688cbd1b8a4ac46648cc52572198c660861719a937763f28247047a092c4fc8c4e9b8b1b6436b81f907ea17d42e94ce9854e12ac5de49f9808e1b6436b81f913f20fdc67485f50ba6185c33286691ae655c46a64ce987ee1b6436b81f919d2174c2fb8617267e37063328d1499d317bc2f98c8d0bfe32b2646d3371ae927e61c6838313f2323467482a3057a370433484a3194537061bc8d0327a634a2674cce919c6325c3348ce7094649fc5d64d958bfa17fc64f4ce98db21b5467486150cc133a66748d951a3a4f4c6b04d95866e4f542ec92951a0533a664f86bb1935323636c86d703f20fd42fa85d30c2a323465692b1191f19a46514c8d991a323c3348ce92572349669792b11a4933a67f792b11aa5323e33489ec991b19a43fe49f993f22b4e3328d3293f319946b986bb1a2a4ac43348d4c93db33c49588ce68ffb35649588d428ff7182c0eb87bfa27208ca3bbc5f12a3d1cee26091888d77176421b92568d170eb40f545dd89d2177434545b38a22181c351451f8ca21d4a1afc3a52311078e36a86ba80c31d0c89487b103c64c52001c6c5000601841228f7c80c3018421897130d8a0d7c6ee90c32a0638121afc6c500c216c485d971b00065c4c361835f0a3e090c81e844f1b8916c6b8d971f1be5147e36286c32e260184001971b21760d7c24e8dbd006a113cb8e910b207a41d49f6823f0e4240648d693a086bf433c8188de9215e08fc121849d201e416c745803327da1d349d040038d8a01847dc86c50d865c4c03080030e7610c421a835f25b63f1a1afc6c50d865c4c03080030e76113c1af851f049636f21afc6c50d865c4c03080030e7610d4227821f21c643ec7a88e0f093a0cd403381bb049a4ca474f908109361adc15382c103ee27b43ad80ab238a263c16e835e8a3f1b14361971300c2000c39d843509d2147c8098f3b062616c228fc6c50d865c4c03080030e7613a42ee844f0a3e010418993a10b621d2c3a78f431b4a44dc3fe849d049a1a2c72f8f230b66075a28fc6c50d865c4c03080030e76087c6478f0f191a3d746e083350376127424c824d265239f4802849b0d6e147c153849505822b4c2b989ed0aea02ac9c9473b843e10c4861910b21da1cecb8d8e0521ba00d4a8192db093a) (ReplayFast.packedGroup 6 0x18c4b01863c96bf01042024b51a5d63022569c1c318951ff61d3915b28b11f168f8917323b51ca603292f28cf706ec3e241a98666143c0d445318fca479c2fe8ca88843017c01881bd011d084e36c86d5056e5472049cd290ffa355a026c093009a08fc10985310c3e3714210867b16a2113c6ab467b88a211345a74421968e343c22c8d0a8427084c298431f80b606dc4fc421383f2013448f85ef047633440fc804d123e17bc1098d49063e199424d8d728427084c026823b047e07e421085f3123e2b4c6964531842630fa210c213009a07e421085f5123e30fa210c31f0e521084026823b16be17bc10b821519e234446688d75191a046c3f387eb22fe1c942988c311afa02442738bf30cf630625afc31f0426013411d81f9123e2b4e3348cc0923f1b6436b83f71b151ca6109804d04761b642b7838f0aca15740fc87290cd217ec6608dfd19b51ca6109804d047608fc36b8ccd1a5a359433383f70bde34f46b444218426013404986d90dae07e45a583f70c3e2b4a109c09304261b64a938b528427084c18fc04d047e313a109c04d04761b6436b821307ea17d490586d9063e199431e8d72863f1b6431e8cd08427111402f804d04761ca418f8cb919be33e42108213041a1aec01a87eb0e4a02340838115021e2ddc91b8bac863f017c65d831e884317cc36b869709ce1aec8b98530863f0c7c0e18d0a863f1ca468c84450bfa017c21087a50e4e023c3b5803116f634445f28325063d208636b86d50c3a0d1c35f4729888a17f402f8c168a63176422892a2809b14c40268c4e8cf706bc91f45318c4e07e42f48645049219ec5ee80930db21b5c6e285d30e52340c01a853110421b1469f4821993e34ec90e875d0e4a332c69447298aca0e0c36a83890ad61ca421c882106962d7c316893b123e1a6c294893696bf32d466d838d070618b460782bf1afe0aa448148218e5210e42ae856b0d8a1b0c3168505126a358c2748d848e531ca468e86c51a411ca664d921d0eba1e8c9548d0a8cf701345ee809303f22d442f486271b8a2d1c322867b16ba1b145af467b96962d0419b929507fa14c2322c6d90dae0fdc9aa404d8126188412b804d178d0aae0929236809b0134049862104ae0aac02f8cbb0c890aae02680930c42095c1558645977e3442155c0930c42095c2ec8451055645fc3f393d516c90aae5ee864508a2176415587250fd64f5439442ab97ba191422882ab0cf632cc6188bd68cf7017460e89f88557176401a84512546139c1558bdd0c8a20840fc8051028e1ca402e8c0513f206bc0c38215187e1b642b7838f0aca15741fb867b1ac1208622885d90bf6188c3f387e522fe44dc90e8729996630f4653464588a2176436c86d70be61ca42fd86230fce1f948bf9137254648742738697041a191465647298be611442ec86d90ade1b5c1c785650aba07e441083f70ba619ec2fb86230fce1fac8bf872525461ca427383250d2d208622885d9006a327c9ea87eb0e4a30146944729996a2fec02e81bd13f101365ee80930c42095c5c38bc3171a0aac3948147009a2dc441085d7177e35d2410c02f088a4f5441087eb035e070c392875525ea01d45dc4b8d8e52140c9dd4b718126188412b8b711b8a175c5c68d75050a55025b8cbdd0126188412b8b8717861ca40268445248901362228dc5194e070c5ca802f16e20a145fa8b3919661f643f287eb23ce1c949548091196a041c30a8cb1255e01345d24b95994e070c6568821050e175c59c8cb28e531ca45b2cbbf19591ca660e844500be37143949297088a00c45f88bed25722fec30a866317ed1ca660e84451b8a01545e4803116ca2fc40998285257248dc5fd8b950c2a1ca45fb4c1d838606f45f84c17a4824cda5e4c445256d2d96017803116c92f0e0498621178e095a5c3c0930c42095c5e180930c42095c5ee8bbf1a5e17d41fa86d90ade0e3c2b2855d03f219ec7f78dc50c2e35cc2fa83fd0cc62f246a4921d275e1d745c38725005e3564602c45919952f766028cdf1b8a2f743138cec980b325c6028ce3182e33b40498b4300ba32ea60bc093168630146718439192e092465c8c1d0c1a305a60eccb9192e303c60bd36319e9303e36c86d50cc20a8c1bc4c058db21b5c0fc83f717ba33b42f4935497bb024c3108257177e33c2155c2ab177e314a5e4cca31936559464f4bbf8db22efa5e3c09317871b645a98bbf850e5142569c5d30bde2d4a4fcc451276d263e6ab8445169d0aae04982570c4e07e41c483830692024c12b85e905561b6436b8dc50ba60fdc298862d0aca15ac1fb853307120e0c1a486d5123e24dc49d869b19fa32d419a8c1c8a6314c45a78d290872342a298c531168e110c6814531886a113c5a542ab8db21b5c2b286d50c1e1afca9085d281271b642b7838f0aca15740fc823d048e024c1558531131e27e41fb861b0cf637142f78b9909362b4a5dec06319c92e665de8d0b0892350a569cb99089a34424fcc38907060d2436b85650daa15ac29586bf0c2a27e45698cc093f311045cc498f8a620aac049823d049627e46ca843108ca263c69493b319c6327c6078d3b0a2a49b48038be8977b11342298d069763312c2298c4493f30aac12389f9188a19a461749f98556091c24d8c2f0cca315a298c531012610c44fc92db07ee0aac123824b0db2)) (q (ReplayFast.packedGroup 6 0x1fcc31c8c451ad246ac42f88b1116e231446a887907420ee42bf853d1cd5232e49b887090f322c416988c48c7321e4618858f0daa0fdc1fc83f511ca232c2678473095e18e401dc03b22a514ce1fb83fb0a6521e66228d6910f20f2c42f8d35118914ce2c686af0a6534d669a88bc9b930e6c39d4879858a007c6228029034a2e7c42f88790052007c0d28f0290f321e445e4d69803e31140148701078e0b140d294ff10be22f443c8f02926f14f449b4c319ad223141cd8c310e7535a641e84cb188a217c1e38701058a23542bf853d1af222146b494b7116d32361fa8c8d1f7137161cd8dc18afe1cea6cac717282935e61e38d789b171c04a044d85909e22126bec4451bc135e638094a49adf4b443e84d698b2a45f46404d4b8d2a352a6b1c22904a11eeeaf287bb09e9355e3448ebc9a9b2dec75b4cf384ba0b3c6794d3f875251d2699c6e110321ebc2494d2d815607225cfc2f907962e7a690c4391b69340e1cd946c99db02b40e94ce987364ec2673c3c3069133968be859a8e7f0f0439f4c45988a336e47288ca99ab3f847dc84eb1d8133463e89129291d33361e59518998b130c2cc4837a92a1a6441b4cc18b0252522b3c5670b4932c60658e32995735946b9866519a130761d48696977f2e1c77d4ba5974a417249fc5850a5524f61e291f691cb239449e8441195524f61fa893d07ee3ea249ec8e5086a11341fb8c1d1f7d24ae2bb85a491cb239460e8fd6922f1c1c7f048e591ca0fd421b8fac91cb0fdc7de48a1a0aa10e482e4879831e235241bc3f707f64da23f9c58d11c91e4e19b91d88e133eb47de84391b6510161fb83fb2df50de69988fa48077172c2de803b0c7a1c2c08f84050af2155c2de85cf0d2e1b0418389171fb20fec1fb852907ea0de42a1853510f205c47d884eb1d750de61fb83791f8110162e585bd007618f47ec85790aae1c2c1fb83f51f623f047f684e9127e0de434c84050afe160449e440597de1cec3e783630736449c375892b0e02250a1bcc3f707f614a4aa48fee823f0fdc1fa84cf015e11ca01dc11f099e0de4427870b1142130442788372aae188421885cb0b7a0fdc00b83f5004a18f40708fb11f823f647198db7007604547c5867104861fcc7bb9129242e4a3c36d43798e1610c42e585bd07ee005c1fa846f099e0de4b34863d0af6489c2738fb11f823f8c7198feb0bb200ec33284051f161e4c12091e7242e3dda1bcc4310e16172c2de83f7002e0fd4012863d0af603842738fb11f8239cc7f18e3300ca17642fe803b0e11047e427870b114213041fb83f508e611c4310808107ee3eec218922f261a192407580af106e047c16a8379048a3dca385c84f0b9616f41fb83f5177e1c2c65885770c7a11cc7d88fcd09161314719883702464c32658cbbf23bd1c2e3858897194715dc8ef4bbf899a1c2c4279551112e15dc1fc83fb177e161c2b94bbf8b9616f431e8c528e170fdc1fa8bbf19621c2c6514cb187ee30fc21b8c1d189d328e6518cb107ee30745b84cb187f20fec2ce859f0ae5328e5df8c8d87ee3f1c21a8fe0977f2efc1fb83f51919213e65183f507ee3ea44278c1d1f5e11047d64ca3909e328c21b8cab983a172c2de863d1fc5328e42783f7183a3efc2268fbc983b0fdc60e8ca31f8e1b1c0018fc31f8a3ef47cb8673089e36bc1258f5b06261772651cc1d086a328c7f04ca9a2724e82651cc1d086a10e400186c71b663f747ef8f9b0c0e092c1228f5f1eea010403583371af24e8260ec3f707ea3ee47d486c700063ed47db8fad1f2a19cc30384431b5a09147b7806b066e307497c4c8d9f5210ec7d64c1d8eb61f1c2d94c1788a255d25fbd5a9178121ee16e83d890ef0b4c8c54853a8ce5162427c8cb182e30746468853109e24fc3fa8bc3122e21dc49f81df07ee00a400b83f508e602b443d818302b63b8a43bcc8d109e214c49f87f5122e133c465484f982e232c42784d31f922fdc42981df0052005c465884f07ee0fd42698473015a060c60e8c17003e2f0c43b85a31d6a16140da81a51df12fde42981df0052005c465884f07ee0fd42698473015a060c60e8c1719462f0c43b8eb503823e62427c853183a305c5fb8ca31786213a651cfc90b3e3f825fbcc1d17ee2f0c6258c490b0e454a5fbc853109f56b4427485397ee214a649c2f917a1214e6468853191f305c46585cb0b7a133c31e8fcc91cb0fdc1fd88e4927b0fdc1fd893d11ca250a646cbe5182e1664618c5810afe15f46184c57ab5a215a618c3f707f6235447288e0983b305c4658bbf1862133c60e8852988b0fdc1fa8c3d8c5a02c423b4c1d874e1cec370854f28cd2efe60e8bbf07ea16742cf8c39186e454a618cc17183b0fd47d54c17919612e41fa83f7181f18b42384853ab5a214a48bc853055e245a5fbc3f507f615d45fb8507180b1a0c0aa937097ef0fd41fd8dc897db165c5f2d5730fa12f76aaf859a979303145e3d46528b12f0e27484eb26e12efe1fa8fb8974b41cc28b8f1c8bbb177c02092110bb90226084808880b7016c5d24bb980be00cc8df4ba5806606dc0474b959f0e36cc0878e6e971b0eb45f34b7196e23f5c7e4843d1f792e1e5c38ef70a2a3f125c3c5130a223c025bdcb7b1d6213a475e4b7b89da13ac7da4b778a0e518c2844b7196e23f2c2208fba96e3114c21d8fbe96cb) (q (ReplayFast.packedGroup 6 0x89ca50825d0ca20cec3b049118aca157436a891108c9247631085650aba1b5440586cf25b634a46618d0b1223012447081c7110923ee0b08c3311f6225c61496a717f923ee5d884b91896113447d89ed19bd23ee47d8c9b256232b247dc8fb181a4ac460c48fb8bfe06ec19a93890eb647141ae894306264ac46ba434d9ab2114c6a44161989e0584126834c901733ac1898d5e8f9b2524619434d989e318c0b0834d04861f343638b5a8f9b2d040268b3f16861b6436b837b07060e24341831306521f343628b5c8f9b005c34c83370696242c47d434d989e05846318243009a0d3463d89110f9a202c6434911809a319c637838d07060e2422a844f08863d746398c77093a126c2f386c50c8a2e841638c830696322c156833711f9202e0268c6700ba31bc2b785650aba15ac9eb8c730bce202c99392b90d8a322a405c04d18ce31bc1c183890d8a19141a58c8b066e24721a6cc4f02c2318c1218033069a1f343628b071016358467e8a991969202e01989ad0d8a2c1c1c48383069601341bd8329101633ac6538313066e2baa405c04d07120dec1948c3303862444189880a960f33e46af8cb31b06332c904921c922332cc18987971222326c2f38644935b312c6198033135a34dc64f8a99a7421d3466549ad8066017c66387210e3e46b48f393a125261b146c147cd989e1b1c631434d869a312c2218c3e869b313c0b08c6304861b1431586d70c221b645a6919b0a1e1b1c6198c2918b21f3462f4161989e05841a6494399be0c4c68c434d8dae1b6400b93ad11f505866278c63009a0dec1c481610d8e0ca20b0cc63189e302c36381610ad615742828c3918b2312c2748af5122610d461f862b0c89058618386c7127601142ae856b0d8a05840e38147030e302c28241618d8e0e0c1bd83e10aca157436a87070b4609141c1894306f60f840268161129230920b0c56b0aca14b41c48383069a33ac6048c9719fa058419e851502562c1c16e89ac92930c4c62c4943809a32e4635831319b124ee026893b18de321c18a8bd2927747d4189831717c1248e3fa8a9891f7189c96a48e5809a322c1888bfa82c30e341c182bd19fa2eb46758cb9192e1454153816091c301bc059813505e2168c38348dbae324e82465c05d2e2923163328d5d1ae611349588d149163013461248a78e1e1e2244bc04d0bb6175c64348899a821e22442c55d0ad64caa43fc26d0b71215e2df863c909f4a143ec4837826254ba419c04500de071c05947f389b2141233bc2dd099639c22e5c017053a0a6405c91a08a670e141bb832681af005c06b92e6880b005c2f78d3c819f005c33b80ce87ef004c93843f5a1ce394424590be802f311400b403b8a2e3ef200fc7b90f59005e6ee884f11ca00ec00b88970a660fd44534017802e22c401d87f30a66172c00f83f58c5a0fdc1fa847109725bfa00bc6830076005c2998405106621fc16e96c2880b14cc01d91ef1022206c40e91270f621c7467488370afa160449d8405124520de01d87f311ca005c1fb83f50b3212e441b8c0f119520de29988370996215a3f9c03b0e1614cc470470b8736173eaaf8bae8b9721fc2a189428587097c17182c28b7b0e541ad83d4802f1c2c46d8533191e005c3838c8c87f3162437b403b918a005e00b8d84805303ac1fc40178e16236c26087f3110a076401485990f9e1f4489391292c1200ec36d86830b9616f431e801711f62dfa01dc70b1112236a014c017075600ec2e585bd0052173c1e282e104be18f441e8391103e2e2418249198c7a3fc247dc2eb002d23be16a83c12885222647d891910e3160465745c58782147a1fdcf7b1fe60ab473b43f9ad3e5552096c0db052d00962c08cc4802f213c00b870b11b6009429988a6804b1c2c46d801711120fe425c8902803f23944384017802e0bc417283ad1292172c2e285bd0b9e59aa00bccdb075a0fe400b84cf1291005e0968c4507f200a400f8017004a37f4345818726fa2d52096c3f9195615e48bc813102660764096915307ea0fec477850524ba555a477c70b11b615f41fc84b90b321f4489488e511dd32ae2bc83ad004a49524a4c03b07ee0094aa692548f070f043c1493b8b0215fc4a448efa30a23ba320c3ad29250fe62e585bd0c820fe47e644ad84e241a21fcc70b0982236a096c03b07ee12b42b2803b07ee0fe409684b6920716041af412d8e16172c2de863f120600ec1fb83f5195634bc6888d65025a1354aab8241197601ac65649038c5a12e4472837b07061b54477893b0e16236c2c08d0122da240a6fec017004a049c07148bd871a22f26f9c43d08ae377a6eec70b11b524d629a859290e324d42a188709adb0ea41f146e78b021b9a6b4cce5190134d610e825898af122c7194c318dfe169a49ec63d2b1d235617788d4926f0ee41eb48d58756508245ec04d053122de056813e861b0e8c18648858b02238241ec04d071a0dec1708298893f0eb4a6b411f85c224f201dc70b11b6172c08f8cdb098207642de863d1f9a3fc4629849f0075047e3f9870b11b6336c08f84c10c9220f462b88a6907b16043a9859906c61f4441e8d6d110922c62bc95a290bf0eb41f047f38e1614cc46d4639a83a1f42299cc450052007c6b486390fe6068c299885f117a22dc46288d506ae0e542bf95e110f31e343d88bee8fe7) (ReplayFast.packedGroup 6 0x520a4a4c0172d11250e00b929a923f005c978468d802e1a3248ec0172c5108de00b82369223005c9c848fb802e474a3b4c0170ed1239600b8b629197005c9ba48c5802e4bb20f1c01703c503c600b80f09163005ca1746b9802e1ae2410c01717cd203e00b8b849017005c56a47ed802e2eaa35ac0170d691f3600b918e8f93005c8c847c5802e5202352c0172319187e00b92208ba7005c2e9402b802e00aa30ec5ff00ba176c019861d25f2187c0478357270a4f5230fc5db24dd18762ff85db26090aae14682aa86e301741b888ca8bef16345b74465809211842094423822247f21a6c6a527990a261448daf086a36b2144c44f08863ea2109c4d729950586024841081270b94383405784260a240fd8057123e17c4026838906f60ca4049816114f108c6408918482c307ec48f85f10f9a22c202bc017069a084c049828903f60584310804d0db215bc36b85650aba15ac11893270bfa11942fb83070c3e18742e987c90baa24ec92b87e523ce4bac5ac842318022cfc02b8347038e465a30fc56b0ade01342b2855d264e119463786d70d9e17c489d869717a6139c0e0934b0a9517de144834d046215ac2b7804d0aca1574993846502c2084c049862106f60e242fb86990a522bdcb7b86ce8bef005c144834d046215ac2b7804d0aca1574993846502c2024c0fd86d90dae322c30e85d30baa1072232c04d0a1e14442898c8b10423002118c01702c20a24109809303f6013436c86d706f6159436a83890ad6176c23285f12276174c19385f70c3a188c29487e7235a187c57c8af7041208c401e8aeb0d362fea30fc01702c2176c14480930dae1b640fd821308ca17c42e9913b0c3a0d3430f96e319c60c445f4461f91ca33f2232c01702c20a2410981fb0c421b6436b84650bda174c30e86ce88cb05842ed8289069a024c3108cf11a5e35d42fe925706261f9c3f291ad23ce1b3c10492eb00023064211850f10410d36109809302c201342b785650aba15ac63d8ceb0bb60d3469492570fce46b48ee8bf12276357c9d0803917024c2c6ac434d84260a240fd834c8427024c14481fb02c201341098c7b19d6342c30f891f08ca1c843f387c525b6304c02d8b4f048233243328d5d093619a46a147c5809a31ec2ed95531ac111960268c7b0082176c8d6820908ca202a30fc04d18f6176c36b8d291986495c183880b0fce45fc5af84e70d2e11962f58d588427024c0b08c63042622c461c846519c617f42ed880f24ae49f45a187e70fca2f8418f91e716a111962ed879708ca1f144078d370c3e01042ed86d722fe46b45af820909ce0c1c34b85eb1a5d1f162ed86d716962d6c6619257060e1f9c8bf8b5f09ce1a5c2f58b5288cb119461f461f8fce554c3608d3a88cb1e643cb85db0dae17f46619257060e1f9c3f2917f23ce2d7c97584e708ca2fe434b85eb17e511965fe831f828e071c02287ec8427024c1448161009a0c7c639821318d619943348c8309363d7219dc11301dd084e02681fb123e090459f8035009a084c64185f90f8a31fc2f58c86863f0a240fd891f0126058419d824108ca084c61c85d50c3e08cc3a891ad0e4a1f9c8ed95530bf22d5c6bf831f25b6306a30fc26d0b72314a232ccdf0082084c67a85f90f8a33c42f58cf886770a240b086d90daa0cec65c84650cca547467a446599720e341c1919f17510cee0b08621009a09640b0828903f6247c2ea8c030c3e024c631833b08ca010447d8209235a1f9c8ed85f912221a4c462491199b235ec334849b1aa123ee049828903f6247c19d84651806187c631830718b223163cc85eb002e1b642b2856b0d821a3429688c517e6011491f48c58ad6159429681c7179d11964888d1886771e5c61c4093851205840498b9908ca126c19d8459089a2d1c12088c519790cee2328b990936342c2288b4f04822314664409398c6058414481fb0676024c1a6c91f0bda3562049c6211a52024c4c7433b88b21104229833b1a4a2d2a19dc1fb123e17b403f8c030c3e1164026838906f618841c683830daa2d4c1a680490482467c19d88fb2b7124462f885eb1a2123ee4b280b285130584310804d05120952470c5811022206c89387b10dda198c2cc489790361c6c640488586aa5782144c1610c420134144825086770f8426887068513058463185650aba1b54144833b11c2312c3608897196a2f5c2fd927d1936012444248979866157436a8565067623844588c4b179e17fc2ed91dd03820c4493e874f235a47143f3835d27aa0cdc22986c11aa634742b8d2b11fdd0cee45886d9067633ac6538c1325821d5c8d691dd17e244ec685823304da570c6ac433b985230cc5fe833500ce32fc61c804922762212144c16118c601342b2855d0daa225c19d8c6f18f6319c144893b11c2300419a8067197e15c463984531eba4ac463f4289809a31bc6338c7b11f630040dd8335051123ee0268c8718f60e241bd83290c4215bc2b2855d0daa15ac470850917a613b457a84410d9e4b6c993433b82c2188463185650aba1b5447d891d11c224ec48886cf25b60cec65984ed17ad24462ae856b07121b542b288e10a1224ec026837b0652188457a96d91221238602281c711c10cee0b085ff18c623ec44b804d07120dec19486d512224f5457c87e70fca46b489b8209040a00e41d28001044a)))) (q (q (ReplayFast.packedGroup 6 0x7e40048f931efe3dac7aa86c70d8a3e3caa18f909087231c42186ff179a306616493c6982746d495e4c0983f607fc98c4843981209344214c098b7e174436986971763161ca0548c7918216fc2e8870525ae231c12686d30b0e2ec2463c7051087074c463943c861f17342e385bf061e304c0e988c7293e302442a884b0e0a4b5c2d582e50c7e210c3308651222530266048c1381560c3c2df85d110961c1496b92350b560b9412684b9107e210c3698bb10afa162468088549813074c93588c7802a009c46348d19d8e3b242748ec4918f15d42bb8188861f17342df839b107222cc60380ab16ae4bfc17682e70c5a22a431f88ad118e09741dc800311a222e41aa8c15102633bc187878891a322b42e685c703f607fc286834b11a20f2c46e86610ca2515c6b893eb2145301e1648b5781564eb2490c5bf002a009c37f8589293e2d5c5a3940b082e24840c48cd4980302ac0e84bff8aea527a5efc1fb003a009c0ff83c318022f7a1c4c38910d52ff6ab995e297c307ec00a801d03f24b34aad4bdf83f607fc673494191322d8c4a0435391a22f341ca835b07aa1e1c89381af03f62374412858328ae22e4a4a88ad0d320f241a943418d360d025e6c3bb11b92f2e17b949a8acb1594a474b4386264dc249dc5750b41226e44087f51165216643387f510b122360ad815d111914360ce850c90cb161c26685a08ee70edc3fe438996d622cc5e6885b10ca009c00a8b6b03022f2c0fe81ff07120e443b981591d5d1dce5ef88a305ee1dcca1488988ee7209444d83b505ee16fc00a84d9127644c4285951f0aae227c20985810a56117c23292fe8a5714a42958699031a1dca49dc4d90b7e007401386c10d8e4bfc49d84650a0e155c0d1852c9277007401381a30a5d159640e871d0b790e262df85d10ad61b542b28be11276015c0ac83890d82228c6759597104a06fc44d8b4317e311842944bdf83f6007401386f103463bcc7b6833d1f492f562c69632979b3e9c432c027003a068c432494392860d5c1aa886c9287219c1ac890c90cb2dac4328027002a06047508335183121965b581fb03f2219419a83390366219c18a83111ffe3ff2432cb6b03f607e443289431e0921965b581f9179a0d5c1aa8315062221644368f0b1e1a1b0c360955b29660bac4328cf3110d2f365b588b29797005401381d916d606045e688b3004e00745f881a303f607e45e58c9518da301c5ef833d062e33ec67b86c119fd2f2e0fd81f917960c445ff833518c92f2e5ea833517952f360138bf1002a07645b5818110d6223c485815917992fc61c08b6896d7005401381ff03f20ca4193869503052da60fd801d004e07fc60442278bb6089c9ea4009820e17342df8015003a008c5fe80090d062da44f680df0c7e38ca113c2270fce00049b34b69916600245fe8107002a07e401180e31c420c4c7134009820e07ec0fc800907860f245b48c1306662ff45f8800907860f24083963506e6171c2df81fb002a00742e88023016630941a781cd0a1a1b0c89d842f16d630a406f81710d2d30a67118e271c5e38ac70c8e311c5211344024c259826041c00a801d016606bc1998bfd00120dcc2e381ff03f2071c0ce8327085e306460d8e271c2a38ac710831123b1306e00a802301c530660fd81f91eda3d4c4a18eaa9827041c00483c3079218b4179955a96d707ec00a801d004602cc0f781c701be38647118e111c5e38a40338c13197e38941268e3096d30bcc1274943862222ca004cbf117fa041c0fd801503fa07fc011833306960d2400480df16d62da41c88e2703f2388400a86c31c5e4bfc71881ed1c2a0c8c0e3864683db0c448ee81c1273500260fd81ff06920d2c5fe81070b7e00540fe801d0ba2008c19981d90d864bfc60c894307221a5c2bc800901c607b2004c4e703f6005400e81e7038e140c7118e2f1c6202cc71485ff0862002465f4c19804615741bd925497e317342df8bf098275acc15388fe910f239c4308159110d303e0848dbc981b17342df863f1f3d30261a48c01ab420d2a5fec0cb11511cd6058873497f7365c5fcc1bb1b652fce7b182711f1513ee27d92dc97e318fc7f64be990b2031c430434185ee0d025f3c0a5041e093a5ebc0cb019228a25e9cbd31b3e3ca40de8ea497a72f4c6c881b71db12f4e0d981b11bad2f3e00c800f01c12ed66a591af29712ec6a098696975b0ee4165915897131bfc2c486f78d5e1bdca4f85a90ab22e225d5c58918612ea6165881297430ffc85a4b998042006c4f64b938a7a2e0a38bc717291d2e3621296ac880b097c15e915f080a0a5a080c25f01aa0404a604b89893614a25c2c1550e862f025c0c0ff2a092dfe1ff848c96df136493446f78b1a1bda5b1c3bb16bf0e546c04b5d899a16a25add52d1cb92d661dd8b9296af15dca6347bb82be1eea32cc6590ca6174a140c28105220e423ffd3a10ce61d2c3ff86a296ab0ce419a902096a33c8419b8f10969f163c8d2409d814e02740154b4da63649a25a5c6b7033a14ba00bc0b90096005a5a3c6b117692d0602c8c848c2f18c430b85d2967f0164017808882233f4c73b81111b752c1e8a28ce895f3135c2bf851a87130e241bd804d064e1a5a57bc58526252bae093923695ab10fc9f24017802e44ca54cc017171927b600b96ba935b005c906498f802e) (q (ReplayFast.packedGroup 6 0x143442d48cd83f607fc46686b11241233646e88b311022f34b7a839928d220ac376839907aa0f5caf587d10cce16621a4c6b1124d037e44088b30fea2332004c88101be1bdc1e8800916d60dcc1d7834907a2002437f8be9179a2d421a4c3d1001207e4162834911ed1bde0fd80df0a1a22041e880090b0a2e1437f86f6970b23e41e88b6906e60ebc5f48b5183f22e145a84bdf87725bf2417c3af16d1159e16e882e81bf2f7c37f85892962037c47c944d07a200245b583af002a009c0fc883f2816060cb4c832c81bf2f7c37f8589110230341e88009004e0074a5881ad0daa159c1d7944d107e0f4400483af03f607440e683230da609347bf8ef11ed60cd406f4567a2c2157c2b34c0d87a200241b98b6886930d245c24be983f607f41648859292220fa5c2d6c32b621a0c3c48b85065923deb6788f697bf0f44004888117be2f345a8d6fd16a22da25efcbdf11012f86268927897bf0f4400481f916d20ebc5ef8683065a05545e087430f120d24ad84bdf87a200245b483af06925b0a5b4c1ff03f22d8e1948c05064d2d461d788f691d31a64934488f875e2daa443c35b2c9d219e3578b6e8dbf0d541cd91570dbd1e5eabb8ffa8acb002438343498592000e42285bf03f6005400e81ff03f2008c2b281af16ae556c9d6862d107e219c18394b9082a221c4f696eb065a071c1a480df111a1b14b898003200a420482d879720e9037e00a802301be223c423930711d1221e0fd81f90d8e1b0c8119005209e420c82d833710e71784020939c90cf21142b28b572ab620fc439860110cd21ce3628f9290cf21142b28b572ab620fc9d681fb10ce071c1a7888d184a211a433c8450aca2d5c41f81f910e518063638f928acb2f842b28015004e07e40118b51030218047b48f931d82221c13880e71c7118062b28b512ab618044334b558d8e556a439cf551f1e3e447c38ead0bbe19cc27683171ad61c8a433c84510d6009c00a8181003a07e436381a31d5e497c7ab8fa3062e219a300c845004e00540c085cd0b8e07ec0fc83332ab61b1c3628c09069e249c42c866110e63ab47c6850f1efe3d547c78f91007a18043ff4b518aca17342df863f1f162dac1b9884503f607f4a48885896872fcc7194565802a007401185652ab627b43638943aa7e3fc2473c5cd2ab655147cf45658aca216c1ad8c0c8acb239ca9f82d91f150dae2b2836b2851250617b9428924f07ec0ff892187960d2a489ce051e9206c4775490b831a146a47cc3b7117116862c285a091c7160437648d784ba19449ec489b8a86165a41fc89b05ba0b6441f489b90960b6c475486b9286242c48d835b10d522661d2873a90b3216447182d911fd216616782d311d521160ff81f9108a0dcc42c832924ba556a446c88d11322d4478b4899867a2d5480e488da09a2d54790487d874a131c8c4485990fa21141e283c3078e22cc46e88b90b0222b446e88a90b9a171c2df863f0cc221643288d7090fb0c3c46b485985ee0e843c14845908a0dec1f04855a2fa2d82422c0ed22c24eb41d683a90b9a07ec00a81fd03f2008caad83e9108a1b1caa280df02463e2c7cf8f631eee3fb415e8e7306260a9c47c48458b9a55140fc8e331f3e0fa47b18bf30d8e239c1898fec906b07f40ff83ab01da0e42384c4cd24690e262c39412861f00241c18009061e2f7c3848015004600241c483ad01be009c1878181003a07e40d1925f10ce20bc5f48e211c2a0c44713438980121c141878015003a009c9f988350302068c92f8388906b002438289408e130024382870928be2502384c00907561c242e685bf03fa07e4ae3863d053d1c2600483838e0a5022004c30f00121c24425944710da24342df8015004e174434b81870706249a384c83500121c2241ac30f0b7e005401385d1030220d434b8859108a226c4894845908a05740ac8898908b3af434488cc906b00241878575293e511c422882f106a2d8c42a4873803a009c0d24279903220743b2871d04f20db41e9486187fe34ca384c57724d620e21c1c15d1aad0a26144870886a715dcb8040098b7e005400484172e0200242df8d8880132304187888d0dfe2184004810706a6161437f830f0b9a171c00a801d004e008c07080e3244a15dc1d983db030e49943f984d90d8214b48cb8c0916d21984b1a838318250d4e1a988b290c3219c436964b10f9002644686ff061e0054013858710e607642bb88150e8e4fd48ef837b0b9a16fc31e801d004e00240d196a119622184473835311d521ce44686ff020e0c3c00a801d004e060443985750a165c04363892090e7009c1878015030216fc2e88872924302cc97f48738d2e21644398920911b041c44689418b0e15dca0881d9061e005401385d12816061c40a84e507b60dec1d98b9d0ae522364468bb1004e0c3c00a81810b7e174434b8859124247044394921924e2504489488d861e1624a0588590b7e174434b8027002a06040fc91c110e636e44894873911a353242cc30f10b221ca463d609121921ee7b48fa710870c445a1430f918e0c3c0fc839b108622cc625878910f60d544908bcd229d312e3a191292bd657a2421c8c70736210ca34839b110215dc61c949f05922f341eb4c4586aa2ff261fc35528d530e62e685bf18630ecc614c63d2db5210e18788c705ba210caad8c2583f6) (ReplayFast.packedGroup 6 0x44dc101820904da16b47f78225248e0fea045c05901161c7c8f3921704863dea103cebf040e01d4036807900ee3c046dd8fc51ef600c44208fde840f3f7c1038f670e720aec7e2480584923e4239cc05527490aee1038f67049636ec11f8f7b1d7e06fc018805d08864a5a103cebf040e3dec1218f9105763f4c9d4849d1c6e3f141b8c271007a09146dd811500be3e9409293bc85773f7c75f82071ef60dc41218f9105761ce4040811b08aa06fc0e9895485773afc1b882431f2200f4218846d08be36ec7e2811b037e2b5464487211fe646b415d91191f4a253c1678c7886e300f42f3810706e210c4236845f1b763f146448ff325c63fba1b8c24306e21ce61228dba86e312e4040831f0281081e0358f91049a36ec39c8fc508be466c24e8fd31f4a0dc4103473980d63e441268dbb007a12a495b84431fbd12a60de8fa4894f050c39c437188aa3f7a103c06b1f2209346dd803300ba04940478721235a4e847fb871f23ce179c62e8c5f0a1e484c7e2845f0952129c27c840e824b070c7ef411780d63e4408b8e37017204946388fee822f03ac0358c5b040e36ec22b81170cc60dc2103c5ff0bb601ac7c8806d025221fc7e2843d040e3f7c0588fa5100a46c47808ebf028e1d52103c04901663e947ef85ff100a46c4103487f80921184181d31d1fdd081e75f81c71e0101ae0358fc5040e36ec1818fb708ce21fc7f34c098cd23f4a401cfe709360de63328ff286070c0c1bc8fd286070c0c73b806b1f8a199c2558ff286f30c0c73b806b093a3f12181c06b1f8a018c18181131fa6126c7f992830eae46b416d82328607081c6dd83791c6e010c03182a700d63f1403988031fa619a47f38c0d181208cc3a5872b067602d47f78ffb004e178c3638617060600aa606cfd30cce3fca401c2071b760de471b804300c601ac7e2849b02623fcc30292830eae46b4119826d01c602d4401437980c601ac7e293f10e9644dc245928306f1302613692d31fdd21fe0358fc50c171994334837986f23fca103c08105920804103437989363f4a10fc49b1fe501ae100806b0592081e10f824e80d701ac1038fb7086a3f7a103cc0b0c1506a62518ff280d7081c6dd81a91fa601ac2b88fb680d7081c6dd841906f201ac7d24207806621fc7e982071c6e0454901487f8066046c90142078066182c9d48fb70bc24d043a582070f3321fc7f7460b8592080410f8250835306a43348fe6835349fc73b81a91c6e010c9a081230e964eac7db846d063f4c2c7f741a98cd23f9c7fd86c726823fdc3a593a680d701ac75f87991fbd01ae305806b063e1d5c3ce92f90352484a1bccfc506f23c025fec49d05812e6675f831f0fcd2e1631595e6968f00d422792de95f3113c9eb48c78b1a231a493c6b72bdd12b62568e3e91fb14d457c4281809a0a02465c449182d20961ab8824918f0674b13479787921e5a2d0c5750b4122f62ba88649173004c5cc488f878647423f9c5750fe51ca621e87288417178410540f186fe03c242dc6ff168d215e1bd88bc908f037446546a585ce1a92135c1db04d508de1e482368ed3162c3b4483da37234c23cbc2e72d051d062f196448deb00e49f045678bc6478a078c38d01e10b1626c8b8c81bf0f1c38082c4804f1e5c06f802683cb07f40ff86d5078e0e4206fc2c90acd009e013879703fa07e416488572db60a6c88e83930766037c0f2892710950796164883c81bf22cc062888101be0ee40f281d5018a07ec0fc8b610e821d2440e931506160c4c3be82a51ea5037e0048881120a30a442d88fc804f1e5c164802701be1bd442b883d83f207f40968891053644740628b610e92207446346f583f600540fe81f90592215cb6d829b06e60ecc91382bc81bf037c3cb456787561bd206fcb5110ae20f2013c797108e037c01381fd03f20b24a2c881b0e362d840628297075e22cc640856681bf17342df82c918622202013c1fd03f20b2409688810592009c1cc81fd17fa2e1445c4027859207e40fe812d07a20054013955b275a223c43581811812037c3618c079816142a423c8470f2d21461e68390908f301c60686f78dee220441788b318520b74428885b108d30a61cc8c44981b0b2461c48578b9a215a096c3b302591e5e16488450f2d2e161e4968296d30e6c48dc2d3237524662e685bf12311bc633293c68573160439d422785723fd41b9822707ba1bd44224227857207ec7bc8373044e0f341e586f11fe6246c19b8fa092370ed448d88fd0de70b4c9e342278e0e0c3c113800916d1089e187857707b60c1c0fc8f6503f63de40ff8fa106521b1c3608fe51fb63fcc19b82270862113489d8fb285730dcc2e685c700462e1415c92150de61c1c460800918722fa62bb926b24a92da65b48890970b17342e383c724511e5e00188ea85730dcc2e685bf0572243437ac5cd0b7e30a215cc5cd0b8e0ae433083cb0dea1e5a5b5c49b1f8d1e5e0fd87971171243631f8ff0805300a4aaa8e750552398a436c891121a0054013963710d920d641a884486370d5417b831a96a30f141708834969b0e5433b492785ba0b5447f492187765bba484c425169923de1dd83b9121123be7178e29089a38c246ec58311dd2336265851e91470ab47e7488b91161944451485b910222cc00a802710b606bc1ad815903023aba42dc1fb119a))) (q (ReplayFast.packedGroup 6 0x1ac35d91b1173101ae780806900623f9c0178cbb1f6d016e02d8f9100623f9c604805b1f2200c4401405b835200de02d8f67048e3e440358fc5006e49fc73b403780623f9c02d8f67048e00dc7c8406b80b63d9c1238f910062182c7f3405b80623f9c03587e700b501ae0178fb7008200c47f391ad0f32088202dc02f26ca3eda018c05b1b7600c40448f7a80b73e940188f7b005e3edc01a805b00d61d74392837080d701ac7b380311ef600bc7db8035011e39dc0458f0119c22012045c0311ef601740178fb7006a023c040808b1f8a045424d8111011a1c7c3958fd31cee01ac7b3807d1fbe024475f834d0b5a1f2c7f78f91050e4b4a048c1f900623dec02881470056092405a8f91054e0cea047c08b1f8a01ac7b380311ef612ac7f995351009022e0188f7b00ba00bc7db80350dfa313494e8f0105460ccc04587a50e4e023c04681af020e56bc0358f671cee043c402408b8062022a035c0311ef601740178fb7006a016c5b98ebf01221c8438f91ad23ce08cc9d0826d00d63f4c08b849d242e3f1208bcff70bca09b489b8031022a45bc7f741159ef63fcc1fd939880d700bc7db80311ef601ac7c88035091638dc7f7804b25a60aac7f993971ced02460188f7b005e3edc02d803506e1016e017805b1f6d00c60178fb7048a36ec018805b889e3f7a018c0311d7e00bc7db823f1ece17841228dbb1f4a090c7c881fb01223f1402f86f51c6e016c39091ad0229016e0178fb7006a2d0402d831e822b00bc7db823f1ece1e641194091805e3edc1228dbb006a3e9411f8f6701221c848d693a11fee1b1c7fd409180623afc0178fb7048a36ec01a8fa504863e4411f8f6703f62d0402d8e771e02127400b8fd3091638da018c02f1f6e09146dd80351f4a090c7c8823f1ece06f44a587510e4a4fb473b80911f8a12747e98031089627aa048c439084100c67e98dbb0236090c7c8402f805e36ec0188fe7012209147bd409180623f9c0178dbb011309341258f9100d63d9a018c0311ece00bc6dd81ed08d63f4c0448fc501221f948f387291cee045c7bd8241056d02460188f670bb607b4218808924ae3f12018c031040e07b421880891f8a17f47ef80911e02213c9754091805e36ec048823d1ef502460178dbb03da00c40a381c701223fdc2eb806f086202243aa8fc48123140c8d34089805e21fc6dd402f81123f9c0488f67005e1ce47e2402f806202247f380911ece3e9408a8f01047e3dec0a38fdf038607e422182251cee01d400b8e37005e1dac8fc871f0a1e44dc94e8333035908960488f6701123f9c11f8f7b1fbe110c7d281c3100a2d1408793df0eb904560448fe71fbe02447b38fa5022a3f14426823f1ef504560448fe70576024601880891fce3f7c02993a51f8a1e7c7fb8fa50bbe00cc6638313278502260488f7b01123f147ef81151ece19e40e18fa4822b024408a8f7a812307b421880311f4a089430e8f911ece07e418183791c6e0a145fa8b391fee175cb538f01002e024409993bb18460392048c431010204440928090860717fc0f68431060600c21bcc02f08620dc66658fde844b089416486212ad50c7e78080171ced089608a82c90c42249208ac2251f2202247e285fd03f607b42188fa5063e38dc017811523f90c7e7e285fd03da10c418f8f011fbe19ec27393ba863f00c400b8e77021e3f7c7e285fd03da10c401881c301220c0e392879f0fd64cdc7fb422581123f147ef8fa5038619e411d8f66811307b422e8fd3011208947d242b78cd23e42112c1ed08ba3f4c7ef8031038619a47c8823b056e3d9c8c0803306664fbc103c79f1fed07b6310803122761b3a0d4c2411ef502263318ff280633e941038fc501123f9c7ef81a91b7611640188f911d7e08947b3861d236207b47bd85f906663fcc15b9180844b02247f382071f8a00c47c88fef050e55947e98663248e3fca103cebf1fbe06a46dd80891fce116402f8fa525ee10820d4cfdf03523d9c10380311f2202247f38ebf04823dec9b58fa4840f02247f384530ae23f4a0d4c031048e3e42045d2171ef500c60188e7701123f9c01bc6691fa619940d4403181123f9c01b80311b7611ac6044031806e10c40188f6701123f9c75f803d16821c847f791ad0bda0884136916f06f100de0188f6701123f9c01b8dbb00b23fbc9858e3727b619a433284451fa63fcc24d8fc4806f0124181403181123f9c75f85f5011600dc0188e371b7608f47bd92e90eba1e8c1038fc50e523f4c23592ba8117022c6dd823d011636ec0448fe71ef64ba43ae87a3040e3f143948fd308d646ba103c5f508c9022e0448fe71d7e12a48d7808b1f8a1174604408ba35e10c49f6871f23ce016497940899d7e081c73b80891f22022c1128fc485771ce47b3422588ce36ec01893a50e72013c7b38e3704e23e940928c790e9a4fb2045c0891f223afc0458fd3275211a471b82251ef646bc1b88f66844b11a403591af1ecd022e0448f91011609147bd806b04963d9a045cebf01123e441038e77022636ec018843f24063dec7d2842101161c842d691ad047e3e949c58f66811710fc2114089811209346dd40899fbe081c73b8ebf010200c40df824904863e940e98f67062202247e9811108aa022c7e2845f12aa0c7c09c40899ef639dc02c93a91c6e0224390871f235a) (q (ReplayFast.packedGroup 6 0x160c3bf881b0d7217f2395c2ef27711c9e39387298d72230a393c5850e4e1c14495472787da185c39387051fc23ee4a56808508223fa402484591b791c9e39386170d1a2252393c4b924691c863d9874918d11c7e1f683f128ce461237ec0570ae51bde20987f28deb12e48ef45cd8e3a472228cc5cd0a311aee208840f001e5bb200fc3ed07e60fc429b848d003e13c233cc3ed07e219e235cc61707da0fc446484bd0cf11a361f683f110a5187616e92a68c2f0fcc1f8861d0c2e134c34688df0b520e6c370881b0e36161c93586430ab215dc46788832b16075442e8b19015a160c469842524d21b1423c46b58b061bb4352d41d10451a3e1dd86f28d1b185c33dc4d32531185e26686168cf30e6c33c4659802e0f6a30bc83b0c2e196441d4679a8ce1b8232cc35325322294a84861c8c8b0be4652463f8ab25ab2248d18510321ebc248461d899a48d4461461787da0fc426288528c17109496295388c031abc93445ff87da0fcc1f885550f5212422fed459112517e605681ca8bcb15d4b8045d987e60fc458c45d78752483a2e9c02522fa2d22001c05d0af2076421280028ba301742c5857903b213642949269000710b402b92390906121400145cd87e20fcc39b44ad8792538a19ac543291e532c40d854d0f62226a0fbcf9b06723bea03cc0792335064eb75956e81df3934256400b866a06ec03382a703ee1d5c3ac875b235a1cb439e91c50466064c9ae800b05ae03ba2e5c04b2c2e060a2e3c2df171516fe313820d223a159c5be82630d1e02422d6c3972b7d15c61e482e529c515962c08aa28a632f142a18ce48a3f0e5c4904503805606040c380d52cf512a61d981f0894f0df48b143f98dfe0fe2235c46b094e272c0af8a0a894f05640ae8a4888d728e44fb815b15e9119e318890088bf04c4021806d244e079441b41f7854e018c0fb4037862e35ac1044003800600da00bc003002d0276001809c8847000c30b442180061962206c0030b95035e00180d687f7000c54c43df800619121ecc00312910de6001891e86e3000c346434d8006247211bc003046d0d2600189108677000c47d431f80061da2187c00311c90c0e00188468577000c46242b7800622c2155c0030d71089e0018820843f000c40541ff80061ad20fec0030f9907ee00187c883f3000c3e241ed80061a920f2c0030fd9024600185d28057000c015408f80ce4a7a013c1b503823c5a011c4ed007a129a00ec74d0e4500561ca892080130f044134003801207f404881f9011e04b42e685bf0c7e00247c5809103ca07b400481fd03f2023c09685cd0b7e07ec00182530c7e21641e68027057a2fcc0918e328007000c04881ed011e07fc00481fd03f204b40f28015003a008c36388e7069227b443541ff801207f40fc808f025a250a047c0091872079400485cd0b7e18fc41f8f8a800702440f2800903f607e45ab8251187220fc0478003184a212a0f6c09103ca00240ff81f9123215941d88b55065107960048c391089024600481ed108a02441d5826d018a03b40f28027185e20d45a88227178e222a0f6c881043e07b41cc82ab2c4a0f5a155c009004e09b4001421f9122087c00485cd0b7e07e41558891001209b4013882f10d90aae475863f17e62f1a10fc21f11810a16265822597ca166210fc00903f607e41288b5703fe000c37b8f551efe18047c78c7d062622ca0f6c1ed043e23e400488451181087e004884506922f3446041ed843e07b4460421f80120ed48b241ed876a00241368027185e0024440826d0b8e16fc2e881ff03f2009cab98f55185a1e244d683d9108622ca092c4c10a3d024600481fd03f24b2442240099232024417880910012087c09281ed1181087ea5d870683db0a1460c400981220bb404882ab043e0024383812503d9087e04882c9044a0b9c10f42ab81220b242c88707024a0aac14288a922b22202155c2ab1121049607f8124855723ac18688fe850f3f3462b8fb0850b0ee4456422591d60334448421f91fe23ac12e8207874a496a0f6c5cd0b8e16fc2e8893111e624145d6889e83530e94a169184824b07ec0fe83cd2af104562c080b482230f0446640b589960d7a049d435291d024604888392b5a2202048c0911182024c1d981d905920e6c05a811111ee356a088c39b0daa45841da8d5a816b0b7c049c943016a076404882f310720b2408880930daa0f348b08393022a23ac49884cb225e1924955892d022f15fc1af4115869223e460c4111816a008c18783b117d102d641c88811a7222a2048c09107560f7c4a14091812217342df863d18a631448b040918b7e17341ee82eb1219023e60d94bc811b0844ac7408b837606dc6d940378d1a00da044ce79181e38e2035d253081a2cd202ec4d90b1610ac587405b8456598201bc5790f9244c201ac5d72d4d00c639c803500623f4201ac24b1b6208fc7b9805d1f323f2457c87391f5500c67d58fc9049608fc6d88f731f32113c01a8ccb0e3e44dc90e86c3005f00dc0178fb700623f9c2268fde806f00dc7e9802f1f6e00c47f3848b1c6e3fbc33493471f2100de7d2802f1f6e00dc6dd80311fce016c3f585311f8a1c9424e8e7700b204944fc405b805e3edc0188fe70bb2495c3118fc500623f9c2fc821e806f00c47f3805b1f8a17f401b8f7b005e3edc11e8f671f4a) (ReplayFast.packedGroup 6 0x1cc43114767872e132c06587cb17de153c24787b30e3a1d9c3d447cb872e1f443ed917b0e3a1ea668d836d05611e060a784e486030fac164897906021ea496b87808f5b0f24a54478185b61e023d4c7a9068a0fac4bc82d514dd1ea61f5897905ba2a4a3c0c2dd15711bee2dd931687d71eb418083eb287e287a1f5c3eb06021bec3b58979105e202ca6e8aef074215dca1d84c50dc2353c32488190eca5c0458d8781157216e406582771a6611341ff909d16420c440b98ee88f03079416f805a8df71bec3c087cb12f11bee18087810dfe162437d89788f0320843d483010f0225e42bb87e709511ea637c8301954a0c041cd89790f525bd400f86768f530c044bc87a923f646ac3e247a986021ea44bc478185e6567a34fc3b32ce519be53e8689153d17ee34f864f0bf619ba1f3c2eb10bd0c061808a93154a0f9c4bc47138e261e0241ad3d10db50a0e13e828307210c065498979106a0c0455248359af256b450f483182de037434547ed8e0a506a3e6c6d723ad0fae3f683eb0f9a1dac417c97905ba4f1c00fc3bb154d003600f800c8f03007c3c045b5803e16d23eec01f0fb91c4e00f87128d3f007c34f47cd8fda25e43e683ea904f0ee453747cd8b0e0e6c16e882728d21f32413c6ff0df70b741cd943b278e19241da86fa8fdb1fb43d68a1e8dc745ac37144bf810e12fa410c979101756b452147ed8fda2a4a402c1b91e051fb61f594d30fda25e2401c2eb0c811fb638193f70fcf031455387f114dd1f969e0870d25191f368e495b115cd1f2e16e944f278e0ee457347c9816a46142a788190f5e52ba3dac4852b051eb6ad689788de3160414243eb954a0fac3d687b51526277c32f92e1230646ac54486c506b20edc7d086f11f391f161db8a888f6b0fac4bc96f515262a9c1cd83bb0ced1eb64bc8a930f5357f45374405873619da1f5caa512f210141f3c7a90f5a287c1f582e107cd0fae52f82db07d51eb669c962f14bd1ea6b7a8aa70f5a1ea2202c979060229bc16a8405143e0fac17583e687d71c041f544059a7258ac52f430194de04445534281a2be0a5c202830105010fae26587a914be15f41d294c307d51eb617080250fa244a437083a126fa29f23d4c0b514bd1be62bb949e861f163c37c86a7061d0aae1d7820d05f22d8a10dc3ab269a0aac10d92b28f4b5a4440d4125878204923ccc3bb2df91dfe89688e10cd51dd616983b91ce11c0e1e387032949146e1d5851a8edb0e9c39d476b8dfe460a3b4c2cb23151d6630f94c08eab35bc5f7475185c24df23a6c70527e51a361cd82d3225d0d0e06b83428a330e649d844f18a32024200fc4f1003e130434647398bce1082394c6670dd91c7e5a78b85061d17fe35986a9012117f634a8c7c8bb30b9ca91451989be23d21b7c3b301b607ca00fc01f06de236218dc76d06350dbe1b7888289ef09ec6844491885a5ab21b7c36f0e52237c6bc88c287e3523c8f984f686df14641b7858111a612441f881ef07261cea248c53d0a6a21d4611886907e70e8415c43f191a614d446743ed87360eec2c0867686df0dbc1f6919329e2031424843ed86de14641f688ce87df1a2436f43ed8a820fc41f7817126fe52f406281cd03a6066c021802b01aa0fb441d88ab098657621f7c8c90b020fbc408948f11690fc62a085810e6e176426085fc87df0fcc1f783f10bfd17661f683ef0bb230ec61a871f08c223222ecc58107e60fc42aa8811291e1764487473782e24dfca5e80d7033602540e5471f87da0fcc45a948f0d12205c3dc84f702aa074a2fec3ad0bfa449ca5f8caf115d17f61f683f10e6d0dbe28c85fd0a8e150c1b788ce8c171bac37686990c92182a2ffc555084a30ea1b7c5790b021c7c1b783bb118617fc8bc471f984613642c088b51192162c21285d10d6e22ec1ab852b85ee14aa2fec4c10bfa1c7c43145fd8a3213042fe88310b020fb41f88c272d1e156443a854110de1cdc1f983f1224e15541b788e90dd51cde3d4848c8bfb041c2c0801f07da0fcc1f783f1098600943e78555186a30ec620845d09a914662fe851909e11cb606b94c08cf30e8439d45198b0214622fec5fd11be19e446980df118519e600f83ed07de1ca44a28679097212f449c8601084a15a426f9537214e436c2f684208e53130433c4727a30a0b2cb2b46b9876607aa30bc1950332035a248c3ed07e2124445545ff818a17fa2fec4f10afe14661f983f1188e4d6a278c01f11b10e260fd92c686831c1c564401f8e521c9c35c83890682007c4a3967511390d061c4872906821c9c00f8947078e536ca6889150756503c478401f8c2e23241a083890bfa1ca446f801f0d12536c45a43898e520d041f683f30e5a160c39b81d507121ed439c85370a3213cc278869b02aa057c34188bb1a7e22d239cc61711911cde39687290682185c1f683f30e6e1eb43dc88830aee4ccc46481550a6e13ca39bc5fd07da0fc4246472d8e4e234a35cc7050e5117f630b84bd11910e261f983f10b0615521a0c3890d720d044998bff125114661f983ef0a31146e381935e86831ca439b85fd0e5a1c1430b83f307de2324467888318460eb44de88b527e6217445d853f031e0efc1a087750a351cde38285fd0e4e22742bb943c8e5b1c9c2c188d28bfb17f41c4c389119d17f60ef81d50e4e1ae41f983f1125e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162c29091810ae64b747b984a5114639b2044d5ad146101a62c8857b00ae162c03492c5095e563471680c9143501a6621858b0a4246042b992dd1ee6129473691c71f9e0ab45b38acb15be28bc5688355179500fe0038591030a11ac3f480070b2201a40f9842508d606142c5850f0d6e592435e802f066610c49a18fe11f8e181c8f5879d0f4245fc3e3803f0b6501a6003859103e6109423587071f8e06147608fe10862143c0448f03028606d4034841f0f421cf40c84089800e16442bd81f3084a11ac3838fc718c2318c2c596490862143c04481a309c214a42b984830bfe18942ea841d1fd102265e7807500de022201fc5af0ce600fc7fc96671f711fa641686bd8e0e3b02329c2dd074e2482235c00708d607cc21284310d7a00bc2c595070ca60ccc37281850a1e592435086250842200440387c722fe46b43d187e910ba3ae48f68eb290bb1754218802f0d9e17cc2f8885d1fae3d7c8ee8f9a90bb554c01f8fae88d707cc2128431000e06142c8858b04da1abca778d0524d24b14b24814f2b5e24249c981a30972194c210806f0c4a1754440846b277620b47548eb31772363a235c6af1a0a49a40a784250b16592496294ef030a16449c981a30c92194c2108bcf00de18942358881277617c444a88af1b4e217473748af912a369c0df89d9113f1a344e9489594ca1a3453b482d905a259c4ab8159134107ce00381f288d711ac72c485d821238ba235cd8f021238520f9c591030a130426a8eb508d63f242a0854713b9043604284351f55001e1d9810d000e13642bc8be302e6226c0f980d510a320ec5c647398bce4702385c6d504be21421f7c4252a724efc39c847880ff0fbc4b9400780fe04343578ca1000e1964a6486010c46225232cc8910d71043603f8659021a1c2a405c075232d0436003807f0b1a1abc086880b084a1804b2492c50ab212a4427801710ba12da405c0070fad1ae62c886b8821b04342ac92690faf16444dd86b989aa13047e4400780fe0ecc003857917c62f5432c8173107603540f9465997aa1abc2c684d90a5201f42bc82cd17c60ecc086816b0a0504361d983da800f01fc357810d1942001c297889d085a227a003c07f0d5e0434650819b0c46001c44a9268800f01fc357810d1942066c311819d035e53bc2c886b9038e1354260870d1b623eacb528e2d1f92113c00387d7227e2d1c32c46b980fe1abc0868ca10336188c35c47d78982202c54846599ace2a3a086c07f0d5e16342c8870b0cb2043426a84c1115e01f445880dd278202cc75a8fc91b621f5c7d548b180fe1c2c32c810d0d7122be1d9852903d6138498d80750c4504362c68591028e20cc457807d0c4613548cb810d0956541a457c6af0b1a14a444a801709aa4c6a32cc6af076649a42ac84a9109e19642c684252c921abc96285912726217632984210c4a4dea385c07f0d5e1634297889d0a5a10b4270889e8a5709549dd847688530f2c35e83b303b205ec9a6939f04c206840cf802a87db0b54336407f87da25f4385842907da217403f8be3113615e426c852b115b25d42a3894c8a572ebc5ac87d10d3244a48f786830a0a4cbc367407f8a560fbc35b819d1696143444e807f1942227a385c42907da0b3438589b9138226fc1cd854109762f72385c70b115316046e4489192ea15044bb470b88520b3441e83ed136a26cc1ff85910e0e3ee2295c9bb0e1510a61d9842903de0fb44be842907da14ac452889107df25dc4b883ef12dd14ae214885d115214aa352c6a5198122962128b4a90bb0fb44b9452ba992597c42e442987da25f445282cd17c615e41f683b3245a0f6c28184290ba2160416684d90d6e162c4b9897112de0eec1aa852a914b0fb4b5f88a49157256c2a189c091530eec2c086990d4a1baa452c591122d227e31184a89137226c64e485d876605c49bf885c913b15649c0489ba8c64e5244ac5590951224e26c96ac912326e41f9899c91170eec2de483d996e20f2443d3f90c790c76026831c910b54344658d7d214921fe3308b6510fd18a68e7804508ed1896312862901210cd621586b30a5d05760ae83349107137c296487584be0b7c43a4881a58a11dcb0a487f84c60a7a340c4df0d0121d61d9945490df1584b56486d833a4e0a435c2df041a026ca7a4869884a30f2431c3951109000e26c80032d5920ee0cd883a90bb07cc311c0d50c45213e1d9855909c212a41ed80dd030d2136039961e908b18e42cc43ed908a213416e83ed13c6213c5518c23150221661ca8886909f132c0ec884e87db0fb4426484f8a86166c3e887db22521c74a478ce923922a0454682b714e52136a87884d184619e453b484d908a27642c88a910a86245a425c25f05be0a5a423c39b124121162c887cb108a2a5c5408395152e0b7438391fb1a9e0edc3109607151921161f687cb076607bc53b8a91291e1f04012484383365172420c42d0a5d202e2c88a8f09aa202a41fc4bb1cc120ee0cb802a9073065c0b181cc8f9705ec3e5482f884a11da410c02b013a5382405c5412ad91f9e260948c8f9705c49bf94bd0f530354015819b03991d6614b829b0bc64ffa398d16710e11c561ab89408e230ecca0145b58e2a16d2387c71110e107ee0b5875903f51936114962084e745ec1ca83b904ba09cc387462381ba00aa07ac0f50c9a) (ReplayFast.packedGroup 6 0x194c1f084b906fe0ed427b9605017a00849c981810346192492f87a0908f18b4175882d84ae08e612c858b084a11dc9dd84d928a608e4934456d8ada15aa414c04b2ca92086a4995ae89df35347ee84ef1f5920260e18db08fb31f6483446b9800e0d1435c47d9a1de199487947cb83b646a235cc00705d6000c1d586b90c561f6412587cb2cde201ea00829a8f971ae43ec824b0c56001c2c884d500060bac06f83ab0f9602949158b650c7a1fa63198d088f9713543e547d98b22001c26a82eb00061fa43ec4801841a1fae95991548fb3164400384d50fb11fa6ac6921a8d73001c260859109aa000c17580df07561ae4ac687e9240e455414b829d047a2d947c28f731f9e0aa420e47e985d6486a35cc00705d6164426084d507561f641f08f850d723f2ca498e6d06fe1fa43da82988fd346bc11e8fab177a3dca3ecc2eb1cc91f5e8c092330a5d1f2e73291cd179e54ba3dad5b90f471d049a947a18ea6278a3cec4970ae51d7e769904903663c7235ed58703d5194e212858b0ca517be2f985fe89ef17bc27b829c8ca7242432984b126361acc301c6370cc1000e301800700060fa203fcf871eea3ef493f8e6e8007164400380030c061af41d583e106fa0dfca49875101be1f2c1068c7d00fe1b0432c46bd875650e232cd23b00ea2102329c559084a2e34934930d0d6e56ba312c559113a50cc294461dacda5aac0c345ef853a17bc14b40038006181e30183e9000d180e17580068bab13644274003800e0d14001415d82ba16044f1456b8ad6588c1c8415d8cf22752001c00702ba0eac916857922f2188c00185d100f601bc36282eb04ad15ee01586230185107653983f314c90ab613087b482bb001c1d5960f0b160ab400380df083a07641d5815d106220e42bd84251042592406a82610f6a0c140f8868b0ab215745c692690722071c3628b6d07ba095a2bdc6b90a8229aa0aec2ad000e037c0ae841c80ff162c03f829923021d0427bc4670c790576532815d13a510762b2867915990f9e2ff867d27f10ab6265800701be0ab41f393bb083909f602683ab04fa4f2220ec0070b220bac43484d505aa3e121f3c007107220c41d582eb07ce0dfc14b80d50c4620eca2e42ad8b8a1072086d1810d8a184cb31852e80ff094412786c50c5a189c26a952d00fe02cc21692be80ff0374939887f09ed01a617b81592c85019e22c844d1bc1019652396c516c101861d3882300c220a201fcb0507fe2c0a003c03f12e600fc00395ad143100fe032803f00ce21a4693879f223100fe2c8810d007e019403f8069176a1962034c06900c9060e183826d041a3d7c105820504063eb42ea802d2381019601f81830c06136434a850f00ce10c421282ad1f8e01943d187eb0af5180e03f81832d7e3f820c1c1830d5e4d0a0c1c18309b201fc93488ad0d71060e03f87d70b221c1c01f957f03060be49f1834c830749a42708d050b1600fcabf800724e6060c303457b8c5a3fe47f087d91fd111ae26c852900fa4a0203fc591000e00fc03f94ef0e0e318415b86030e7a187203fc57b007e001c03f846b0996194c34a85910e0e58f4301407f8b22001c2bd84d9007e16345ea86af0a5201f430086951a5613545da807e8c07132c16e88470c0515ee31285910af60e6401f86bd29de1c1c63082b7229e1cf61dd83b715191af659687888c4b15ec1cc803f05ba509c2d783d714da0eec1db84cb14e6299c322853113a5181e1d7820d28e60c9c210969a8af715ec003950914461f6c38e94ef2392284a2bdc0070af6130c012859b143a288c2a186af00d22712301c39b05ba47ec89783b70772192452092ab145516ce1db91fa8af7001c265857b0b3516be16889368af728742a08a1a8a9718acb1d44a58b025a72235ca232c2629ca20fca8506aa29e220ecaa3150205744f1440b80924c72156c4251f8e10c41999269171a0d1c94a8f7c807f00fc26c84e7000e143c1568067086210949348b8d0d6e3f847e380650f42468c2a581af24e6102c3238ec080cb107c90b91eb00ca3df43018e7926c23fd2205c7a12346152c0e08fa680cf164403342ad807e13642c882ad0c021c1a156c591007e102c26c8007055a067426084d50e0e162c35794ef005e14a48c08f73083a25cc4b7896d072a246a20ecf99066e2a0c5339613142d102e5ea8706855b164435c84d90b161c1c19894ef0a5222b403e859109aa130403f95070c92225415696d505ba493444f42ad94261a3450c407fa4e656bc0d180b300425aba033c4c12b2100fe01f8067055a10945a5807e855b164403384c109aa22447e441f3938217144ca4191932617144df40a7814e064421b8d2083233efc2288dae814f3ea47d784451b5902760ed8bb281130124948406780ce00fc0038089171a13840e881cd014e0622044c0670b16022401f80070b22318463181910a464c240cb84250b16592424184850bfe189404e883b081611da0c8c03f00d2019a086c6af0e0d02262c88707007e019c3578069816221a431681d30f3e1b3a033c59109aa13047ea8591007e001c383859109aa13042c5850f0dca1abca77802f194201a477c852f00ce3dcc8c083cb03a2073405284fe80cf019c304833d0d4220243af92f880d316442bd84d509823f2402b819d00d21504044819116e204347dd41919886)) (q (ReplayFast.packedGroup 6 0x4f626094ec81cf04f409f804301cd23a617b85512b4d239e1d682ef01b65a3ca4988e7286e217a2b7c5810add181e26086510c0d239e5518a810e2a2a323d2cc69019a56d23d1c4cf2c191ace26587a52309151e1d5840385de524a018c4c10f461f242a380310006100c06f86b28f47151c018800314a5151e01884030b8a151ca6c80df0006298a305d5ad1421151e2e2800301be262cb6b835e891b032cb5a43fba30a298a018c4030a8e00c41fd80df099e3f244e9841d0a860b3453643fb8062274c50983a7044a1e8c2c08a728063100c246854701be133c0188fc901fa0fec2e289e30a862a8a246c40301be151c30585990b36153c2c08a2311a6278c29888191036109426785650f5e1c6c24684d917820ff493481c12e2611c2305c7cf0fa2449c89488d30b020f0430548df899e3f32305c4cf0c15151e46f85470806237c06f859b14e616043e89129083a0d7ca2c8a5314261b6c17780db0d062002472c2f12925151e4e9854714d5237e20180df11be1714470c9e30a8e2a7246fc40301be166c3e887ab0f6e44a446f85c511c2308c4f18a9d154646141ff95bb0926298c34180c505de2002470d12901be234a46fc40301be237a461c8c313c5237e2cd87d12252171446cd609150123361d388cc91a7516451148cf812e04fa466c3a1142923267c28fcf05523dca462c2f12241230e5118d69150123065318c69144522ee2c085c514a61d5450948ab97ae25a4066898a8af7187c2bd48838d52220a1a1c0130685117e22f9274913f3c34783436b86b60daa258c2dd096108e6945823886430ecc44f4069873e01a218ec321063919361e4864c90df0ebca4545d78786175a433c0030601171e12f85c6908f0f246a248218b165a8213cc39704f11cfe29e930086070a4c18147138b0e2e5a214c3b9077629ca201c4c10852100c3898a730b022112389ca6908072da420143e78d6e0f9a201c5c508522a5a200c40308021c4a214c4290e7e274c1cd87a38dc2206c3d8859b0a8e150c535886714d91cfe5b4842994d210a4393c0032d2910a64ec86af085214c4a2c8a91103613643d892692da6166a214c42914311b9e26794e48d6725fc48189988d270d7c8c2854f280919d62c895d08c970bb4400463787365a122fdc397175115361cd87268853162c28786af0ba22a442a186370a9e15342a885fb0766309c06d81eb02aa532c53b84290c4917ee37288bf14b216e412e9185074a0b3c3038fef10222064324864b0f5e1c648e3848d076a10043be86750bf518de35794ed0126296453b83b3184e036c214862503d5187640395471001181e1d282cf225d180e0fc91548adf0e9cb42403180621acc484456b8fa2544c3ea44b185aa0b6c555448781962aaa211d57f0d260242162c4872de108e6924842283232fd423b400784a2095c02380b28007001c1a28002819f162c03bd18100ee5ab2060c20d1a265114128807113da035440040bf8092470203fc6510e7d01de8c096b880db1b64adb40038c0e001c17583ab2926000a018c42526b2180a001c00705d60eac03f800300ee54f43d19198800701fcb36800705d6000c1d5803100da481c91d80bf019e45540268191086202c421295af058a18749dd80c10972128c297856b0d820f1c0f98b7b10dd0306212858b0181064600382eb00fe01b41d580bf0496162c2c884d5018213042c884d509562202018c00705d6093c12b95ff0061030617583ab2a7a211c0604031842201fcb5580070006164426a84c10826037c0c88031051101fe00382eb0b2208e403f9181174e08f4122914b00e256e431b80a9256a162c258954d27264c0c2b78c128c6f2e9c8c085912ca101fe11c88bb016210c400382eb075610941f0837f078e18dc25c807f00065b5c212858b000e0eac27b85990f9e449c41082c50dce22aa410d54b104248b4b5f4637800618da45dc00705d6000c2c884d50c6f130431b48b5a35e2fac14c46379cda3e147b982a712d908e600382eb0c6e22d40868238916b001c17595ff0c6d180e212858b29ca20b498d86028c6f162c00382eb0756164426a84c107c2310c1e388b52d824c3498d8637096122d626a824f04ae00c424146618c3e0a5a318c6310c1a1982197c5eb065d02fe05f923b052d22ce189970a90df3e1c7ba8fbd26c63f6a373c52f10de1a6432486e6916306dc79e48af8bc657c2456d3bb2d25228e7429047021e375a44fd22d0c4522067c28fcb0cca3f3a2b5c56b11012256106853322a922062c5852d092219f4ab3484f89b2217442780b290ff0984061485d80920114283484f80de01cca2946378c6e5472416c4252619120e2c584b1095e4b14241882c908f1d04971482d8c2a487a284c6c10a1120869398bcf2c2e068a3ebd2492a991ae62ff83710d9917be36885ef0da5194e02496f28007001c1a2800283571a0c36d415d8356363c6d581c11b65027ead68a2280071ae4003800305d618b4058882c8007001c17586b900060eac3299493000e211c054809f07560bac41082eb0c5a1f5c128820d01be162c2128b8d28a65b9492f815c908f0eac17588210c5a095c03b94930fad194e35c80070006211c05483ab05d6524c31686532b7248ac3d0c5b726a5194e00380030d7210942c58591108e02a404f83ab05d6524c06f820d019e) (q (ReplayFast.packedGroup 6 0x15fc29e8d9484fb293c26082f90a6217f459841f383e6130429e88c283e72bfc5ba8a4e81830ac455640658b023724012c00506da03041808b29004a14f44dc84c30b2a1f4c15a87d122521d0c3e787bd0b221c1c03294ed2c122af457986db0d0634ac585818f041a0cb40aa817f038a2c948a880870d322c7c31686ca804b0094002836d01820c0429e8b2903e6130c47841f3827a260a012c00506da03040f98973098600942b881d9056e1714534402586da03044b980250fa244a4b048a7683e70db4060897301821bc450c40c186da00140f983010a7a03042dc8fd88183001413e83010a7a15fc2cb87d10faa44a438c897d071e1d442618a7305d60b5436d86710d061884060438f8a7a15fc2cb87d122522362170c57f0cf109f6002827d09860b84455838f149e045c514438f860221545c942e184fa130c433857f0a7a16543e887432b02288a0d5c2f9035631f213ec00512d20e3c4bc41f386da101c13e81f30986001418085810a7a165c3e79127176e0eb40ec84f70786171426382e105f21e5411b94750dba0ca418e826513da08d41a5821503fd0b86261835f0cf2295213ec0050602160429e85970f9e449c5db827d0ea20b8433c8a7485c30b84320427d83e6130c00283010b0214f42cb87cf224e2edc13e85c514cd09f6002830103e6160429e85970fa244a41d681d90786044420e82f90db64fe49f1868303fe22e425a888f00f606920f9c4c10b020014180853d0b2e1f4489496cd000a0c042c0853d0b2e1f3c8938bb712e2001418083ad03b2524c9f983450d52308c17c86bd03e609f40aa957d0e7d1aa62c086a90cf22632354c5810a7a1c3c2cb440786da101a31cc0050601101e2c08005060214f42cb87d10e86101c07296b7091a38ba203c4c10b8a0d1450995ad12d90db61b68407152e0014b7a84c1154e14f42c987d12252239c1fd44ebadea1304275853d0b261f4489483fa89d71304b7a835f158d101e002840709d615c62c084c1152614f42c98a832aba1f3a275c40706da00142c084c1152614f42c987cf224e21c453480ff050223c2203c36d0b02101c2608bef0b8a1f3c89384eb176e127c53344eb89821714002849f14dd101e1d684070b0213042e28403098f0d7c52944bf85e21902201c3ad08050e3e5f28b9286db00141b68aa70a7a5bd42cb87d12252234a1b6c0052dea0e3c29e836d094b165c47a87d086db13042e2836c880f0ba4a49438fadea1db450f436d8a7a164c3e791270fa244a41c7945906d90e3e2c987d122520e3c17493b9119a1b821c7c41d0e5622ea04cc0fd01310db65db8a1686cf5b3c5634363856e0e3c99a42cd898e166a090c4cb06cd03d616b876680630b640184083872e0e544c0400581060012018c39722b20db43d24005800a00c44f188a913b100c606f800513c616040188003129a27442618367138a0eb4002800313a2253416d84c30b020d9c4e280cb29da46141d295d90fee353c408912f06da113489386490dd6276c34c842524d215842ac92508063001401882e9078a03d44e885b90242217c4e24121a30a206c38d84c113c61604a7683a5019a57640f083fd02aa13ac4ee82670a16017602e837081eb0d140184099813204fa002c005010753bc018400589820014001808314c61f244be4083800a000c01885810b321f443ea87ab0e661c6431c808301ea032c16d8121097e124c338851f01022a3c1fe8621105d03d62c085990fb61c7452c8407094a0b7434c9117108e295a041c031000a000c31c85810b321f5438c87330fa21eac8bd82a3059a032c16d8277024212fc247811d0cda19c42ed8083090203d2166c031000a000c2c085990fa244a431c859105ca16e439d86790c161b6c1b18a550d061d4c5c882cd1172192434c8a5d0ae2016c0d18d0509aa296cb658ba08c7316042cc85438fa244a4b664407911629620bec3c9241d024e4ae80cd12d50016002803102fa024c31c94ef11ee130435486990b3612942a188e1151a2a8c3738425099e0d641a49713080e11c231cc639012523ee1ff8a78912f097c09644f786be295a049c897006223ec0be88971506001401887cf224e53bc0188a972a1e0efc37586ed0d32192437385d114022a442c580ff098223c404983b304be036c171810114ee13dc0f5842d06f105f6002803102fa1adca7788f78ba22fbc2b28543118313042cd417d8fa244a4a0a817c9117222c52a417d8fa244a400281d9112e00c48c286e114b20e8415b8a7682d705f40b5872f81ee03ec0154281879207641d9825f01b60b8c14082c28d430b9c11480af2bfd001644b8031000a1a8431c94ef17de1cbc2c08a228e5f2fbc2a7858114c6230406684c1280d1a86b58917d11f5001644b803111ee53bc47d800511fe234c5838a8c800b03fc08382a30a1e164419986b7005e1c1c73c80050e5e1f1c35088ff8b022fba47dcbef11f353bca8748f7806253bc47b88f90fb61c745f28ce9142d23e647b803105c6225c3ed871d0fa244a42c8870711a655cc631888b266a285247bc7d1112e23d6ab98a1891e7097c3cb48f1a9da296244bc031093e225a373c0ff0dcd23ae1d69707245a035a44bc03101be225c511858109821cec1af88cd0ea2284244bc0df2d9e225c53185810ed9225e06f87510eda160446c88971501) (ReplayFast.packedGroup 6 0x1c6c07f80ab01f61a142aa8a8b1442031406c80d3176e078455281551076072a1f1c5b907c60b64530460386321b94383864f05da29c437282d30c062d9483e464f8c9e0c6202dc05b0aaa32840fc468587661a7c06d81eb0aaa058c397466d85da04dc130866b81fa00aa327c6e52ba114c6298816510dd193626788b68c730eec3c746178c2e0742301c65105a641fa18cc319152917f6315821104b11706a788173095b185c0e64319838a0c6425645b385da02ac31c43198b661704171839b0dc2207438e881b0e36205c3b780fb162e0c6452896dd10c603141b28b0086330b8c1cd968f1746225c5998b0104021a241aa831881f70b8c11495f501f6171a2e0c39b0dc2207438e887715d116cea4480ab05da16cc53883b905a60e6c2c7946b0b82192c54583550c7229fa2e0c39b0dc2206438c82d30c921a3433584b9097a188409f8603153516ce538839b0dc2206438c82d30b1e0e6c53883b901560bb4a3585b30c962a2c3a083550c7a29fc2e0863328f646648c085fc8c970f2cb1845b381560bb42d946398b7e344a301c4ab08f117f607e84b68b671924aea866b05264bba256ca610b660b6425645fb812a00aa256c5b905ce3e2a032c6b12cfa02ac1739679045257d4127864d095a03dc032802a8b8b0314a5e45b394e22f7c53040fb81f603dc5f3802a8b2b2ed42b8c0ad227914c6171825f0a61026626780988aab02ac17381368a8712f4a42453382ca05d4015453190d6180a130c26128f9147655d80cd148913de26684f68a3715dca6a44f7884a48bc93244b5896a4612275d5612309131e217922e896b355440c44b3a98a2042258c3a7094b160cb42441d883a5282240c44d20e111fe099907c883b1e2c2fd4407834e3c8a200c0fd119d0f8e173907c871f53bc97083310d6216e4ae282e71e3d0de6358834c86db01e42594369879208a40ff962086cf1a243dd4365841a45544008c050a6509961bb826524a905a61d88d1702d2035c0f8432f87720d5417b88a70bf50c9e2688c98856f125429242b59f0e3e242268f80842f42cc872844f1bed07164f081c5042e09f62dc87051fe1085e1c187ed042e4fdc38180c5129a274c3f889e2842f0e0c3f6851b042e09f432887051fe22d947fa427d929e56b44e3421792b656b44e741f3900e0e1419741c583e6276410b81c5103a1c7443b89f1235621dc4f889ff076e218c8fd96fd278e27ec4ac89e7059208341d7825f112e0a5c5e489cc842f07cc42d81f313b2085c1cd86e11036207438d871d10ee274c4eb83b72bc20ac492789d1075e0834a2f884b1922271210dc1d907661c2a10bc85b129a16cc4eb41f393c6276413e89d903e60eecb7e89e128be27420f9c1f3042e28244e794592d9e56b440e89e912b61c7443b88f313e5085e0f9821b042e09f61dd91fb1299086e4ec83bb2dfa4f1c16989d311e6274210bc9532b5a27220f9c9d913c627141dd96cf278e2f1c3fe89d105920b4c062924f22ea274a0e2d415140d00de2ef80368183063c541405f869e0d2c17f81a4803f017ca138005003e017c0e282b719d221dc06091ab1511030641380c0838b017c00f8005056e0c04a44942710ee29ba0d5c4b11321060e16c8a52828b1304a0f875480bf051402f81ab020e18e429e84c30afe23c20a2c05f020e06ac31c853d098615fc2ca87d122521d0c3e787bd003e5824ac08a771432308c54884d7030629a48d5814525c1060e02f81ab020e18e429e857f0e760da426185950fa21d0cac08a192252582453b8c231522135c9ad847f0db61a1434388bf0faa1c6416a866d0c9e1f743a58182835706ac083801f000a0c0429e85b90e02441a0a2c6990a3a2a0a02fc14500be0014549857f0a7a165c3e89129038905fe0c78970828b086c0bf805f028a09f20e2d18514b105fe02f8145000a2a4a0a2c005028a25e42bf853d0a86165a0a2cd8b003d019610b833a80bf001403281f304360c9c1b38301134e15fc29e85970f9e1f443e987db0f6e44a415a86e10db60d941b4868326461ef40c7853d0afe21240aa817f038a26d426b88fd171e1a142798555028a017c34e847f090210021b3c00501b647845028a930afe165c3e891290db61a0c325432783e6086c0028a930afe14f4252421bab4a007a0f9c005035609f454941abac56007a032c06503e606ac1178972835707cc0328005043614f42bf85970fa244a40d5421b94861304a2c83a70a62206c39d8b210e36153c5e0885302aa0ff49b941f380ca007c0f9832704361a0c29e857f0b2e56143e8421b87961b541d782f903b20e4413093f92a52086c4f684b500f64742193c06503e61cac1d7853d0afe165c3e882f917a225720f9c065000a1cac4bc4065803e00140f9806504fb09f453b406580ca2a4a13ec57f0a7a165c3e891292c1107cea7f801e80cb25e4012c3ab05de1c041f1401f804a007c0028107056e0c0200fc065004a001400f8aa70afe14f42cb87db0e3a33a4546401f83e60194012800509d60ecc00f857f0a7a165c3e887b704fa08bc61189c105f208341938d1f18f909f61c7801f92f25bd400f827d15fe08be06d82ed041a4554299826106f2025c117947a84fb21e42de41f380ca009400281f304fa0adc012427d86ce293a0f9c1f3056e293c58a83590ee507ce0f9827d056f)))) (q (q (ReplayFast.packedGroup 6 0x34e442881150edd214e35b886c90a3287429a85410602211c50d48498b020eec3274847aafe1abc42392aa8f1756b43c58a10908f4e1c19d481381ca138a393c4c30d251a9603a95c086c7204c183856f108e0b8c1b18813060e15bc42394891092007c39389e313b21a944eb484990260c1c3a8856e908f0c1c2b788130ea2219c2bf801f098216643e89129282a2762417ca2312fa544453148138e4e15fc00f889913a1200639e82b08e4f001439347f185f205f43f7c04d06511fb6116862704ad1f7621f90d88a2f380c6d085171bd91f4e3ca82368f9341c4881866521f91f0686085171e6505b60b6802a8f770ea4a5947b78b7616dc35f456f898e15bc00f95a5024a278a3b3d18514b91d4e8c28a568adf131c00f856e8c8b18b412c456f96d22762204c07f152d095605596e8840f131c204820706021c9c12a8a5f05de2e8c8908a1f078e15bc55342558f6e0c3450f4207881200141d484c7040e095406f864505de44841be964d024a288c5518bd10fa22f1c16680c50dba2a72322c1250ecd095600186452b5a0952322c95d29b22842303ca110c0e288a12ac30d12d5081e2048005098e1d4ca5e8737018a0954322820712d51916a6c811114c50956a5e91430ab61cdc99d859127264d441c585b90aae05c40ec83a9078e19143f7921908420854ae4825501621304aed47b78b8a081a3d2d12b230917ee05085fa8f1f005c0e8478b8d6625723b9c0c5040d1dbe4be8a231a72298a103c25d059e081a3b3ca632d9e288a3aac0c509691d4e5d188668e9729742a08a5a881310242638b6915251c9e00f89de8c0302840154409898e2da420440f981f22ed2257ce610a9e1072239d1851421102620484c687df1804267856907dd10262048a19074e0014260873b28b2153c40d88530f620ff42cd8d4b17862a42204c7270e6e001207cc4d90b16109426780ad08e61024428848501f212ba39cc2d3059e2962365c4cb12ed131e05b8a6481e715fc09e40b78ea602dc2638a730b021b2c0798ba30eda284a079c5810752219c3a585990f9e1f448938bb714ce03cc6498a128d97294c53983a50571131ead280b78e721d4c05b8a69085229cc26385810eaa2e8c5098bed00c214d42a08cc114de29ac34c937f0d951d562c0839b0cee25b239cc7530e7202da263c4c714d91ce6534839b0e72370453747398d5e1ce2365d4c90d951ce6001873714264dfc39c819b0d951ce639b8a1326fe14bc21686cb83f21b2a0bcc17922322ed2256c171095a52f205bc753016e29a452984292df902de5348a530e7229b4a5c80b70402284c0c195948e73294c8c296fd10360edc3d88a672e12191453743ef815a0fba141c73908f103ce8a1855d02e207641d483c305f2190414180f28ea7007c4e9474b899625b233fc67f06091d0605a8a248e7f132c29a94ec8e5f46143e097088dcb16e483e46a58d361a92166c54105991b2e17683648c9f0e6433b42fd8d2a5934a2486d30d9a0bf4aee44c7841a52e2259c57f0a6a3652218ced506220c5480194f720f50f4e12b824f0c5659921a6c0f1057d0c2e59c86ce86130f2c3588275832a5802137c3a10d1250c426b8537293103ee12e80fb061209bc34e40fba96a0c2c93b827480bf0bc402f82c901f62bc4a278b0081f70b9c02f870701f60b24176872b1aee0f4c1ad8abb15ba2cac1a6839d230a09741e084b287a70e84370881d0e3a0f4c54a434d8e7e2aea09ac067026904e6009800f0359033e07e84c680bf017c380968100bf03ec395805f0c56090c1a6843080bf0bb439582e701f6017c0978133059210c432780cf02721d02327d5010861019e3278067042d193e223845308aa379202fc05f0e5618ac121864f069b0f2c35896210699193e07d843188623e7a2f9cfd91b6e06fc75d405f85da017a241ceb71d4206e46c7438f9bee48142208dea826b5be46fa405f81f6017c0d782c9071d017e07d872b00be04d4241858f1f3e10c43aa864a8907133c3a0405f81f61cac164805f0d96033c04b824101463e7c21883cb0d624a1c1a582ff28fa00aa218c6e50c9e2bc2067c43101f6120c06785f30b1e2aec578872f0c960e74a6145f386b62acc5ef8ace819f03ec0d780ce8907428484c84571bb5033e3a586af0d9e17cc12a9181019e120c29784e101fa068a2f9c58d29ee17cc9398bd511061a5a365c741015e1b2a3a0cabf15c22f7c58e46cb81f604e43b345f780fa069209cc6b10d9e11ec3cf815c80bf03ec0d7872b0272025c12085f707961ac48e1805e8bef06bc3a086af0da104e63b7872b2a0210c407d81af0e9617dc35786cb02720954a7b8b3924e61d4c5e94139a6c204e23b7d5010ecf2a6c0578a9b0ece2fd48bb476784aa460423c475589363f8c6db84451f811d4e25e8a9a8e9757140d38f411e96115c6d14741ab8a069c7a7473f95ba09740d4472f897a2c72395c2ed0b711c3eae58b1c8dcf03648f44181801e0602372c35906b62bb236ec0ad2ab103de07b951682a70bfc0b381528d7b2fd412c400984ba0b3c00480eb1a021d8c25c94e88d530e8ca66469d859e4f3a343c3690121193e1ab8b088c07189c04843d387a6204c1dd8ae88aab0d6431c441d897a2dfa1f1c39708390c6605681d081f72a5418c86e50e0e071430183e307365054408881b224e) (ReplayFast.packedGroup 6 0x2400a80f31af20eb4a5f8ced02de0e8c05685b90d12130426790f521ee1b1cb79847a87df0bc41e943a380fe131c1678a81074a1f9a079c015001235e407983ad297e0e8c2b2839d87de0e742b28aa308e75a1453643ef80fe2bf426384c11a010e8e2a08319953a0494535413d85d204f2004c3ef002a362c00480f3230a20448938319153e2a8c29d9457176e045c53686a1150d0c66a078a1f0a6a2872004c0f3002a01fc50a8a7b0746150429a8a7914fa02b4676831901be065c54081890b02012c00484c705d21b72079c01508e6060c079807f097e502417880ab07a651dc31c810d06160962239c0f307df005403f835f28120bc405583d3180251dc0cb81890096014409b825901fe04321afd2ad033a1adc2868b4b078654ec05680a104ea53cc27f413d8c92096c07f941881e703cc00a8d792dea04f20c1c3ad297d03ce03f80f3027a15fc50f940f153d03ce0798a7c8013194400441179246286a032c147035900560328a5900ca00542608693019625ca064c57f1525005600a80650b72045c0c184c11f9a461440d87b1099e032208bc065022e2a4a18dc2c9177606aa032c065063625ac6e485810afe298c18094ef2bfa294a18dc0650636297c1af85b90982237a1afc07f14aa005452d830d0e9612ec52e8cd10b350c6e03f8a55072a37020a2c58d084a59241f74065863601940a288890ed2218c1af819d0d6e539c921896c86bf490c4b8414580fe051218dcc0100fe019400a831b032e06740cd80d7230a2f7c40e871d10c607b4533431b97be131ca7780ff150216043b3835e861b05cc26c8691258d065625d84ae830705cc64e92c7009e034444d883b0bf1047618d811c828b490c4b74065802a019403f8117060229f42e091850f8a2a2440e83550e3a16b2032c67500fe045c1808a7d0cde2f7c36f8a6f00ca2a2208bc4c1022d04761db95bc81932a441668a8e816b02c435e847a8063159405a4015802a00c4064814501fe0c32064ca190063060c239801501d601fc0188a5512d603245a484c30e8a1ccc16e811c8307005407f81830c0e00c6018847282a706540a945af950221c42634473942216bc4ae85d908e6196c40e85cd142517662d78a11144616041f545af9422005407f872e8a3f192432540f58156176200ac01514b25b3c07a414594b205144b987b30e92544207aca19002b147c00a80f507321234b6e87430f1216bc3e8807f0e6e218c01887730e42294c52b857f2be60c02390c84914c6132c1cc864f0eea0edc52991ab14ad147e07a80152d9e25aa07ac51f01ea284228fc01512b90cbe0cd8490802b005450c8a590e42051200ac51f002a060c19780310c0f50ac529432f80fe1cdc1ca8a111426130430387750aa215fc1978a1f118e285a397ca130e5e1da200ac07f0e6e005401886790b0215fc4288a62802b01fc39b8a1105b2130400a865b14451cbe3978788861b286452c830d14d1147e28f8a9100fe286439c87450f5e051652c80cd02891ce663487528e530b4cb1c451f80fe1ca439b87390a3d1dce47f8a628a3f284450e85350a820b642608a1f1436147c2678a230d5e242239bca5500622852394c7290e6e1ce63fa803114b91cde39b88c083071ce40c14767897254123a9d5e515611ca603f87290062295239bc7d10e5f44a4239472980fe2852393c18903b64bf2365c43120951a460b9857924c6141c34892ba8cab1e24431463981560bc48d983d2880b0e54202459786021656668970889672edc88d8862880b0d5431c43fba2d22602109c53504250f0607f813685eb52f41c596e702e2173c32a81ad039906a63f78d2282f30e94897407f860e05e410380b7080a01fc17a8535078205e403f80b7080a09741b194b904021ce40d443c197be2a4217ac30702f20fec202407f880a0c1c0bc8207016e0d8c03f95a50b2a03cc29a8aa30ece0b3c32883c1074a1dfa03fd5a507520c1c0bc80b7080a081c2bf836300fe26f4b2683eb05ea0e943b781d50f0501fe1838179040e01fc29a80b712ee0444551407f880a05e405b836300fe05c43b9868a80ff0c1c0bc82070afe165c3e88743016e01fc4174405860e05e4103857f080a56946e48a58880b298c202830702f2081c05b83630b2a297429a807e880b0c1c0bc82070afe02dc4b584b314b20ee420244b392d612ccad28a62896705e408880b687f703cc10343eb816a2572112c95d091a1c9a0bcc36302f20892158c267012108961b1822505621cdc1f583fb297a0314260869287f729742598a5e87d708941b182b10e6e528c52c8a910e5e2a4a158c3eb06c608942e781710e520fec180857f05625c24365859885631f443ed91290e3a0ac41db875287f70d8c11281710b9e0fac3948655098220043c4878d22521ec42cc858107f51ca64b58a5709960edc16e944f1f06298c32a8a5e87d7574c52c8973016a0b6c2bf88f907d5173e0b883b103b20be41e487d328e908963c585cf14ba25aca518a591422211c531858107760894a2780610e51211e423857f10a353bc52f48478eda28422e7c78b108e5b3c4ae83a510a2173c5114851a946196e50c96fd076e46ac50b4655aafe1abc955865b0caa0cec21195c90d9d211e3c583632d9e28744ae85350a82528c50f8a1b1432214c423873d2df91e2e30581070f16)) (q (ReplayFast.packedGroup 6 0x284c4de8a68816f016c00296f5024a132c2c88bef0f9e1f443ea87db224e44a438c871d044a01fc1b183af016e0b540888aa30a6a56b41f688771446192420486db02e220c48a194bd0d06155c2ad80c501aa0cac59b856b131e109c26a422580b619e42d7413d80b610a45a6412580b625f4092896c80b704f41b1805b0daa01fc1e6938d23064b8432f86c126f20c6209ec13b027a0a0411288671b8a04f2112c01f001227949218950827b0a0415c8a7680b7016c140822480b704ec00f813d0afe0ae4140830b12e6132c2cc87d12252016c53b8285106a286209ec281057204f4433800913e90d8650b83b70ced0c6615d919485c3132c422428182760014170830084eb0b7416c8986833309d431181992a1500160028003001105ae1b7816b05010c2e004807f13a90b3643380088573007cb1580df001201fc4ea800905c2277a139c4d706cd065634894f082a34f7428240fd800a007c07e413b802a0d8c002801f027503f607e8a0e8277277c17089d481fb001400f812513dd016e0a889d4802b016c00482ef01e60eaca5394bf002a0c6407e830b027503ce32680f30db904ee004805b05de0eaca5394bf01fa130400a819502762a8a0cac3a72ae61f44730847281fb02ac02d800905de034c00a81d307b2055407e8137018a0e9cad481e081f318ec10f40c98fea2b9202dc00905da032407f864d01f2002406494892a1e0054547805b152204ee5f2883e80b703e40048a8f01921304a44950f152e0054a2c88111036449c3d885930a762a4c4938a83077e016a07cc0c901f2005405680ff099e04ec06296dd028b1d2440e941481f303e400480c9291205142a785810aca2a7416687d10f56107207cc0090192522400a81450b025bd449380f9057105163b68014819300541398a690982516440888191036449c3d787b110e22a5c1b08a91032a2a3c0a28a93019224d21b0c273001229a400a94591022449c4388a9710361ec426083a70e76166c06481450b1e034c547853b15262f54357883b262603640508137093a0502139c01504e60d843fa822486c32da4536430b8afe16042b2813d0fea2a02139c0152ae613043c487d10b3215fc2c0830b04e6218c112427389ce21dc1398a66861721dc53942b9950255cc32a8a8c84c30084130427394de231c53642618a6621ba103cbb510790056103800907560bbc00a80ab01b607ac4188213826e058c04cc0d30cd5005613083070012081c17794a7002a288c4668730802b002410382ef07560f841da94a7098209841098547145628dcb0485811022206c89387b1176e1bac2c980d314661a642c58ca101320054235860107b1098650a8009040e0bbc1d583e106fa0fa40558c7d0d8e344a109c009040e0eaca5f42078012081c109422596d2131a109ca19044a084c5b48a12842700241ca8212844b28541128dc502790896004839b04271cec2c09489144504b6176812c840f1a7c06d83b303d6058c055866d0011026636e809903f107ee05592ac80b703fc00482e30dd6238c34c864900b505de2dd836882cf131c5674151860e15ba09ec307040d04860a8867e81a7034c130401f835e007a08ac2cb04e502d63148186807b155c312403797c607ea018c03d006d00565188541145d00260048015006201fc05a8015001226f452a8a1114c60e7c15c40ef81de3d7205ad6cf016a005400489bd044902d605a8d8b002902d600a807f022a0bc431680b4822b02ac00a82f1281200244de807f07de3004a3b811500f605541ba837303fa048412c86c50c56189c9118091027a46648c2835f10365bd438d887d2292286a09ec65701ed0486a3b8c0101560fbc5fa823f022e4b6c05396cf1435045e11f830a822b52fca0482f1015623941e98c0128ee01ec0bb8167035a466408685b71a6900c61e387010e3d0026004803114b902d626780b48063002400a803100fe29546bc8a630b02523c4089127195e127c5294031801201fc52a8015142200c44b584cb2bca1d0c3e897090b32297c2c080df14c500c6004801500fe2954508815f073e0754a4782131022297c893835f01be295c53182f7077e1604657877d11c604f452940098012045400a81171af200c2004c115001225da08bc115001200544bb8a1d024215fc2b280df153d04560048115022e0d8400a83a31af2132c16d87a50c420fac1fd8425169602c488c886903a214ac0b791bd28b50fee18096f50e7d0fae24f8014874735e4b6b897d291e20448938caf093e25b21b0c0151af201fc4b78a810222127c26341178012005403f8361022e0e8c06f83010afe1cfa1d1c7f507f60faa1b0c95d0fea25ba08bca15024216042bf8a8101be29f208ac00906c2150408b80151af2224408a8a9c822f0d8403f8541022e29e21b0c00906c200546bc807f07461acc6bc96d70e2d0e8e35996d710fa267a1b0c01500120d841d180df0e2e0fee2c0876e87470d84004859686c300241d1801507a201fc0d78f9b06c21de48d684af1ebe0fec7ec80a529f651c47ee970d1f5912be25780a52cee3f62257c1d303a201440cb818887f7074c0e88db3032e00cc0c4820900a617847d643a380fe0c042bf97090fa244a41d1951507f50e8e3a08960873b1e3c0e940f3815a1e3c6764009802a00246bc80f30aca0eb4a5f839c81e7) (q (ReplayFast.packedGroup 6 0x2f435b86af079e001418080bd0d6e1abc1d981d90012079400d83e72492066c2c5842d092215a4b1f84b68013000c1a08008817b000c0028301017a162c32c84a90ab214a444e819d095612741d981eb038e49a43a3869f03de00241a0921b238e0b241da80f90c4247ec001965d15e103e6004921b05921044367967f01f2000c58e806707e902f600283010d3e0ecc156883b0a5e09ec44e83db085a02f207cd6990d9d002600189a3132e00244db40bd82de058c2bd401f872a0472002c005003e02f41d894d6817b000c05e801f29ba03e400282f5068103e600180bd003e00142e794dd131226bc07c84eb138503e600f800505ea02f6001801f000a53740b881d9278a02f4a5e914302f6155c2ad855d0682097c1e681e3271a203c159828d01f102f6001801f29ba25ea00fc005024a534c00f80bd022249840818111024a1be400f8577035e477c25c8a8114aa0b7406584eb022a49644398d328207007c08881250df215dc00289a51302160c16c941509d6204440c899b0f7a1ebc38c835323be04f44cf84b9018a040caec848f0ce205cc2a98437089a242c0e64111824a1d1c0629193003e05dc53d84c50736044469941778e8e03148c989a1282a20643d783530a86267a05eca77003f049400294d3024a05dc37c850f003e065411287e5017a08d40f38155033209920f3c1e7251909961328355080a527413a4265935609bc4d442358b7258244089127176e00fc5818b050a6e42fa112c17329e2079e1c581e6817b04940ca801f02ee1be411a82650aee0014287809b014a08942c391df0972079c0b182bb0179079e94681cd2dce06b205ec0570a1e07640b1802b09c602f42b996a30ac219240f34265872a15dc00282650a1e074c0e88163035a006403a807b24aa0dcc15e82c723be0b2432484b9225d08d658f8b2513722af426483a107fe032c6994225936227044c58355076e1a2460a401f824a079404d801e83331cf48fd401f824a07940e8807b00ea464c0ca85770e8e0314002825f0df20b7c15e86a5076a192400f86f50d6a0e540cc81e7872a0b748974199937e21844e0401f824a1be400f85832d161bb20cac3530249007e8c9801e82fb0b7caff4103824a0d4c02b810282ef049400283c90aee143c1a9858723be015c25c813d020605cc8c981ef032a07340e9826506ea0e4c2b49275140612dc5c58649059244ba081c005024a04f42bb91df0b0e143c08185b904ce05da09ed28d27ea138c0b78163027905de0928577000a09941e4850f03b25b9c0bb81d302de079c5ce87cd288105de0218b9d02ee54aa081c587079215dc0ec83b304be07943e68391003608d408184e50f3a129a09ec02b06ea525a092c005093e049209dc0031591049609280b700c2000cafc41258006001403091ab0681045616b80cb04f2461205bc0031529001605b94dd000a299405b943f022a160c05b94dd000a18dc53b4115816e1be400294dd150104461a988fa81fb000c15740b7800a000c02d82af00c101fe1a08061800625ea02dc00314fd002600183b9074226bc1698c3e800b00241e88307000a05cc02d928d23260314b4b82f300c2294c0e994150b72010c218827880c305cc94680c50df2464c1d08061239230ac75687870f12449c08a945714c501864be896b0b061d8a02dc00302e60f441d0890714e225ec168919329e2298417980c504ba4cf41f1831517b203ea002c00907a2018437c800512da29cc53682dd080a299c89a81e505e60d4c53585b900b50016004800500c21be48e487870f12449c894948f28ae2a8a002c00900c21be4002406180060f441d08307120e2a84538897b0d120b441a08d032cb22a2c0308a6105e603ec66b94fb199d018635883cb033212a4a1d85570a3d016e29b9070802b1a2424483f080130024a1f805b002a00241d084c52c1220643d7835315b201840d582f31556121c2dc8d4f09025762030c747232603142a18ada80b70024a1f800907421be42528a96803f2c942bb83b307b605541378353163d0056004897312da26f4381800592ee00144be400980062a5453889bd1af22a845548005ab3a523a001c111003e01fc1b180050ea200242c8801500060ebc02d8707027602dc17e884900c102de00f807f06c600143a88015024a044405b897301fa2a0a09dc01f00fe0d8c00287510012005409280b70afe28644ae839b06c10496002801f00fe097c3a883af00b616443838c6118c605f2088c111003e01fc1b180050ea2164400a80b70afe016c3838c6118c645344be8a970e7a193a088c00900b6288a00fc13b003e04943788110803f04f4140800900b6269451e89fd1a722ad4433853d003d04f605b857f0eda0496140800914290446140896e81fb0efc34d84cb1721007e4338be51705002600f800906c627541f9805b13c6002607e8009016e15fc1704009800a002405b857f04be0ecc0ec805b099604442cc87cf0fa219e4893912914ee1b6cac986830fe104461a2800881fb04ec4a68005001202dc2bf83451b9225ca05bc009002a219a002c13b00090186433857f12ba25dcb84859500c21f444b78bb7075e324c4b8400580b6001405b82cd01f9001602d80052dea007c092811114e6278c5f787db0e3a56b443b8a23137a2a5a088c111003e131c4e985d3027a) (ReplayFast.packedGroup 6 0xf4e44e91de878f05545fb43bf875a1d320f7c2d3068207bc5af816685df0bbc12982d306310bbe16782d903cd0b861708dc71b950b86450844f08864142165cdcd0596417422c905e8597110c222906e851f13443214145828a562a141c70528950486090857284fb143412092ac84c30b9410a8314844b001428d8300842b0bac13e41099b6e38cc0848e7284270bec38a8166840f0b842a282ca83d755a43c2960883c716e48344127842a13c206cc0b7062a000c37940a18426028417681eb02220bb40f580ab0142084c1d782250a62083468994790ace300c0f18759040e16cc06c863d04c2049c233858f0e0e16c2130c13f0802098404c42258156034c2b884cf19da14cc0ba84270506553a0f1c225051e1ca40f140a181560744069883b01420bbc02f817503a50bbe069819b1076028406c819d026e03fc0e9805105361e848cc8be68427084c17783ab07c20dfc0698c0128ee20a441d421385de0eac1f083c703d652fc0648315056a12c40f241eb8d3e02ac06d83b3042607aa1dac7d90cce19a488643a3892a15ca1ccc3752a610e5e236804908290e563e1830880030cdc33987ff0d46000496c43939fae144c7df40038006241a1c8c00327950df6001870e80bf000c02f41c5800607121b7c0030a390da600195c486cf000cb464363800656621b0c00324f50d06001923c8657000c589431b8006278218cc003155d0c560018a708617000c4f843098006152217ec003165d0bee0018ad685eb000c51f42e380062bb2170c00316190b5e0018b0885a3000c55042cd80062832165c00316210b1e0018b228587000c57142b980062b1215ac00315490ace0018b26855f000c54d42ad80062a2a148c003140d0a3e0018b1c851b000c5594289800627ea142c00315f50a060018af084f3000c4ff427580062732137c003156d09960018a6084a7000c55d423580062912112c0031495085e0018a3a8423000c52641ef800628d20f3c00315b907960018aa883c7000c570405d80ba44c20bdc17b103e0b7c0f1860d115e4d5c0f241e382f6207c16f817703c60a44108837504520f241a5861503cb099c34341e385be358a0bdc17b03330f241d9825f03b21f3416f881f0452152c1a441959b7a20147f0417b845205ec14782df0b8e093c05cc0b9024658120bdc2df103e171c114825f01fe02e45e79619244e5814206820f25c6178c129417784be1e448af406b8aee450c03f40198032121403541738b7242d20b8c6d70db2024209ec37326d904d6039842e824b0bac8c396110b560d141bf8125041a5bac88e86c70f6904960019187076a0d141e3961105d604740928135000619245d3813d00060b547bf8f6b1552000c5108a8b14fe0cdcaf587f8824b000c08e9611230e0f1c1a282eb0bfa05c409282572bfe18c40e981d126de005c732849b25760a2454d4171800604d609a813dab5a28d209ac00305aa3e343288aa8824b18648cc807b28b904760838119806a0014388817106020beca5e869f0f5104562bb8d168223000c54a80158006005453f8111002a0324001927b2bee1ff2089c2d329f904460888309002a163c8d5864b0226575489a81f88227000c5108003120e5bf43948aae8223000c00a8a7f002a04440018aa5155212cc545411180062884001968d10565bf408080ff0792000c5528aa914c2160c3768649058504060018aa51552515c53840c98006288200ad47f002a0324080916902222a02080c015019204048b4811114f904062c183bb22d2204489394570dda19245f080ff02222992064ca23143e0e5c08a40158232005452f858709a2190c3378a7d153e4c5440d871b281a03140558100802b00545318119002a0474540858709a2190c39480c8802b04642c183bb07320054b42945914a6044c4084015823a0e642c18125288e160c1cc81d52d0a5164536881b02be135c38d81e1002a2c62092d68514ca047617184d124d603fc98692790c9a04fc04a93208233287c5118a15072a04562c183bb282a5a144088a130227449c376864909a2521a088c81b0e3620643b282d9072e0334b4381e1062209e2080c2ed028100ee5c3803b005d020e08086f900fe00d42dc811112de020c4be83bb05b251ac1aa897082230014180857723be4ab40ce850d16961274120831b1f150406001897b00ff01b401a8003152a16e42bb91df0972296416d83a501960d4c6a78fd91a661134547406d80da1be401a92432a12298a036c003000a0c0401a810102061abca77807f120e1744036410380060d02036c3d70f1244a40368003020501b61eb8789225201b4afe816680db000ca478bdf15c50176036805c82072acca478ac280cf04d40338103042e112c85e410388ae5b7a03fc07f0006289a080c0032ca503e645181130236363203fc003136e26241658996806b0014180800910720d1406f8831137a200c2d582eb10861c1405e862327761a2c8bc936f0ab2155c5b2967f00ee21a426a8061006a071c90d403589aa074412580f900fe220408c961d11de38c471180351c3103e607c91ff00fd03e687c90f10cca41aa05ec3b30c3e188c14b4009800a0c04004884303c901fe7bf8f6b1de23e2415a80351f1d0026001800506020024357807e8013001418080090d3e0404650883b108200aa004c0050602))))) (q (q (q (ReplayFast.packedGroup 6 0x79c27883c907621e5411b81a88a030bb41d286e110321d94a5085010a230bc41b7450180be0bb41c880b6896b0bc405b805f05da140413282ad230a0d641738819038a0c543b286a9096a1714064450185920d84a7e44fb85e2094a278c2352b120a42277c2f105ce017c17682c905a2308c18a84ef04a6000c9e344ef874a1b8440c876529420ed41b744eb9b7a3ee42258fd4874f0e9c1d28a1089cb2274a0844d396f613ba02ac0e500a912967ee84a51dfd13062608fbf1fae10d47d744c989921124265c44d1f9113267d684531f55131e20b8fca89873f847dc844d1fd113062608441089a3ea2260cfbd086e3eb225ed701099a20b225dc57516ed12de80a9011086a403210bc55b042d12ce82b905f086a41ba258d05508824142254c7c1214d0e4e1c98efc83f30bb40fc448181b2040a22dc03b0601085622d8214889f113c10a445188a20852226c44d042911ee26482148897112c10a44498892085222ac4550429119629f8214888b111410a444388860852220c441042910fe21f8214887b10f410a443b8876085221cc439042910de21b8214886b10d410a44338866085220dc41b0429116622c821488af115c10a445388a60852041c3d1010501b6083806c82d715e40b5445d80c61202035c10700d501fe083807e8687003c1a143978bce0e5a07dc3a501f5111e18386ca886315dc94680451029060600d818085c30fdc32342cb842a0b8404282ca882f111c10a440dab5a03221f3c50b1816074a171c05b06362d7c064428985c60a221dacbdf06290d1e10685b881b353bc06c4341a7660f9a06fc4a90819036606f8b8901b108ee7b18f7700023fb2118c545042904ee09d8060815b134c05681d119da19ec1c7847b2776014c3cf91c10d9e149c3db83470e6904765d285130a223c8201dc03b177d046e78d8ba50a2a418a045c5850681021e043821480ab16e40498e32809b013404591af08ba17d4232823b00aa04fc03040558bea01548d78587082e11742d140f9876a046c83b404da776013402a8c1101f213ec2fa8465029d03e62fa84650a02053a045d1af08ba17d4232823b2436022c02a80f9020e071491b811d244d046e3ec866320f103e611d85f508ca46bc22e8e64811746bc22e85f508ca08ec118808b023606f407c8f7e8237022c8d7845d0bea119411d840d0862046c82481b91e2d06f600b815c811708c48d7845d0bea119411d84b1095239940458017038606f477144b1a35e11742fa84650476399411d808b0236070c7c3408b811608c68d7845d0bea119411d921a811717d4232815d011608c2218c5f508ca36aa118c0171b2d053e0e984308297052c0a781cb839608c20fcc1f90cc112a625481c311610e761ce814080cf019c23d8214895f12f410a44a99bea06ec6cf44a78ad2138443f802a893f01cc24a842d085d11e63838b9f0a1e0fcc03d924b08f23ab47bf81c11f0d11e6120815c88eb069c1b48f1e883f028403044058276502403043ff846e0cb2144c27906aa0a221c7c479071e08521f3c47507ce0852053c0a704290f561ff821484bb09940508488843309941d2849f062a0b3c12e84bf1b160ab410c81e484bb09741678061019604ec1ea87e10e020ab43b088d703c90e461c8831504c20f1442f439184ca0e4415682cf074a0864ad281e487ab0eb41ea825d08090f5616d87f6872312fc24442af8b0e190a10ac2af042a1c141ea421587222a3c10a83e887ab2a3c1c8cb6914d60e443b582ae87232a7420f8a1b07220eec15783d107361b849e3881d22e2451c38e800902f60f540e283591509107e1c883bb2dfa107c5429509130a4f1c0bd9170883f0eec8fd83bb2dfa0e444c293c7178e1ff40628355133e0b241b2439187760e443798a6a87231e6452d83910776097c1768bc70ffa03143cb8365083d0e4615794bb14350b361ab8ef284eb09241f24093891a024a118c1b10389085e2b185a482bf085c13a828902be0b3210bc3910462085a252c5131f850026a2f94dd0011123e20987770821122607e8060824b0284092806088132edc4bc434d87360e94129433b879a0cec1a64405878609841f041278846049c1944401ab5a08d21c7c38f080a10042048dec890f06140ae42e9878a0ba41f083770f2d120e1d694b288db11b437b44818c0a4bea239c75f004f009c75181bb1d9911b63f980532a3d10c60ae81c4885b15d491c442985aa0b7456d43ed899a015a000c60900010d063cd85a486170c2c79c9093036e37b2185c30b1e4e06e46ea430b8376070c6ce42e386b20d6c17142f5898a19441f642c38fea09d438a82f484270c2c10982c2850b0d045af423182b60a120e7c70d082201240e7421991ae08c20f9c3af05da1b9c10c81f3052d10761cd86e117ee107440e81550e3a21dc28c8b9b05f510761cd86e117ee20740ac871d10ee059a20ac2ed22c910367948dd703724252204c405087a37fa202c38f0802114c21d8dee8803115c22a87dc861f1bfc18743fb82b62fda1f9cccd0e0d0e3e1c7920508b2110c86943f18ab24dda1f7c6730b690f9e1f38885119637ca067c7df019e4c420dac1c31df506c624181b5036206fc77d41b59b6606d46cb43eb8d8a49a21f3c88507ce112c2198dee87cf379421f90a887c70d8405b428b8516221a1ebc55b2659) (ReplayFast.packedGroup 6 0x12bc0f1405f85ce04a402f8077104e0bb4b7e8a5e825301dc02f82f11525045622b8515010a43f202fc05f24d60bb42dc805f09a204542ac848900be134425e9269084a04a4193411585da573a03bc11502b601dc02f812f142a23b4a2380ce825f52ec02f411582b60bc4176805f022a296450c857725960e940998bab152e160cb428272822b056c02f81c905f2216c1cd81151446160c17396851425045603b805f184604541d892cb019e0554099812f0a72135ca0a88170f7213d4279868307fa0ca41248066839301dc02f82c9039215dc965813317561cf49e341c98736143c0d781a7142e0d640c785551e5e1bfc511415b80ee07245fb815502b6033c34a8077065a091c0ae427385ce29a20e4c1c9019e01dc29c82ed0a0e562c3a4881d04e645a452a450780ee0bc44768a76815b029c98e84b280ef071403b805f0a0e511c056805e8a0f02ac02f851703921344283451780be02ac9569135288e466c055814f0e56145a259c4b30a6a11042228e008a6b37c422c90da8967381c87e844321bd072602f857524d6017a03bc077038a02ac29a84b2827304e40b781c88a6b07440a7807d00c914ae6de8fb908723f1a28fce0d21c210e486644b380ee0714055805f03a2053c0a381ad00ea12cc8a0407780ee071228ec51d1c02379c2268e068a3b147485f845921891476228844f21f9145e386851080ef12cc03b45118a2237c470084351bcd144628890bf088642aa288c44f0872436a03bc2ed00be16e4055814f0b0a143c17392670b520fc403b80ad0e1a141c12486c50d8e3fbc2888df921ce113c85a45118a2214546e18dbf0002382a28ac44b08aa42fa288cddb08964232283c14f0e1a019a26ac25b218913167ae946f00823782259c4d100bd12262578fcc88f336cc2208dae887b10f47dc44498aae1564987443d9fc2113c6de4401a78205840a041bd824606f213bc4c30b3e132413b43fb8d6e474216dc4b305b63ebc2198fbe85b7112421e8fa8858735b40648f9305560bba15cc17b06290a262dc82ef20f9097614480c904ba0ae48d581e728b220643b280a10d52094a15cc25d0802018212ec25d081a018212ed1ab0512036400181112dfa0972144d1ab038a032406c82890912017c05b80032dfa0aac17782b908f23e4a144c0b700060b8a026c38f009a019a12dc44d086a437a10cc28905ae0a42065c26504320984acd80c88153099416d80cb1c82536418a83c504c2099416d83a1020e16e4b7384c50fee4964a1d8d4f20d2096c10086490c42135440780a904b107ce0f995ad00c107ce0ef818d819206341fd80c6831b03240d78369031a1364b678bf7178e09940aa8159018a034c02d81f326721244015421181b61d620afc05b02be0b0c5fb821089673eec7d584371f9512c625984b1086e113482e450186e64b0a27dc68b2e0e061a16bc28905ae0d5c14044ef846213ba278ce09089a37a2277c3d51bc5131e6d784351b5912d624d82c0895b012c91344839c8e392c2268e4888ff533c1dbc47f024a0b241db82db078a049442f860a88ff0b7405b43ff800a0c021a0c25704b2300c1a043f985b60b7412943bd877a110421a90c6877b43fc21b90c0863b0c740c442d585aa28b21dcc2dd05aa079a1dbc2d505b60c621d3cdd108aa41b21c1c83906010dbe0e081c4867b012420981610b6e127a193c6c5071d023e047833d254909de7d784c71fad02b631680ac83db16142ba85a509b2547c28385f10d82053c5f881ec846f119428b42359b563e6c0dc8ef283db104c89d885d029d07561ea80c682f315dc0029411060105a620b8dd8818f03ec5488169154658ac52e80cf12ee0b443818a1d018e07542c495fb150e0e9c38283e92b4a098453d83bd05ee1a720b4c0fb15220b4438281690b5629720b4c2d101f62a4438280cf02d225dc1d28d39143a4fdc2bb8483018a169c536857d0ec505a607d8a9105a21c1425c83e905920984175865102f2297207dc0cf12ee47ec92183b707722974543817b14d9033e168823704ee297416c80cf15460eeca7e816914f609dc52e80cf154603ec5368235143a0d541ad8a8713ba02ac30b81ec81f70b641dd854d283a03ec4118551195d033e16880cf0ed629b2067c2d10cf6036437f83270c920fe435684d1019d0c9e1938a9105a219ec257868c864f0b4437f940884ef05a453d82d128be287413b88d51522216c06c8a87002a0edc5af89dc84ef2a8c168945f143a08d411b416985a205a411bc383152105a6168827714ba0b6411b8a6d05ce05a455186ff0dc905a611b8a6d05a208d450e8577064e05a211bc27714ba0b4411b8aa3046a28742bb83b10eaa07c211bc2d10dfe09dc52e8237175a287213bc2d128be287411a8aa329121ca4536423785a208dc551858928be15dc1d881f114ba16e42d382d908fd08de16882352896287211ac3bb2dfa29743478a6d289e0b240bd87fd150e2f1c1aa80c506ca29ea0f0c4af291906a686a84352169017e02f81a905ce0ed20d4c2ed04c9017e17684fb05da017c25a83a50dc220643b281a9095a078428894a083c3017c25a81a9095a0bb41d286e110361c6c40c87650b720b2413081e706de08d40f0827702aa080413383fe83530bb427783a50dc2206c38d88190eca16e4628805f096a0be4164850104c2)) (q (ReplayFast.packedGroup 6 0x103203fc35b00b500de01b810700fe040c01bc40d015206bc01b81a706d203f402d82cd055902a620680d9020e04ec3838109072216e4054410981b203f402d81e52c12206438c82f5062a041c09d80d9068a1c1a01bc64102120a0c05a81c502164fdc3818037077e09840838301034e043c08f87051b49047e0c78a8d08f62372087c2eb020e591a085c51b050504261a98282820b365c5fc8234816b0a0c0838224806f0b2c1418037020e0ffc32081a7020e00dc1ff811e806f0b2c0408107075a042401b80b5035e535c0ae81b50342041407e82272c81032e127825700a2537a05ac1090102041c10d81c4806f04241658081020e00dc10d831a806f0b2c083813b010e06bc08482cb010219040ae81b501fa067c0d080cb0baa188c01b842524d21b1405a4109820e0eb41d381c5010e053408585b9021249442ac8b8d24e6202cb684109838a0204083833502120e2cb7381a2821705340b783a70102047c0db810f021506de405814e823f06d40e2410f838a162c1658081172a0cd40df80fd0baa047c756810f1cb1047e07e80dd018a0eb40ec81470a0607a491f807b25ca047c42b857308fa125c01481eb02cd053608382cb074e071409d858b010207641ee814f036a051c93981a3036e03f40c384fb08d60e2c0a6827e874f0b2c1db81250b72032c7c5416f859602041d683a7137a04942dc816f08f63f320b7d60d277e179c8e0816f2d790e9e08382cb027602040e280872c1a4efc2f383a7238249cc02981b0874f13641f5433581022e540dc833485970e9c0e2810701020ffc2bb91df02f2086c23f859d27ee505c0258035173a26f4a6e83ad03b2074441d80bb2e02015c09791b50ada0f7416543a7a46a133404343359cb6043c77841b795a630ca0dac081046a06dc0da421ba55a0ffa054c05b019602a203fc061081a0364180806101fa01fc0e2833505ba0ee41fc82810766086c0bd922d0cfa4b8219ac06101fa01fc0e280b710b2016a16ace351fa2122c7da40bf8bda02fa169c4e1127d09ee452815283f74e8c0fd896305a6257a0fdc2dd27460b520a9c27d033a073c0a984d92bde5c1493385750922125402b852503ba00ac0fe885d22b9073e13e953b255a02940ce81cf03f6162c0d783331696143435b8ca1089250441d3833529ce08f4122827b07a61c14367849b0752062427f830708460dfc31d85b904da0f942448f9d1f5e0f847b04489889a009e7ca8f5906ba472c01343e59f5a3e6c7af83e1a73608ca1d4c0090356001213ec27d03f60ea213ec27d07860f841ba89648753120403043a7848214321cfc459089e43221c1c4f11c090dee1d390748653115421d84171bbd092638283a90d2a0be46b686d304920ca20a8d32f02a2142a034c0610e0a2ec4063806900c24b5c1f282eb0b721c241ea8fb080d301a4030870516ba0dec030870509ce0f5465b85ab0b723ec21bdc06125ae1c1436986cd049a074c0e8870927ce4b6c2d582c78b721442034c1c512de1a241cf86e300d1020ea6e8082809f013c0a042af888238aa102cc9d07fd07fe13181ff250d01b61b380b6804f176c1024005a976009c6058f87000a071424481c9038206ec03688331e3210d478d406d9da210d47674005800a010c0b7928c800b52ec01a85b9004e328c02b8c0b000a01b424d82ae800b52ec00283ff070600ac41d8073058d01b61ff85770b0e076424282c50ae618ac26f8602804f52ec01383ff00da0584024889a80db52ec01380350aee161c2d285b907fe537464e84bd07a201b4041837b130d12f61ff8c9d006a16e4382806b136a0dee1ea9058804f52ec2bb858703b207147c384650602213c0b084b100e64b3ca97970306f612f48da8026897b12f420b844d20cd12f6829845320ad00d6a6e8034891301cc99481c5259e02cca9782452e0611cc1ba837324e6149c1a542c7a97615dc1ff852f0d8a5042140c2c711da0a0217ec23108ca0bf21f2c48900c212f41f2832d0ca6053a25ec48900c212f41f2c79f0e0a0f9225ed4eb091346bc03085e527750afe25e966909ed0a7e2dc825a851713f49da411d853e17ac145411b823a046a141c2eb019508ee1268245057d06a670e8e5103763912095c12b0352092c141932909121354363824504751356095828321ee105c8664489a132105c846423b8a1e1b1411d8fee850704ac0d4824b2652143c80b82452076427488386c51fde1b1c000910483530a0c0d48417087642aa141d0e7217e10cc86d412b89aa017c098846f0496126c122812b09120abc5a1828289ab126c057825a8957017c09584ab01f1131e02f814084b7131c12d84d5088242aa263d0bf21fa10dc86d44899f6210d47e043fda13a42342278dda876346d4b3843a585d65092193c24d048a0ddc1b982bf09461402178d087212a113c6eb4133826642da176ce851cfe3a440008e9285cf0dcca1142afa0b2418421a9070850742fc80b90db1d2a1fec81d427384e636cc7d684391f7909ce263844f08863ea20f1cf9b1b56113c7ca41c9a086411421a904882e71404a59408f8c12023a0adc15b2162378422190a482b7056c227843921a1056e6f584351be904ce6fd844f21d104be2cf86fc82535bac462407785062a4c26882af0aee5c042bb8c2700be1f9403b84af07aa05ca03bcac105b2) (q (ReplayFast.packedGroup 6 0x80400a8099024a0c5467982648133005401b806100be00f405581111a260bbc09d4015806e018406480ad016e005404c8264815b0ab415a803700c2017ca53812503ca2edc04bc823225245a4132407b838a019606c806d006e018402f8125007a02aca3b88431802012c12c8051022e48cc29394a3032202b2025c03d006e018402f80ab04ad00f602581c5016a019401e823f048a012c309803700c2017c04b83ad030608441f49199021a16e403d8369019502d6032806d007a091402580d9038a0da40d381b51b2d028e0fa85df07de4e82032c03700c2017c03293b900ca00f4114803700c2017c05182c3020608bc17740a380ca0be401e823f0d8e447c0a64065807a08a4199806501460bbc01e823f006e018402f8f55048a3e4c7bf8da90d8e00cc7c396e11f1d028e01e823f0146019401e823f0192053443d805a80cb019401b8061097e025e064803d048a0f1c0ae4065838a012e025827d007a09143168c030c5600dc0309477006e01840509115058d012e01e8613006e018402f8065012e1b1c3629477180218ac0a3807b035a46641e294d706ea0ddc34080b500960d2440740b5807a00dc0308613180201ec8cc805f048a0f0204bc03700c25024032c03d016a08ac04b803700c230040329476816b00f41228613233201ec0e8409781b201b201ec0b5007a00dc03080ab0496025c0e2962b01460324a44841d016d028e01b806100be0ecc1084097806e018401e80a30496025c05a862b01ae01b41d581f900be084405780ab07d20d1420a83a50d8e0dfcb758631052e057c098812326161374988850481af00dc03081ff025a0324b08870710f60aac02d40b5806e018406b9409016a035c07883c9020d03c601e80b501ae189c315810f020e03c411d92d31fe102d606b803d006e018405586270c56017c08d806d01b2071405a8369034e0bbc79783cd06761dec16b411b880a035e01b8061007a025c055862d0496017c36386c5027a052c06b818311d604a42dc8c0b038a084c09582d1046241c481d82a92205035e01e86c5027a052c01b80610156189c316862b00be1c1c06c81c526520da40d3811b05de0cec1e680d702a1046e01b806100be223408d832a82a31b1437d922305fa3d1206bc03d0d8a04f40a5803700c202ac38380d9034e0da40e281d9012e189c316862b06ea0e140a880d702b21bec90c82191e59056601b806100be0cec18282ef23c222341038f1c82a30e141ba8171006e018402f87cb2c3611cc19d82ee829700dc03080ab069e12fc38383cb01b20d2c17f9324827b1b1401b806100be04f40a5814d84ba1c1a09ec03d006e018405581c5007a092c36286c7006e0184055813d01920534156818d02a2059c5fb815502b20cb4146416784e22f1a0a8c89f1e09053601b806100be223413c83c708e5052e1e19124827b01bc8cb832d180e057a09dc0c90132013c18c963904a5032e6d18f2d03863d1204cc0b706c25bf201ec0cb013200dc030805f049e00f42f1862702760a4c1e0413b806e018402f95b328a21bec31a833b0f5a01b2065c099006e018402f824f007a032c383862d02760a4c083413b806e1c1c030805f028204dc24e91af0a55032e04c803700c200f4065947b0bc600dc03080d90c7a17240508379038a08640d38369036a3662065c5b90079026601e85b9006e018402f83e9049e00f40928293041e584431686c5028204dc59e849d013212840e2814f0296051c29681b5027900f601b806100be093c01b806100be04ec1f4803d0d8a3fbc0a780cb0c5a574c44791af07fa3e2c0a683371b8640ec227902e829b09bc16782fa827700dc01e806100be04ec3628707029e0364065862d0c4e0fcc8d785112ce24b8460082ef08e904eeae7803d8bd200dc030805f0c4e18b42df820f235e04ec2a3812526de0fa40e280db0d8a1b1c0af814f02a2191c0c0803d036a10bc09ec3690616366c21a8da0827700dc030805f0b7e18b4313813b027a00dc03080a1038a059c12e870709d504f6313862d027600dc030805f0b7e02840e2813d029a126c0b3825d0e0e14aa0b3c03700c201b410c818d01b257320a6c03700c202840e280c900be00a416081e702ce0ae4142413d8c5a1274288413b806e018402f83b301b6309c0a08137027a0a742ab84a304c607fc048806d0d4e471a08fc05f027d042eb47810a821f1aacb10410b85220a041594109806e34b403040fb80b60dac07d40158d0a14c400a410785de040a05ac03700c2017c1b4840680db02dc0368cd3016a07141ac82ac820700dc030805f1f2503f68cd800f265d02d601b80610156040c07e80370e0e02d403080a100be191460185b91c1a43842219106820703f401b806100be093a07ec0370e0e02d4030805f01fa095c01b870700c2028402f862d020616e414491af0a3e03fc25a41038c5a00dc03080a100be2e04177837a81fb00dc03080a101c608fc02640e3806e01842678c030b7246bc28f40b5806e0184050805f0e0e16e414480ab04ce441c70687ed016a18b43d140b588b2113c88890cd0c561ae4042404f806e107a024c05f0092013a008c011001e010c1c440a98712010c19080e2806f00dc0e280fd015204941db80c9016a567a07ec0a9024a16e408381df091a039471940a98902041c01b81c507fe) (ReplayFast.packedGroup 6 0x4d24001418796ba000a0c1c51b00050606384800282fb10c40014177893e000a0b7c2170005022e045800282d748c400140098012000a0b3c48f0005058e651800282bf11b40014159885a000a0a8d299000505361e98002829724ec001413d97fe000a09dc30f000504e61f88002826f52ec001413187ae000a096d411000504a65f0800280d701ac00141258fca000a090c92b0005046e3b58002822f117c00141138b42000a088c8bd0005043e42d8002821b2bdc001410b90ca000a084c7130005041e3f98002820b547c0014103a826000a080d235000503eea6e800281f352b400140f7a816000a07ad49f000503cea2f800281e34b5c00140e7a51a000a071d14100050376935800281b7499c00140d7a3be000a06ac643000503462c280028197161c00140c98aea000a05ec4cd000502de37f8002816b1c1400140ad8b52000a054c5a50005029e2d180028143167c00140998b3a000a04bc5770005025604a8fbb086a3eaa04ac43b082e3ea2046c45521f901fe1478002809f0fb4001403589a2000a012c495258900862f185eb0d9d006e00d822d0452013c010807f006a1afc2e487b70766009411e893c806b000c1d9857703b21b542c481210e150096001945f006a071411481a7004901fe001801b0452517c01a804f034e00841d981c500fe563c11e802480ff000c319876b0f6e18f2027c003003608ac027822928be00d41d985772bae000ca2f8035004a0712036c527006d013e001858504560b7c43a945f006a0ecc2bb81d9048a08f4059884b2b1e02f427092e51b0e00f615f8002804300f401080030b0a006c115822928be00d41d985770c461384aeb852c807b000c00d822928be00d40d3822b05be0ecc12f857700da07140d8804f00fe18b401e407f800600dcb808c0280db000c00d822b0766517c122823d0d9e212cac785eb01aa18f42e480a92cb500f68cd803c809f22d43cf9288809b5184001401b8006013c036858500360664a2f8035076615dc0f883db0b4a03740129197247e11ac362804c80f7000c2bb81d9056d01b6001819928be00d40d3830100360714036800328be00d40e28199034e0d14180801b031e030453a835b046901b60da8da102fa1192032c91300ca558c6d24065837e06e4753406189362ff2027c00328be00d40e2401b8006517c01a83b303b2161c43a82df00ca5c5c05982c1003601cc32e817700da0c0c0278061030e4c7c8a084db092e04ba036c24b26ae563a032c3530005018604682b080b73e6c77985131f2d013e00183b328c1013616f8256809746d4925403d8a5e0c2c1808465046e10e4254403788ee029a012c1b5020900863a38002802b5c04001c00300960d140104003862a000c1b1802100960eac012803d002a06bc01b806100be079402d865107421b84b428811224e1dc43748699009a0324a4982ad03e6057c17b835711d22dbc19f82a503c1013601b803d0096016c0128021002a018420185d1055a1c54063404b816e000c1b3804b0de60c52025c00306ce01b401e8021002a06bc01b806101f605ac1714025800600f40108015006e01840f282b500b623b441280c7055a00942a380b6804b00dc01e8003004200540d7806106ce5a3c1714003806e0184010804b004a097401e8015016e01fc07d816b062a000c089404b804200dc030805f2c5a008401b8061291200540d7803d05ae03641f1804b19a6013401b803d004200540d7810b00c1013601e801503de02da025c015035e069c1b4803700c2017c778403d804200dc030820d007a031406d8bc7019100f601083af006e018402f861c8043012c026803700c2017cae883c52242013401b8061007a012cae880ff0042013401b8061297e5742010c04d078a00dc03082e9002a06bc02f8377075a04fc073957b0042577c0d1925e807b012cae8804d078a00dc03085b900be03fc01e84cf009e0ddc280919f00ca04c42594065806e018402f804d01fe04dc11e8b4304c9013e0268037297e0182025c04d006e01840258015035e00f402f865f25c216e407c84cf29560364358833106fa0da47a2404d862a0994167803700c2017cacf404b84ca0ed402591ab006e01840268015035e013c02f85b908e9013ea77804b8096013616c826480970f443838102802b071400a803d006e018402f80ab04b2013461193bb0095013601b806100be02ac01e8259009e2fd4025c03700c2017c01e80ab04ae013402785b901f20054025807b01ea08ac0368065079a04e407b802b02c651da03dc03700c2012c17784cf00f5013601b8061014200dc324804b007a018402f80950156096412b804d09720d348974095806e012c01e806105de03d432f806c80f700f401b806100be41dc6e7845120b1012e00a803700c2071409285b900be0eb41a189bd10be0dfc025816300f600dc03081c500be03ca03dc03d006e0184208851d04b602542fd84ab0e59012e01b8061075a017c12a94a706861a2c67683db01a2012c41d810880970eb401b8061297e26f402f94930686049401e803700c2017c055804b068209648c08aeb0fae087200ac03d006e018402f8015038a01ec0a69607009e02ac12b825901c6013203dc0c9006e01841af8125006e018402f94a705d2025c080401580f60714064803d006e018402f80ab04b2)))) (q (q (ReplayFast.packedGroup 6 0x31416d40cd80924c72062d35702d5028e2b9885d032212140b6402b875e54cca8d802a813718f497187e8812343ac87490350c12028a047c0d10192213a034c15b0652056c0348de3086637b203cc05f265201e409f40838192035a03dd6c9072e014c0e9406982b610fc22590a680c30934030909b086a422a031c3bd00d201ec2208edd2056018c805407b80d2106425b8edf00c640b2034c419086e10d425b8ee72072018e188879280c3106421b80cc805f5c641044027800602c4052816708221e7c0e38104801701ac07d81191302020c4ce400380d2018400580b10136029406880ab035e000c136811900f6015c0318495013a00ac0ee91b50a4a07343938307041a009c017808f089a3bf47b0820b0e9e47147ce833906b9023e0fb83e4804f3e547d78ef5005e0ce401340638016018a03dc069001602c405084c280c302c405280610331007e068883b0a4600160ee82a0800702ac058808b02a616e400181d9012e03ec035820500ae0a7c03d849b236a1b3c0e6868302aa00141648fb107aa03bc4da801f1341001600287c91fc6113433290ca800716e405580b10116054c072800303ba121427182f3035612c424d849d0856460416294c12b720e141bb838d0bde028429286cf024e5492001c0d10162026c052883b0056076c2708003092a04bc261408b816202d4261408180560624162842280c702c426040618162026c06884d90322071c0fe80572502077430d8176807f1b1c08340298a5e5ab436285590259002e040824d01e2091412580690156002c7cb8f7f1eda3d5c24d849d00c206ac7d081331ccd002e122824d00d2002c1518061007e3dc4014802e807f1b147e340298a1e1a6419b860904461d6c3e386a30ce6022c3638fc280170204315862702e2093407880d9048a092c03480b101360294068850f0016028436286c7004a00bc083809d0056077409784df012200a401f82c509363dc47ad80011f8500fe055862b09be024413482450162054c031808f066e00fc16e80ee811f46747b84063848a092c12680b102a602ac0d780eb01860f3c06285b903720a542b6830703f619cc0318f750bba3d4a014cf551ed600047c7400b8052020412680f100d23f1c24e800b1cf100a65b58068801704b4122824b049a143caa680290a4e3da47be8fe11f26002c7814029805203e405581a1038e33547c984291329020604086c71f71018e031880c81033ed40478fb901a2093407680690162026c3628025025e02940408621097208543d387ab0b72124c06284a7093a3ea2047c62b0c4e05c4122824b00d202c404d80a50a1e05a405086c502be423c842902519ba19cc04783b11e4905a612680f10c5601a405586cd0bfe099c0b492a10356416a0b4c49b1f51057e0b880d10a1e02843628025013a00ac0ee812f09be0244162849b2012409c00090ac80d302c428780ad00d2057c12582450d8a1b1c25790b9210e3d748148001216d057e06880a7016206c2034c0b1095e036c034414d816a1b42077c3d5135503368448441210902ee0a6908681730b7c4094069817202c40b080ab007a058c28781af07aa01a412682471eba02ec13682330e9e468c18490e68177259c0728987019a120a034c0ab0172058c05883d512ce058401e806901ca261c07780cd0496120a034c0ab0162054c4d5816312ce00f4034829b01765812034c24b041a26840a6835500d226d20a6d097089a425205dc0bb02c6259c01e81c3053226841d58c29136902e605881610156029401e8163035e11ec0a6824d049609147ae8fab07aa057c13682e7053608ccb0c9605017202ec0e1874f057a06248d18f9902d23a3c81a8ee306222b34153906482d3143c184415f8162058c01e80ab02c211ec0a6824d04963eac1ea8f5d0a1e06bc07283f501de0e54119414d816205840a6815f007a02c423d90b482bf02c423d84ca829b02c423d8fca8267117413687be820b041408384d901a20cbc5c681fd00ae00640af40bf818a0b2416c896b06ca25bc431827b12e101461788051089605a2028cdd308aa422201ec0db007a035c0f0805100ce071c09c8b8d0361014606b80ad0b720544080803d0abe036c0b185e30d8a18f40a68635032e067405f805105260c740f3883a817f02b4362814d032e00f40e3813901a2035c06d81e10aba04c40b180bf27d2062426385e30c7a17249ab85b9015a1b1c316831f2d560b7c90d84af1eba04cc178831312dd02fe05686c5029a06740cb803d038e04e4068852900fa178c31e85c926ae16e413687a101b607840d7830702ea4efc257831f057613147ae919904061d3c8e281d503d100f605681e50d8e036c0e980bf007907a684390b920520cdc1ae403d81ae00f40d841e789c60f3a0f2c1e5068e0cb20f2c1d301b602fc05681630a1e59fc0f282450bc64d5c12586c50c7a172418f80b905aa079c7178fad09163f220f3c0c709da13a44688ee11dae000476141e581b6035c0e980bf0362074c0e680db017e11c429386cf004253e20f0c053236d070e07280bb2239066644984d9038e0662001c2d3000506e61d48002836f092400140838106000a002c005000504be097800280ef01dc00141b184ee000a0d1c1ed000505e60bc800283431394001419f867a000a0ccc4bb000506469a28002831b) (q (ReplayFast.packedGroup 6 0x1402f83ff001e00c400a80bd0aba157c0648067071e109c0e981d1028e014c0c481ad115a175a018c00f016a053436981d303a21e7c96d8036801f00c400780b5030214aa007c10108d2003a018c03108c60402018c611000a59c40e84005800a060401880b501e209340e88033007e149c366967f001900fe00280f1049a0604018807b04e500ce05a94b706fe4dfc096855902020cbc0b7818301e2001401881d30a6605d401f86c30066126c9b4403f816a09d2019c6c326d2127430880c318aa0202018c0d10205001600280b500621b4c329808a8063009c20c80d10192136407c93131126071c284400583a2074c0028181029a1c34036400583a2066c01880d10192136400283d88063157402780d6805b01fc6da8fd708863efa011c3c32245005e03b8300801b00342598511001f4f9c0a7400d9b6e00342278fd8801b005c0068d651a22179c1ef400d801e005c6288023092a3ec4016803308560564006808500620ec405086c88067314401691af093a126c60186bb01fa00cc025400d98a200b48d7849d092a05649e0870d010a43f472a8eed20363a748878f4b028606fc0fa8059062e0032011c023001e145485a4023801e005c6288023007e056404290ef08aa0452011c00f002e008c01fc0fd007d012e80d8e9d221a40fc8878eed08ba44e439140238ab6003c00b8c51004600fe04690ee804702149f3805c801f005c6288de71c0e2d4c2f3840f08260324007919b2472125406b401798a2005c6f38b531c02114c6fc80231c1600b665b80cb092a13e2011ce0108a637e40008b5318a200b47f7849925b6368c8d78dbf092a00c435d92530602364c23280228063125496d81590e1a072a016c6731c02114c6fc8b5318a246bc6df802d09ce00c46c9803381961254929402da35e36fc700870d1b2613b4018401d892a00b200bcfb1002e115c22c8c511ab2439c00e849502b21c342f9401d9ab2314406584950d76494c2f9401788ae116400090e7002e300c81d849d09363a540e291af22060ffc80b8c750eae1d748d680330e4a088459f826d01ca394200bc45908ae439c6ac8c5101a2005c06484d90745005e8d790172782394424e870d1d2a32dc7748b3f003a4412000c0cb000200d402f80d50801000601a805f00c602b409c800100d204fc263807901a21b142968017029d00060388035015a0144031803f009601e412586c70a1e39ec12286c51d2e3a0474c80011d0d014601a80ad01060714232807d00c600fc36386c500a2092c7ae807100c20bb2028c0350106071403e8051098e06f406f4083806a017c055839d00a101f620b84551b5a105c01f8e6900e300d4056812300060a1a031c1b101b900fe01a806300be00fcb54406380c603ac09493570255018e0758050807f03ac01a805f027e018c01f80ab038a01c40e080351f3101c601a8eb4807f00d40758063007e01c426490b280e300d40758063007e11347e5403f807e00d404a406381d600d40318071012a00fe0558035265200fc09b862b030a55fc18f809b025501c622984171f5d018e05581c500c6105c0e08eb080c7105c7ca4061806a017c09f806108a6105c05581c500c6091476f81c12115018e05581c500e200d4022824521160b6c6878d0d0376300c0658f35026e01f2030c03500a202ac03881c5048a0b6c60180cb026e018c0308045017606ec608804505b6020c2268d4700fa3cfa041c0451a0e3cc403ec52101d2191c06480a280c7070405d40619db611347724051806a047a025ce891d1a10cc747403f807e044a023d0e1219a10d4883403d87060e7c8808451218500b609780a880570fdc8f24029849a053a010c07d0095007e2dc824b049a1d62001c02b00a2102c01e800309821b14014845a800f14bc36284c080070144037802b0006001c1fb80b2800f000c0158051106600b404c93fb000e178c363824d07ce18f407686330f0204ba003c051007a102c26040038056014401e802d0142026400388330346073c0cb840b000606bc03787a100ae029400f80210c7a119c08b82bb2332011c126824700c60182023c1a30b722254b3f84d3018d001e028803d0816001c12284c0800f00b4028806f106e00ac05980470b72102c01e80830732004c00387590d8a0dcc1a5954a81070934260403d805a0284015809900a2102c3d08057083204d424a8003013a00f496d83b1070e0e04076954b04820d2a01ec073259e497c0e2402d80a2102c06b802d0d8a06c2016c05101ae102c0d8802b095e014406280730f4204d401e80b3008e3d7401692cf2a5e16e4041840b0bc61b1c9ab8245049a18f4a9988070c5e18d41b9823b05aa22cc0488b7b11922b32048c09121290316028840b0189014601584af0b72053c9fe80cd00ce178c36286c726ae18f4317814f27fa01a404180510262019c06580d706da025c01e889d0b9603a40e28185005a083c3f58f5d0486202404840cd829e4ff43d080570142078c13980cd076207440e281b517f5033661b8b3b089e312203fc47908b211147de402b806a03bc01580cb019a03740d881390d8a14b403c402b816e1e8407780cd2ce203740d885e3005603fc04d402b8f42017c06e8239262216e407980cd019601fcb38803d038a01f406981bd028200acb3f818509a6033a077c0cd018b) (ReplayFast.packedGroup 5 0x4440858045031a04242ae803f000a17dc1e1810f016a4ca4b0580411a4e4c7c13592491839011600080b5000a01d40d2966d283600ac17287bb0c5a08a4a928d2680570004002802b007d0106172822902e500fe01b815d019600141fb80b502420b840db80e88077021465b86d2807300044b691fb14d100d605b8b792ce2003a006c003001900ce06480572471009e06491b5021900060008035004e45dc0578000804f00d40a880010196035402491c1004e1184071816b01fe4922013c0350092032c06a91c10bce4eec02f8258801f009c01d80390066003c0e2403b806600740e280271f4e06ec7f040399f4e06cc7604037800a0712019c19503a20712013c0371e8602f47a480271e9a00dc7a18c1f1842113422084591e6e3cec0cf8da4804f00dc7a1803908de302c79b8f49086a3cec0198027265100e601b8f43017a369460f8c211e92113c2218f371e76021407e80c9104100de25c80ac806700d47a48033109a0114753836f1e5d00ce7a48da5089e116479b8f4d27ce01940e240138026010c0be402f805e130412680f0805f0714000802b09820914125830108ca00bc1a780330d8a1b0c8619019213e437481e910b0082236a019c333069e3ce47998f2b1e123c4c3618041253a32a47a3402f80020c0423284c1048a092c12681a7005e3ce47998f1d1e123c4c20d85e100661d5c8d6938f0466386c13696468067000462681d705462d6a017c0010602119406080331eaa072482e9055203e17841ad8041005d00ce0c78a8305ba05fa018c6ef259d007e6b683c32c0e090c1fd401d838e003a00cc1d1001f02c4055800f00ae006420c8073004e0ffc601813523360d442e185b701960d3c05b86cf039a011495a828b003e1a5c064801d01a9007e0a4800502ca0c94191853304a202e417983cf0c3e09fc08e4019801e006436280ab003d00660558019003f14bc22d4019801e000c0658057015606bc2608089082246bc20988930be20c041ff84a507263bbc05b87b7039a016c199801927de038401c82af1fb1003e00780350159003e0078027025a106431f400f839a0c04058803106a2007c180800f016200c41a8805b039a0ccc0528179035e18ac361824b048a12947778193019644549f780f7008200e40c496191c51003e180800f00631b44994803a803f130489d86d2801f0c04058835102f2073400787b7222a130430786bf27f6011a007c0f5001e04f4353835102c21304315813b043e10841b9818b2a9a12b400f400f815a480424d803a800b040405e800501e209340074005801e001401884c106a20532018c0cb001e040c0b0400f81e2))) (q (ReplayFast.packedGroup 4 0x44ae8001003607141e894151022206c40e91270e361c7400c802312fa5adc5e393c710ee00e400980bf0811006600080b701b2043c00d81c5003203d40a884b9023625b40ab868d0c92061c01a954c8037505440e871d0036077c28c88770002007402a401b8002257401280c70002505440e871d07360f449d88877004e00a408780230b7a5bf400d898080530004a0a881d0e3a0e6c9d88970804f00045ed8970804b0514012800112b9009604b84e7002a0f5411881251f590076009896c803700044b0801b1319004e000817b12e1003601395ec801700440094005800a01aa004c001000a00240bc8097002a003400e80e702c6013c0ec801907fe46d42dc830d024a096c0268327001600a402181ab088d008e0008973077625f200fc0cb016a03dc0c080cb016a048400280230dde02d400f8005232e003a011c0b5004600dc0ae824d07d1008e05a803b09820004065814d016a0484002802300624b6c92f8036804702d401d803c803f00140e280cb016a00ac35b86cd2c1656ac00f80c902960dc426c810d004a126c2dc87e2803f007c05a802b0d6e053412682450045007e0658005016a0484015801f090d00ae01580cb000202d4090960b01c900ae05a960b019600ac01b80b5024216e40d48001012500ae01580b5017a) (q (ReplayFast.packedGroup 3 0x2f401d843d1f2609342614005800e000e0028001012e2862000c0010005001ea8480088007007c0018a19000b56b40044003801256b407a80092a12288a000c0150012000400281c5000e002c00b8465001a0044059806f001e000c7ec400d800e002c0048005038a005c23280871b65002e0008009000a015c0ec80f901b600cc047800d092a1b1401640078196000400480050026005409280a9014e0064005884d016601bc00340198196002400a80a7000a0714043812500ae07640ae82731b5600845fd4013818e032c0048001000a005405381c5024a021c277800b109a00ba004c001003e25cc00d81c50012) (ReplayFast.packedGroup 0 0xf80050002032404b800300120b7404f8151016e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35200 : (runProg 6 (evenMask 217) (s35200,get4 s35200 0) p35200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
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
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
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
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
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
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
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
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h38 h56 h62 h64 h79 h80 h84 h92 h102 h103 h108 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s35200 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3852,(R Z7500 u64 64),(R u1 Z3 1)⟩,⟨Z883,Z5002,Z883,Z883⟩,⟨(R u38 Z1729 38),Z6240,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2586 49),(R (R Z6864 u54 54) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z141,(R (R Z4122 u15 15) u79 79),(R Z7686 u64 64),Z141⟩,⟨Z1128,(R (R Z5246 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u45 (R u38 Z1880 38) 45),Z6386,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z2942,(R Z7100 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z342 103),Z4382,(R (R Z7822 u64 64) u108 108),(R u103 Z342 103)⟩,⟨(R u93 Z1293 93),Z5646,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,Z6534,Z2180,Z2180⟩,⟨(R u124 Z3297 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z506,Z4800,Z506,Z506⟩,⟨(R u93 Z1491 93),(R Z6074 u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),(R Z6698 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3594,(R (R Z7424 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,Z7576,(R u65 Z28 65)⟩,⟨(R Z957 u20 20),(R (R Z5068 u15 15) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1788 u39 39),(R Z6292 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,(R (R Z6932 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z178,Z4172,(R (R Z7718 u54 54) u92 92),Z178⟩,⟨Z1147,(R (R Z5293 u15 15) u79 79),Z1147,Z1147⟩,⟨(R u103 Z2012 103),Z6418,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z3022 u60 60),(R (R Z7173 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z379 u16 16),Z4486,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1350,Z5732,Z1350,Z1350⟩,⟨Z2230,(R Z6568 u64 64),Z2230,Z2230⟩,⟨Z3352,Z7341,Z3352,Z3352⟩⟩,⟨⟨Z558,Z4831,Z558,Z558⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6116,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2482 u108 108),(R Z6772 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3647,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R Z7631 u64 64),(R u1 Z45 1)⟩,⟨(R u84 Z1021 84),Z5137,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1826,(R (R Z6317 u16 16) u80 80),Z1826,Z1826⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6977 u54 54),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4210 u15 15) u79 79),(R Z7752 u108 108),(R u65 Z233 65)⟩,⟨Z1197,Z5488,Z1197,Z1197⟩,⟨(R u56 (R u38 Z2044 38) 56),Z6460,(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u124 Z3079 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z405 u80 80),Z4670,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1383,Z5980,Z1383,Z1383⟩,⟨Z2253,(R Z6602 u108 108),Z2253,Z2253⟩,⟨Z3451,(R Z7372 u54 54),Z3451,Z3451⟩⟩,⟨⟨Z581,Z4888,Z581,Z581⟩,⟨(R u29 Z1568 29),Z6154,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),(R Z6805 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3722,(R (R (R Z7456 u16 16) u54 54) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4062,(R Z7655 u54 54),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),(R (R Z5217 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1848,Z1848⟩,⟨(R Z2835 u120 120),(R (R Z7068 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4252 u15 15) u79 79),(R (R Z7790 u54 54) u64 64),(R Z295 u102 102)⟩,⟨Z1229,Z5546,Z1229,Z1229⟩,⟨(R u109 Z2122 109),(R Z6498 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),Z7255,(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z483,Z4755,Z483,Z483⟩,⟨(R (R Z1439 u20 20) u60 60),Z6030,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),(R Z6648 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3527,(R (R Z7405 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4932 u15 15) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z6192 u92 92),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2532 49),Z6840,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3773,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3857,Z7522,(R u1 Z11 1)⟩,⟨(R Z907 u20 20),Z5011,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1753,(R Z6252 u92 92),Z1753,Z1753⟩,⟨(R u49 Z2590 49),(R Z6873 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z162 u20 20),Z4132,(R (R Z7690 u92 92) u108 108),(R Z162 u20 20)⟩,⟨Z1135,(R (R Z5252 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u38 Z1931 38),Z6394,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 Z2965 62),(R Z7130 u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z354,Z4418,(R (R Z7829 u64 64) u108 108),Z354⟩,⟨Z1309,Z5658,Z1309,Z1309⟩,⟨(R Z2185 u108 108),(R Z6542 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3318,(R Z7313 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z510,Z4808,Z510,Z510⟩,⟨(R u93 Z1495 93),Z6086,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),(R Z6730 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3615,(R (R Z7428 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,Z7589,(R u65 Z32 65)⟩,⟨(R u84 Z967 84),Z5101,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1800,(R (R Z6300 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u124 Z2668 124),(R (R Z6936 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4194 u15 15) u79 79),Z7735,(R u84 Z183 84)⟩,⟨Z1155,(R (R Z5306 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u103 Z2021 103),Z6426,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3028 124),(R (R Z7188 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z385,Z4527,Z385,Z385⟩,⟨(R Z1355 u92 92),Z5742,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2236 u108 108),(R Z6576 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3373,(R Z7345 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z562,Z4839,Z562,Z562⟩,⟨(R u93 Z1527 93),Z6124,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6781 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3671,(R (R Z7444 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4005,(R (R Z7636 u92 92) u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z1028 84),Z5150,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1830,(R (R (R Z6322 u16 16) u80 80) u108 108),Z1830,Z1830⟩,⟨Z2787,(R Z7009 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4215 u15 15) u79 79),(R Z7758 u64 64),(R u38 Z262 38)⟩,⟨Z1201,Z5502,Z1201,Z1201⟩,⟨(R u56 Z2049 56),(R Z6468 u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7224,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4692,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1407 u92 92),Z5994,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2265 u60 60),(R Z6612 u54 54),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3458,(R (R Z7382 u64 64) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4910,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1590 93),Z6164,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6820,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3735,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4071,(R Z7662 u54 54),(R u1 Z103 1)⟩,⟨(R u93 Z1088 93),(R (R Z5224 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1856,Z6354,Z1856,Z1856⟩,⟨(R u56 Z2859 56),(R (R Z7072 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z299 u102 102),Z4322,(R Z7800 u108 108),(R Z299 u102 102)⟩,⟨Z1235,Z5580,Z1235,Z1235⟩,⟨Z2150,(R (R Z6506 u92 92) u108 108),Z2150,Z2150⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7273 u54 54) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4767,Z491,Z491⟩,⟨(R u29 Z1471 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),Z6660,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3536,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3536,Z3536⟩⟩,⟨⟨Z715,Z4965,Z715,Z715⟩,⟨(R (R Z1657 u80 80) u92 92),Z6200,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2552 113),(R Z6847 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3797,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,Z7533,(R u65 Z20 65)⟩,⟨(R u84 Z922 84),(R (R Z5058 u15 15) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1760 u102 102),(R Z6266 u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2604 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4146,(R (R Z7696 u64 64) u92 92),(R Z166 u20 20)⟩,⟨Z1139,(R (R Z5261 u15 15) u79 79),Z1139,Z1139⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6402,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u124 Z2986 124),Z7149,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z360,Z4430,(R (R Z7836 u54 54) u64 64),Z360⟩,⟨Z1321,Z5688,Z1321,Z1321⟩,⟨Z2197,(R Z6552 u54 54),Z2197,Z2197⟩,⟨Z3324,Z7320,Z3324,Z3324⟩⟩,⟨⟨(R Z534 u15 15),Z4815,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1499 93),(R Z6098 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6756,Z2435,Z2435⟩,⟨Z3620,(R (R Z7432 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3975,(R Z7596 u64 64),(R u1 Z37 1)⟩,⟨(R u84 Z971 84),Z5108,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1818,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4200 u15 15) u79 79),(R Z7741 u108 108),(R u84 Z187 84)⟩,⟨Z1172,Z5432,Z1172,Z1172⟩,⟨(R u103 Z2026 103),Z6436,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3032 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z392,Z4534,Z392,Z392⟩,⟨(R Z1359 u92 92),Z5842,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2240 u108 108),Z6586,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3390,Z7354,Z3390,Z3390⟩⟩,⟨⟨Z567,Z4848,Z567,Z567⟩,⟨(R u93 Z1532 93),Z6132,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2494 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3677,(R (R (R Z7448 u16 16) u54 54) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4030,Z7643,(R u65 Z69 65)⟩,⟨(R (R u84 Z1037 84) u92 92),Z5186,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1834,(R (R (R Z6330 u16 16) u54 54) u80 80),Z1834,Z1834⟩,⟨(R u56 Z2796 56),(R (R Z7017 u54 54) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z275,(R (R Z4230 u15 15) u79 79),(R Z7769 u108 108),Z275⟩,⟨Z1209,Z5522,Z1209,Z1209⟩,⟨(R u103 Z2065 103),(R Z6476 u54 54),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7229,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4738,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1411 u92 92),Z6008,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2305 45),Z6620,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3495,(R Z7396 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4922 u15 15) u79 79),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1606,Z6178,Z1606,Z1606⟩,⟨(R u113 Z2519 113),(R Z6828 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3759,(R (R Z7465 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R (R Z7668 u54 54) u108 108),(R u65 Z117 65)⟩,⟨Z1107,(R (R Z5230 u15 15) u79 79),Z1107,Z1107⟩,⟨(R Z1865 u108 108),Z6362,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z4347,Z7805,(R (R Z324 u15 15) u39 39)⟩,⟨(R u84 Z1244 84),Z5603,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z2157 u46 46),(R (R Z6516 u54 54) u92 92),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3244,(R (R Z7295 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨Z497,(R (R Z4772 u15 15) u79 79),Z497,Z497⟩,⟨(R (R u29 Z1483 29) u61 61),Z6052,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2326 109),(R Z6673 u54 54),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3572,(R (R Z7414 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R Z721 u80 80),Z4974,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6208 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6851 u54 54),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3826,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R (R Z7551 u64 64) u108 108),(R u65 Z24 65)⟩,⟨Z926,(R (R Z5062 u15 15) u79 79),Z926,Z926⟩,⟨Z1765,(R Z6276 u54 54),Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z174,Z4162,(R (R Z7707 u54 54) u92 92),Z174⟩,⟨Z1143,(R (R Z5270 u15 15) u79 79),Z1143,Z1143⟩,⟨(R u103 Z2008 103),Z6410,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2999,(R Z7156 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z369,Z4468,Z369,Z369⟩,⟨Z1329,Z5710,Z1329,Z1329⟩,⟨Z2210,Z6560,Z2210,Z2210⟩,⟨Z3335,Z7333,Z3335,Z3335⟩⟩,⟨⟨Z546,Z4825,Z546,Z546⟩,⟨(R u29 Z1503 29),Z6108,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6768 u92 92),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3641,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3982 u15 15) u79 79),(R Z7612 u108 108),(R u1 Z41 1)⟩,⟨Z988,Z5117,Z988,Z988⟩,⟨Z1822,(R (R Z6312 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4206 u15 15) u79 79),Z7746,(R u65 Z221 65)⟩,⟨Z1183,Z5458,Z1183,Z1183⟩,⟨Z2030,(R Z6452 u92 92),Z2030,Z2030⟩,⟨Z3038,(R (R Z7196 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R Z401 u80 80),Z4571,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1370,Z5962,Z1370,Z1370⟩,⟨Z2246,Z6594,Z2246,Z2246⟩,⟨Z3417,(R Z7363 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z574,Z4858,Z574,Z574⟩,⟨(R u29 Z1555 29),(R Z6144 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3710,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4050,(R Z7647 u54 54),(R u1 Z89 1)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z5211 u15 15) u79 79),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1838,(R (R Z6340 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u103 Z2830 103),(R (R Z7038 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z285,(R (R Z4235 u15 15) u79 79),(R Z7776 u108 108),Z285⟩,⟨(R u56 Z1216 56),Z5532,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2110 109),Z6484,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7240 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z471,Z4746,Z471,Z471⟩,⟨Z1419,Z6018,Z1419,Z1419⟩,⟨(R u109 Z2314 109),(R (R Z6636 u54 54) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3501,(R (R Z7401 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4926 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6185,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z6832 u92 92) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3763,(R (R (R (R Z7469 u16 16) u54 54) u80 80) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R Z7678 u54 54),(R u65 Z127 65)⟩,⟨(R Z1119 u54 54),(R (R Z5237 u15 15) u79 79),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1869 u108 108),(R Z6374 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2928 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4370,Z7812,(R u103 Z330 103)⟩,⟨(R u93 Z1281 93),Z5616,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,(R Z6524 u92 92),Z2170,Z2170⟩,⟨Z3260,(R (R Z7299 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z501,(R (R Z4778 u15 15) u79 79),Z501,Z501⟩,⟨(R u93 Z1487 93),Z6062,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),Z6690,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3582,(R (R Z7419 u16 16) u80 80),Z3582,Z3582⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4984,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6224,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6858 u54 54),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3832,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R Z7507 u54 54),(R u1 Z5 1)⟩,⟨(R Z904 u20 20),Z5005,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u38 Z1730 38),Z6246,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2587 49),(R Z6867 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z146,(R (R Z4123 u15 15) u79 79),(R Z7687 u64 64),Z146⟩,⟨Z1132,(R (R Z5247 u15 15) u79 79),Z1132,Z1132⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6388,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2946,(R Z7106 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z345 103),Z4384,(R (R Z7823 u54 54) u108 108),(R u103 Z345 103)⟩,⟨(R u93 Z1299 93),Z5653,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,Z6536,Z2182,Z2182⟩,⟨Z3300,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z507,Z4802,Z507,Z507⟩,⟨(R u93 Z1492 93),(R Z6076 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z6704,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3596,(R (R Z7425 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R Z7577 u64 64),(R u65 Z29 65)⟩,⟨(R Z958 u20 20),(R (R Z5072 u15 15) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,(R (R Z6294 u16 16) u80 80),Z1789,Z1789⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6933 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u84 Z179 84),Z4186,(R (R Z7723 u54 54) u92 92),(R u84 Z179 84)⟩,⟨Z1148,(R (R Z5297 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u103 Z2013 103),Z6420,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z3023 u60 60),Z7176,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z380,Z4512,Z380,Z380⟩,⟨Z1352,Z5733,Z1352,Z1352⟩,⟨Z2231,Z6570,Z2231,Z2231⟩,⟨Z3355,(R Z7342 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z559 u79 79),Z4833,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1508 29),Z6118,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6774 u54 54),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3649,(R (R (R Z7441 u16 16) u80 80) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3994,(R Z7633 u92 92),(R u65 Z62 65)⟩,⟨(R u84 Z1022 84),Z5142,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1827,(R (R Z6318 u16 16) u80 80),Z1827,Z1827⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z6981 u64 64),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z244,(R (R Z4211 u15 15) u79 79),(R (R Z7753 u64 64) u108 108),Z244⟩,⟨Z1198,Z5489,Z1198,Z1198⟩,⟨(R u38 Z2045 38),Z6462,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u124 Z3080 124),Z7205,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4672,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,(R Z5988 u92 92),Z1402,Z1402⟩,⟨Z2255,(R Z6604 u108 108),Z2255,Z2255⟩,⟨Z3452,(R Z7376 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z585,Z4897,Z585,Z585⟩,⟨(R u93 Z1580 93),Z6156,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R Z6813 u54 54),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3726,(R (R Z7458 u16 16) u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4063,Z7658,(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),(R (R Z5221 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1850,Z1850⟩,⟨(R u56 Z2846 56),(R (R Z7069 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z296 u102 102),Z4314,(R Z7795 u64 64),(R Z296 u102 102)⟩,⟨Z1230,Z5567,Z1230,Z1230⟩,⟨(R u109 Z2128 109),(R Z6500 u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R Z7265 u108 108),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨Z486,Z4757,Z486,Z486⟩,⟨(R u29 Z1468 29),Z6034,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R (R Z6652 u64 64) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3528,(R (R (R Z7406 u16 16) u54 54) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z4936 u15 15) u79 79),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1654 u92 92),Z6194,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2549 113),(R Z6841 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3774,(R (R (R Z7474 u16 16) u54 54) u80 80),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R Z7524 u108 108),(R u1 Z12 1)⟩,⟨Z908,Z5014,Z908,Z908⟩,⟨Z1754,Z6254,Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R Z6875 u54 54),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z163,Z4134,(R Z7691 u92 92),Z163⟩,⟨Z1136,(R (R Z5253 u15 15) u79 79),Z1136,Z1136⟩,⟨(R u38 Z1937 38),Z6396,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2970 u60 60),(R Z7136 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z356,Z4422,(R (R Z7831 u64 64) u108 108),Z356⟩,⟨Z1311,Z5662,Z1311,Z1311⟩,⟨(R Z2186 u108 108),(R Z6544 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,Z7317,Z3319,Z3319⟩⟩,⟨⟨Z511,Z4812,Z511,Z511⟩,⟨(R u93 Z1496 93),Z6090,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3617,(R (R (R Z7429 u16 16) u54 54) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R Z7590 u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z968 84),Z5103,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1808 103),(R (R Z6301 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6937 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4195 u15 15) u79 79),(R Z7736 u54 54),(R u84 Z184 84)⟩,⟨Z1158,Z5420,Z1158,Z1158⟩,⟨(R u103 Z2022 103),Z6428,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3029 124),(R (R Z7189 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z386,Z4528,Z386,Z386⟩,⟨(R Z1356 u92 92),Z5746,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2237 u108 108),Z6578,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3382,(R (R Z7346 u92 92) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z563 u79 79),Z4842,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1528 93),(R Z6126 u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3672,(R (R Z7445 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4006,(R (R Z7638 u54 54) u92 92),(R u65 Z66 65)⟩,⟨(R u84 Z1031 84),Z5152,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1831,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1831,Z1831⟩,⟨(R u56 Z2791 56),Z7010,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4216 u15 15) u79 79),(R Z7759 u54 54),(R u38 Z263 38)⟩,⟨Z1203,Z5511,Z1203,Z1203⟩,⟨(R u56 Z2050 56),Z6470,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7226 u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4733,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1408 u92 92),Z5996,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2266 u60 60),Z6614,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3488,(R Z7383 u54 54),Z3488,Z3488⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4911,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1592 93),Z6170,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),(R Z6822 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3739,(R (R Z7462 u16 16) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4074,Z7664,(R u1 Z104 1)⟩,⟨Z1091,(R (R Z5225 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1857,Z6356,Z1857,Z1857⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨Z300,Z4326,(R Z7801 u108 108),Z300⟩,⟨(R u84 Z1238 84),Z5588,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2151,(R (R Z6508 u92 92) u108 108),Z2151,Z2151⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7277 u64 64) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z492,(R (R Z4769 u15 15) u79 79),Z492,Z492⟩,⟨(R u29 Z1473 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z6662,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3540,(R (R Z7411 u16 16) u80 80),Z3540,Z3540⟩⟩,⟨⟨(R Z718 u80 80),Z4966,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6202,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2553 113),Z6848,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3799,(R (R (R Z7479 u16 16) u54 54) u80 80),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R Z7538 u64 64),(R u65 Z21 65)⟩,⟨(R u84 Z923 84),(R (R Z5059 u15 15) u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1761 u102 102),(R Z6268 u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2605 113),(R Z6900 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4147,(R (R Z7698 u92 92) u108 108),(R Z167 u20 20)⟩,⟨Z1140,(R (R Z5262 u15 15) u79 79),Z1140,Z1140⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6404,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R u124 Z2987 124),Z7150,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z363,Z4442,(R (R Z7845 u54 54) u64 64),Z363⟩,⟨Z1322,Z5693,Z1322,Z1322⟩,⟨Z2198,Z6554,Z2198,Z2198⟩,⟨Z3325,(R Z7325 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z536,Z4816,Z536,Z536⟩,⟨Z1500,Z6102,Z1500,Z1500⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6759 u54 54),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3632,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3976,(R Z7604 u64 64),(R u1 Z38 1)⟩,⟨(R u84 Z972 84),Z5109,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1819,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1819,Z1819⟩,⟨(R u113 Z2713 113),(R (R (R Z6941 u16 16) u54 54) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z189,(R (R Z4202 u15 15) u79 79),Z7742,Z189⟩,⟨Z1179,Z5438,Z1179,Z1179⟩,⟨(R u103 Z2027 103),Z6440,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z3033 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z395,Z4551,Z395,Z395⟩,⟨Z1360,Z5846,Z1360,Z1360⟩,⟨Z2241,Z6588,Z2241,Z2241⟩,⟨Z3395,(R Z7355 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z568,Z4849,Z568,Z568⟩,⟨(R u93 Z1534 93),Z6134,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3679,(R (R Z7449 u16 16) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,Z7644,(R u65 Z70 65)⟩,⟨(R u84 Z1038 84),(R (R Z5208 u15 15) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1835,(R (R (R Z6332 u16 16) u54 54) u80 80),Z1835,Z1835⟩,⟨(R u103 Z2827 103),(R (R Z7021 u64 64) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z276,(R (R Z4231 u15 15) u79 79),Z7770,Z276⟩,⟨(R u56 Z1210 56),Z5525,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2074,Z6478,Z2074,Z2074⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7231 u108 108),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z455,Z4740,Z455,Z455⟩,⟨Z1412,(R Z6012 u54 54),Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6624,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3496,(R (R Z7398 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z4923 u15 15) u79 79),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R Z1628 u64 64),Z6180,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2521 113),(R Z6829 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3760,(R (R Z7466 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R Z7671 u108 108),(R u65 Z118 65)⟩,⟨Z1116,(R (R Z5234 u15 15) u79 79),Z1116,Z1116⟩,⟨(R Z1866 u108 108),Z6364,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2895 49),(R (R (R Z7077 u16 16) u54 54) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4350,(R Z7808 u54 54),(R (R Z325 u15 15) u39 39)⟩,⟨(R Z1251 u120 120),Z5607,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2158 u46 46),(R Z6518 u92 92),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3246,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3246,Z3246⟩⟩,⟨⟨Z498,(R (R Z4773 u15 15) u79 79),Z498,Z498⟩,⟨(R u93 Z1484 93),Z6054,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),(R Z6676 u54 54),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3575,(R (R Z7415 u16 16) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z722,Z4978,Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6216 u54 54),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6855 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3827,(R (R Z7484 u16 16) u80 80),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R Z7552 u54 54),(R u65 Z25 65)⟩,⟨Z927,(R (R Z5063 u15 15) u79 79),Z927,Z927⟩,⟨Z1773,Z6280,Z1773,Z1773⟩,⟨(R u113 Z2615 113),(R Z6925 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4166,(R (R Z7712 u92 92) u108 108),(R u84 Z175 84)⟩,⟨Z1144,(R (R Z5272 u15 15) u79 79),Z1144,Z1144⟩,⟨(R u103 Z2009 103),Z6412,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z3018,(R (R Z7157 u64 64) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z372,Z4470,Z372,Z372⟩,⟨Z1330,Z5711,Z1330,Z1330⟩,⟨Z2211,Z6562,Z2211,Z2211⟩,⟨Z3337,Z7334,Z3337,Z3337⟩⟩,⟨⟨Z547,Z4826,Z547,Z547⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6110 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6769,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3642,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3983 u15 15) u79 79),(R (R Z7613 u54 54) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z1016 84),Z5122,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1823,(R (R Z6313 u16 16) u80 80),Z1823,Z1823⟩,⟨Z2731,(R Z6958 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4207 u15 15) u79 79),(R Z7747 u64 64),(R u65 Z226 65)⟩,⟨Z1193,Z5459,Z1193,Z1193⟩,⟨(R u38 Z2041 38),Z6454,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3043,(R (R (R Z7197 u16 16) u54 54) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z402,Z4588,Z402,Z402⟩,⟨Z1375,(R (R Z5970 u16 16) u80 80),Z1375,Z1375⟩,⟨Z2247,Z6596,Z2247,Z2247⟩,⟨Z3422,(R Z7369 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z575,Z4861,Z575,Z575⟩,⟨(R u29 Z1557 29),Z6146,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3715,(R (R Z7453 u16 16) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4054 u15 15) u79 79),(R Z7651 u64 64),(R u1 Z90 1)⟩,⟨Z1042,(R (R Z5212 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1841,(R (R Z6341 u16 16) u80 80),Z1841,Z1841⟩,⟨Z2831,(R (R Z7053 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z287,(R (R Z4236 u15 15) u79 79),(R (R Z7777 u54 54) u108 108),Z287⟩,⟨(R u56 Z1217 56),Z5535,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2115 109),Z6488,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),Z7249,(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z472,Z4750,Z472,Z472⟩,⟨Z1425,Z6020,Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R Z6638 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3503,(R (R Z7402 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4927 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6186,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z6834 u54 54) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3764,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4104,(R Z7679 u54 54),(R u65 Z128 65)⟩,⟨(R Z1121 u54 54),(R (R Z5240 u15 15) u79 79),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1870 u108 108),(R Z6376 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2933 113),(R Z7088 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z332,Z4372,(R Z7816 u64 64),Z332⟩,⟨(R u93 Z1286 93),Z5633,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R Z6526 u92 92),Z2171,Z2171⟩,⟨Z3261,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3261,Z3261⟩⟩,⟨⟨Z502,(R (R Z4779 u15 15) u79 79),Z502,Z502⟩,⟨(R u93 Z1488 93),Z6064,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6692,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3585,(R (R Z7421 u16 16) u80 80),Z3585,Z3585⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4986,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6228,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),Z6860,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3843,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3855,(R Z7511 u64 64),(R u1 Z8 1)⟩,⟨(R Z905 u20 20),Z5006,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1736,Z6248,Z1736,Z1736⟩,⟨(R u49 Z2588 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z148,(R (R Z4124 u15 15) u79 79),(R Z7688 u92 92),Z148⟩,⟨Z1133,(R (R Z5248 u15 15) u79 79),Z1133,Z1133⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6390,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2952 62),(R Z7120 u92 92),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z347 u79 79),Z4402,(R (R Z7824 u54 54) u108 108),(R Z347 u79 79)⟩,⟨Z1304,Z5656,Z1304,Z1304⟩,⟨(R Z2183 u108 108),Z6538,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3309 124),Z7307,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z508,Z4803,Z508,Z508⟩,⟨(R u93 Z1493 93),Z6078,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z6708 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3613,(R (R Z7426 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R Z7578 u92 92),(R u65 Z30 65)⟩,⟨(R Z959 u20 20),Z5089,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1796 103),(R (R Z6296 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2662 124),(R (R Z6934 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u84 Z181 84),Z4187,Z7733,(R u84 Z181 84)⟩,⟨Z1149,(R (R Z5298 u15 15) u79 79),Z1149,Z1149⟩,⟨(R u103 Z2015 103),(R Z6422 u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z3024 u60 60),Z7180,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z382,Z4516,Z382,Z382⟩,⟨Z1353,Z5737,Z1353,Z1353⟩,⟨Z2232,Z6572,Z2232,Z2232⟩,⟨Z3357,(R Z7343 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z560 u79 79),Z4837,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6120,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6778 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3651,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R Z7634 u92 92),(R u65 Z63 65)⟩,⟨(R u84 Z1025 84),Z5143,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1828,(R (R Z6320 u16 16) u80 80),Z1828,Z1828⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6987 u54 54) u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z247,(R (R Z4212 u15 15) u79 79),(R Z7754 u54 54),Z247⟩,⟨Z1199,Z5494,Z1199,Z1199⟩,⟨(R u56 (R u38 Z2046 38) 56),Z6464,(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R u124 Z3083 124),Z7217,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z429,Z4675,Z429,Z429⟩,⟨Z1403,Z5990,Z1403,Z1403⟩,⟨Z2257,Z6606,Z2257,Z2257⟩,⟨Z3455,(R (R Z7378 u54 54) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4904 u15 15) u79 79),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1581 93),Z6158,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R Z6817 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3729,(R (R Z7459 u16 16) u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4066,(R Z7660 u108 108),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R (R Z5222 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z6350,Z1851,Z1851⟩,⟨(R u56 Z2847 56),(R (R Z7070 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z297 u102 102),Z4316,(R Z7797 u108 108),(R Z297 u102 102)⟩,⟨(R u84 Z1232 84),Z5571,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2133,(R Z6502 u92 92),Z2133,Z2133⟩,⟨Z3211,Z7266,Z3211,Z3211⟩⟩,⟨⟨Z488,Z4758,Z488,Z488⟩,⟨(R u29 Z1469 29),Z6036,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),(R Z6656 u54 54),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3531,(R (R Z7407 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4953,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6196,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2550 113),Z6842,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3793,(R (R Z7475 u16 16) u80 80),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7525,(R u1 Z18 1)⟩,⟨(R u84 Z920 84),Z5037,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1758,Z6256,Z1758,Z1758⟩,⟨(R u113 Z2602 113),(R (R Z6877 u54 54) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4138,(R (R Z7692 u54 54) u92 92),(R Z164 u20 20)⟩,⟨Z1137,(R (R Z5257 u15 15) u79 79),Z1137,Z1137⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z6398 u64 64),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u124 Z2975 124),(R Z7138 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z357,Z4426,(R Z7833 u54 54),Z357⟩,⟨Z1315,Z5667,Z1315,Z1315⟩,⟨(R Z2188 u108 108),Z6546,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3320,Z7318,Z3320,Z3320⟩⟩,⟨⟨Z512,Z4813,Z512,Z512⟩,⟨(R u93 Z1497 93),Z6092,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),(R Z6737 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3618,(R (R Z7430 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3922,Z7591,Z35⟩,⟨(R u84 Z969 84),Z5104,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u103 Z1809 103),(R (R Z6302 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6938 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z185,(R (R Z4198 u15 15) u79 79),Z7739,Z185⟩,⟨Z1167,Z5425,Z1167,Z1167⟩,⟨(R u103 Z2024 103),(R Z6432 u54 54),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z3030 124),(R (R Z7190 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z389,Z4530,Z389,Z389⟩,⟨(R Z1357 u92 92),Z5782,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2238 u108 108),Z6580,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3385,(R (R Z7348 u54 54) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R Z564 u79 79),Z4843,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1529 93),(R Z6128 u92 92),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3674,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4008,(R Z7641 u92 92),(R u65 Z67 65)⟩,⟨(R u84 Z1034 84),Z5173,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1832,(R (R Z6326 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u56 Z2792 56),(R Z7011 u54 54),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4226 u15 15) u79 79),(R (R Z7762 u54 54) u64 64),(R u38 Z267 38)⟩,⟨Z1204,Z5514,Z1204,Z1204⟩,⟨(R u103 Z2061 103),Z6472,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7227 u92 92),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4734 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1409 u92 92),Z5998,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2302 45),Z6616,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3489,(R Z7387 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4916,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1594 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),Z6823,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3756,(R (R (R Z7463 u16 16) u54 54) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4078,(R Z7666 u64 64),(R u65 Z115 65)⟩,⟨Z1095,(R (R Z5228 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1860,(R Z6358 u92 92),Z1860,Z1860⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R Z7074 u16 16) u80 80),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z321 u15 15),Z4330,(R (R Z7802 u64 64) u108 108),(R Z321 u15 15)⟩,⟨(R u84 Z1239 84),Z5593,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2152,(R Z6512 u92 92),Z2152,Z2152⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7278 u54 54),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z495,(R (R Z4770 u15 15) u79 79),Z495,Z495⟩,⟨(R u29 Z1474 29),Z6046,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),Z6666,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3564,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3564,Z3564⟩⟩,⟨⟨(R Z719 u80 80),Z4967,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6204,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6849 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3800,(R (R (R Z7480 u16 16) u54 54) u80 80),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R Z7546 u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z924 84),(R (R Z5060 u15 15) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1762,Z6270,Z1762,Z1762⟩,⟨(R u113 Z2612 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z172,Z4151,(R (R Z7705 u92 92) u108 108),Z172⟩,⟨Z1141,(R (R Z5263 u15 15) u79 79),Z1141,Z1141⟩,⟨(R u103 Z2004 103),(R Z6406 u92 92),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 Z2988 124),(R (R Z7153 u54 54) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z365,Z4447,Z365,Z365⟩,⟨Z1323,Z5697,Z1323,Z1323⟩,⟨Z2199,Z6556,Z2199,Z2199⟩,⟨Z3328,(R Z7331 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z541,Z4819,Z541,Z541⟩,⟨(R u29 Z1501 29),Z6104,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6763 u64 64),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3633,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3978,(R Z7605 u108 108),(R u1 Z39 1)⟩,⟨Z979,Z5110,Z979,Z979⟩,⟨Z1820,(R (R Z6309 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2714 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,(R (R Z4203 u15 15) u79 79),(R Z7743 u54 54),Z194⟩,⟨Z1180,Z5442,Z1180,Z1180⟩,⟨(R u103 Z2028 103),Z6444,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z3034 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z398,Z4564,Z398,Z398⟩,⟨Z1368,Z5954,Z1368,Z1368⟩,⟨Z2243,Z6590,Z2243,Z2243⟩,⟨Z3399,Z7356,Z3399,Z3399⟩⟩,⟨⟨Z569,Z4852,Z569,Z569⟩,⟨Z1553,Z6138,Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3707,(R (R Z7450 u16 16) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R Z7645 u108 108),(R u65 Z71 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z5209 u15 15) u79 79),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1836,(R (R Z6334 u16 16) u80 80),Z1836,Z1836⟩,⟨Z2828,(R Z7022 u54 54),Z2828,Z2828⟩⟩,⟨⟨Z281,(R (R Z4232 u15 15) u79 79),(R Z7771 u54 54),Z281⟩,⟨(R u56 Z1211 56),Z5526,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6480,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7233 u54 54),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z459,Z4741,Z459,Z459⟩,⟨Z1414,Z6014,Z1414,Z1414⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6630 u108 108),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3498,(R (R Z7399 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4924 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6182,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2522,(R Z6830 u92 92),Z2522,Z2522⟩,⟨Z3761,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4095,(R (R Z7672 u64 64) u108 108),(R u65 Z125 65)⟩,⟨(R Z1117 u54 54),(R (R Z5235 u15 15) u79 79),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1867,Z6366,Z1867,Z1867⟩,⟨(R u49 Z2908 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z4352,(R Z7809 u54 54),(R (R Z326 u15 15) u39 39)⟩,⟨Z1254,Z5610,Z1254,Z1254⟩,⟨(R Z2159 u46 46),(R Z6520 u92 92),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3255,(R (R Z7297 u16 16) u80 80),Z3255,Z3255⟩⟩,⟨⟨Z499,(R (R Z4774 u15 15) u79 79),Z499,Z499⟩,⟨(R u93 Z1485 93),(R Z6058 u92 92),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R Z6680 u54 54),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3578,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4980,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6218,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6856 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3829,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R Z7567 u92 92),(R u65 Z26 65)⟩,⟨Z934,(R (R Z5066 u15 15) u79 79),Z934,Z934⟩,⟨(R Z1786 u39 39),Z6288,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6927 u54 54),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z176,Z4167,(R (R (R Z7713 u54 54) u92 92) u108 108),Z176⟩,⟨Z1145,(R (R Z5276 u15 15) u79 79),Z1145,Z1145⟩,⟨(R u103 Z2010 103),Z6414,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z3019,(R Z7158 u54 54),Z3019,Z3019⟩⟩,⟨⟨(R Z377 u16 16),Z4474,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1341,Z5712,Z1341,Z1341⟩,⟨Z2212,Z6564,Z2212,Z2212⟩,⟨Z3339,(R Z7336 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z548,Z4827,Z548,Z548⟩,⟨(R u29 Z1505 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,Z6770,Z2469,Z2469⟩,⟨Z3644,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3984 u15 15) u79 79),(R (R Z7617 u64 64) u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z1018 84),Z5126,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1824,(R (R Z6314 u16 16) u80 80),Z1824,Z1824⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z6970 u64 64),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4208 u15 15) u79 79),(R Z7748 u108 108),(R u65 Z227 65)⟩,⟨Z1195,Z5463,Z1195,Z1195⟩,⟨(R u56 (R u38 Z2042 38) 56),Z6456,(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨Z3044,(R (R Z7199 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R Z403 u80 80),Z4652,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1380,Z5974,Z1380,Z1380⟩,⟨Z2249,(R Z6598 u64 64),Z2249,Z2249⟩,⟨Z3427,(R Z7370 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z579,Z4862,Z579,Z579⟩,⟨(R u29 Z1564 29),Z6148,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3716,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4055 u15 15) u79 79),(R Z7653 u108 108),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R (R Z5215 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,(R (R Z6342 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u103 Z2832 103),(R Z7061 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z290,(R (R Z4250 u15 15) u79 79),(R (R Z7781 u64 64) u108 108),Z290⟩,⟨(R u56 Z1221 56),Z5537,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2116 109),(R Z6494 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R Z7250 u108 108),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z475,(R (R Z4751 u15 15) u79 79),Z475,Z475⟩,⟨(R (R Z1437 u20 20) u60 60),Z6024,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),(R Z6640 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3505,(R (R Z7403 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4930 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1641,Z6188,Z1641,Z1641⟩,⟨(R u49 Z2530 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3765,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R (R Z7681 u54 54) u64 64),(R u65 Z129 65)⟩,⟨Z1122,(R (R Z5241 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1871,Z6378,Z1871,Z1871⟩,⟨(R u113 Z2934 113),(R Z7094 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4374,(R (R Z7818 u54 54) u108 108),(R u103 Z333 103)⟩,⟨(R u93 Z1287 93),Z5637,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2172,(R Z6528 u92 92),Z2172,Z2172⟩,⟨Z3263,(R (R Z7301 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z503,(R (R Z4783 u15 15) u79 79),Z503,Z503⟩,⟨(R u93 Z1489 93),Z6066,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,Z6694,Z2382,Z2382⟩,⟨Z3589,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4990,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R (R Z6236 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R Z6862 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3847,Z7498,Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3856,(R Z7520 u92 92),(R u1 Z10 1)⟩,⟨(R Z906 u20 20),Z5007,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1752,(R Z6250 u92 92),Z1752,Z1752⟩,⟨(R u49 Z2589 49),(R Z6869 u54 54),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z159,Z4130,(R Z7689 u92 92),Z159⟩,⟨Z1134,(R (R Z5251 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u109 Z1917 109),Z6392,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2963 62),(R (R Z7121 u92 92) u108 108),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z353,Z4404,(R (R (R Z7826 u54 54) u64 64) u108 108),Z353⟩,⟨Z1307,Z5657,Z1307,Z1307⟩,⟨(R Z2184 u108 108),Z6540,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7309 u92 92),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z509,Z4806,Z509,Z509⟩,⟨(R u93 Z1494 93),(R Z6084 u54 54),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3614,(R (R (R Z7427 u16 16) u80 80) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,Z7588,(R u65 Z31 65)⟩,⟨(R Z960 u20 20),Z5097,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1798 103),(R (R Z6298 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z182,Z4188,(R Z7734 u108 108),Z182⟩,⟨Z1154,(R (R Z5302 u15 15) u79 79),Z1154,Z1154⟩,⟨(R u103 Z2016 103),(R Z6424 u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3026 124),(R Z7187 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z383,Z4526,Z383,Z383⟩,⟨(R Z1354 u92 92),Z5738,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2235,(R Z6574 u108 108),Z2235,Z2235⟩,⟨Z3359,(R Z7344 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z561 u79 79),Z4838,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6122,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2485 u80 80),(R (R Z6779 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3653,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R Z7635 u92 92),(R u65 Z64 65)⟩,⟨(R u84 Z1027 84),Z5147,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1829,(R (R (R Z6321 u16 16) u80 80) u108 108),Z1829,Z1829⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6993,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z261,(R (R Z4214 u15 15) u79 79),Z7757,Z261⟩,⟨Z1200,Z5498,Z1200,Z1200⟩,⟨(R u56 Z2047 56),(R Z6466 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3089 124),(R Z7220 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4691,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,Z5992,Z1406,Z1406⟩,⟨Z2260,Z6608,Z2260,Z2260⟩,⟨Z3456,(R Z7380 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z593,Z4907,Z593,Z593⟩,⟨(R u93 Z1583 93),Z6160,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2514 113),Z6819,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3733,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4070,Z7661,(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),(R (R Z5223 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,Z6352,Z1854,Z1854⟩,⟨(R u56 Z2850 56),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z298 u102 102),Z4318,(R (R Z7798 u54 54) u108 108),(R Z298 u102 102)⟩,⟨(R u84 Z1233 84),Z5576,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2136,(R Z6504 u92 92),Z2136,Z2136⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7272 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z489,Z4761,Z489,Z489⟩,⟨(R u29 Z1470 29),Z6038,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6658,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3534,(R (R Z7409 u16 16) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z714,Z4961,Z714,Z714⟩,⟨(R Z1656 u80 80),Z6198,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2551 113),(R Z6843 u54 54),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3794,(R (R Z7477 u16 16) u80 80),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R Z7530 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z921 84),Z5046,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1759 u102 102),Z6260,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2603 113),(R Z6882 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4142,(R Z7695 u92 92),(R Z165 u20 20)⟩,⟨Z1138,(R (R Z5258 u15 15) u79 79),Z1138,Z1138⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R Z6400 u64 64),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u124 Z2976 124),(R Z7145 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z359,Z4427,(R Z7834 u54 54),Z359⟩,⟨Z1316,Z5671,Z1316,Z1316⟩,⟨Z2189,Z6548,Z2189,Z2189⟩,⟨Z3323,(R Z7319 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z522,Z4814,Z522,Z522⟩,⟨(R u93 Z1498 93),Z6094,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3619,(R (R Z7431 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3974,(R Z7592 u54 54),(R u1 Z36 1)⟩,⟨(R u84 Z970 84),Z5105,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1815,(R (R Z6304 u16 16) u80 80),Z1815,Z1815⟩,⟨Z2681,(R (R (R Z6939 u16 16) u80 80) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4199 u15 15) u79 79),(R Z7740 u64 64),(R u84 Z186 84)⟩,⟨Z1170,Z5426,Z1170,Z1170⟩,⟨(R u103 Z2025 103),Z6434,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z3031 124),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z391,Z4531,Z391,Z391⟩,⟨Z1358,Z5838,Z1358,Z1358⟩,⟨(R Z2239 u108 108),(R Z6584 u54 54),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3386,(R (R Z7352 u64 64) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z565,Z4844,Z565,Z565⟩,⟨(R u93 Z1531 93),Z6130,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3675,(R (R Z7447 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R (R Z7642 u64 64) u92 92),(R u65 Z68 65)⟩,⟨(R (R u84 Z1036 84) u92 92),Z5182,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1833,(R (R Z6328 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u56 Z2794 56),(R Z7015 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z268,(R (R Z4227 u15 15) u79 79),(R Z7767 u64 64),Z268⟩,⟨(R u56 Z1205 56),Z5516,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2063 103),(R Z6473 u54 54),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7228,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4737,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1410 u92 92),(R Z6004 u108 108),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2303 45),Z6618,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3493,(R (R Z7391 u54 54) u64 64),Z3493,Z3493⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4920,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1604 u79 79),(R (R Z6176 u16 16) u80 80),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2518 113),(R Z6824 u54 54),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3758,(R (R Z7464 u16 16) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4083,(R Z7667 u108 108),(R u65 Z116 65)⟩,⟨Z1101,(R (R Z5229 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1863,(R Z6360 u92 92),Z1863,Z1863⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R (R Z7075 u16 16) u80 80) u108 108),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),Z4332,(R Z7803 u54 54),(R Z323 u39 39)⟩,⟨Z1241,Z5602,Z1241,Z1241⟩,⟨Z2156,(R (R Z6513 u54 54) u92 92),Z2156,Z2156⟩,⟨Z3242,(R (R Z7293 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z496,(R (R Z4771 u15 15) u79 79),Z496,Z496⟩,⟨(R u29 Z1475 29),Z6050,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),Z6668,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3566,(R (R Z7413 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R Z720 u80 80),Z4973,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6206 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6850,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3823,(R (R (R Z7481 u16 16) u54 54) u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R (R Z7547 u54 54) u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z925 84),(R (R Z5061 u15 15) u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1763 u102 102),Z6272,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2613 113),(R Z6916 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4152,(R Z7706 u92 92),(R u84 Z173 84)⟩,⟨Z1142,(R (R Z5267 u15 15) u79 79),Z1142,Z1142⟩,⟨(R u103 Z2006 103),(R Z6408 u92 92),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2997 u126 126),(R Z7155 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z366,Z4452,Z366,Z366⟩,⟨Z1327,Z5701,Z1327,Z1327⟩,⟨Z2209,Z6558,Z2209,Z2209⟩,⟨Z3331,(R Z7332 u92 92),Z3331,Z3331⟩⟩,⟨⟨Z542,Z4821,Z542,Z542⟩,⟨(R u29 Z1502 29),Z6106,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6764 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3639,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3980,(R Z7611 u64 64),(R u1 Z40 1)⟩,⟨Z980,Z5114,Z980,Z980⟩,⟨Z1821,(R (R Z6310 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4204 u15 15) u79 79),Z7745,(R u1 Z195 1)⟩,⟨Z1181,Z5449,Z1181,Z1181⟩,⟨(R u103 Z2029 103),(R Z6446 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3035 124),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4568,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1369,Z5958,Z1369,Z1369⟩,⟨Z2244,Z6592,Z2244,Z2244⟩,⟨Z3410,(R Z7361 u64 64),Z3410,Z3410⟩⟩,⟨⟨Z573,Z4854,Z573,Z573⟩,⟨(R u29 Z1554 29),(R Z6142 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z6788 u16 16) u54 54) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3708,(R (R Z7451 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,Z4048,Z7646,Z88⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R Z5210 u15 15) u79 79),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1837,(R (R Z6336 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u103 Z2829 103),(R Z7035 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z284,(R (R Z4234 u15 15) u79 79),(R Z7775 u64 64),Z284⟩,⟨Z1215,Z5527,Z1215,Z1215⟩,⟨(R u45 Z2084 45),Z6481,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7238 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z466,Z4744,Z466,Z466⟩,⟨Z1416,Z6016,Z1416,Z1416⟩,⟨(R u109 Z2313 109),(R Z6632 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3500,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4925 u15 15) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6184,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6831 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3762,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4096,(R Z7673 u54 54),(R u65 Z126 65)⟩,⟨(R Z1118 u54 54),(R (R Z5236 u15 15) u79 79),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨(R Z1868 u108 108),Z6368,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z329,Z4366,(R (R Z7811 u54 54) u64 64),Z329⟩,⟨(R u29 Z1255 29),Z5611,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2161 u46 46),(R Z6522 u92 92),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3258,(R (R Z7298 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z500,(R (R Z4777 u15 15) u79 79),Z500,Z500⟩,⟨(R u93 Z1486 93),(R Z6060 u92 92),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),(R (R Z6685 u54 54) u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3581,(R (R (R Z7418 u16 16) u54 54) u80 80),Z3581,Z3581⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4981,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6220,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,Z6857,Z2575,Z2575⟩,⟨Z3830,(R (R Z7486 u16 16) u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R Z7571 u108 108),(R u65 Z27 65)⟩,⟨Z936,(R (R Z5067 u15 15) u79 79),Z936,Z936⟩,⟨(R Z1787 u39 39),(R Z6290 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2617 113),(R Z6931 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4170,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u84 Z177 84)⟩,⟨Z1146,(R (R Z5292 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u103 Z2011 103),Z6416,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z3020 u60 60),(R Z7171 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4476,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1343,Z5716,Z1343,Z1343⟩,⟨Z2229,(R Z6566 u64 64),Z2229,Z2229⟩,⟨Z3351,(R Z7338 u54 54),Z3351,Z3351⟩⟩,⟨⟨Z554,Z4828,Z554,Z554⟩,⟨(R u29 Z1506 29),Z6114,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,Z6771,Z2475,Z2475⟩,⟨Z3645,(R (R (R (R Z7439 u16 16) u54 54) u80 80) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R Z7618 u54 54),(R u1 Z44 1)⟩,⟨(R u84 Z1019 84),Z5133,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1825,(R (R Z6316 u16 16) u80 80),Z1825,Z1825⟩,⟨(R (R Z2782 u120 120) u126 126),Z6974,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4209 u15 15) u79 79),(R (R Z7749 u54 54) u108 108),(R u65 Z232 65)⟩,⟨Z1196,Z5468,Z1196,Z1196⟩,⟨(R u38 Z2043 38),Z6458,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3051,(R (R Z7200 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R Z404 u80 80),Z4656,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1381,Z5976,Z1381,Z1381⟩,⟨Z2251,(R Z6600 u64 64),Z2251,Z2251⟩,⟨Z3434,Z7371,Z3434,Z3434⟩⟩,⟨⟨Z580,Z4867,Z580,Z580⟩,⟨(R u29 Z1566 29),(R Z6152 u54 54),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),(R Z6801 u54 54),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3718,(R (R Z7455 u16 16) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4056 u15 15) u79 79),Z7654,(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),(R (R Z5216 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R (R Z6344 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u103 Z2833 103),(R Z7067 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z294,(R (R Z4251 u15 15) u79 79),(R Z7782 u54 54),Z294⟩,⟨(R u84 Z1228 84),Z5544,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2121 109),(R Z6496 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7251,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z478,Z4754,Z478,Z478⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z6028 u64 64),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),(R Z6644 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3506,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z671,(R (R Z4931 u15 15) u79 79),Z671,Z671⟩,⟨Z1647,(R Z6190 u92 92),Z1647,Z1647⟩,⟨(R u49 Z2531 49),Z6839,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3767,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R Z7684 u64 64),(R u65 Z130 65)⟩,⟨Z1124,(R (R Z5242 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u45 (R u38 Z1879 38) 45),(R Z6384 u54 54),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u113 Z2939 113),Z7099,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4378,(R Z7821 u108 108),(R u103 Z336 103)⟩,⟨(R u93 Z1292 93),Z5642,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2179,(R (R Z6530 u64 64) u92 92),Z2179,Z2179⟩,⟨(R u124 Z3296 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z504,Z4799,Z504,Z504⟩,⟨(R u93 Z1490 93),Z6070,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z6696,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3591,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4997,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u38 Z1723 38),Z6238,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2579 49),(R Z6863 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3850,Z7499,Z3850,Z3850⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35200 ok35200)
