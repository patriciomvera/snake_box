import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s33222 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 9076545771971115532324) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1135012667535654928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028807) (lf 116561923440716) (lf 7047028807) (lf 7047028807)) (node (lf 7047274535) (lf 1130538762775740532) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004101) (lf 3383707) (lf 9076861034940148318264) (lf 13490004101)) (node (lf 131403384971407) (lf 8855392004271011168284) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510190609) (lf 1130504670935449612) (lf 6510190609) (lf 6510190609)) (node (lf 13503521126143666995246) (lf 1098953083654275080) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12013723795) (lf 13087637548) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 7822338316140471222316) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 85222217875478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805189939383) (lf 7969885229540465754124) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 221195) (lf 15033172003) (lf 221195) (lf 221195)) (node (lf 12953559221) (lf 8265096207105371308084) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 134150821412912) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 8560117993903508357140) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3424585) (lf 972867685371641892) (lf 1335443)) (node (lf 12416491657) (lf 14362001424) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125705) (lf 131955757547606) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266164902) (lf 639585918440816648) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 123156241842192) (lf 9003056051943247773766) (lf 24740957921293)) (node (lf 35737416605713) (lf 98966650126366) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 738675560569667598) (lf 14295916691) (lf 14295916691)) (node (lf 925807) (lf 6789041407241773760524) (lf 925807) (lf 925807))) (node (node (lf 117110136348821) (lf 1008913531129298998) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 9297969756748374245422) (lf 1515577) (lf 1515577)) (node (lf 794713) (lf 1130538756467507222) (lf 794713) (lf 794713)) (node (lf 7986683961) (lf 9076473702282449567758) (lf 7986683961) (lf 7986683961))) (node (node (lf 121506572181645) (lf 900805692213133328) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 8265060179407863906358) (lf 4228309023) (lf 4228309023)) (node (lf 794717) (lf 1130537659237564472) (lf 794717) (lf 794717)) (node (lf 3424537) (lf 9003074038853966594068) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 891803990382641190) (lf 11074084997)) (node (lf 15772016811) (lf 7527055294175667142684) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 1130494775062216712) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 7305586267904576503816) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707914) (lf 900805692213452828) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1482805) (lf 116558836432926) (lf 1482805) (lf 1482805)) (node (lf 134705007239381) (lf 1071941932995690510) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175169768) (lf 7305586270103599759372) (lf 16175169768) (lf 16175169768))) (node (node (lf 47832447049751) (lf 12886237248) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 8855337970971087274030) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 1107975678689460260) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 1107963581577953294) (lf 2056427) (lf 2056427))) (node (node (lf 12886196380) (lf 864785690750451728) (lf 12886196380) (lf 12886196380)) (node (lf 581699) (lf 9298059838636526469184) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1130522267014070342) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 9076545764274534137878) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3162479) (lf 1062958370958917680) (lf 9597689991)) (node (lf 1062944631225090188) (lf 7379562406379015110684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13624729743) (lf 1130534357481406472) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823949) (lf 891787497708060680) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 783713206178758790) (lf 10940039198) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 7527082324569524437036) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 137998641954836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576213) (lf 828739301008605196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5972877333) (lf 1080976068271767619) (lf 5972877333) (lf 5972877333)) (node (lf 1466523) (lf 100067638165556) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 1130537658029604902) (lf 1810525) (lf 1810525)) (node (lf 925761) (lf 7305649324896429572116) (lf 925761) (lf 925761))) (node (node (lf 88255274414894044026257412) (lf 900818886352863248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736542807803314182) (lf 138551351017536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 1062977065811017832) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 1107967979624628246) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 972867685371478052) (lf 1106053)) (node (lf 12282290311) (lf 1008916274136809488) (lf 12282290311) (lf 12282290311)) (node (lf 57729259986953) (lf 123158993305676) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 6051162634893771505672) (lf 7986798631) (lf 7986798631))) (node (node (lf 80396297311661228071944203) (lf 89620801110032) (lf 1071965570347876420) (lf 80396297311661228071944203)) (node (lf 855780147877691534) (lf 123155772080156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583899665) (lf 891789700288266252) (lf 7583899665) (lf 7583899665)) (node (lf 132507192090799) (lf 8707754990291166740488) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 1080959579020197934) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 9298077842039919706156) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 85222218039318) (lf 1777753) (lf 1777753)) (node (lf 1112522164304265398) (lf 8707836057283482812428) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269899) (lf 1135039058432458864) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 117659824472116) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 101165472186424) (lf 1826911) (lf 1826911)) (node (lf 3358987) (lf 972858889278619668) (lf 3358987) (lf 3358987)))) (node (node (node (lf 872488965) (lf 3539277) (lf 8707755005684329529380) (lf 872488965)) (node (lf 101166211170440) (lf 6346391615862070296604) (lf 101166211170440) (lf 101166211170440)) (node (lf 118760746303624) (lf 138554572243056) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175145191) (lf 5534689829625983565832) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000833945388945089052676) (lf 138549404860432) (lf 9003056061838852423768) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 8855256897381701435422) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8929188018558074372242) (lf 78073580355598) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695729) (lf 6051198665889813790732) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954862087049461892) (lf 13087719478) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543159) (lf 7527091332868290822190) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509769) (lf 828752501791981604) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852597337) (lf 738668408778031118) (lf 7852597337) (lf 7852597337))) (node (node (lf 10551960965571011592206) (lf 10469212176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 8265105215404137693238) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 118757658394692) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440925) (lf 738672805482364950) (lf 3440925) (lf 3440925)))) (node (node (node (lf 738671712145571973) (lf 3539291) (lf 891813885987192880) (lf 738671712145571973)) (node (lf 59926672416805) (lf 9297942725255005323292) (lf 59926672416805) (lf 59926672416805)) (node (lf 5167947789) (lf 1130504670667014152) (lf 5167947789) (lf 5167947789)) (node (lf 68727060930605) (lf 9076473698983914684424) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 25840603766799) (lf 954848888547205148) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 117658348077086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990910679573217428) (lf 1107970730014720014) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16443662547) (lf 9076473701182937939980) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145171) (lf 918844280247222339) (lf 118209782145171) (lf 118209782145171)) (node (lf 417835) (lf 9298077843139431333934) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 91269867536422) (lf 2056413) (lf 2056413)) (node (lf 139104664527037) (lf 9076861011850404134926) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15033958556) (lf 1080958476085461008) (lf 15033958556) (lf 15033958556)) (node (lf 1663171) (lf 8265060184905422045248) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1130533262130511942) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 1044917583901753366) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3178869) (lf 1099008059235991600) (lf 10134610055)) (node (lf 1433647) (lf 8855301932278463594524) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 1130538755527983112) (lf 16040648847) (lf 16040648847)) (node (lf 132507057627309) (lf 1071931485487235080) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175854089) (lf 810742501865848876) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857884217955877012) (lf 98967589650476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 1130522263658627092) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664461493) (lf 1044912086343614476) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825377289) (lf 13691543628) (lf 3825377289) (lf 3825377289)) (node (lf 2056347) (lf 7896071253637961613364) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 138001057775664) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 747678906567671828) (lf 3162371) (lf 3162371))) (node (node (lf 12148056197) (lf 12080021520) (lf 12148056197) (lf 12148056197)) (node (lf 15503794375) (lf 8265096218100487585864) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 1099005862830047336) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 9003056025554968707094) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1098968476816900132) (lf 1597573)) (node (lf 127005338427527) (lf 1080976068271767568) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745221) (lf 117661971955796) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 7305541231908302716936) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 107214061027344) (lf 1062968266563715140) (lf 11476787339)) (node (lf 1071961176664227982) (lf 7084324430306089467934) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513271052548505616) (lf 1062934733606715404) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 16040943791) (lf 8560262102494514708488) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704491029) (lf 954862087988478004) (lf 5704491029) (lf 5704491029)) (node (lf 105015642742935) (lf 9298167914032467279916) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 1130522263792844822) (lf 6510288983) (lf 6510288983)) (node (lf 7986913385) (lf 5534689832924518449166) (lf 7986913385) (lf 7986913385))) (node (node (lf 10478164980977407000588) (lf 16107724912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091053) (lf 131953475846196) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 972878684984377400) (lf 15101321431) (lf 15101321431)) (node (lf 3162383) (lf 1098959680724041748) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3293521) (lf 8781695104366632828964) (lf 1409392645)) (node (lf 127555698213000) (lf 86871887822876) (lf 127555698213000) (lf 127555698213000)) (node (lf 127557845983368) (lf 1130480481410842632) (lf 127557845983368) (lf 127557845983368)) (node (lf 15638241481) (lf 7305577260705321746440) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835723) (lf 548880) (lf 9076861061328427384936) (lf 112711552835723)) (node (lf 3691421747) (lf 105563719991326) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 137998239301646) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161841) (lf 666609715228344332) (lf 7584161841) (lf 7584161841))) (node (node (lf 2080563219) (lf 963875879145463872) (lf 2080563219) (lf 2080563219)) (node (lf 466997) (lf 100067235512366) (lf 466997) (lf 466997)) (node (lf 123159866687688) (lf 972867689868099620) (lf 123159866687688) (lf 123159866687688)) (node (lf 860217) (lf 8781388847497343172622) (lf 860217) (lf 860217))) (node (node (lf 12819095703) (lf 864777994168942608) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 9298167919530025418806) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 876647) (lf 129752774836292) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 7969732112650693017622) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 1098979471933243440) (lf 2617319431)) (node (lf 90673421238059478307651620) (lf 7896017197248293535772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871693) (lf 1130512367248523272) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 747672308155727880) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961448981879765196806) (lf 1135014318951071772) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 101716973740181) (lf 131951999451166) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 738675560972320788) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 738667309266403340) (lf 16309182643) (lf 16309182643))) (node (node (lf 819742003734659206) (lf 1080973869248479299) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548459) (lf 117659421818926) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 972868789379727398) (lf 2056415) (lf 2056415)) (node (lf 1139548160517701820) (lf 675621312529612820) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1351843) (lf 900815587817930768) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 8265096213702441074752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 1130537660177088582) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 7969822184643240591382) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 1044936275599589432) (lf 13355901063)) (node (lf 34637904994319) (lf 8855337961075482624028) (lf 34637904994319) (lf 34637904994319)) (node (lf 130855441318030) (lf 698140415009931276) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104127393965) (lf 8560117987306438590472) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1140957193) (lf 918828887084392492) (lf 1140957193) (lf 1140957193)) (node (lf 65424767508503) (lf 7527136367765052981292) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 1130533258775068692) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 7305739392490930634764) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1261038683465875464) (lf 1135023665269669972) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575917) (lf 7527172400960118521908) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 138001997414448) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 81368424251412) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113556504708) (lf 1135007169977434128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 8265105225299742343240) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 1071986464089030764) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 9076897045045469675542) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 7969822192339821985828) (lf 1597575)) (node (lf 15637733541) (lf 1135023662652096528) (lf 15637733541) (lf 15637733541)) (node (lf 5973286921) (lf 9298239993616737894484) (lf 5973286921) (lf 5973286921)) (node (lf 16040911015) (lf 5460875831733246869512) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 109964249595920) (lf 1108015258624950340) (lf 1155085)) (node (lf 62125695688749) (lf 94568603549726) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 1107970729880502284) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946225) (lf 9076861008551869251592) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525670547) (lf 12080930868) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 7084360467899201519662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 1130533258909286422) (lf 6510288981) (lf 6510288981)) (node (lf 974937) (lf 7969660050658608447502) (lf 974937) (lf 974937))) (node (node (lf 10537312397) (lf 711654505045000208) (lf 10537312397) (lf 10537312397)) (node (lf 4362592311) (lf 8265042165009354391606) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 1062950677531951160) (lf 14967038111) (lf 14967038111)) (node (lf 3457297) (lf 9002983966861419020308) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 828753594659766310) (lf 4630683653)) (node (lf 11745468587) (lf 7895981168451274506268) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 738675560167014408) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 6124994647185017716744) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552966797) (lf 783715955829489692) (lf 9076897092324469669996) (lf 112711552966797)) (node (lf 12282388627) (lf 8855355976573503766558) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 1130522263255973902) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507124990184) (lf 8707529812508821061644) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838725143) (lf 1080971125838446656) (lf 5838725143) (lf 5838725143)) (node (lf 12953526455) (lf 9298023799943902789678) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 1062939682415673380) (lf 761931) (lf 761931)) (node (lf 1007731) (lf 828740400520232974) (lf 1007731) (lf 1007731))) (node (node (lf 12953313437) (lf 1008893184392282128) (lf 12953313437) (lf 12953313437)) (node (lf 12953575609) (lf 7527172407557188288576) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 138005084799044) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 747680004737122326) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3309929) (lf 127550328700976) (lf 4764852231)) (node (lf 130303739125901) (lf 7527091322972686172188) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464460) (lf 1130531058946473992) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 8781397851398063046664) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911367) (lf 783715955963707422) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447573) (lf 7895990184446622285868) (lf 103916265447573) (lf 103916265447573)) (node (lf 65427317907527) (lf 137998641790996) (lf 65427317907527) (lf 65427317907527)) (node (lf 8389566517) (lf 8707601870102859120652) (lf 8389566517) (lf 8389566517))) (node (node (lf 963870386419851398) (lf 954875276826345539) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564843) (lf 7084369478396991160372) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 1062940781927301158) (lf 1728667) (lf 1728667)) (node (lf 1024065) (lf 8707538824106122330132) (lf 1024065) (lf 1024065))) (node (node (lf 1351717) (lf 1080959575597105168) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 117660629778496) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1130531064315183192) (lf 7852597349) (lf 7852597349)) (node (lf 3506477) (lf 891795194289618966) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4899020805) (lf 3441021) (lf 8560181064089500958776) (lf 4899020805)) (node (lf 61026049777679) (lf 8265060165114212745244) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510190665) (lf 85221546786828) (lf 6510190665) (lf 6510190665)) (node (lf 9298240007368015970476) (lf 972852292208853000) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1204243) (lf 1080958476085649452) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 105564659515436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1130538756333289492) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 9076626823570268815372) (lf 2023543) (lf 2023543))) (node (node (lf 1261056277933621256) (lf 1080981565829988419) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8389107765) (lf 7822338320538517733428) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 138004279394352) (lf 16980386013) (lf 16980386013)) (node (lf 3449251) (lf 1098959680723877908) (lf 3449251) (lf 3449251))) (node (node (lf 10846928735012479320070) (lf 954868679756480528) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964805) (lf 131954818023496) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 1099009161364930670) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 7305658340891777351716) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 828752495148138532) (lf 90117)) (node (lf 12282355879) (lf 12885426192) (lf 12282355879) (lf 12282355879)) (node (lf 4899528713) (lf 117661435084876) (lf 4899528713) (lf 4899528713)) (node (lf 7449927751) (lf 5239505895649074839560) (lf 7449927751) (lf 7449927751))) (node (node (lf 109960357789828) (lf 3178881) (lf 972886377069330500) (lf 109960357789828)) (node (lf 105015105872015) (lf 9298113862040845713436) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583932433) (lf 85221546950668) (lf 7583932433) (lf 7583932433)) (node (lf 1648379043718709294) (lf 1107960283043233800) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 14161207443) (lf 900827139535339566) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 7896125292435443646508) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 82471626866710) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805928259798) (lf 8560181039900245147660) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1286299) (lf 15033720928) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 9298113875234985246772) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 138005084799024) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 8707691946493453205524) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3391821) (lf 1044925280483311652) (lf 1597587)) (node (lf 15637880997) (lf 15033171984) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147913) (lf 138552827412566) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 7305550239107557474312) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 131952334995472) (lf 9076843028238220197958) (lf 42333143965709)) (node (lf 62126769446957) (lf 7084369466302363254814) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309215443) (lf 747682759824424974) (lf 16309215443) (lf 16309215443)) (node (lf 7584210993) (lf 8559928838321111941132) (lf 7584210993) (lf 7584210993))) (node (node (lf 810733704834072708) (lf 1080971125167358006) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 98967723868206) (lf 35737953558581) (lf 35737953558581)) (node (lf 729161) (lf 747687708499165220) (lf 729161) (lf 729161)) (node (lf 958569) (lf 6125057700878335901710) (lf 958569) (lf 958569))) (node (node (lf 8117414155484147122316) (lf 954848888546885648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 112162400469046) (lf 4228243487) (lf 4228243487)) (node (lf 794713) (lf 1130538758749208632) (lf 794713) (lf 794713)) (node (lf 3490073) (lf 9076861015148939018260) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 9076689888258703278118) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 7895990175650529263644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996997) (lf 85221278351368) (lf 5167996997) (lf 5167996997)) (node (lf 1941613) (lf 7969669054559328321544) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 918820090991370268) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 8265105202209998159902) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 1130534357884059662) (lf 121510599237781) (lf 121510599237781)) (node (lf 1990771) (lf 7969669056758351577100) (lf 1990771) (lf 1990771))) (node (node (lf 84023517546408279781031942) (lf 12885450816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516147) (lf 109962840309806) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 91269867372582) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 828740401325604878) (lf 2072701) (lf 2072701))) (node (node (lf 15033680028) (lf 900814488306286608) (lf 15033680028) (lf 15033680028)) (node (lf 614467) (lf 109964048269376) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1044943975603830854) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 828744798566744086) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3244399) (lf 1107994367903711280) (lf 10134560903)) (node (lf 1062952877763674252) (lf 7527136358968959959068) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681615) (lf 1098963530357309448) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823917) (lf 972852292208689160) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9346855575561) (lf 10603749406) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 7822230229749414133804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511405016791359471638) (lf 891797948303196180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139104664576181) (lf 76970377740300) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825393673) (lf 1080976073842098252) (lf 3825393673) (lf 3825393673)) (node (lf 2056371) (lf 7379562419573154644020) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 1107976778201088038) (lf 6510321749) (lf 6510321749)) (node (lf 794689) (lf 8560027921910960783380) (lf 794689) (lf 794689))) (node (node (lf 12148121765) (lf 918833285130780688) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821732469624815622) (lf 7822338331533634011208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1130533264412213352) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 8560181045397803286550) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1044925280483147812) (lf 1138821)) (node (lf 15503646887) (lf 1080973869248479248) (lf 15503646887) (lf 15503646887)) (node (lf 5973286981) (lf 131955086458956) (lf 5973286981) (lf 5973286981)) (node (lf 6912794663) (lf 6124949611188743929864) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 94568939094032) (lf 1098987168514752580) (lf 9597722763)) (node (lf 1071961176664260774) (lf 131951865233436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7584096273) (lf 1130512367516958732) (lf 7584096273) (lf 7584096273)) (node (lf 16175194343) (lf 8781541966586139164680) (lf 16175194343) (lf 16175194343))) (node (node (lf 3556941843) (lf 1080971124630487086) (lf 3556941843) (lf 3556941843)) (node (lf 135802102669463) (lf 112161729380396) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 137998776172566) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805122822326) (lf 9076770938758344933388) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1286173) (lf 1135039055815114819) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 8855446060660679245876) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 138001057873976) (lf 6510338135) (lf 6510338135)) (node (lf 3457291) (lf 1044916484390289428) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 9076689887159191650340) (lf 1409359877)) (node (lf 127555698213028) (lf 6641539521041959993372) (lf 127555698213028) (lf 127555698213028)) (node (lf 127556839325832) (lf 85221547401228) (lf 127556839325832) (lf 127556839325832)) (node (lf 15638257865) (lf 666607514862911496) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000834017446539126980612) (lf 138546787147792) (lf 9076843038133824847960) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 9297978755151535980574) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 828747553117241358) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 6124985642184786214924) (lf 7584194609) (lf 7584194609))) (node (node (lf 7822230220957683957892) (lf 900827140743299136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 466999) (lf 7896026214343152943150) (lf 466999) (lf 466999)) (node (lf 123709622493385) (lf 90170355908644) (lf 123709622493385) (lf 123709622493385)) (node (lf 7852597305) (lf 7305649321597894688782) (lf 7852597305) (lf 7852597305))) (node (node (lf 10551960982613777399830) (lf 774706000279355408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 8855401025763917086774) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 138003205521476) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 6789140491931134230550) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3318163) (lf 972878680487821360) (lf 1105927)) (node (lf 59926672416781) (lf 7084360458003596869660) (lf 59926672416781) (lf 59926672416781)) (node (lf 7315496973) (lf 85221278515208) (lf 7315496973) (lf 7315496973)) (node (lf 62129722466349) (lf 6125057697579801018376) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81604190059559036492267526) (lf 963856087936163868) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337364) (lf 9298167906335885885470) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070630109332) (lf 1130538755930636302) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443662515) (lf 6125057699778824273932) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488007) (lf 918844288233209928) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 112161863598126) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 137999849914406) (lf 1810587) (lf 1810587)) (node (lf 1139548161054703836) (lf 6124994653782087483412) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 303139) (lf 1135001672419213328) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 9298077853035035983936) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1071965573368102982) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 1107967979624464406) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 1108015258624950320) (lf 11208351879)) (node (lf 26941189349391) (lf 105563585773596) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040845455) (lf 698136016963354636) (lf 16040845455) (lf 16040845455)) (node (lf 139104127590605) (lf 828737102790721544) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1140973577) (lf 864785697394393132) (lf 1140973577) (lf 1140973577)) (node (lf 1499191) (lf 7527091331768779194412) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 1044920335634071572) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664330421) (lf 1098955282677366796) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5972860937) (lf 13690830915) (lf 5972860937) (lf 5972860937)) (node (lf 9224227824150015983770) (lf 8265006135112823734324) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 10402431024) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 7969741118750436147220) (lf 3187075) (lf 3187075))) (node (node (lf 15369412773) (lf 900819985864507408) (lf 15369412773) (lf 15369412773)) (node (lf 13490512007) (lf 8855392028460266979400) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 1130537662458789992) (lf 15906709733) (lf 15906709733)) (node (lf 3506485) (lf 9076843001849941131286) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1107975676205858852) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1135019264605519888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 8855446078252865290324) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 7969624018563054534664) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 98966985670672) (lf 1062977062656868420) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 7527046288075924013086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271053890682896) (lf 1130533258238197772) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 16040911023) (lf 8707836055084459556872) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704687637) (lf 1008905283517022260) (lf 5704687637) (lf 5704687637)) (node (lf 135801968320663) (lf 123156845821996) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 1044920335768289302) (lf 5973401673) (lf 5973401673)) (node (lf 7986913369) (lf 666610813397794830) (lf 7986913369) (lf 7986913369))) (node (node (lf 10478164998020038606868) (lf 16912769148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091037) (lf 138550545711156) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 1130522266074546232) (lf 1843423) (lf 1843423)) (node (lf 3211535) (lf 1107966880113000468) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 9003056033251550101540) (lf 2483134469)) (node (lf 127555698196616) (lf 6715389547731715719196) (lf 127555698196616) (lf 127555698196616)) (node (lf 1663051) (lf 698136016694919176) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 7969660047360073564168) (lf 16175145161) (lf 16175145161))) (node (node (lf 95118293049477) (lf 1597456) (lf 9076870068527682142312) (lf 95118293049477)) (node (lf 12282405043) (lf 109961766567966) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 891797947900542990) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 925745) (lf 7305577262904345001996) (lf 925745) (lf 925745))) (node (node (lf 3691175955) (lf 1008911880586788928) (lf 3691175955) (lf 3691175955)) (node (lf 532537) (lf 7379562416274619760686) (lf 532537) (lf 532537)) (node (lf 123159866671304) (lf 1044925280483049499) (lf 123159866671304) (lf 123159866671304)) (node (lf 729145) (lf 9002749776382260445198) (lf 729145) (lf 729145))) (node (node (lf 14966579351) (lf 900806791724777488) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 138004547862596) (lf 843843) (lf 843843)) (node (lf 3408159) (lf 8560027923010472411158) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 1107986671322202160) (lf 4764803079)) (node (lf 90673421184014633310388236) (lf 8264952078723155656732) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 129757137707210) (lf 972862740790706184) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104396091627) (lf 747672309497905160) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96217938911371) (lf 10940022812) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025331) (lf 138549069316126) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 747682760227078164) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 7305649320498383061004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963857191810515078) (lf 1135017065582231619) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548443) (lf 123156980039726) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 1130522264866586662) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 7305586274501646270484) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368227) (lf 918829986595848208) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 8855392024062220468288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1107994370387132486) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375405) (lf 8707691947592964833302) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 1062950674377506872) (lf 13356032135)) (node (lf 61026184060943) (lf 109961632350236) (lf 61026184060943) (lf 61026184060943)) (node (lf 130856783528078) (lf 738675560435449868) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298240007368016167116) (lf 8707691939896383438856) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3288473613) (lf 918841537910636588) (lf 3288473613) (lf 3288473613)) (node (lf 30239992635415) (lf 7896071249239915102252) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 1071941933398343700) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513849524) (lf 8560117989505461846028) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1261056275651919880) (lf 1135023662652096579) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362575901) (lf 7822320306140008218676) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 118757658394672) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 891794094777827348) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 12214255632) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9298122893429356281928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 1130537662727225452) (lf 15906676901) (lf 15906676901)) (node (lf 3506487) (lf 747687701318516772) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 8560118002699601379364) (lf 1204363)) (node (lf 12416508041) (lf 14227767312) (lf 12416508041) (lf 12416508041)) (node (lf 7047028745) (lf 131955623329876) (lf 7047028745) (lf 7047028745)) (node (lf 16577781959) (lf 5534662808028219293704) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740152582155) (lf 112155286593552) (lf 8560262136579375169606) (lf 24740152582155)) (node (lf 35737416622097) (lf 7084333437505344225310) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704933395) (lf 698139315632504846) (lf 5704933395) (lf 5704933395)) (node (lf 7584211049) (lf 5460875833932270125068) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136283283) (lf 878307492667850806) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 7527082325669036064814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 1071941933532561430) (lf 6510288981) (lf 6510288981)) (node (lf 974905) (lf 8559955861018387841038) (lf 974905) (lf 974905))) (node (node (lf 12684861589) (lf 810733698323546128) (lf 12684861589) (lf 12684861589)) (node (lf 4362592303) (lf 8855337975369133785142) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 1130533261190987832) (lf 1826975) (lf 1826975)) (node (lf 3277079) (lf 9076770943156391444500) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 91264028901414) (lf 4630814725)) (node (lf 11611234443) (lf 8264916049926136627228) (lf 11611234443) (lf 11611234443)) (node (lf 1925323) (lf 747672307484549128) (lf 1925323) (lf 1925323)) (node (lf 15906726059) (lf 675614714117668872) (lf 15906726059) (lf 15906726059))) (node (node (lf 774704907278172292) (lf 878297595318222876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308953267) (lf 9298077834343338311710) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400518164) (lf 1044920335231418382) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507124990184) (lf 8781316788803793485836) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3691175943) (lf 1135012670153392192) (lf 3691175943) (lf 3691175943)) (node (lf 12953526453) (lf 105564793733166) (lf 12953526453) (lf 12953526453)) (node (lf 778323) (lf 1130533259848810532) (lf 778323) (lf 778323)) (node (lf 1007723) (lf 78069889368078) (lf 1007723) (lf 1007723))) (node (node (lf 15100797085) (lf 10603446288) (lf 15100797085) (lf 15100797085)) (node (lf 12953559225) (lf 7822320312737077985344) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 135250333057092) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 747680006079299606) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3342697) (lf 130849266237488) (lf 2617434119)) (node (lf 130303739076749) (lf 8264961085922410414108) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 1062934733338279944) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639725) (lf 9076545756577952743432) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671480967) (lf 810737553727979550) (lf 10671480967) (lf 10671480967)) (node (lf 101716973625493) (lf 8855220876281263800364) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 828747553519894548) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852433461) (lf 8781388846397831544844) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026205551422750854) (lf 963882476215304259) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 7379517383576880857140) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1130533259983028262) (lf 2056395) (lf 2056395)) (node (lf 8389533793) (lf 9076473705580984451092) (lf 8389533793) (lf 8389533793))) (node (node (lf 55528894341157) (lf 11677319184) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 123158187999296) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258181) (lf 1062968269717995608) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 972859988790247446) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4899086345) (lf 3473789) (lf 9076689898154307928120) (lf 4899086345)) (node (lf 91276186993368266130636814) (lf 9298077833243826683932) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7583932489) (lf 76974068727820) (lf 7583932489) (lf 7583932489)) (node (lf 9298226494919463764140) (lf 1044909887320522760) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 1135001675037114412) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 7527172396562072010796) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 738675561106538518) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 891789696731480076) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 1135024762163740739) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 7896125296833490157620) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 129752774836272) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 828743699860488212) (lf 3514795) (lf 3514795))) (node (node (lf 10847144912193109418018) (lf 963875879145439248) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259987013) (lf 138551887888456) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 1130537662861443182) (lf 7449944167) (lf 7449944167)) (node (lf 3506491) (lf 7969741127546529169444) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 90164517273636) (lf 90119)) (node (lf 11745419399) (lf 918844280247222288) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745223) (lf 8855446073854818779212) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 5460866824533992112136) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 89620666875920) (lf 1044943972181000260) (lf 1138699)) (node (lf 131404458746023) (lf 116558702215196) (lf 131404458746023) (lf 131404458746023)) (node (lf 7584096329) (lf 137998105083916) (lf 7584096329) (lf 7584096329)) (node (lf 1648379043718676526) (lf 7969885227341442498568) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 14161436819) (lf 918829992434565166) (lf 14161436819) (lf 14161436819)) (node (lf 135802505339063) (lf 8265060173910305767468) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 137998776008726) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259766) (lf 8707754992490189996044) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1302683) (lf 15033172035) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 116560312827956) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 135250333057072) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 9002839851673342902292) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 7969885242734605287460) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 16107044880) (lf 15637717129) (lf 15637717129)) (node (lf 128107668906121) (lf 131956428636256) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960349040712) (lf 7969633025762309292040) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217707533) (lf 131954482479120) (lf 9076861042636729712710) (lf 42334217707533)) (node (lf 62125695672337) (lf 7527091324072197799966) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 1130494775464869902) (lf 14430134419) (lf 14430134419)) (node (lf 7584210993) (lf 9076437672385918910476) (lf 7584210993) (lf 7584210993))) (node (node (lf 954848892909928580) (lf 1135007172595253302) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655861) (lf 7084369475098456277038) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509781) (lf 90170355744804) (lf 123709622509781) (lf 123709622509781)) (node (lf 958553) (lf 738668407435853838) (lf 958553) (lf 958553))) (node (node (lf 1302559) (lf 1008892084880637968) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 8265096208204882935862) (lf 12953575607) (lf 12953575607)) (node (lf 15101321433) (lf 108862053597252) (lf 15101321433) (lf 15101321433)) (node (lf 3375389) (lf 9076897043945958047764) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 9076861025044543668262) (lf 11074117765)) (node (lf 1417261) (lf 8264925057125391384604) (lf 1417261) (lf 1417261)) (node (lf 6241755205) (lf 137997836484616) (lf 6241755205) (lf 6241755205)) (node (lf 59930564993069) (lf 8559964864919107715080) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 918828892453707908) (lf 918841536836894748) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64325255864357) (lf 8855401012569777553438) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 1098963530759962638) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986896947) (lf 8559964867118130970636) (lf 7986896947) (lf 7986896947))) (node (node (lf 100615985488019) (lf 13087801408) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 8265060175009817395246) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 137999849750566) (lf 1810643) (lf 1810643)) (node (lf 8389566573) (lf 891790796243107854) (lf 8389566573) (lf 8389566573))) (node (node (lf 123158188507292) (lf 918828887084204048) (lf 123158188507292) (lf 123158188507292)) (node (lf 680003) (lf 7822338327135587500096) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1130531063107223622) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 82467935879190) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 1062968266563715120) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 7822284264148849655836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845511) (lf 1130537656016338952) (lf 16040845511) (lf 16040845511)) (node (lf 139104396091597) (lf 1044909887320358920) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 26939175854093) (lf 783720904101576748) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759972) (lf 7896017206044386557996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 1130512368053829652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 134706483601589) (lf 891789696731316236) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5972877321) (lf 1135019264605519939) (lf 5972877321) (lf 5972877321)) (node (lf 1400987) (lf 7527136372163099492404) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 1130538757541249062) (lf 6510321741) (lf 6510321741)) (node (lf 7584096321) (lf 8707601874500905631764) (lf 7584096321) (lf 7584096321))) (node (node (lf 11611185285) (lf 954862082686615568) (lf 11611185285) (lf 11611185285)) (node (lf 12027736550504384708614) (lf 8855355999663247949896) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 1071984265065775208) (lf 7852564549) (lf 7852564549)) (node (lf 3375413) (lf 9076689879462610255894) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1062939679261065252) (lf 1204357)) (node (lf 100617059360903) (lf 13422362640) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028805) (lf 138552156323916) (lf 7047028805) (lf 7047028805)) (node (lf 16040927463) (lf 630578717843881992) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 107213926793232) (lf 1107994367903711300) (lf 11476770955)) (node (lf 1071952929991475342) (lf 138548935098396) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513271053890715720) (lf 972862741059141644) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 132507192058031) (lf 9002902895471056437256) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190509587) (lf 11678277678) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 117659287601196) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 891797948437413910) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 9076842996352382992396) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 33537050976269) (lf 16107462768) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091061) (lf 9298167918430513791028) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 891813891691561016) (lf 6510338079) (lf 6510338079)) (node (lf 3195149) (lf 1062930883168206868) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 8560262117887677497380) (lf 2483101701)) (node (lf 127554490237064) (lf 6715326497336932417564) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044953874296258696) (lf 10402881584) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388489) (lf 6789068426640514777096) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293049483) (lf 286736) (lf 9076861052532334362712) (lf 95118293049483)) (node (lf 11216124835161333661712) (lf 100066161770526) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 64327403610181) (lf 1130504671069667342) (lf 64327403610181) (lf 64327403610181)) (node (lf 925801) (lf 666609713886167052) (lf 925801) (lf 925801))) (node (node (lf 954862087519248516) (lf 918841539252813888) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362543157) (lf 8264961095818015064110) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687700) (lf 891802896575283236) (lf 123159866687700) (lf 123159866687700)) (node (lf 7852466233) (lf 7969732108252646506510) (lf 7852466233) (lf 7852466233))) (node (node (lf 10551960982613777399822) (lf 783713199668314128) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 117659958689846) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 127553751547972) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 738672806824542230) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1044936275599491120) (lf 1006706695)) (node (lf 59926403915789) (lf 7379508363183486566428) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 137997836648456) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 738665108900970504) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961376916589078724614) (lf 1134996726765027356) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93091568025198314593222676) (lf 123155906297886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364884) (lf 698140415546802196) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880275) (lf 738667307924226060) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532423) (lf 954873077803057219) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 8265096203806836424750) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 891803996086911014) (lf 1827027) (lf 1827027)) (node (lf 1139548161054703804) (lf 675621311187435540) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 319523) (lf 11543085072) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 112163071557696) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1130534361642156102) (lf 1925283) (lf 1925283)) (node (lf 3260711) (lf 828744799372115990) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3277175) (lf 891813885987291192) (lf 13355835527)) (node (lf 26941189316623) (lf 7527172387765978988572) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783528134) (lf 698139315498287116) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127590573) (lf 7305739390291907379208) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3288473615) (lf 900814488306475052) (lf 3288473615) (lf 3288473615)) (node (lf 31339772698647) (lf 8264961094718503436332) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 1130531059751780372) (lf 122610110881991) (lf 122610110881991)) (node (lf 134705544077493) (lf 1107962482066325516) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5973155861) (lf 13691805772) (lf 5973155861) (lf 5973155861)) (node (lf 1548349) (lf 9298023803242437673012) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 16844881968) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 9076545763175022510100) (lf 3195139) (lf 3195139))) (node (node (lf 15369281669) (lf 918834384642424848) (lf 15369281669) (lf 15369281669)) (node (lf 127008023060679) (lf 9298113886230101524552) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 1108013062084804712) (lf 16443580645) (lf 16443580645)) (node (lf 3522869) (lf 9076861016248450646038) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 828752495953510436) (lf 1204359)) (node (lf 12416508069) (lf 13690830864) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 9298167936022699835476) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 8707493781512778776584) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 105564055535632) (lf 1099005860212703300) (lf 13624500363)) (node (lf 35737416622125) (lf 8855211861385427648542) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473472743178256) (lf 1071941932861472780) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 1080995317913796782) (lf 9076770936559321677832) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801187861) (lf 1135006073083625524) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 131952938975276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1130531059885998102) (lf 5973401673) (lf 5973401673)) (node (lf 7986913337) (lf 6789068429939049660430) (lf 7986913337) (lf 7986913337))) (node (node (lf 10478164998020038606860) (lf 16912449603) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9298023808193998979228) (lf 9298023804341949300790) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321375) (lf 1044936279022436408) (lf 15101321375) (lf 15101321375)) (node (lf 3244303) (lf 7969885233938512265236) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 9076843009546522525732) (lf 4630618117)) (node (lf 1400875) (lf 7084324429206577840156) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 698139315229851656) (lf 1679563) (lf 1679563)) (node (lf 1080992019110461640) (lf 8559955857719852957704) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093893) (lf 774708756574732316) (lf 9076897090125446414440) (lf 112710479093893)) (node (lf 12148170899) (lf 7896125284738862252062) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 1130512367651176462) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 7969660049559096819724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080563207) (lf 1008913531800387648) (lf 2080563207) (lf 2080563207)) (node (lf 106115288719541) (lf 7896071250339426730030) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 1044925283906158628) (lf 778333) (lf 778333)) (node (lf 7047159865) (lf 9076536752677232869390) (lf 7047159865) (lf 7047159865))) (node (node (lf 12819095695) (lf 918821190502694928) (lf 12819095695) (lf 12819095695)) (node (lf 4362543153) (lf 131953610063926) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 130852286480452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 8781388851895389683734) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3211625) (lf 108856349327408) (lf 1543626759)) (node (lf 90673421238059478307651596) (lf 9297969746852769595420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 120960038027404) (lf 1130522262853320712) (lf 120960038027404) (lf 120960038027404)) (node (lf 132507057873101) (lf 7305658325498614562824) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671480971) (lf 10469531676) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573477) (lf 7084333445201925619756) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 1130494775867523092) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 7969732107153134878732) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419851410) (lf 13422362691) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056381) (lf 131953073193006) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1044926383417786406) (lf 1728715) (lf 1728715)) (node (lf 1024113) (lf 7969669061156398088212) (lf 1024113) (lf 1024113))) (node (node (lf 1400995) (lf 954858784151683088) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 9298113881832055013440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1130538759688732742) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 9002839852772854530070) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1107986671322300472) (lf 1122313)) (node (lf 25841409253391) (lf 7822338307344378200092) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783495310) (lf 1130493675819008012) (lf 130856783495310) (lf 130856783495310)) (node (lf 9298240007368016167084) (lf 9002839845076273135624) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3288473609) (lf 1008900885470511148) (lf 3288473609) (lf 3288473609)) (node (lf 65424633159703) (lf 8855301941074556616748) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1098963531162615828) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 8707691942095406694412) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261056277933637652) (lf 14228414548) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4094074925) (lf 8265042163909842763828) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 138003205521456) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 972858889278455828) (lf 3326211) (lf 3326211))) (node (node (lf 30239724199943) (lf 900825483422728208) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646665) (lf 117661166649416) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1108015261108060268) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 6789149506826970382372) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 8707691955289546227748) (lf 1335435)) (node (lf 15637880999) (lf 1008923970718318608) (lf 15637880999) (lf 15637880999)) (node (lf 99135754527523827993837576) (lf 138552693194836) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577781927) (lf 639585917098639368) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888523) (lf 112163272884240) (lf 9002983994349209714758) (lf 24740957888523)) (node (lf 62126769446959) (lf 7822230222052832739358) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 698140415144149006) (lf 14430150867) (lf 14430150867)) (node (lf 7584211049) (lf 6051171644292049518604) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516339626117) (lf 900819991971561526) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 8264952088618760306734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 1130534358420930582) (lf 5973385289) (lf 5973385289)) (node (lf 7986815065) (lf 6051207674188580175886) (lf 7986815065) (lf 7986815065))) (node (node (lf 14832345237) (lf 819740897712504848) (lf 14832345237) (lf 14832345237)) (node (lf 4362592287) (lf 109963377180726) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1071957876786708536) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 9003056024455457079316) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 891803990382477350) (lf 9463472261)) (node (lf 15772000427) (lf 94568469331996) (lf 15772000427) (lf 15772000427)) (node (lf 1663115) (lf 747682759421771784) (lf 1663115) (lf 1663115)) (node (lf 16040943819) (lf 6789077433839769534472) (lf 16040943819) (lf 16040943819))) (node (node (lf 918820095354028164) (lf 810737553593761820) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16308920467) (lf 112160789856286) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771155) (lf 1130531059349127182) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175186156) (lf 9002677717688710758412) (lf 16175186156) (lf 16175186156))) (node (node (lf 5838921751) (lf 1135012667535679552) (lf 5838921751) (lf 5838921751)) (node (lf 105565532897460) (lf 7527172397661583638574) (lf 105565532897460) (lf 105565532897460)) (node (lf 1007711) (lf 1071946881670430756) (lf 1007711) (lf 1007711)) (node (lf 2072827) (lf 972855590743572494) (lf 2072827) (lf 2072827))) (node (node (lf 15101075615) (lf 783720896249823248) (lf 15101075615) (lf 15101075615)) (node (lf 106115624304824) (lf 7896107289032050409536) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 138005219033156) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 7305658333195195957270) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3195245) (lf 135247849619504) (lf 4764917767)) (node (lf 846771849111306380) (lf 9297978754052024352796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129757137707148) (lf 1130533257969762312) (lf 129757137707148) (lf 129757137707148)) (node (lf 130307900154029) (lf 828737101985349640) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222791) (lf 819744752982736926) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025317) (lf 95669054717996) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 1130504671472320532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329169461) (lf 9002749775282748817420) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1543675913) (lf 1008918479804039244) (lf 1543675913) (lf 1543675913)) (node (lf 2056383) (lf 7527091336166825705524) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 1071947981182058534) (lf 1663131) (lf 1663131)) (node (lf 8389533761) (lf 738671705970737172) (lf 8389533761) (lf 8389533761))) (node (node (lf 10773348923200854310916) (lf 819754091852234768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736550504451858498) (lf 9298239982621621616704) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258149) (lf 1071975468972752984) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 1044917583901917206) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205138888510980100) (lf 3506557) (lf 9076770962947600744504) (lf 9740205138888510980100)) (node (lf 91277957943850287122169870) (lf 112160655638556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167980561) (lf 137998104920076) (lf 5167980561) (lf 5167980561)) (node (lf 9298240007367613317292) (lf 1062924286098440200) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 1135001672419401772) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 8265042159511796252716) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 747682760361295894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798700558169410289718) (lf 972854491232108556) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 237595) (lf 14362001475) (lf 237595) (lf 237595)) (node (lf 8389107757) (lf 8265060178308352278580) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 138004547862576) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 7305739396888977145876) (lf 3547567) (lf 3547567))) (node (node (lf 10847144907794593103878) (lf 1008911876090232848) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 7896161338824648720460) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 1108016360619688046) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 8560036937906308562980) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 891802890870849572) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 963880277192015888) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 9298167931624653324364) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 5534653800828964536328) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 107212852920336) (lf 1062958370958917700) (lf 1006739467)) (node (lf 131403384938639) (lf 117658213859356) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510157841) (lf 891797947766325260) (lf 6510157841) (lf 6510157841)) (node (lf 16175194347) (lf 8560181037701221892104) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 918841538044854318) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8855355984270085161004) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1130504671606538262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928128694) (lf 9002902897670079692812) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1269907) (lf 15033983072) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 8265105214304626065460) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 138005219033136) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 891794094777991188) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3457357) (lf 8560181053094384680996) (lf 1089541)) (node (lf 15637880969) (lf 16912449552) (lf 15637880969) (lf 15637880969)) (node (lf 127557845983430) (lf 138553498501216) (lf 127557845983430) (lf 127557845983430)) (node (lf 132506789404873) (lf 8707502788712033533960) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217805837) (lf 138546786885648) (lf 9076870049835984470086) (lf 42334217805837)) (node (lf 62126769446929) (lf 8264961087021922041886) (lf 62126769446929) (lf 62126769446929)) (node (lf 16309182611) (lf 85221681004558) (lf 16309182611) (lf 16309182611)) (node (lf 7584194665) (lf 5534689831825006821388) (lf 7584194665) (lf 7584194665))) (node (node (lf 954862087519248530) (lf 12215148598) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825655861) (lf 7379517380278345973806) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764553) (lf 137999715532836) (lf 119311441764553) (lf 119311441764553)) (node (lf 958521) (lf 6789140487533087719438) (lf 958521) (lf 958521))) (node (node (lf 10551816850382935736334) (lf 1134992876326060048) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 116560447045686) (lf 12953575599) (lf 12953575599)) (node (lf 15101305049) (lf 138001997414468) (lf 15101305049) (lf 15101305049)) (node (lf 3391773) (lf 6125057705276382412822) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 101159633616944) (lf 11074183301)) (node (lf 26941055082509) (lf 8855220867485170778140) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315497029) (lf 828747552714588168) (lf 7315497029) (lf 7315497029)) (node (lf 68727060930637) (lf 8707538817509052563464) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 954852741669879836) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 9298122870339612098590) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854716114) (lf 1130537656418992142) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16577896691) (lf 8707538819708075819020) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532435) (lf 918844280247222307) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007679) (lf 8855355985369596788782) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 1130504672680280102) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 9076770939857856561166) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15033958558) (lf 963864884028997648) (lf 15033958558) (lf 15033958558)) (node (lf 1630403) (lf 7896125303430559924288) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1062958374113345606) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 972859988790083606) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 1108004263508508720) (lf 13355786375)) (node (lf 1062952877763625100) (lf 7896071240443822080028) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966907023) (lf 1107970729612066824) (lf 14966907023) (lf 14966907023)) (node (lf 139104396091565) (lf 1062924286098276360) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1140973581) (lf 878297596391964716) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 8264952087519248678956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 972862741596012564) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461525) (lf 972854491231944716) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5973155863) (lf 13690830883) (lf 5973155863) (lf 5973155863)) (node (lf 2056363) (lf 7822284277342989189172) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 101165472088112) (lf 6510321693) (lf 6510321693)) (node (lf 1729450434148171840) (lf 9002749779680795328532) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 15369347237) (lf 1135006070465789968) (lf 15369347237) (lf 15369347237)) (node (lf 14430052551) (lf 112163608428616) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 1130534363923857512) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 9076770944255903072278) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1071946878650023972) (lf 1335429)) (node (lf 127005875364007) (lf 1008918473160097808) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899512329) (lf 8265105231896812109908) (lf 4899512329) (lf 4899512329)) (node (lf 16577798375) (lf 6789032397843495747592) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 95668450738192) (lf 1044953867785797700) (lf 13624254603)) (node (lf 1071961176664260750) (lf 6420241643651337650206) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513262256455483408) (lf 1044920335097200652) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 16175194287) (lf 9076689871766028861448) (lf 16175194287) (lf 16175194287))) (node (node (lf 3557007381) (lf 11677491246) (lf 3557007381) (lf 3557007381)) (node (lf 135801968418967) (lf 8855446056262632734764) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401685) (lf 1130512368188047382) (lf 5973401685) (lf 5973401685)) (node (lf 974965) (lf 9076861010750892507148) (lf 974965) (lf 974965))) (node (node (lf 10478020865789331144716) (lf 16107044931) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12684992669) (lf 123157382692916) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 1130512370469748792) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 1071938082557165588) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 8707836070477622345764) (lf 4630585349)) (node (lf 1044936279761125512) (lf 7526983236581629083676) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044953874296258696) (lf 698134917183275016) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175145189) (lf 666607516205088776) (lf 16175145189) (lf 16175145189))) (node (node (lf 112710479093899) (lf 1335312) (lf 9076897081329353392216) (lf 112710479093899)) (node (lf 1466419) (lf 7527136360068471586846) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 85221681168398) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584161841) (lf 6789068428839538032652) (lf 7584161841) (lf 7584161841))) (node (node (lf 1237015) (lf 954868679756505152) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 9297978763947629002798) (lf 4362543157) (lf 4362543157)) (node (lf 119311374647496) (lf 1130512369127571492) (lf 119311374647496) (lf 119311374647496)) (node (lf 860249) (lf 8560027918612425900046) (lf 860249) (lf 860249))) (node (node (lf 10671546511) (lf 819741997224149008) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 8855446061760190873654) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 138004279394372) (lf 827427) (lf 827427)) (node (lf 3522845) (lf 7305649325995941199894) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1062950674377408560) (lf 1543577607)) (node (lf 90671650296583557193433100) (lf 7527082315773431414812) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 891797947497889800) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016824881924623630630988) (lf 6789140484234552836104) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9961448974183116652550) (lf 1134992876326379548) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 9298239963929923944478) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716052) (lf 1130485979774369812) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16577880243) (lf 6789140486433576091660) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782210711) (lf 963880277192015907) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 8855392014166615818286) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1130512369261789222) (lf 1827019) (lf 1827019)) (node (lf 1139548161054572732) (lf 6789077440436839301140) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 417827) (lf 864786790262095888) (lf 417827) (lf 417827)) (node (lf 97926681115943860034904130) (lf 7896161332227578953792) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 1098987171132375110) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 7305739397988488773654) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 972878680487919672) (lf 11208417415)) (node (lf 61026184060967) (lf 7822320292945868685340) (lf 61026184060967) (lf 61026184060967)) (node (lf 122059348295822) (lf 1130484879725854732) (lf 122059348295822) (lf 122059348295822)) (node (lf 130307497500845) (lf 7969822176946659196936) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175837705) (lf 918828892922937388) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424767508519) (lf 100067101294636) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881943) (lf 1062934734143586324) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980628) (lf 828739301813977100) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5973155849) (lf 963886874261880899) (lf 5973155849) (lf 5973155849)) (node (lf 4362575925) (lf 105565196386356) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 108862053597232) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 828743699055116308) (lf 3219847) (lf 3219847))) (node (node (lf 99517413499013) (lf 963870381587218448) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909063) (lf 116561655005256) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 1130538761970434152) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 9076870023447705403414) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 7305739405685070168100) (lf 1335431)) (node (lf 11208532105) (lf 963886874261880848) (lf 11208532105) (lf 11208532105)) (node (lf 7047159881) (lf 123159530176596) (lf 7047159881) (lf 7047159881)) (node (lf 16040911047) (lf 9076428662987640897544) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 109955995164688) (lf 1108013059601662020) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 9297933719155262193694) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 1098963530625744908) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 8707908112678497615880) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 1135006070465912884) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 138550008840236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729175) (lf 1062934734277804054) (lf 729175) (lf 729175)) (node (lf 974953) (lf 666610814739972110) (lf 974953) (lf 974953))) (node (node (lf 85837127663780156267462668) (lf 16913031292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 1130531062167699512) (lf 1827031) (lf 1827031)) (node (lf 3408145) (lf 8560181044298291658772) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 9076861023945032040484) (lf 2483200005)) (node (lf 3154485291) (lf 7527046286976412385308) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 698140414741495816) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 8707529810309797806088) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 878296495806578716) (lf 9076870070726705397868) (lf 112711552835717)) (node (lf 16308936883) (lf 8265060166213724373022) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 972862741193359374) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124990184) (lf 8559955859918876213260) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3691241495) (lf 1080969474624847936) (lf 3691241495) (lf 3691241495)) (node (lf 12416639157) (lf 8855301942174068244526) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 1044925281758674980) (lf 761939) (lf 761939)) (node (lf 1024123) (lf 747675606690611214) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140077751713934) (lf 963857187447488528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 138550679928886) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 134150821412932) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 9076536757075279380502) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3228009) (lf 118753161936944) (lf 2617368583)) (node (lf 90673421238059478307602444) (lf 98966515908636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129756131049612) (lf 1044920334828765192) (lf 129756131049612) (lf 129756131049612)) (node (lf 132507057873069) (lf 8707610875103090622472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222795) (lf 774708756708950046) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573461) (lf 7527055302971760164908) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 85222083657748) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566549) (lf 8560027917512914272268) (lf 8389566549) (lf 8389566549))) (node (node (lf 963870385950048390) (lf 13423370312) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 138550143057966) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1130531060959739942) (lf 2056403) (lf 2056403)) (node (lf 1024097) (lf 8559964871516177481748) (lf 1024097) (lf 1024097))) (node (node (lf 1466531) (lf 963865983540641808) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 116561118134336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1044953871208480856) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 9076626829067826954262) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1140924423) (lf 3416479) (lf 7969885253729721565240) (lf 1140924423)) (node (lf 34637770711055) (lf 7896125283639350624284) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978770662473870) (lf 747682759690207244) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8855504637150434525356) (lf 891787497708224520) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10035244958226898321416) (lf 1080958479508570156) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93694038668630720082395158) (lf 9298023798844391161900) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 1107970730417373204) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041811574325428) (lf 9002839847275296391180) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1261056277933637640) (lf 14227767363) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4094074909) (lf 109963242962996) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 127553751547952) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 1044916484390125588) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 918839882200645648) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 123158724870216) (lf 4899528773) (lf 4899528773)) (node (lf 1099008067021611172) (lf 1130538762238869612) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3391803) (lf 747687702660694052) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 891802890871013412) (lf 1597579)) (node (lf 15637733513) (lf 1080981565829988368) (lf 15637733513) (lf 15637733513)) (node (lf 128107668906183) (lf 123159664394326) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 6789041405042750504968) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740152582149) (lf 117658683621392) (lf 9076770970644182138950) (lf 24740152582149)) (node (lf 62125695688721) (lf 9297969747952281223198) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309199059) (lf 1130485979371716622) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913457) (lf 639588116121894924) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670533) (lf 1008906383028650038) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 8855247898978539700270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729173) (lf 1130537656955863062) (lf 729173) (lf 729173)) (node (lf 7986815033) (lf 675618012652552206) (lf 7986815033) (lf 7986815033))) (node (node (lf 12684861581) (lf 864776894657298448) (lf 12684861581) (lf 12684861581)) (node (lf 4228309039) (lf 7896125297933001785398) (lf 4228309039) (lf 4228309039)) (node (lf 794719) (lf 1130534360702631992) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 9076843000750429503508) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 1107976775717486630) (lf 10000343173)) (node (lf 11745452171) (lf 6641611578635998052380) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 747672313188892680) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 675614715459846152) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891447050372) (lf 900805692213190684) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 9298113863140357341214) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307530389) (lf 1062934733740933134) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175186152) (lf 675616914483101708) (lf 16175186152) (lf 16175186152))) (node (node (lf 30238650327059) (lf 1135014321366990912) (lf 30238650327059) (lf 30238650327059)) (node (lf 516157) (lf 8265042160611307880494) (lf 516157) (lf 516157)) (node (lf 680011) (lf 1098968479434702884) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 1044913185855242254) (lf 2056435) (lf 2056435))) (node (node (lf 15101075613) (lf 819749693805658128) (lf 15101075613) (lf 15101075613)) (node (lf 565315) (lf 8855337980866691924032) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 972886381565771846) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 8560036930209727168534) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 1044943972181000240) (lf 4765048839)) (node (lf 1062952877763674276) (lf 100066027552796) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040681671) (lf 1071941932593037320) (lf 16040681671) (lf 16040681671)) (node (lf 139104396091621) (lf 74771354484744) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745353871) (lf 1134993975838007326) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025301) (lf 7084360466799689891884) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 85222083821588) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 112434676543674628493180980) (lf 8560036924712169029644) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3825393685) (lf 1080976071694614604) (lf 3825393685) (lf 3825393685)) (node (lf 1466539) (lf 8264961099116549947444) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 1098969578946330662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 925793) (lf 738671707312914452) (lf 925793) (lf 925793))) (node (node (lf 10773348927598900822020) (lf 864790088797028368) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027664485213765386246) (lf 131954281152576) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852630117) (lf 1130537661385048152) (lf 7852630117) (lf 7852630117)) (node (lf 3178801) (lf 1062931982679834646) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13490004103) (lf 3539325) (lf 9003074058645175894072) (lf 13490004103)) (node (lf 96218744414351) (lf 8265096193911231774748) (lf 96218744414351) (lf 96218744414351)) (node (lf 7584096333) (lf 828747552983023628) (lf 7584096333) (lf 7584096333)) (node (lf 1957999) (lf 1071931485487398920) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 11544059948) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 109962706092076) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 1130494776001740822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 1062926485121695756) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 253979) (lf 1135030262339436640) (lf 253979) (lf 253979)) (node (lf 8389107741) (lf 112162266251316) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 130852286480432) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 7969822183543728963604) (lf 3178761) (lf 3178761))) (node (node (lf 10847144912192639614982) (lf 1080969471201902608) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5973286983) (lf 8265096220299510841420) (lf 5973286983) (lf 5973286983)) (node (lf 7047274567) (lf 1130538762373087342) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 9002758795676143108132) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p33222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18928d5c071235512fe25f855e88cf119c2af521b878e01c427d83f290bb019c041447590e62172238c4710a9e11d23c8c8710f21218e4358862a4331f1c154515f839a457a90bc1af02a51fd644087f5069548562788706a3ab07348ea5213a25a071c908c5930b51483e3638702a41b17ac31b86b50ced482e2d583e0a4130bb48ed51cf807e020a267c4c50a65132e2658545099d472e02f91caa367017c8e791768edb0e0c12e42018c16017c0e683c1010e09b48d987750ee61db43fe884b10e6207c3e7879307c608040a080caa40f182c02f83c10656145c8ed91c707c5481606787951031480e2aa854f09f947ae8cb83ab06be0a22406c80d10e6017c8f5515f83fa0aac3e3d15f0f8d480601e80828b5f16bc2d582d985da07fa168c2d905a20daa8e5d1cb238e45de0e69176a3ff1b3c38251fd89a21c1a8fdc199038146ae30883c7083e46aa8fcc6690d7947de2e285c7004947d61e082f5236e476c8e3d1c7103947ce2cb855ea39f473c3e85131878e183c20f9130a3e3180c1f051ef8d960daa8f6c5ab22b547ae40b9172a3d3073402891778c1245da8f3c3bf005e0f528f2c4d105d6055a8f1c2450ced4786305915aa3bf1e9c3d951dd84820daa8b2d1651019476e0e6860b03fd4766303915aa3af0ed415551d584da07f28e9c3c1039a182c0ff83e305d6134438451d1903a471c0fe51cf8ffa207c8b951cd8332010c06251cb8782181c26983e2a39343ac40b51c790961f3a277c5c90d2913ae27784eb0abd47161f0915110a5470e13781fca383172437751bf877e179425683d48a0b1e1c3fe881f07c10f7e1e083de8a07140c2a68504a37b12bc1ea51bb8a660f9c29651b9808606648bf51a585ea46928dbc60709b60f8a3c2c84b0f090c7630d806707e50c6e18d8357063946d601e9184a36701540438006a287072c8a151b18dde0adc33e51a5839a46928d7c1cd04da07f406591ad8f961e564358794a35713cc1f951a9801a00240a851a78012054a8d2c60100b607fa3cdc8650f3505662cb83e709f905560ac801502a91bde21a846e8de703ec091467d8dee16ec37946798cfa16e433c51a390f61f5e43387d697ab1b6436d8bd4a34311d4236809301c1467e11b827ca33b0c4c185822aa33718dc34a5199811602ea109c3ad075e084a8cbc3ab062946562e88024a32703ec0a951918b6e16e434a518f814a29e242dc7fd10b52056438881507c107760e58033049a07728c6c0fb0251462e36091898c6e19ea8c3c08b01c1461604580be8e171b1c37a47078e0e170c385518383a6460630e8212a1f70e9c87d47f190de1fc211dc25f04ce08ec05e517f811602f28bec189030602f28bdc49f0da545e60ea823b0049456e029915aa2ef0bbc0ff5175802e174a8b9c60b07c30f041f051718782017c1f1516f85660daa8b6c35306ca09728b5c1d30c32174a8b4c84f0efd459e2c9846e9c2f01848a04a1981e603d470b49e79432279c36b89e494331b6436d8a188f7f01f43df916590e61e023f1c86b0fc5458e31281fd22c3213c4294831909620c28afc8710fbd45768a8882aa2b70f041f0807d102a21c43bf515988361004628515784720a2243cc879107321bc41c51558ba61cfc366855e87a70efc1e95153806600ec75843dd87820f728a8c8711029453e2a5855d08a945360e581dca297018c04151458e7e45128a4c3bf0bb610341e951478f1e1f028a2c6c90abd450e16185dd006e077a8a0c2390122038289fc6eb0e9d031607d81248183030400580c4a27b05fc1d08137035544ee37386e10ba544e62c7817f027206a489bc4e10ef21ed289ac75518491d765ed8c250eba309a3a8c5830ea104b639e874f0ea21b1c2f885d2824f049c006812c8edf001c3b7876c8f4321bc3d051338bba0772898c4f107e544be1899116a25b071c2bd81c0a2570aec1b5512985660c5a893c1af01c2006c0a95125871a0e440f85123883e1afa890c0fb02ad447e24e855e998715f42af486190e22182660ccc31982157a88ed11910a920464258810a23706bc0a8801b01c1446643987bea22f1b1c384511585820cf2889c0fd06d51f1607d804705c204a23bbc7770f89025e0c48096a223185c30f828aa21f15dc886c43508a9442e0f28024a213074c109510787020ef2882c10102a1440e07d8150a20310d423950ff81be0a3a87ec11f0232009287dc239051d43e62be84c8a1ef074c30f8212a1eb0e0c1de478f90d61e3a42fc86b10bd43ce36386ee8fdb15dc22a477d8efa1fb2878c57921df0e34876c73d0ea143ae439880c907b220441e47d590ee1f52874c63308611de63bc8840a1cf204442587c2a1cb0e0c86650e38fd221bc3d450e1901a21cc42a4b33853e2cca86fc2a7053a274286ec7e910de21e286dc239051543663078634a1af08e433781e704bd43562db8704a1a71dec43e50d18c2a1c12867c1d503ae0daa866c23904c542fe1cc90bea19720043d3c8770f4d43260f1838904b9431e16588010fcf21dc3f350c587920f2c2af50c38a1a126425b42cf859e08e41c4836aa18305f42b98192a17f0ac417c484f90e21f1a403c77d100d1dae3b5884f0b691f7643387dc8fb722043ed50bd81f6009243ac87710e91ec644087b08f7321343dc477b8ef61eb23cbc7a710ee1e5a85dc43b08d9) (ReplayFast.packedGroup 6 0x182c42487cf103a0f94802813901a11f1e803826d0d660ed43e34fab9f5e3eac7d38fa900b2182c076826d0d66253a91dcfad039d27be09c89ee9f5b00c4033913307e617e47d68055240248ec92e80ed010e491c903c26d240d47ae07680d093a3405c7d78ff905da401c076826d13d647ac4e8526f80b249bc7d34fb19f623eac39a8fb2a4e33e9c02b8faf24df47d47d4526d85da34da935c08f017949a615a8106a4cf405c1fb9014a4cb183c90752638572041a92fc5ab07a5001e3ca80069f5b3ecc2068faca41700d42ff826b1ec347241f14edb8ff6203a768c06722653b2e15e8106887310e404b4d2f9a5a34bc2af49e186be0c7a3c9c44907a509c690583d2806300c410f914b00c600340ab82eb02a609c4899803f007a1e4c69b8f23019a2784502859b0ded1e4e7958ed301ce1e4a138c063006244cc8a5803d001a054c0d2878f00c6087c138478f9e560fdc7944271819a09c41fb90051fee182c0684031a29600f4013800d00c6054c0ab81a505d6497c76d80311e5e3cac74e8f290bfe09ac875885524ae1ac479240319db6018c8a5803d001a054c0d2815705d6497c01f878f019a166c89386f70061033607680e71d9900c603182eb24be34dc02c8a0513c20c4c01885ff07c220648a8879510a603340438ecd1da227d6358925693c33b2c2248ff68f1f009c8138ed3203e3d840738087089209ac407878f0152043c4f0833705660b8c80b8381066627d276dc063229600f40068153034a055c175925f004e0fcc89f92550bf23b6c7978e9d1e623ca434e826b24c3438492b4edb80c60bac92f926101ce3b5c7658edb1da2015c0ff869d22c3458492b526180c60bac506925fa4a64974073808724be073e0e79027081a407a92fc3f3227e17e4923805703fe1f2c3ca80cca4bb3b5c2068ed0a4b7495c2ed803910aa43ac1ea522380ae488a92cc60103f9495e2ed8624a4ab185c1f952539e5e103479452479ffa10347fb523ba016103480251ad8bfe1ac41f0915d0925034602b826d03fa46b406851d18d621a948184d37a2a634ce8e3917a929f0ed48af48bf8c12457a3e3c2ab0f8e07e2138cf2b1da6021c7fc900704da015c3c980cf01f61e540ab87cb05d607e2135c4492291073e20083f72045063602c91f481f347448a94031878204bc8058f2f1a6634dc81a8ed71ec60164303808700620f8440c881f0f2a033c066826b04e206940a980f90eea073c4a784d903561ecc3c4836d031a068c45f522f8a9a15542374793a00e3cac7fc8f611da6073413680570062021c06787930f2a1f2c0fc81fd05d616cc0ab80f90edd482635a8634a40f033c8d681fca3eb454c30591d384da474640f87d103f9449e2a19126a37b167429851b7a00e1ac481351af8b261bda8b1c8630d0144fe30f83f2a26718441f951278a8e11ba88dc05f23a542fe862922e84030394100488180ae46ba43bc043248d21ce300916290e3180c8e8486f8a46481a436c069223521ae034912690cf01bc91d4865809a488a428c05123a916be02d85ae909b017c8fa484b878246da424c05f2411211e0e59132908b1cf489f419382fa064a0d3c17f034d06b60bf81ac8e8f1cdc3a341e1839607820efc1cb03bd06560be8194832f05f40cb418f82fa063a0c8c17d03210f3e1df83ce87a30efc1e843d7877e0f5a404c323217d06ae0bf81aa835305fc0d441f9839a07e21f1c3c107c507f60e681fc83f707340fd43e587820f923fec41123791eee40487ba8f5f20243d747a3909a1e8a3bac7fd0ee91e1e3fe87868ee7212c3b9481d909620723b8c8670ee1209e43388268f33219c3cc482190de20823f4c86f0fd11fde43b87f68f1321dc3c4482390ee208a044c88101111fbe44087ee905f219443647fb90d620ba3c6c8730f191da643887688b6b21442da4541909215023fcc8470a811fde422854086971fec1a5478b8ff20d2a3c4c7f7069502263c480888ee31e2c04440078ee2001a3b4c769000d1dce3b980068eeb1dd400351f18b9219d28edc05923e145ee02f91da863b0f1c18e421383a6084a8b9c73f22f507762f181dca2a7017c8b95125806e454a3a8c73d0ea11d3e0e89124820f061c08346d38e7e1b4a121c1d50485068e0c181a283e307440f846418e8219023a6c73d0e9d1d2e39e874c89531cf43a543f3878e0fca15fc1d7057d0f2e1e584a8836f06140db47538e7a1d4a90dc61b243543de03990f6a4a3016402f8f22a49f0d7c1ac8316a49b127427e42678c360c2c88b426184c20d44133524b8d1e1aea924c68f0d7d46f601c91bca48f06640919245803602ea921c421078e13c418e52418c6e19ca91fc1a5038d1eb63d6834b109a1fea91dc0fb247548f616081288fa31ff43e8523b8626055a17dc2fb06d548e621a8458a2c70734137869f22c548de31b90baa46b47143125233886a11b241bc877106d46f61df85db2379432e86583b6a3870f048e152318c3a0c2488b522fa28a157c08184a887ab0efc1ea522d8d3618920ffc1cd03fd0b660e6860105b147460e691f104f24742915c0e300f9460603781d306264602914c5ff07c1489e2d68624a44b035c01251c389aa0f8a420c1cd2385137626e8541108221bc42352238c024752910c5db0bf61a7c312485b8f0e216c312521f90b61e1a90ec5d70d52)) (q (ReplayFast.packedGroup 6 0x8064d983f520d603940438fed00aa42b44e390a50a0613540b389b7210204c44fd8201043641124fdc0352131271e04c8423213242c422b83bf006a1124135889b136a202c0988768936741ac07280c701323fb485689c7247a3fb42918a07027226ca4e3d0ad24a2271c28b8a06938f41ac4e38fb293af089c84049c7869a0d641d783a904c614544e389fb052a275a928cfed215a48f62818067240f020c01f81611f45481639890b0a3d744b485851db82ce42028e8c061010547161fa8082a38700ec2ee862510aa43ac88c83d3229a110412291b48d371a6c85b51b78d3a458623490b6a25f42647a4903320d544b639a9080a06b00ec1ea81df095648f2819c60122c140c61fa90990d3a495a22ec307203643da22bc4570a8e1172816c60b00be09bc07c49eb807227aa810c1d3078e187c80d90212211409e14390258c324422810c025028a038280dc20301be05527ffd26104d53fde1d683188987129c3678106897f130c25f4f2f89560b040934f2780ba470a018c61d225d000e0188003043e086c79787311e4d00c6001821f006127be35984908063000c10d89ef000600c41fa8fff20363fdc810502384b218ee31d808ca0431c9c38d9033241e40d2415c3a5077909c601a8449092220b441590eb22a209c27ffc0590bfe0f848a888531ffe40827fcc5ad1ff1408692b873120293ffe3588ffea03f01648ed827324093ec6358869d201d3cc615982e293df000c10d803113de10842848fb11e6127be001821b13dd406615d9172a02f09042e94ed78a9a155423949ef80623b5c4f7421384263eca4f7c9ef1e61400638f90129fff402c39890029ffb45448004ffb8aa615742374ff984e61a027fbc3d90c3211c27fac5c10ce53ece2cd81b69e6b18fc046c08d04853cce1c283810de53cc67989027084a4092798c421084640b2796c26b0892285a795c6b122ba495a794c601240d3c8e397900a9e3b131c0944ed78e5e1ccc80d4a1d888e452250bcedb092127be398901893d712bc1e8489f8aee16a2396c57d0e4310d422944658af212a217ed12724210b6617e815684cf016c16c41cf85be131a001c03107ea000c21284230c56089c0e78ff50e663fea0e7c1cf1e4e3cb4795872d0e423ccc79a86c723a21c220e7c057039e40948fa9008839f073c0c68733202d073e3999002800700c403f808107ea08ac0e78f2f1ffa402c0c69027084240b48118267000617e43028609206240d42328a1706720c140db8085a25a16a40e340039f663ff40c69027078e09b4076805723aa47ac90387c9034a0214001808721d646fc76b9033113e40d430d9117067207040cc89ea913f3ecc7fe86f905ea135c4f7889f13ae058401283ab1ec603f418f4267a05a099c2fc8609206a0c2c50bd1170e4a40ca133d02d01da47ac0d281532326040c28f85210a2e285c50e85750991073e01883f504ce073c7918f2500b618043588f1d1e56213479a8f290bb6495c43988531e62213c8a8861522361b1c3918f329e3b10843978f2c839f00c413383f500aa3ffc0e78ff31ff21ac47fb41cf80620fd430081cf24461ac43e7884f103a214c8a98f1c839f18041fa81ce9fff0fd421090210e5e3fea133c22b00620fd41338fff1e463c9479586010d62494479491c524ad3ffe018822b04ce0fd49388fff1fe63fe435880591fef17fc1f0915110a6495c7fb500190a6495a7ffc3f500ae18047ff82eb02aa06948f581cfa00e454c8a881cf20093ffe30083f503fe34dc42791b710a63c7692b901e84cf0fd42108fff20423c74796871d0e523cd41338f329fff3e9c7fd871d0e5240041338ffea043180439790092042458691186b122c1489e0cc8126a37b066404b515d90a63a768a89152839f214c3569256819b15dc2294031839e03340188065227e3cac10f8f2f1e4a17fc358922710aa43ac9008e9d04d63ca2018c0cd043e00c27d7c6b322ba12424f5c1611ec500c601881cf019a3ebc02a8065227e086c8de89eb201617fc90083e11d9a205c875826b200946f68138fb18e62405a135c03504d53ebe7d98065227e3ebc2ff805907c220643fd821b1f623ea407686b1237a124a438c3a5063b0ef41a78314819b0c740668ed11e563c8c0188f1d039e089c438431d819a073c018831ca4a71a5c24849d18bca0f5218ec227063a49bc4e88ff313d703b44f549d180b247d49369002863b089c76889d0819b03340188f23039e3cbc18e8f24a48f07fc8e383e2863b3c74358831d1e5618048a9915110a6489e92b8f28863b019c18e5163827a0f8a18ec60100b60c7492a8f351e62469413788730f9616b48b14871a4da3c9a066c0cd039e00c49388055244e03b480590071fe617fc4388d3722a6213480782eb22a2404c4298615222e40442ec923b8d5a1892913c9eb24e147461758d369f6b47443c7c6ad2015033603383f30bf249540e780310f1e019c041803d019a27ae503813d027227ac4d987c78b360eb40db478f9f663e9c7da805704f21a740fe87cb109e218c42992270d01073e0e792531da21e3a0e7c7c7043e1f1c032913f039d3eb61a6831e800f001c0674fab8d1e11c23e3cfad1f561f1c076900707ee40127d5cff907ee3fda3e3cfad2476089c93380311f5a48ec1138fab00aa0bb43e383f700623eac02a82ed0f8e) (ReplayFast.packedGroup 6 0x1a6c78790b70d0a42c42fd869d1ffe426242dc85b00f94a0634290b1245b033c20d8e9889db13b4273855e8d371a1485880cf1d32106c34d4ff988820f4a34dc68521623fe481b85dd216e17ec34d92810f0a2164916469b819e3a64025804f00a2013403b8fed208a3d2434d90a50d0a42c485b81af230e41ac35d869f14160f9c80d5281a50249fe0678e99206349fc03e5021808606648e686f309560b044eb83d49ff34a040678e9920423d240268ff901d601f27fcd0211e9242dc34290b10bf61dfc3c2886110b241ac34f8ff90c494086022869b214a022c940906b216e1a14858869d00da17ec0678e9901ea1aec50583e7206221643c2807d009e01447f6902120894a06067927d1d3148d616d81228d37033c74c8053216e1a1485885fb2132176c91a86850d3642c293fc0f520d51a160678e9920d603d4342526d8bd20f4c8a68441048a461240ac8150f791a160678e990d0a42942019099216e1a148528603019e3a644fdc02f22b51a160678e990d0a013c0288fed13f64112342c68524d9475e12382a88d0b033c74c89b324fa41ac85b86850d4a01b41e380cf1d3201f43bf8783109e1f8c3fd8841208a074c93f8f0f0116010c8eb802501f63fb293fc491089242628ebc12f216e41ac420904503a61a14352806d0c220f1c045804323ae44240128219057208740cc8319069a0d6412f84910882030a233c46108cd21063028840a3af010c83590b70d0a1a9413482a9048a1e560cc91988d0b41ac85b80cf1d323d2434290810f2a213c8eb821d20891e56342908124fe033c74c906b01d201343bf8794a4ff033c74c802d044640da342c0cf1d321a1493ec02f2131475e30288508bcf0b142f34685a0d642dc13980cf1d3203a4026927b0f061f8c35191d68d071a0c2d88684a4f7033c74c87958f2a01f293cc44124ef17a41e945e78bce077a93ac5e90f2549ce301802901e2456a938c3a5038149be1598318a4db47947d152678c0a0144075827924c301f48b481fca4bb20741f051e5819e3a640ae816b1fda46ac85649fb819e3a6410e91ab210205bc85649b3819e3a643cac40f213108062ce81c8819f08044fd80cf214a019c2109200819f033c84087950bfe26ca3cac0cf21021e544d9c22721611e5683591e50f2a019403090451e92488c427885324791e564fd803d0106479483583f5213248f43ca89b310a548f635884010c49481e079844904d61ac450b52058ff612424fdcf0f019e42048358221044e086c81b90b1208a1774123860124a21ef43e09119109e1f8c42a92231e921ac40798625055210044fd40cf840241ac9028425019e3c3c0798225240e40dc1308fed048e46ac4e190a507ee4262903c12f20d6033c78780f3240a0c84112821f206e0984822831b048e0bb44df40cf84024814212803d22963fb484c9205044a40dc01d85e9043e4114067923b0f9244648a6923d03be09147d182c110ed472622083e123920f4a8e1c3d321c218924d9ce9d20891e56206906b0d623ffc787925710a645441f0805923863d22067d205040241ac067821f208a182c30290a5216e46ac2348fed1e92016c176826d03f1033e3e58795240e0804212906b0c16181485290b700ce46ac2348fed1e92016c13680ed019e48044d952518066091c8a6523d80720b0c0ef523b80b60bb40ff51e58bb642628e1d1c3042e40da3fcc8390ff146de2a18500a2bb446442a8624a25f12748f9512d8afa48e285ec03b0bd2476c16189d790261ddc0ef4201a15a41ac85e90a5225e40dc1008027007e00f484c8fa31e1e0fe42578247138d08061008063238a42b410090bd214a44bc81b89d70bd242624ebd12d216240dc8db915d213203ec01d8fa323b6204c3bb81df0586275a8dbd12d216240dc16091b6a3b712bc1ea51b7843e411484c803b03be3a743de515d80c645743e48817043e411402f860b22f647941f1515da1d6426401d83d5095612bc0948fa2a25b40dc89685dd080a17fc835821b208a1ac48ae8624a25f42b411290b10e6a088484050bda15a41ac85e8027008200fc01e9099206e3e8c78784af048e102c4e350bd840242b48978f49078e018c83591b7208a452c1fa8423213242c42ed86010d6218947ff88551e1e43ac04591c30ffa40dc7d181d1217946de03180830436420421191b6a25f080485680c72296108c858912f247641128e9c05704da18048af49b3810e3c3a100c2011e1e00f48e990a500ce26cc8588423010526de0cc81c29367474c852806713660804787803d136e4114041912f87ea44ba4dbcfed136e42b28e9cfed13663d2485691d323b548ee10d912ca3a70154835860b23a64582903c21f208947ae1c7825e936708047878fed215a481c4d991dba08a086c10f91eaa36f1cd485849b387ea26cc81b91db214a108c84c90b1236e18048e151db936640dc30591db1d3a089c42990b10bba48ea903c2011e1e0184900516189aa0ffc1f149fb84de458485249b38442476a100cfed215a08047a489b313f5281e020808293f7018490349c78bd2453487383d4936742b41fa8fed20d626dc8228167210208841139037216200cc12385dd0c02211c88c885511031ac431242019fda42b4835808701ca26cc10081a5110241144dbc21b23b5220683588810c16180485284232161))) (q (q (ReplayFast.packedGroup 6 0x74401292db12c61a3c07052e78c6610aa477c187031223bc4798024a4bb0d4c1b28263030e062492e80251922074469c8247030622d496f88ef0146222a96fc55d0a96116292ec35306ca098c96e8c910aba152c22d8db124ba4b7c69c525d9ab20f1c6e3860b1b6200d492e8de1044a316c07792e187fa456a92ecd59078e371c02f860b1b620fec2ed925d0c16216491e52dd8aba061c2a5818903a600941e3845b25ba32446d88dc7006a4b8469c82170432316c6f080ef25cb1054971c5ff22b54b866d892df848e112447952dd8a96157422d86a90a96157422d824911e64b6e225844719051aa61e386a90496112c47946a9830e060c6418c8718e6178410a8217043231fc6178c8f005e105435485ff0c4a215487583d5095605a40928c6c8baf325464885d706a60d941318c79030e0d6c0c48c77051609bc473824918e607440128c83078e321c02f83fb10e5239e0c3818911ce239401252d9849231ca96bc139035121162bf838d10894b5605381948cab195433085d29f570f9c06f8faaa5a71fc4401463d8e8218f42af45678ace3b42968c147029a0092967c5030a0e127429952cd893a149c26452cb85c24aba964c23f051d4b1e1e48452a58b197c32985d2a5871b8c37485d2a583170c2db86f4a57f159c95c52bd8b0e4aee3328720868302d40d142578aaa153c280425384ae0d0412952b986f602840ca4e6d87ee103c73652b784920b3295ac203051921e62b586dd0e8e21e486152b389da11ba958c3930e994a3e2c3928ea36346c417152ad86e20a5495652af8bea07c2148c53f088612d2146c29106b20a32956c23704a94aae32190eca5531994229524f8406493c14552a78af243b2952c75717f54a8e2528106a5430e1c876529f8a8a140294ed21b227e0c5a94dc43d012d4a663a690ed0b5f17c42d7867689df170c27752978d9a0f2a86ec30700de440a7f6c6cf1fd90b2686e82c88fb3080c14541978fb21dec0cb52958bea17cc3a95293846e0a6412a52918c9a15bc3a3528f872643b2945c7d50fce4a2a946c3430595138624c850d09c14a2e12a834905951dce29d84b68b6b1dcc2da46578cc6195c2e9528983c60ad417150a587224292943c1e305c549fe3098634a4fb153c22c527b8efa20ea928c2090629491e2bc874ca2bb1fc43da50a58af240c284cc2b90942041a840c7af107541ae0f182e4a08b127427f503787de174a342c5bb0d0940c633390ec9f7b01c48814fa38c2a1c0a787d1450de93b4608781929d330d6412f4e39897a157a6fbc13d05f137d608a819693a31e9c3cf46858b9219ca282c203051111ae235850500be017471c450588d6395402d8e4088d7013c02880531f7906862f492508257108c76840cf808604ac0c181a10abd02a60678e9924fa11ac34280a908d242940678e9908062744818446b8d0a02a423490a5019e3a64201846308d627442828df71bea1e043bf90eb223245448a983e1208a16ac0e9806b04320874835903721024944016914d03be3c3c12282c301163e8c021909907a6110406181a1218a157c07f8024a173182c0fe50b1a4a203bc3df50358b5607f24e8c6850152033c4e88e988a0b02a434280cf1d3214144e8c05313a1141605486850a0a27427f6c0fd057d14160678e9924fa033c74c90b1081217fc282927e9e9301ac8134f2f805a03bc3df92828f171804028925903fe0ac41cf827d0fba1e2a440c6010bba2202406c4831019274623490a4936712c44e8451989a20bac92340a99366033c74c8f49009a4264017927b00fa1dfc4278519208a02a48ea906a815302a44d980cf1d323d240269099005e49ec03e8781223243ac8ae8519208a16ac30083d5216212ac111903703be0b04093906b24a2066478745af8b921bd2054d0810b5e26cc0678e991e92013484c802f24f601f43c0878d22ba062c0cc8f0f010e112405445af9366033c74c8f49009a4264017927b00fa1e0488c90eb22ba16bc02390370bd20f5479781de8b5f26cc0678e991e92013484c802f24f601f43c0911921d645742d781631fda03ec0629035095640dc1ea82e10bca42e22d7c9b3019e3a647a4804d213200bc93d807d0efe213c3c090eb22ba146482281270de612ac7f685af07a949ee93d8f48a50b04fc3b7527b819e03ac74c42778bba00b4300804d0f021dfc88c884f108e077c432925903fe0ac41ba827504ee48b63fa87d304a9476e015841323b545768ae8fa2901b20341e9515da2ba42c48358519208a033c74c802b1e92013407492230f9e1e148f2c41b00f945760678e99005614648228f49009a4794852860b20d603a48ea87cf0f0a100c03e50ad8f9e0fd43c2807c8a33146485890ad043a4202856c0cf1d3245740678e9920d648b481b802d1e920134074927b0f0244642f390b902de05a48568fa3098a42648e685e924a23c3a81ac5e9206948b628c8219216127ee1b5858b8d960afa28cc9fb214a48b40678e991e92013483580e9213200bc03e86b10bb61e0487583d509561e0c3fd84930b3a14648dd90ac89bb162c24c84dc93f742642ff80cf1d3210248358f4901d227ea941c5dd24a14a062ff8409005a216e2ee885aa457090c1b5463f8c7e090a8aec1631fd916e62e485b90de942de2ee85fb0d3e4574928469b805201349154685a502) (ReplayFast.packedGroup 6 0x73c09150dd925a340486e803f232b058466b50dd9a020594621492d81c635dc496840d1ad5258e0c3818509e6054a496c0e31aee24b450b802718f215740c1854b12c6010401f8d6b1a4a335c22a826b0892204c3bb81df021e0204536496381c635dc49680271ae631e4621896312d203c403e4a178bb635aa4b4c78121d609ac6b54963830e06140298051009e35bc6a18d0109e6056c18983071b0a1c7c6b3495d830e06242e79194925b038c6bb81e106ca061c1a98189125a00940e881d30b7e173412e8d430c0231e42ae854b1ad611542068fff0d2e19da496c0e31aee31e41e38d6b1ade1ab413590eb10aa17fc206925681c731e40f0855d030e152c0c480e312d200941e38d6b1ade115422483f7129625746b98425188603c4029892d0d6a285c6bf492d98f235ac22485cb0bd60d941a9835b0cee258c12e82230ec20ef4496495d8a12154c2a585a90b462572570d25d0e9925a663c855d0a9635ac22a844912d128de0c3818923ed285e350827084e7170433d40e383c217ac2ae836506a6152c13986b50c6e038c621804104ba2b82071c27303c217ac31b86b501c601d46b98d6b18f2453c50b8a3684e7038c6b98d6b18f209cc62189e3142f03c42098027030a011c692927510261e1c03e816f02ca01446b38d0121ba350a4f1c16b19ad09ce6b5803f0082285a071cd6b004e31e41b2835b04e617e430686130c220a2c6b780e31886010401f89e281c7038c97042739ad6009c0f08c7906ca0d4c139803f008e310c12e8d2522ca35fc078840f24e649d46b7881323561e1c680804f00f947d61fa841f24e635ba8b2c5eb0aba152c35a863715c3115433b427383c217ac13986b50c6e1a7c212914f146f01240f2867684e7335c6b58c791afe28dc0208c43081e49cc1398d6e946f01246b58a1798f2278e8a784491a4a335c1b2835306b60d840c48185043e089c1458d6705c603841618ca701ce278a34fc5eb241111363e7881d07c9038e0c4818501c6038465343d7830e06140a941e18d3e07846b54273a356057468041e18d3e31e46bd82730bc211340f0824d1a4a01040238c4319ae0f5c0b58d7287af01046218027081e0f4c405884f008e335c0208c43030e06140ae81691a02359c8d48153042a0bac2798d4322f635ba0f0c54b0aba116c34f8c791af61134139835306ca098c0f08041008e310c66b83d7120705a46b343d787ae335c16e916515c10f5e66b854b0ab23604266890283c3152c2ae845b0d3e31e46bd844d0bc209cc013835306ca098c0f08c431a4a11342f081dd0f86204420783d283c334940c18a37004e00fc66b810f030607843e1881123ea0f5a34fc27306a60d94131855d0a96285c648845b1b621a7c62d804125b237c60798449138933be2a9846e8d3f285c1398db11922009c07792df1a72011c6778de1082a4ba49728dc708d237c434f85fb1ffd4ba650b82731b62009c64892df1a72011c6778de1082a32fc34d878121d609aa677cdb1081e36c496f8d3919de4ba43c0877f21d6213c8a892f125e6371c8a992eca5e74bcc89880a90432088c6ac91771b314bce6778db11bb611244f552f180a24bb610c8d58a5d303bc0b5815d00fa376c68b80532356371a96fc1a10f8620442079274a3eb044451b4a1786a60d941318273142e47d42ae854b08b6092c96d80f3138947d6013855d06a6152c1b08c2f008200fc22d8c8325b231cc8fa8c8f25b6089c63f82e306622b8292ec5ed0c6947d642387c31022287250bd1f504e6009c35580f519064b6c2f0840f142e0f4a90fc41b08d2370a8fac55d0a961164077824b06a60d9413192db138945960c1810f146d242e1e98907a2ca01f2481c4b1160124066848d8911e70c1c8d448ef881e36d2473c40f190523160c3818502d205746948cfb060e054245dd21f00f91aa602888408baf05bc646427386a60d94131855d030e0d6c2a5818923ea09cc0e881d9118a009422d83c711ce22ec12586a9192a320c6438c770bae0a2c34c826f191e242c1128633185e0ff448148bb878e152c2ae845b06ca060c1ad8c911be236c46e388ef051635641378907014e22ea477c603006a085c10c8c5b1bc203bc1fe805300fa1a7c90f925691cf0d4c1b282630a96157422d88ef11ce32442248db091cf0d4c1b282630a96157422d88ef11e64ba2139d1f506a60d94131818706b6062492e92df25b209cc14581d312020092139d2d911de06240c288e725d223cc6f8827301c232fa974d2db19214b6697492d919214ba6123824b1a714b7696e827304da357296ec55d0aa6152c2ac8ca304de330292ec35306ca098c2ae854b1af6497463c51f586a60d94131855d0a9647d46bd8c79118a497622c8d25049a23ce22588ee918b31e46bd835306ca098c2ae81870306152c0c481d1004a116c6b5844d11e62314050889ca3eb0d4c1b282630aba061c1ad854b03124b7492e92e905124bb40e8802508b60f1c9788c7718d6320c643805723ea0fec1fe8c8f044a30ba978c24b25e2239a976c35b06a60d9413192dd25d20a2492e855d0a964bb412588e708b64bc6477844d25df35241368caea5db31dc6358c7304da092447352eb878e11ba974d25d06a60d94131855d0a961164974824b25d54ba635592e918e60924975d2db11dd4ba60c38189030a)) (q (ReplayFast.packedGroup 6 0x4b7c12e84551b4a48349398db483df038c18381a1013a07842ae836506a6154c2a5855907a20974697927303dd0f4601480e301ea0c1c0d0809d07a208646a6805100fa175c3c143d181c603d47d783d08baf1fec4f743d180a600a407180f5060e068404e807d0f0243ac10c915307c2497c6a441efa2ca34f2086cd3d0446367204ec55d030e060c2a58189191e315c6e1802901ea100c1e0805311ce07bc1238d3503a211542158dad14da251c4a5809d004a011c675810d0f0201f2086d0eb0ede04341e841ef991e315c6e180f511ce100c2ae81870306152c0c485d71a6a074422a842b14da2bec4a58025008e07bc675810f16e1175e02984030052175a473c4491b59175e8f690b08343038c18385d718ae06846d68189030e0f1c0e98025004e323c96f8d35008e33ac10a8ce28baf068410e85d70aba239c2a5845501c60d4c1ad83bd1772312c6238449076a2f325dcc0f5081e36241da8a02968f10642078da891cf239c61745d78bae107c1a9835b077a152c2a985a9038b060c0c281c48baf15742a5845501c60d4c1ad85d7185e312c6238449077a0ed45dc45d783420864071836506a609745a391ab0bae31fc1238afe98ff34a40b78d308baf175c63f4b4781ea270c5a38c7198e2058c63f4b47848e34a40b18cfa967b339c0b78cda93d705a46c8485186b60d8489891ab06310686071836506b621440d08c3d13d62cf41458c5f04de30f4617855d06b6152c1b084551896102c2248c53226246ac633831f186e0bd45944b3d90a20f1c8a7914693d721441e3855d0a9627ac22a914693d7068461e885101c60d941ad828b18be09bc3528c2f0aba152c22a8c4b08922cf43198b4691df05ac6a841a181c603d442881e10bd60f1c2ae8365030e0d4c2a58189034231dc02888ef08aa276403e877f109e21044f58c9495c301f48b4884091df239c0d0c8510c220f1c0d080e301ea07842ae854b08aa451c47791e300a209bc42087cb0fc62b842078d2b0d4a475a570c0510c0a09bc0c3818903a20094570869722be088c20783b51b112b861fa81e515c219e28f1c40f1a91451e0f085eb06ca061c1a9818913d5068607180f510a207842f583c70aba0d940c383530a96062422a81a113d718dc35a867704ba074488541a1805218441e38187031206840e88025008e451c028807d0f021dfc3c190eb109e1fec4208db519e611244d989eb1bf2377420f925324b9451e0d08189030e0f1c0e88025008e30ae669815d02d633f48d58d50834300a46158d491a4606848739274985700a4028807d0f021dfc88c884f108234f40d08db490a30c1c0718c8f18ae35546d691471bca014407780290892103c03e87810efe43ac42783d30b562144615514780a203bc01488410f9e1e1403e90b7881e36b2671c1691b2932660c38183008e48d24ffc8f31a25039663b8d5d1a9a039465149d9805200bc64149cf86a60d6c1de4299939e0a744e0829913fd0a7614a829d1391273e4de89d90546273a646d14701552b861a9854b15c131ce016802918e530ae2348cba97c7011c9654a1f87ea287c1fe88bb1b85287e1fa8dad1177183431a46af989e0fec6254307860e158e20d840d189513766ee92211b51110e22091e2860f2f8c07191f70e5e05ec07a83071856323435888bb25b20f6463985dd005a4a043c087830f0a43ac3fd88590c4a17f464c84f11906124c24883d50ac6110c26e8a1e860f038c8fb8307216e1abc67150b78aba152c22a80e317c61cbc31186b1216e36a4218844917c942de07191f701ea0c1c3588189030e07441e38025008e3cb466f8c9782ba258c684430781c647dc07a872f24620c1c64b92e525e5325e07186b1192e34f42fd8fff1a55325e071872f1a6247dc07a9231060e4b843c090eb25d12f8e07191f70e5e078434b80f5192e00a45f18ce325c60c1a813c2871a450c1e311855d0aa6152c2ac8d2f1e5e42dc028804d009e372c6a68cb31a1a409c1838232a5eb36949038d2a99c700a407a86230aba152c22a842b19c64bb69718da499c707440c38183031211247ff894b14da17fc01281e9008e2dc40878ce297c747dc0f080e30e5e325c311855d030e060c2a5855903120f1c97692f31a6207440128da908aa10c402384490992339c536811117c54bce79790b7009a37742348cb6a5db0784071872f23ee325c31192ed0d7d4bc62e4867aa5db03d497283c70c6e185c970878121d64ba40e885f30ba609ac38b87231b761b1c6db52e984d634aa970c0290d3601f4027896325c14b9679790b7009a013c4b18d1b25c311a464e4c9781ea1a5c64688bb078e4b6463985dd005a4a043c0878521d6446442c81df110231dc0e98c830d2e0b04639802d0bba0d4c2a583d52442495c25586db192a17e42fe8c970c6e3264096867ca50301f40279280a5b322ec1e3818703120744012804718da0574940c96318e122ee64385ff00a6320c01788bb24ad48c601492e2a40f014c940501f8aba154c23640e5810e039480f51f7985e312c90380e2a32b13c49184c999932350479790b700a601346fe8dd308d23322496c05307c51c7631b916a81c7038c6bb892d0e3a1cd46b350dd877a070238ec92d01c635dc0c3818521ba0544185871d1b0943764968d0121ba14248ca81cf830e060c2a58559024a) (q (ReplayFast.packedGroup 6 0x1a6c6518c9d18d61804014807d0efe1e144278859234a189466485d90d8e331234dc0730096002434d87810efe43ac427922318ee09ac6a4469b80fa1a6c4a34969800a01b46538d7718f2106c4b4869a960f057467540e581ca350a3dfc009007a0012351c55d0aa61a8a3c9c55d0aa60014351c0610d451e4601f8124819700a434d808701961dfa3b4c36506a6060c0c480bd0182011412f45b3830e06240e98073004907362f4803b0f7e453209fc1cd027e32441b2835304e3097c0f0c55d0306152c22980c0839b04fc64880450a961574229917c827f026409f8cbf039a1e443b485b318b604fc65f80990f2637840f08069044609c23c9c5b318b603c4014805100fa1e04875826b1b611e466ac806b00091da669c87691b6107362d981cd18b51da62d98c5b00524b7c6bd45b3827e32fc04c8b06827f04fc62d80c70aba02642a9846f00ce078209fc0c70aba02642a9813f000a01cc237413f827e07362078db0827f021c073804d1ab204fc68b80290d361dfc065826d1af504fe6ac8029009a073434d87810efe43ac2d9884f03fe0bac09f45b38b561e4c6d841cd8806106c20c8dc71bc246ac6ed413f8efe45440c3818522a6371c0388150819707343c8884f03fa07e406585b3027e1da242dc41b0c02216a5b8c26d13a52c1e03081e095f7100c90f4a6d9446287e3b18a02934320041db494f8fae2012495c40123591f060c1818503811a8e033846e855b15742a9847284e3345c0b18d9883bb1044002836506a6310c4958c3300da01ac0348c4f187a30dc4d0827104c607741118c4710920ab43e541dd98860d4c1b2827104c6104462d8c2f187207743e082ad8fc60ab46178c5b049615742a584590d56112c58342ad985e316c125855d06a6152c34b82ad08b243b42258759161109c66218271129e1a8c62f494f8c6e268430682710d2e17ac002892b186601a461b806b187a01b4627801700320d941a9854b129e088c12e86750c6a0fd4426812d18cd253e0348c3700d630f40368c4f188e0bb469b83f5139109c64d08005125630cc0368c4f00d630f43058c2f188610440258a1f048e30e41118c4704e230f46218c5f04de253a50fc005125630cc0358c3d1886104402589ef18be09c64d089c907ea09c24f7c26f243221024e4c5eb137b18349044271800a24ac619806d189e30bc208804b04e2312a4d0c005125630cc0368c4f00d630f43058c2f1886315c35884011ffe312a495cc43000a24ac6278073187a09b41ad80c706ca0a24617841106a626841318c5b049626f24d0c9a1018e15742a989c90d6a11ca4e4c92b189e00141f589a10bd624ac62786110c692686002892b189e310c0398c3d185e021c208804b1e52315a495c0c70f051e360c18185038510463c68411125603d46174947830e060c0158c73246a31b2495c0f30821239e30583e48f1b1044002806101da03cc6354411800a31e420880e7194d104603080f118851016202878d07f610446df44059b4a36b42028da88f1b1e346e14879876a24aa3c6c3f91bad038e1238df0800b0014071835303060d6c0c2821b21b90c1e1e3846c8343044c43c40e386ca0d6c0c481850342038c14580e081c706843c6835306ca0c1c12e80e30312061405580e1190e239c34780f31392251c3588dc291cf15742a9854b0ab2321c1238d2e83430d4c1b2830704ba038c0f088e703424b748b288b9120a4a0c3e1881104d64bba482ccbb04da355245ccd2304da32820d0c8e706b60d941448353060e09740c181a111ca22e4053914f1209068607188e701e60d6c1b2828906a60c1c12e81e10aba152c22a81a1134226f41238d2b081a34d24d0c55d0aa6270a0d0c0e311ce03cc1b2878d06a60c1c12e80050aba061c0c1854b031211540d089a10049270e906847291cf0d941a9830704ba038c0f0855d0aa6152c63b8c6b08e6115464188e7241a40cc64748e78aba152c22a8c83241a1034647478d8aba154c1ec846f0f1a0f641a98365060e097400280e303c215742a588e7203e251c22a89c308020fdc6d649c381e6060c4f789a1810228144d080a7138527be0798187031200944f78247111527be0798189030a34d435880e10d1e228a4a3c1e106a60d94183825d22c9239e63b914f1906182c1fb902d192a48347958c8e8f1b1e0c2e5835306ca0c1c12e81e10b7a15742a584550cee0d6c3c6882d8d1e0a2a3c6c189030a03823c1c55d07b233ba183c0050aba061c2a9818903a2010401283c708de06240c3855d0a9611540e88005008200940d080e3060e320c63b83f70c16017c0c4818501c209a407c43078312061c0e88041004a0f1c2ae8553030a03cc070846d0d1e1acc45241a1878e038c6438da501e6112444e40ab86ca0d6c0c4818501c20276234828a806b0f6480f400583c2038c18381a1013a17ac2ae836506a6154c0028441006a03d44ec846d0d6a483412e8a1f043202ac2248da503df47846a440ab990e478463b4035800a30bc2248c4a800b07840718307034202742ae854b03de30bc62780f308aa312c80f920d048a1acc1fb8035092209c441680050f1a02aa0f7c1a103de175e201840f1b4907be07180f5034207bc643805313b2320c1e8c07d0f0243ac8f683d283df038c18381a1013a07842ae836506a6152c01481ef03b2) (ReplayFast.packedGroup 6 0x11040e6824524191dde022813f0b5617a40fe8d3d04d21a7631b84dd8d6a1a52155c673016e19d20bdc02b02f60aac26e869d043a05ac4f5470b822604444cd469d80560024002817b0556010c26e8ce702de087466d44dd883e03d450642c385860bc45ad42db821e063a155c02b001200140218c2a82f7103c00480050086032e66f816b192e36a2015c0750056158c85b802b805635dc1558d5509ba370c06580f50c162412065c02b0556355402880cb1aee36b40178075027e03d40bd807d1a6a1e042f9825b03e243ac11882db05ba33ac4d98de889bb00ac1558d5500a2032c6bb8dad005e04fc0c1818909ba002403680f502f632ec03e8d350f021dfc12d90eb109e030c8ea844124bd13761e3802b0196061c0c484dd1a6a1a6e0e880450049137606582ab005635546bb80511b5a00bc07a807d0f02446487585e902f60f540ef8043022633aa155c02b019635dc0c282ab078e16cc0218ceb01ea05a426e8d95009e27fa26ec02b019635dc6d682ab078e16cc0228d350bd2010c6758073005e01f43c090eb2232216c1ea42ab9b5a00bc09f81830312370c02982ab1a6a096c02280c301ea11041e842ab80a636b40bd804319d603d42f48053005e04fc0c2807d02d21e043bf8d9521d644648a883d51366077c2558de9058217c437a86c71bda212c4ff417b9b5a17a40178183031203d403e81cd0f0209148758ff9018500ae40a80cb005621940048043008a05ec34e869b0d621c2c23488470bb6220491092571a7a33cc2fe81691bfa3674184918304d2137440788130fc61ddc15581df0766445226ed22113661ff46fc919509b92206004818510aa216487591190f0a0f5403e804f10b6333447989631679216e61788c4908f06146958cdf0bba36d42fd862510aa44648a1815d12011c2e358869d008a010c1e3813f0e1634ac66f8caf0bba013403e87810f0a446442c81df0c4a0b1c2fe85fb1b6e36ec4238db48e171ac4004869d008a010c3858185102643ac3c3885500fa495c026804f0bfa3274664831323511c2e2ed86b107aa1c2c3c0807d009a013c28f8c9d12c632da385c5db07aa446438588590f0a01f40268ca1185e326a385d1190bb60f54255813f24ae17f442d8cd119ee077c16086db19ea17c4385485ba4ae17f491091190bb60f541e3813f136630bc69e8d411a7e211e31b86c70be245aa34dc0cb102a00ac432869d008a010c6928d6b142e335c34d8ca7009a01f43c0878ba1d6446461783d48d37060c34d469d830603d40758d6b194e1a6e2348d7f0bf61a7492b885521d644645dc8b07018105ee4328009102a05ec07a80eb04ef02ac653417b819621940218009005620540bd807d00a2013c6698cfd12c623ba0bdc0cb10ca0114021800f0056205404c878510b231fc13b805102f509de3c288590f0243ac1e3813f1a86352434d8cd30d6218dc30b89b324ae357c2fe85f11ac61b1c2e9417b8bba1e0488c81df108e0dd43c288590efe213c0bd888110b64964616869d046e09dc3c54c7f9a5634946918c778bb6316e35886010c4921960158815078e032c0c381890b66316c2208c7718fe320c03e87810efe43ac4278bb9229234ac6a481d110ca00940368cae9907061c0c4804b00a200940e88d2298ff20541e385b300ea07641164c778306062407a80bb160e439c5dc4c5ba2fa032a015c815078e032c03a813f004e00bc016802b0b6634ac66f85f304b607c416d8230902b032c09f901f102a316c013802f005603d435892f519be17cc12d81f125960b6c6db872b1b11316e62d80f518ee1e0403e8c6d809631b263bc0f5027e15740c185530a9615640c490eb22324bb48a484410186091412d884725c634ba62dc009008a31fc62d844118ee43ac4b48da51a5603d4358920698ff0114004855d0aa6152c2ac824518ee44644238d2f01ea4b8a63bcc6d0f0231ce07a807c98db06240c2805300a201346a68cb318d70a1c0704c5b83060302617c11303bd205640a8d6e977311048a48d6a960f04fc122825b108e349240ac053128e04fc0c18189102a02f405d8441048a096c6b591491a4a204c3bb8846902b17fc0c180451a4a20546b58a170bfe472240ac0c1048a20544234afb848a030a570cd6f22b6251e0178d6a920b009c8ad40cb800a032c482806b15f6251c5708c771a9a49cc6ae4ae1800a24140358afb0196251c57089d90c020014025841100fa1dfc4279259160e09bc8ad8d6e960f00140258601082201f43bf884f03fe0bac8a880691b96346c42683e323fa37f2570c005009610446bb8c8f1aaa37940148ae095f70014482806b0196104457d8b071b86323c6aa802923c12c1e4828afb000a012c2088b070f9e1e144ec807c960f241457d8411160e17fc4ec915a960f032c4828afb027e18dc002806900d6012c00b8019082215742a9854b0ab235bc6438d4d1a1a3cbc8d28d2f1ba617cc30a85d31b86321c6a68d0d0052106c03e877f109e46946e987230d8e373a4b4c5db07a5251e201841b1b8524167fd80cb800a01d403980cb04591a6e6aa8d5d24423522065c075000a01cc1188071082225a406580750ac6344c64c8b06819701b4038807300961a6c6478d131976355448280ca8d3701b42ae855308e6005c09f86370be6006430b85d300da01c4039804b0d62))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc2f588bb203d0f460768cae855b03b465042ab807617a48a641cf827e1ad480f41cd989e317c6258c3d07ee40b2065c183031202ec01ac669017900ae09f802b006a0fd42f589bd203e0f1c06585b3039a01b405541cd827e0f1c06585b300560436308836506b60a2434e82ac806b15742a983d108da0f4401a802b021a0aac10c8d2d039e032c6d280f518da0732155c1cf006a0f4407a810d019604fc01585eb06a6060c1ad81891a9a014415581d104b6369411180c3005e3634220807d0f021dfc875884f07a621048bb85e51b96374c6e786370d6a183436386b3076a174c1de893885570f4401a8d4d00a2073c07a810d019634b46d281cd805a01f43c090eb030606240e682ab24ed0f4606583c70b6616b405583c7019616cc1e88051009a328a1e8c35b078e032c2d983650512073c07a8189030e16b401281d112ba0434015813f07a21ad41eb8caf1a9209b4359890887af07441e380cb0b66073c017807d0f021dfc875884f07ae1a04220927707a622e481a468181960f1c2d9802b027e07441eb802f00fa1dfc4278611039e17ac0c181890186091431a81cd07ce22e40fe81f90c120bac3848d4087af060c0c48d2307ae0aac0e645ad821a00ac09f83c7019616cc0e781830312012c038806d01ea1ddc96e83d104b6088c06184410fc600bc03e87810efe43ac427886107a616ac0fe8d5d0b5a1acc34047e39a12058c6c447778c2217ac35a83eb0c690f4607a83d10306062469e8db5005a073403e82450f02030c875927887a3060c0c486a507a20914061844107ae210490287ca87af348c6a4802d120e49da1e8c9ef1a4607346a4410d827e00ac2ae8553000a453c086806d07a245b44e1410d839e00d40028411009604fc0158c87005201f43bf884f1ff601ac6a68841021a372a1e8c0cb039e0014208914f00960064015836506b616cc038806d0512276403e8781044631c41b0835b062a06141e88d4919fa328c1df8449010e226c4da928513d90f461eb81631a120f4464e43d79b1232ac1e8c44916e100d601a89d9006a00b40178d2b027e032c0f7c1830312039612d80ba806b00d407283d9039e04fc01585eb0aa618dc35a83d70ce619d4220824504b60f4437b869f01ea014c0e681ee8d3f06240c2828700d603821e8c0531a5603d41e843d78196039409f8183031202f433880ba84ef00648ba40e587b204fc015800501ca043631b86b50c1a09da072c053082201f43bf884f000a073c01583d701ca01bc8ad85ab0c06325468d90b102c60432072c3d901ca4b7485c43d78822001403591e122b6180c6ae42778aba154c13b8694839f00ac09f81cf1ade100c1eb89470eee35fc42380050d3e1f8a423c9470196073c6b784031ad61ff609f8183031202f405d8441048a096c69285e910291dde09f89470196073c6b7840300a6060c0c4860324e6456c1f08c7901d6205c05d8ca721d644646b5825b24da349234fc60f0d3d0f5e06581cf1ade100c0158d6b005e0f5c30787e3146d0f5e3bb802b1ad600bc0e78d6f080615742a983d70ffa11b400b8019027e17ac1a9854b0c6e1ad42e9812d0d8e19cc33a8d810882091412d85e51a4a20561e990e722991ff61eb87771ad600bc06581cf1ade100c029855d0aa625743fe807d0efe213c8a8911b1a8611bc0e78d6f08061ff440a8d7f0c062b8240ac189030a31aa3fecd6f00a615742a9818501d6329c8c3846d04d20a1c07c8d4287af073c2ae855308da073c6b78053080635ac01787e307ae3614303877722b606140758ca7050e461a1ebcd850c0e061c0c28d43109a34041eb84d107c6054440f82eb0fa245ea3f1cd850fc603ac653806b00d2350c4268d008fc747646c2477780561ddc6b5802f027e073c6b7840300a617ac2ae836506a6152c002841118f2115400c801700fa47d422487810efe35fc875884f0c6e183490683d30ba609742f28223043236046b38d430d8e45dc6c24777839e175e03a842884ef037423741cf839e103c6b541cf839e01b465383c7019616cc6a1802b027e09dc6b9841f139235fc4a3926684ef073c03885d6839f0f1c06585b30056061c0c48025128e35ac20782771ae6073c2ebc1651a010aae2208afa839f35cc6b581d11a4a17a400281cf1ace42f48108cd6839f35cc0e789e284ef350c1ad8361226246ac20f8d85063e340417a891c8197032c6b5840f0012001402180cb19ae00ac13b821d120509de06582ab1ade0024013802b027e350c2eb8d7f24ce09da2ebc61106ca0d6c34e846905110aae00480050086032c66b813f0056014c0b48d67043a350c01a860d0d3a05ee13480f88197032c80f802b02f6184c065813f0aba154c34e828708dd05ee0bd80cb001200140228027030635246918d4d00a60ff407a807d039a1e0412290eb24f203020bdc0510196009c09f802b0bae407c306869d04d205ec07c8dd30c1203d493040f98c1603e20bdc13f019600ac80f86b50c1a003c2f580110c6e002400282ab06a6152c09640cb80120014015813f0aba154c308817b03e6032c20f869f015611ca065c0510c2201140218027001204fc5a380cb0eee334407a807d039a1e043bf824521d6213c93b8841088248346794777968e01440228027027e31cc3c0877f21d6213c42080f50eee476c1e98d311bba) (ReplayFast.packedGroup 6 0x11ca44dc23904bd20361f385028d131a2434685d28a0b122440643fb8b2614120e6c3fb039914e6076892a852314e414848918bfe48f2440c40d1ffd21ce200920a853b0a6c14e41a186f20682432c58f25ad216e1bb8ed090a30e24835484b80d2485a423c03b138d0b6608082d88303015c8ea4089830202223b8c1810ee120561bd86ae9023164c88047fd8b26227a0cac37f03291f8e01d92768f87017c85c47bf807226ca3dec06323251e4e1be9290806313d401845b38b3616ca0e7c5f3039d063616b818c8f070e1c95347778b0e4ac2384c073227d1abe2b892d48d4715c486592d48d3f047c0d1469d8ad604441bf81928d37080c8cb468186e20a841db45e78ada4ae2161c571058516ce1d780df036d16b6103868d21b5158e0a787c68ab344dc0d5450588e6151c2d444af8b1e04e40d54443875614120cac5730329101609b81a687af01ac8c143d18eaa2f02156c2ad08e50d8633887508587028c0ca42ada30e01b423641ef85c6045c8bc41dd83c608ca0e7c04504b607c20e6c5ff005e176c28f85171ec20f520c6c0fd0b1505ee0289258821b15f421a912e819f018c89040cb8a46148428b8bf08157061c0c4869a809701a4070402b8056032c0bd8c4f015604fc025810d019e00ac0658c53015607740bd8c4f1896102c1e385b30432010c61c8c35217a0874623417b80961e0a055c0cb0056012c61980cf18a6310c62b86b1082e02ac62780590bfe0f847fe8c4a8157033c01580cb18a6315c20b8c43009630cc1e380ab0b6630f48198c4a8157314c62b841718861ac40ee854b0ab200240218c4b086230d42649033039e12bc61e8beb24b617f42fd8c6718be1a3c1849182809700ac06580ab00da313c0678c5300d230dc0358c3d0c16154c2ac84ff0096310c1ff902d22c2213462f881f18ce1f4430a917b05d6445c3928c628157033c01580cb18a607740c2918704d205ec61e80ab189e0ffc07c417b8d3e032c0158c5f019e314c62181dd0aba060c2a9846d0d4a0f1c2d98027008601146258c351872102c25785e9138e0f54122880f01821fec22085a30919032e3df818703121a8c00280cb03a600941e3821f02f5032e3df818903061a8c00280bb048a04fc8be844103de06341fa81850196461c05582690bce056c34040cb8d4600143df813f03de06341fa917d088606240c180bb048a11041b2818706b60a2415680cb1172223c4488024819706341fa813f0f7e1a8c00281ef22fa11040c481830176091422182ad0196061c0e6815b078e108c6d680250d62228a156c3d102b60ab20e6c189030602ec122917d088204fc0f7844302b61c220c6c7bf0d46020a0bdd17d027e06240c180bb048a11040f780cb019e1014221869d1a6a36b40adc5e90b59033e0ad80cf00ce10840bd415b819e0f1c015813f03060774621818d07ea107c62b8c4b0d62176c0ad85b3004e010c0228c3518720f5c63185f1039a2154910862518be17f431b916b0d8e319a0e6d0eb223245241558441048a03020adcc4b083e315c2ed8c430d620fd461e86012066495c6198853109e11a40368c3d0c020fd46218187030a317c439826f00b607ec1f38c3705d6056a0c6c18d005604fc06781cd0ac6315a0e6c1dd0bd618440e680cb0c6907360ee80091392010c61a91ab186e15742a98473015608740af8c46831b00ac0ee80cf078e04fc1a98361031a315c8d58c37039a01b489880ab18ce16cc10e82190086311c4288c39186a0b8c16141cd8aba154c4e48472831b00ac0ee8c4b1886033c31186b1031a176c00481cd10aa48843128c5f0bfa49542788c66831b00ac0ee83c7027e16cc0c641cf83ba03960228232819f039401580cf0d5e312c2ed8c4f0bfe310c2ae8553247a214c8a8846d08de454c34f8c3c839b446487585db004e010c02283d5186a30bc61c418d83de08b2067c0cf0056315c072c0e50aba154c3bb817ba4020012072c0cf0aba154c1fa81cd039e1efc0728d771b8605ec6aa846f0aba154c34f846c82f71e4c0c4818500be063465d817b01c11e4e03280611aaa063465d40e58f7a04fc0c1818901ca1e4a3dec79307ea15742a984430d3a1dde030846e8e1336946a4818d195d1a760c18189017a110405d82450aba061c2a9854b0ab2061434e80250e12176c2d68d2f0bfe48f43588853114a0ab48c38e9d204e11b2384c55d0aa606146d28d2b0bfe1ac42ee8625114a214c1e88e9d230e3524143846c8d3b06140e98ffb230e09a42f385dd0b5a1a066d280f91a91179e2ae85530a9615646978d2301f3017c07c45ad80762052221cd251ad600ec3fe43d793660b1c4eb41cd839a073e067842a839b073403f8004839b04fc01e80ca819f04fc2ae8553019e1ad423640cf8056073c2128c4b189e310c1fa813f0bd60f5c61e81cd0c6e033c1118c3900763a743de880b0556110c93b40cf8c1a04fc31b802b084a312c0ee83f5030606242d680cf04b6011405d45ad83ba17ac11481d104b601140f886750b5a4b0a1ebc02b039e109462581dd07ea04fc2f5855d0aa6086410e83d7019e11b4363863722d616b66238c4306a60d6c1de86b3076a24e2067cc47187200ec2f483690aba061c1a9855306c215641728c630bce1f0c40883d5136612ac0678c3487af0874212802b18ce1c6c62341cf839e)) (q (ReplayFast.packedGroup 6 0x2b2e3d08174933711cc238843b206d0b9e17185f505cd06760f7819d1a9a0e2c4cd928f0c862f6c5a98b1307360ccc34088010faa4ab40528c09186e30e255bc1b3217d266e0ce8908925710ec33d492180e2055a48fc435189d21ee1d68ca084a70acc48e419d9a9a06e456681ef16a606745878d4d07160ef406483a519de2eca0cecd4d071606e45a9819d0eee1b8c0f78c3716260ef456683a5046e0a5c6a0928f019235dc3d987b70faa1f7413d81f301920a5c3218cef1242247c5d092c5014a18a4495825290eb188c118475d8b1e143c3ae419d833a1d1689a8c26833b35340dc8acd0e8a190c6a88d4d10ea0e2c6aa83bd06ae0e5c1d282e505ce07640cc819d16a608dc6bb87b30faa0944129837d014a443460347459aa2353443a838b037221ec6bd8acb077a1d141d2832b154d21ee14b8b5290eb35340dc8acd1a9a0e2c0dc8b5303de2adc3218d51046e0a5c6a086d5019221ec04c80a513360ef41d28d770f661edc43a87dd04f607cc5d8858503462f8c08e822b045218cc63f8533010601846714bb197fe301c2b5837d0e8d21ee0648237052e3504613837d04aa1f4c3eb87b110f606b429a874680cb08ac119806522112ade6a68bb1013206e46a880a51af6321c55b4d7b96a603246a882371aaa35341c581b91a820ef41d28d770f6e1f7413e867f0d7935de49c8bb29aab2d4c0f7829716252ec66a68b53071606e41de8357074a309c0f78b1306fa2b340f786d5176235045898237052e35341c582f30fa6093c0ec82e30332115a5d8cb13046e0a5c6aa8acb176203241958ee116b63ce26aacd55181135ce1de83a903852d162c186650ea516d61728357077907de5a2825483eb07dc0fa85b49adf01a40a84d6b8c2644226b3c599036d358e61c8bda9abf10d485f4d4d9a9a07226acc56d1ab1357622387e29ab3044428f84ba9aab0df43c991a3118935460f78b129a9b070c1d491069a930e7c5d942f385e62eca6a1c61d0e092c3e14f8297161d24ce3d789328f2f02843cb4d4187462b32627c4730d1619542294b71815a2dc401241ef989e07bc61c4d3f906e12da627c9b717b507be0f78c4f136e072269ec6fb0ab312642c7855893a327440bc4d2f8ada34ba69cd187001245fa69ad28f0391271e0d9814b028a271a698c56d06e634be0888192936f0e2419d83bd03c60cec1c4835706b20ea44db4d2d8cce34ae74c83bc9a530b7c0d14d238cce1af268dc1112185345e1d383bc9a27186434a4d0d87121ba4336874a9a13028c0c84d01815a025a67ec37f058524d649a87b4994f0dfc8604c9d87d211c20f7cc9d17b607bc1dc81ef07520d641ab8389194d190632b86410ba5329e0f189b683df329c0f781c68ebb12642ac41ef83de08e4638875d194f0cec6534cbb85660c52648c07b0a4605da49ac7a102ed07be64e8bdb067607ba499c87f0e8d00d601a825c83df32741c48ca7126a24cc67e81e319220acc10482e3039204740f74c91994e071c6538cfd03c6324465d4cfd994e078c11481c71923325464e8933126a072464881ef83c60e240f74cfb946e3eca653c389077907be65390c906be07ba65dc2330c2632ec8844cf79c3a03c474f4cbb80d632ea67ace1d01ce383263fcc7f19e7018c0a84cef826e0cac79c886d1f8533ae8a0918704c5339e2cb846c9923018c6484ce39e723c7c0b38f3c992b078c1c4803f007a325222cc59708b1337e2b9869d0222333266dc60f0e09334e00580e099a30f2c2af4797832a1e5c07b4ccda102430a664c7ef0f49331641b90c2997f1d545d74cbb80de3eca653c0b3194d32de031815699670ea41de4cafa18632ae41b879e994f0e240cc80ad13d60b8a4dbc2e3136e4322651c065204932860a592508a0b17a401d8504993b0ecc4844c9b847231c61d78c70993302cc12e4c97826e0be264ad0c906be0b8a4cdc581133532460308fb2991f02e4643c5852471320e91784fe98ff0ad407d82e298f30d7c1744c718d1e43fa636c38d186d31ae865818e98cf031c0d34c6383c6098262fc1e30cd2098222cc45909fd314e340894f929e4ab2627c667251d311e1f3842885e71ec406482f30a7a06b2621c2550c86192c3a88c08987b43140964c398ec2309261bc6650ea130d61b982c298670f9c2384c2f8b361a3c06f9100985b150c93e4c2b86ae0b8a5f8c741047a0daa179c17f0f621f6c17987f493c702e44f14a3781b628da5e0c3a30359036606e922481a703640694bb9823a0d025b8c22b00ca08ca4aec0c9074625725a2c7d70f55291652282c316892d6e8c3800923091d16827874520a12d1e37782e6967b045c08e8024960f15f42294afb8962496a570c63704bd28de06a8024942f04f40ba40d381a600924ffcba902722a9a320c43b0c8127ae15a802485e709ec17981a693c716140d144598aaa11b20f0c54b0aba078422c49d9a19e405c1b549d7808a46624e4c2b706d50c1e1e48306938f43148bc49c38d9a174a167c239071200ac167825c937b127c26649b38122090a4cdc1210345258e24f84c6918b1934462495d8b1e06b24a3c38f0172098a49cc0c9080924ae0ec822a923b0eb41b54909984e241e3ac8bda920b05042c781aa920707ac11949018ae64ae2477c6890d712316052825491771a1c34585d291730acc7fb48a58b2e) (ReplayFast.packedGroup 6 0x1ddc36a8bb31a9204745898b8f130226146128b53159a29141528375046e0ac40bf80c912720bcc3d987b70fa61f943c487dd2526094416587390e7609ec04f809b03b6042c0fa4f298726369276dc32505953b4610881b91ac537760f28ddc9d330e441b54e6583ce0982404c323101137f603591869bf3097431b85f30ce521f61bb887d1b2937de00e801701c137c621b855e9bd30c9417c4de58db6430a60ac6db1829285e28b8a169bc3438c42d4ddd816e09726edc6d1094a0afa6ebc2030756436a6e9c4a70da5373e39f82bd06d5372e00d800d0179370e00d80bc842308440e14da9822629fa357c6690d810d861c88360842308440e442db83a2074c115421184222a2416d8dc31b520cc41bb83831b9630245d982c30562043c3d487e905961b5436d86af182d21f608a887c9b970e0c1b04dc783ca02dc1304da9823a36a45c74dc385b636fe1c18da49b7700f405e4db78b6e1a526dac2b9063136a654482db070636941d483bd0642043c1bb8c271b52438c8604db18cca12a216dc2db162531ee1c38da498870e645d94c13827205d2602c6330d812b9e1158ae704612ebe2c78c1e85b70b6c0e44a45864e2eca16dc2db15111eb6363870485b7070c3d68a4505b62e2e1c38d170d1e350410e86be8d5f15fc3a642db86f629141d387ad070e04746d882db054a36941de8b8b180a2ebc19086af05621ea408787e905961b5436d874d0afe304a16dc11d171e1eb45228db101820e1c0508c7b06f60b6c1a28c4285b705f41d38da5077a0c845d985b301be0ac409782db0fde1fd417b823503e60a226d8c3a7070e02841bd811d0b061d3436a8b8f1b4a0ef45d983210562043c43e818e9b5b0e1c3a64da5874a32fa522ca45038535ee36d82ca996718442e94c4f8b064aea522ca4503912d361c383bc948b2c4c5228a88965b1b1c9608704948b1eb41c38d7b186e030408e837b19660c846278b1d148a0ce43d4810f165a1fa415882cb0daa1b6c3a6857f1699313e1bd8c4f070e047414b82371b5a36c45be81110d5e2e046d287aa9b6304741c38c4f052e08dc0878dad86f6063c75687ab024e36963eb857f25560952659c7ad070e32ca6bdca890f5a2d4c050811d052e2e3c1c38237188535266a48b52997f0ce41de4c4386f63094087818f0f561f5c6214acb9596110a576c3a10fde1ec417b81a703e6031c1444acb86be1a6a51dc68f25691eb63d681c28fd72b2c3d447ad8f5a0722140c3990d01024614080908f5b1eb461342db8f4a0b6a3d6c7eb0f5921ee1018d408fd72a2458989010f521fa40508d7b075204743f59135077a0d3c43d8b1d0db20cc40878db11b3121ee43d89010f561f5c050837d023a0a5c11b8a3b118a18cc5768b7d16ea01ec3cb80c70b363ecc2b1929d0ded2bb614b80a1023a043c1988d9895cf010495747eb87521faa51dc297046e36dc12a47eb877a0d3c1a8869b035e110a3d6ca3b023a2e3c3d68a5b066236b23d6c2b10fd62d4c6a4823715120df439b817d0f5a24023f5c7eb147704745738aed064e28ea3f5c211197e2a223d1c7a30fd532fe6bd8db51b4a0c9465f4da5875236941de4db78c861b026dacd7b07520ef41a88c71014204740878d99054a30926d8c37d256e06526bdc321067236c451dc11d14762bb457383771b3a043c1588d7a9b6304745c78a891b5b0df448087a90fd236a65d982b10db2043c1654da586a231c23edc3a30fb5366677088771edd20266cc88089b3b15cc42d4d99a5a60eda6cac3770ada04540c94905874224126bdc7a90fd21b641654933807e005409141418282163c17c915d035521f687182ca88ef21f43bd885a842304745c741958ae60dfc499819483df007400780bc833b2ecc37d8c1e823b07bc0ce82111af636540e3811d03060e3439e83af219e1ddc9478587108a1b8c37480df0b36431464384770cee18e4239411d8eee1ba4371838d251e30dc4c38183071a1cf41d790cf0b0e4b1434482070c52047414681a3236a46140f4822c9b2b35ec0e44d918d5a39926c6c0090249362601f82289b0b004c00480be88ef16cc2cd843508ee157c27b90be9b03007c00880ba9aff031c64e4d7b833a0e9c108838d1aef0cec1de4d558c4e0fa42154be98a46147c5f44d518d1e440211fc23f015e10e2641c3e70b2e320a6a6c5f10cf5084610889089a83037c6a04ac3827a04dc5614d418d1e0a32694c7a10f69084619d8210939317c433a42119392242208ecd29023a045c06992c9051a08440124d2983aa074c1454cf7887644ba67ad04f200609347704cef840e0a32671c74123b9321e34886930ba5314e2e08674980f052c0a2802493930674483c3811a2d1c463888ef90e563c32388c7150e223bca31fc73f139115f62be911e8123024431f463b9db612320cecc87038e241c603818303de0e3439e819d18a60acc1d6863b06d5328667a80eb19ed303e28f8c0e8c77161c1c6928f0eee18ec6944c5396a635446a48c87120e301c2c3838d033a0c8494787770c860b7c0d1809918a62f6a643c33b033931fe0888eac989f02848c74bb98b0a0e2c5dc4907920e309a61cc6330d7d241e6038c390372241a61cc19d0676071a603c19d067607225ffc6fb1bed2f8e24e84cc976312942af47db8f621f6c0d3827b025e07cc18a4b0f8f6a))) (q (q (ReplayFast.packedGroup 6 0xd746ba828b00c6010404186151a9e0164652873f1bea47b627a87029aeb353c02c8ca523da21aa04ec217044200e41339151109e02746ba91b31a9e016465251b3a446017c65a4d759aea46cc134920900be07ec1778dd4a4130d8c1ae83171a9e06bc0aa91ed89a20f728d9c36306ba0c5c4364d759b1e017c6a3409d842e088401c8267109e0274904922319961c7c656409d86c60d7410b8221062e0d9c04e886c84cf213c1338d4490171c7c6c342679ad2099c682871f1b0e1cd46ba924309ea35c48f6870680730884112873d101646cc6bc8d690e56360c2fa871f1b0e1cd46ba8d6d21e6176c25583d5098a00e466c51b390a6202c1108217044a31dc6cb8d57243e37148d98225042e08844298c771aae202c90f8dc501f208946f7921f1b8a085c6ab873f04de379c69b82eb21a148862ef9220a43f08943a0855b06d215442a481d1078e36bc90f8def05e6490c2ea85f30bea37646f18deb244312b422383cea43f089410b8221078e365c3a0873f06ba0d8c0e886f9062e2c9c2e985f50e2a37aa90bc26d08d232f2593cd5705de0d9c1ae86170516379c1378b2707da10845958dd909ae05b468a80cf19d931de90b921f1a8e31dc6c5521f878e1d042ad873f06d215442a481d1243e0bcc2e9861724421c7c6de5221a4421c7c6ff521f8be617d490d86010e56358290dd21d24331cac6f952178e62363c6c585db1121482e2ff86011a9d48266a392078e3e35926aecdc51b5e0ff462c45d98bb617646dc463b9aba111c31d4ed584923b52902c60d0c3208b21f2c05d09b60f928fec3f7088e17841f0800107a547de08887eb1a5d47d609b913d064a2c3a661c435198547b6175917a805b00b403e51718c1645c28f1c34d069e486c3848314a3bf16448224a118a9a16a2502ca05141611e45084a05890e12045f245b5870216d2242c485091628126c6c0151b1934ae1c18d2aa3bb0d641de51db870e1d2a8ecc57b0345475e65391df035547561c38c36914b22942384d098ae234220e6c053039914e602c853895ef0dcc57b456786ee159a6e9c2bd1ba547261b2802b0c860d4c13151c18af24a628d8c597256546b61ba928a8d470dec35151a380e24a726e7c1871b9d465e2799142a32b0e6c1cc8b30a31f39e42068e90a307006c0925175869a0c628b6c3c925d52bde1bd8af6a2cb15442375161873a12ba8afc06f232545763848470978303245e0515581da32828a7c5510ab611ca8a3c59709fd380e07a80f31c05450e03883f2a27f004c00480baa26f187c2e948a5914a0fca712c0ed01ea3892320c5d3047a190289ac29715f12b7614d82a115b944861ab834d05c9447e87b85630e11446e00d800d017d445e07f8124a20f074488351158b0e1d4a813c5510ab611b257bc37f15ed227603d8176856f0adc8134253830a094a44cc89d08f22262883c1d504bd43fe2f9867aa1cf285423c8a0ca1c7190c0154ad785362b5a86ec5f1238219ea860c0f31c2542e65358bcd0146280a85bc9cd13b60a5450150b1874a0e9c87b506b9c1e03cc72e4a8f8a862a3a81bc58308a540d62dd92f0a0671614229502183a24082514c0a3145123960f48048911f2394447829511152396150829b11c909ce2db8272a04f1b948b94e398016002407044c1898238e2812c1e30cf540860e9822895374b6c09f4a2f871246c24d8c0a5014228ba4d6c9ad1361274e36b8194938b274c14a89c4946b028c51a4a91852e2cd24f5d0cf13d60daa4d8ca9115360a5c4d846ef8b8616dc3774c8f8cd2323a547c54708d926b64d68a8f053626aa4d6c295054226b2773cee7049a402280fcfff1cc605a47ba4b4785ce2d1a80bcfc71cc605747ba4fffa09639740b58f6e84eb0e8c0bf82749ffb0e8c2574ffb8afe44ec3a64ff98a2e21f609c8b0f095d1fbe36d887c84eb1ec43f787f5034e09d417b4ff78136288a7f6cfed06d532fe0c18ff6926b04e449a4ac3870a32fa4ffcac313fd3fde2c38c3c83eb0e840fa4faf865605da60ac5f50de11f4e3e98c1517191f4e36c87d29bef0ce419d82be84ef37dc13b85d299a7018466980829e5f17cc0f84f2b9da235ba64cc1e519313ca61fa8d369e470c2c19e4d49861e3522404c39910113b4600d801501c1270e86289c30abd09de13b801f01c137d623484269b533c8c8044d498202338e36782be992f0ac40a0c3a1028130961bb856d1be9278e1c789e295db04dc576469f8b020e3c059869e948b01bc8824981821e36a23e9c6d717011e8e1b782ca8f13053c2d947458946157a39dc581225d1ce66c2920085e7186c8aa428f8226430a0fac7b50fe207d2128c52302f1084611b83750f1107d61588325192d076e03a817682170de43a3409f8b6e17cc032409b8e8a3b440e3821101360d8461284831811026e3bb86d5251e0e4c2c3811d1e52026c1d383bd0642027c5898b8f184a2b345d98375056204dc0858c170a3e044c0ba818d8f460b2a085c9870cb21cf40c18393219e17c436a85870dc244ec103810b046a321c145410b823a2e3c5d982b1159a0e840bf83750306042c0d1810905961f943d887f50a7a44f2085cbb3159a04dc08e8b8f05620e840bf8375054a190c04c8451245a340c8978154813f17c40c186770c6e0904671828f031a162c0d1800d2309026e794928f0c86) (ReplayFast.packedGroup 6 0x214c3e787850f9243ac0fe85d90836180431282670d6235b2133c6010c4a01440178969090601f20fcc1fd0836016c39f873d04ce014402d81fd07c62104911860103fe0bac0bd826907ca0fe46fd8cc708d2374443681f91a3d0fe639181fc87cb176462d43e387a21c8c6c143d18e7e1cf4133c2dd182907f60fe805b044600e462c8d5700a235e407a826707a2379c2348dc523c200bc6d743d184de210435282898f96218c341426780b6088c6bc8d570e820d9c2ad873f0aa20d742a4873d03a20a2465e914f08de45b413686170ba636bc2f985f503d6378c3908deb088e2d2436c8b1a83fb016c111803918b2103c6d740f982ba33b204ec16919d9016e04e81fd04ce016c3a0873f03a20f4407c83c70ba617d46f583e309f61c0a1f1c7151bdd03e604e81fd07a2355c01c8dc51aba146407c43d181f2186c30a9026865300e46ae807c81f307f404e82670e3637ba04ec26700720d741b1809d0c52183c315831701f20d541ae83bd173a1cf419483d1177d03e60e885ef0d321c6c1f1409d83a217bc34c83e504ce016c01c87410e7e174c07c8da7005e0fe404e83fd0e3637521fec73f23d90fe66b8873f07fa1c0c27a83f887fb353c0288dd523d21f3c3c28c7281f321341fe84070e36361c6b289570c6603e48168dfe880f21341fe873f0e061c1426884f505d6101c6999170909b1cfc6a5860b0e3636f4381870509a213d4175809d22f6471c49643e583fa099c02d803903a231642f7884d188231141b3835d06c6183c306831718d20a2c1f28c60909b1a646288c410e7e1c6c634851923da027228cc60b00be1cfc38185190e0921261de88788d331d0439f83c7196512b60b7816919d1104e3958c64880f05bc6a943f982de3702133cd8b007208c401c8c4904ce363c1fe8d4703a217bc6b483f90c1a101a1fccd691a8e1d0439f85d307f2101e8168d9e87f303e4319895681f31d0434a826901f1099e3a0873f03a20f1c0fe8d970bde32ca0fec03910e907e6300805110a6213c8a8916322f5033e0b18d1480b70d8c1ae831500720d9c2a885570462016c06785f90c1a1844145850703f2368c6b28d871a4237fc176826683f311ac1ae8363062a07e40fe836706ba0a2c6b88d4f1b9a0f96177826784de2cc20fec36706ba0a2c0fe8cff05e2136c5d641fda2ee0bbc3e7881d07ca3474598826f1a0907e61b3835d05160d8c18a8d691a8e341c6c78d9f05ea136c0fc40cf83a20d8c1ae8315007208c42f7805b0e821cfc2e98231078e0d8c1ae8315019e255c0fe826707c731a46ea83fd1b79099e49482ef05ea341a0fecc411a9e0ff46a540cf878e0d8c1ae831506aa0fd431980cf077a07f46a28cff1aca0ed4178891a83fb07f4177892883fb361c69082ed0d66248a067cd471a0e363c4268da2813b027462a8dc107fa36aa04ec09d189a101c6d3409d87f2104c628405b8e7e336a01cc09d0072016c06741f984de2caa067c401081a369a04ec039013a0fd4020914a813b08946bc82211b2e0ed411282171aae08846cb8d1505da0d741b3804100720fd41b1831523a20a246bc8cbd04da0d541de8b2480b7019c01c83f5140d00e61108217044a0d741b18039109e02746cb8d571af2016c68a81f91b8a033c92184211bde0c5c593919683f302741128039042e3a746ab40cf813a089401c884f0442365c10b8d571af2016c68a873f019e32f41368057030207e48bb85f905d632d46f740cf844a085c110809d1af20f1c01c884f1b2e355c3a083670ab60da42a8835d0a920744234828b1bce181413781fb019e0bbc1798dee819f379c6d78dd91af215242ab85f30bea378c6f584c7095a1a6435d8b4e80b7016c42482ed108237140fc92171bcd027601c9151109e088410b835d06c6099c63b885521d6027418a80cf0c02488c0fe83e300b648ec4208cad1b3e364c79384691b1d0f8e39f85510aae341c64f8d1107c634846528d0f09fe017c38688410c2a3472652c7410ab60da42a8854903a20f1c17985f30bea342c68c92211a3d0f8e68882ef239632920fed2230c0207f46838c9f07c63484177917b194b07ec687826f08d234721f1d24322a6343a0fec601247646946d1924322a6363a067c217013a00e48a88cff194a482c6a7805d07c1027610b82210072099c63b885521d602742fc8601019e482a04ec217044200e4133884f0e7e0274658922303fa07fc13482eb19720f8c30d8cb589f61c321f1d151109e21040ff82eb03fa09a4911855b0e7e15442a4855707c61c3430a886d19810f8e26883e310da32d265cc2eb044232e44368cac997300e4427917710da332a658c09d042e00e48a88ca507c2353a652c2170442351c01c826718ee21548758ca5240d033e1b1835d042e08846528317078e01043a0873f0a92155c0e885d31a9617d40f58d610f7e335406780fb09e63c72652c3c70e82156c1b485510a92074492182f31aa617cc2fa8d4b1ab648846b0409d842e088401c826718ee2154875884f0e82156c39f83690aa215240e88001013a32941e3861b248613ec179870d0bea0bac6588d531a9646fc6b04cb1a44607ec134886b197232c48df8cc6994b000410b82210072099c63b885521d6213c652805f2366369c4b48441143a09ac6e48c8b04b646d2652c217013a089401c915106ce)) (q (ReplayFast.packedGroup 6 0x12b44c38011037e007c3a18018803f12b44c380110612007c2d28518803f16c449f40198b622512008c4ad130e00442bb802307ca19a41e487ca802325b43e785c5095a261c18485cb0b7a004400f85a70b4a02f400c867b1536431440780a701462232407cc93088e32123e7c5c5095a261c1848011003e169c2d280bd110e006446885cb0b7a19ec45b8a9b0c9a029464990c48033006400290c50b9f0d541b3803104b917162568987061216942d380230032004400f873d214a431406180048b8322642408487129516ae09481a2895b22cc256848112d9154e1c085c08a0b1d8c4a244ad895a008a267c0c9052e3c7a256c5ab07f31d5c4cb40239322008c2e285cb0d2a0f1c1e488b307f2164c2bb83e508de190c143802b218a1acc01883c71ae2349c6b685051a890fe64c3848b1165008e25685cb0b8a133c2c989870aa6150c34a83f90e7a172c2de80230b9e0e9c1c392a10cee08e41b58df70779133e2e285cb0d2a1cf426790c50af214643e781c29017044468447f980620d9c1aa825e8f9f0f1c1e4859b01be11ba3e5cd8108a91f160b48f54890b281423f84848f7f34bc08889d08f0b18cc041477f822647d23a5c10f02e91cd63af89908e5713140d147298d2a11c238fc3b906d51bce61583bc8d7715b46f246a58722199c3a54651872240c22d5c5830b55193e6ca9081096d187e8b08139161d17f62bf85ef8cce4a822ecc6671135132e09184ca8bab0e4c0d145c1866a20aa0a0c2b1064e1bec0a045198e7a060c2c390c487a30acc19a83a506290c261e883090a3116c63ac89968b570f2495445518af248421e8c3d112ad14662c985a90af212b62568996899f0064008917d000912b63aa8990892b164427f4491a0c2401c1268ee488a70e9c8ab44158af2104e2c885a887a300441fa801901060f42203c2471e110fe64c8876512890f461e883f887fb261c4c8875b132d0fe61e383f91cf20fdc74243f9878e100c207908287cb15dc96343078b260c1a1e8c419078e102c1ff8e7686d30e240f18c7921910ca61598389250d0c261e382fb8c66109a179c7a9107212d2133c30105f507f62db85c10ced06060c085b10ca107b602680eb23c907ae2ee8624839b18dc6db867281df00ec1ea40e98af236b2067c52b0b5102762ad916480b301649144073943a43842ff86a724ad016e24c87f92185013e39f861d06121c1201cc7170e1e37aa018c03900b60864018804f081a103c62c404f989a106c6d740318062016c0e8804f0bea07346d381d100b6013c2fa81cd006201cc6e482191b8a35c435880cf01ea08546c780390e821cf4215809d0882112433d825b191502762ed802f07a6203c3fd84950b3a05bc0b48dc1099e3392039c05b043200c40e8804f0bea07346e28d710d6200e43a0855b0e7e152432184530856369c223894b17ca45ac35d404f819e016c10a821903a203a40778267039a17540f681eb00e6013c353862510aa43ac0fe8d8b02c6342a027cd791b5e345407a802f088e013c485407380e60bcc19483fd013a365c6c58da119ba1a9c57d409d87a203d435583691062216490e809c87a3202c6bc43698922111c0b48ce0865301cc17984ad1b2e36843948d9285e70f1c2a4855701f6009478e83670ab613cc8c986f301aa46f2133c0ef0c8603a4067803100b6085410c8d8f1b8a35c490d885521d6369c0fec02f143903be07780e9019e016c10a81fd0be607b40f58d9b1b6635f46f9921b10aa43ac13387bf02c612ac678918d1a3107f6077803100b608540e881cd1b1e1cac6e841cd8e821cfc1e3913681df00c402d82190e821cfc0e88dc51bc60f1c30f81cc81d3033c018805b042a086401c87410e7e07442fc80e901de37146f183c7039b17cc2e940ef80b6086410a8031019e17e401c81d101d21d0439f835506ba17f407781cd0be6174c1e38d8f085621220e6d2191b3503be01887410ab60da42a8854903a235c46c38d7d078e17cc17940e981d21aac3538d7881d3156c2a4864308a617e43a0873f01de111c07489030ba60f1c215894a81df362c6d78da70bfa36f40b18d0b09f60f42074c55b0a92190c22985ab0b6200bc22383d3101e217c3fd864f01d217f40778dd11b4238040fe873509e2377a077c6d916fd03a66bc80f50921033e018805b042a086401c87410e7e074462c8c4918a20f1c30f85d30bea104a018c0390062313402d8219007200c462c85db019e17fc62286b11122220442a8853186243ac8a891fd01d217cc62e40e98bfe1d0439e922923fa000462e896904b603a2067c05b043200e40188c5907b24562018c40300b6086401882151b2e014c1ec8daf005e03bc3bf915100a60f841ef860709a237bc1e880ce81df016c10c8d7901ea0ca2074c4410cf500c620485ff00a6016c10a8723006235a46c58da107f207a40f189f5005e215442c90eb0f0a25a403e844101de03a46409185195900c6391805b07ca07340188ddf02c6347c38f8e0107fb13d40fe403180b60fe417081cd02d2058c6748ccf00621c7c67c43f98e7e1cf460a43e58e4636e40b7816902c636ac6708d0b098a1f121e8c73f0c3a0c4c38641fd8e7e07e630e870280b7016c0fe81f907a21c8c6b041f98072016c0fc81fd07a20f8e3918c6484cf176c20a91e683f3016c1e881f9109e) (q (ReplayFast.packedGroup 6 0x5e2e385bf03a6003c00b81d1010618d411646c5871647622eac13501de0b1419e4135826a0bd6162894085471c8c75b413581de0cdc09a82a311fd0b6e45e88c712210a8e151800f004200743b18983123206ec05d88d30246028417a42a3858a07544478c71054504d61628135111e0a8c1d582da826b0b140e081351636133e3ac8992826b0c8400b801d072e0c0c18283ab11fe1a0407087ff10021ec409a8f4111c2032448641358756243400b801d075603841cb82eb03a62464470817f22c203242678ca91e6e04d4108860903fe1b143e6882f0df90bd60878eac85b7074c0ea882c81df0b144a0833305ea408416d82c503a6003c00b81d1010618cc21284230546411c82490032072412c2f4860b00be147c28b8f6101dd0bd6810800f002e4712177c5870ba90a8e17788f711160a8c45142ef912a24dc15288ea858b222419d82c485db224c17682ef1f850bb617a82ed2071224e82982ed1f950b16810888911260b142e383a7075217340078017003a0384041863308461ca2444c2c5075222d41d388d911ae22a446d83a50042005c0a888cd052e2222466c3a9074a237419281d3077240e42e38fc320a20bd43d69052916b0b141d388ff074a249c1d480170042054409b84cf921a005c00e80e1099e22ba454c8a9058a1b541a6874d0afe246436d89749153264c36c8918858f14ac90842c5858e0b1428cc75713050b16162873d13250b1e47f88b5058a003c00e8b71037e02ec28c8643115222bc48c81d111a602840ca82c718e922a639e891511522334050810f18dd23a61aa83bc916b0b141aa8d7691270cec16d42c5801e075400b81d7003a0b141c38b1b06d600ac00286430ea2030a162c2c503aa005c0eb83bb12250b1644982c5070223ec2df85d10de22c3c1c088e9070a1d5c47a8b71116a0cc47c242c5858a224a489c36b030625c400242c5870a0e0416289710b7e17440e886f1122630c462082490e4e3b3a620c64303a21c9c67a4c3183a2093412587272005244e489824d049640424b8c00f003a02ea489cedd04923baa449c1d503ae30ac1b547858f0a245436d89708f0b1b6436b8910858b00ac86787850589221620691c288ef407482782471de90b166208385070216fc2e883bb0de2221445482db11260b143ab8476858b17342df800f002e07445b880830c66043c33a82c488ef15cc489847702150b167c18fa1058a3d923c2c02b219e31043c283bb05b51e163c28385070203cc113800f003a02ec2e685bf002e00840e8808302460fd431984250cea3bfc76c8ef51e1242f475c478598621e14620c3bb20411e161dd85cd0b7e19d400780170f0a0b6a618c3810b7e17441dd904f0de21c9c8344c2b801e005c00e8183017600124bfc1d503ae0e0c88390e306d5244e48986d912fd30563388391220d301e2e685bf03aa07440f7867304c900d61c1800f03aa074400e8035220d231e08788c697cb19cc88348f785420a9c47b4b71801e00840df8122969306940e04b3d8daa0b2a209c575082522f6088811311792cae5958403081e3e1a595ce3107ee38ba593c51d0f7d2c96007801d01760d840f74b1b83061cf41c990ce84a301ec1284b0f91d21b6447d48b591d2043c45a4afb869a0c5251bc2b11bd128761019128941332848aa8e02940b02940518a3c93eb047450449eb8026002405e49d98b2e0f9c37b499b8fd6329a4cbc50d1a79251e338894693231cdc2b587f6930f0f342b484ba92db17b487949698db612da4abccb7001a452a4a5c58d17810d0605081f7257d047e1c98587023e0d0248fd0c3123e12ba4a2c3e7228d035e11c80ad01ae4a6a49fc51f066647da496cb0f035524a61c6874c92470f9c237464f8ada0454327475d82721d7248fc8390f69246e30786cf0ba50bb617882ed207d0bbe7e582ef1f71242e91781588f1718548768637025900de01b878a920718dc30b85d291df02d422a46418b224932008c0110c81234600889ea917700447fd48b780222cf2459c011180d22660088c869123004448f488d8022266a443c011117521e60088cfa90eb00445b840d980220362431c011146d034e00880d290bf00444ec471d80221c7232bc0110cad1a260088688909b0044477484980224b42420c01125891956008865490630044961480f802243f23e7c01122f11f2e008913a825b004409645d38022174a012c01100491bce1c086f28f2b03ac8ad473580861e522e5c1af19a517160e181af0a0d17063a0873d0bd619ca28cc0310a32349c63e824d1af900b6028802c8b7b020c01f81a2858f0b1c63741eb8bfe07aa28cc0310b7a146469d45bd8492091c64945b1807a217228cc24b18e9141601f914a895b16dc381419182220642131c01104c6097c045910a86bf0d7c1a882e281570044055800487fb00348d343f98ec62f321e3c3c70896111c77e43c79e121124848401990722092008c019002214144c3401180220f1a184c3a506110f9619a9128860f0e9c86d40118032261c1fc83070022348a1e4c37b1a5d0c2619a926e860f0c1c1e48019130e0c244c843c98d2e0f1e00c8735130d0c268ea83f8860f00644c385c10b9616f41838677003200441e3830907f90c1e319830686132a3c950430780221afa011c6ad0d4242ca00fc401083639da00cc3070023) (ReplayFast.packedGroup 6 0x14dc1a382c7077e0f142a0858912de232c2b584b48b131cdc2c488c90ae61fda2c4c58f02fe0f141e1850f1322221a2a0c7370af606fc2d4858912ee25f44a1856b02720e742a0488d882625dc29b85910b5215ec2b0834711aa0efc1e284b5822212d434e454182fe0f141e185410f7606aa1a3c537068e25ec2c885a9082615dc2bd897312ca233c45584bb822215841df83c51a1212d63d488390a3e12d21a3c5372422163c2b0857512e6143c25d8347107d1fde0bf83c50786163c28b87f7110f20fc25d4849a42214de29585290a12221c41b85370b1e12ec42187bb22c22124448888c9133044425a4891877e250c07486d51ab206fc46a488d8a5625da424c5290a56221c41b85370a12163c25d88430f7645841a3884912e624bc2b981bf119121260bf83c5078626442b6893d037e233a1a3c58f0976210c3dd817f10920d1c25745378a120efc1e2896f0a6e25ec36b856b096514de29b85690ada256c4658393037e24c461b876112f1221e29488870b1e25f2443c83f0a1212ec4be45378a120efc1e284b3096a1b540888777119512ee1e283c10272137a25cc4b90a6e12ea43cc9090ec624243ab8be090eb04744fe486384720d3c15c825f219a0114012484d90b6332451b484987860f143fb48418756493a418c65901dd20b60369132901f448465d47cd8c1e0c2c3d641258086370c09244d787560ce492744d389ae134c7e747cb93ea2dd23c5cbf70eb62fea3c2c59324651d967e78fd709a63f42378c6f1021e044c53746f1949a04445b946998be218e4077400f801e240a344c00f0f15098e00782628ce7003c34c4011801e004232bc00f1385195600788ba8bb3003c45b45d3801e23d22e8c00f1165173600788988b8f003c44845bf801e22322a5c00f110d152600788788a33003c43a40d9801e0362267c00f10c5034e00780d28997003c47b4323801e195a16dc00f0d110b16007884c84ef003c42441ef801e21020eac00f0ca9074e007883083a3003c40741c5801e1f2a096c00f025903be00785d2804b003c0124035a3de1d32010c57b242100760b0816d1f85005e0b0816b1c75003e28c882d03aa074400780ef038a0e4412e8765037e2c92007c82d001e152c0df8034801f20b412285c70b7e074c00780210ba2074413b801d002e08a4116863507ea07bc37881230f9a0e0c1dc8c070646152422082c483df074c0e880170452133c16d4017905a09dc00e84cf03de005c16dc33b128100762e685bf071e02e45f240178b7e17443788277002e0fd40f7882d048a003c010801d017a133c09184410aee25041dc8323058b155c26682da83df171c2df81d303a208ac31a8425084607bc13bc2c50f9907be2e385bf03a60744115863507ea20b42e681d504ee132c0f7867323d5132e2df85d10de220b4122800f0042110405c84cb05b509de2e385bf0b9a17442678941037a241c13b85d88a3320b43c2851913251e1607781c511ae22823b6c4bf0a5d0b6e2df85d10de2003c010812303a20b6c3c28f6702b63e42162c1d503a21db41624927871a1bd244ac373219634c22ecc5cd0b8e1ca2043c0870bb11f363e689370eaa24ea2a5c4cf128115262a4854b219d033e2ba80ce8ecb1d9444a492583ce226a48dc20501ba0a3248cc6bf0c6e1b0248ac231008208aa188c311061a0daa003c055010e001a204c2b9254507ae20481ea8f2b100c3ca402d81ea00b48b486a89227127c661491187264452486c5ed0bd612a20abc00d0012055a485cf7f02ba39ba477c58511dd22261d08888832315b40c846bb822a1aea163c575058d075e0eb891a8c83149432048ff8706345a1f2c3a507c90166200805891f700c46934875816621d247bc73d187923d639e8cbe91d70d944e348e1870e4702446c59711190046443801090130dbc404409f8bd6027a46ec32b17fd23161958a1686fb0df446248db874a2b0a46cc2bb0da522f624e8527128907161c881c4916b1cf474c45d9806632348a640d18c120342191c97f0589099619182b10f4507163339106826b0e442ec40ef917a1cf40778391026a433c4bf81c4826b03bc1c888bd03a204d41dc8d2d182a22d404d413581de0e4445e81d503a204d43338265251e2c9209ac1350135235e3af898c826b04d44a048cd86ee0b0a45ec8cd11792036294880c918f0f9c48548bd917a231a469c2df0679231e46381bf1281231e59288c7128222f4466d0a501dd231e0ea81d1070e097416248bd8ec2263245ac4810916257a0c9c3730ae2064a457c10f133522a694f85a8914712643274893866e2872447c58d2279222e2908be8852b0a541db4889826e265a416c0ef115d1d963b088a28c3f160c6d845d58b2214942d444138a4a104a17ac5170c3d0a0628f91f6826b1d944c640ef81de0b1409a85d505ea20b416f888903820a043ac877711f50a0616288890382048419082df0212222c14088030f4225d4470851f026e05d2445c7590eee2492444c88b11fe249c1b881bb02120c8414088010f4e234c417c0a1031d20b6615882d0e7a17541c690cf03ae074417486eb05ea003c00e882f0b0e068c44480be91171d8c08e4889871a1d8461b898c905f0b140e083af111e003c00e80bb11a625d447f80a118fd20b64c9875905e91f363ac876113111bf62148227084d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4c2ce8241003217bc2bf838709762a1c4a38c11175a221c5c44947867635ca25dc019097609048ea81bf1442307c2408c029283183c09649399e263c7c0ae8e1c91c70ee419d89fa91ab00540048128897700640df8293183d03f600d80fd24550a4e3af8c20835314846074019848225042bc8947257600640e089410b2609042bc89470b52429451081a911aa350406f868f08e21afc20f8708835325044a382410b2615e42d48a21214a00640d48953180624e4876834d06a212ec06f868f12b20a4a25dcc030666238c25d86a3150d24e61208941128e288485280190b2615e42d481a912a6190c49c82c70666240c4aa80df0d1e11c43848d4092730ccc49c89030a5e256425d895516f62ff41978a7692b3037c347912308e1255649c88e309760edc351880114861f5495649539282251c12085930af216a41c688450e9a43b429786e90dc607bc4a8c54b0c4e1afa149d15d052506a62c985790b5214248528903178e2bcc533881506f61eac3d487d7107211f45de80cf179e25445b4833103521fbc223834904a925461c6874d21da1ba4371864303de152c12a8c9d046e037c59a44bb960628e45728ad90ae212ea00ccbd90482251c4a090a5144200641508b0c80332f644a08947048242943bb928f0cbe194c2c985790b52254c0dd8a2100320b1c601847d17e900663bb928f0666006436a8643161a1a044008c03182225445c449538dd625342974951814a044c8d6494d8dc6074c2a58d55193a0fa48da806108da0bbc4a4c43d0bb1179e196810f18d50cbe19785e70fde1e9c1a189a0928f30843b08bd89287313c12049419282307a2e3c435228a171a4a0c76317b124f615c831e927702cc012493986e60dbc52848b78a3e22da49bc6cd02060f2a498c66d0cb603ba497c3e901dd245e36d81130f451f661d587d891ab235456c829b15e5243e2dd91f09213157c36883ca9207240c05280a31471240e58180a114ed23e63ad809a91eb0ccc1db48eb83c61bca120c2411845237e34788f90d7d1f6e39f912a80330e7456440078032001a3bac0190ee91dae00c876a8edf00643b742418eb2233c4758bd90482237c3ed88f511fb1a3c3fe91230f0923d646f88cf0fb623d412048f7a48a054a47ac59311e91f6e12088cf11be06f45108a8706fe05f439b88fd15922c345a889010746032411b82970f4a1fd43d882af11ee0e9419c87da91fb19a4476c5770e41090660188df119e2a1c4768a2119fa1ebc43f83a706fe15cc2c9868f0d7e1af432185eb0e8e23e433d824121760a2c38480cf0dae304247cc8ff043a0c1a476cc03144233f43d287b1037a23b456488f9161923b667e87ab0fae23b45a848f99b7e23de5d68b51074224e247ac68f1aa21afc416878491e308dc14b825491db0a5c11b837c91d7233c0df8bd891bf1d54610455b875a3ecc46f85d10ab60d9c68048e387362d4246fc5d111d610f468048d78676077246ac2a11521233e60f88cb8eae308a464c68f060d230e0f190c903321bca460c30922be0f92431c32310c522ee2c385ee83eb07d489e48b7822625a2459c6a50cce3434371854b0022189c35b48b18472251a455c3870ca922862bf81c50951209e05388270f55224631c90ec910f0ac419387ee90930f9c21a8ce6906b06bc2384265a4f60992404c59904ee06da057c0af016a00922c4c5ed0bd6244228ac49d078912e610580ee89671c040e242f388ce141a00cc01905e626121e2c52702b10f0e2c38be285e71d7c3b182f3132a250c4c791d512d6120445842f38eae0bca1e0c4a5028e045c93443bf9986128426742f3803226120d4c11309710066448894300320bcc1e283c112fa25540de88e31162163c09c851509be210c3dd81a912ba11f424480c7121e25ac4c785931aa1006645888ab05e600641df8949101225421dfc47d0912258200cc2f3110e1494455884911421a5c41a801908fa25940df90a5118623c42c490810791006645588a1110e142417983bf078a0f0c4a48953096615a43c180e9014a190c36a8019089d20d617988870a4a22ac42488a10a1222cc41a81bf118122ce17988870a4a22ac42488a10a1211f441a81bf1185212642489589157221c2928977110e142445988351166162441d87af05e622ac4a984891b2a0f240c8898b122e23f404c8c5e915720ec3d788b311420bcc8ea8361079222aa2c4c56d110e14242c448b391aa06fc45048ab91f2122447648a19122250a44cd201239e0bba44bc3f10105221e44387fd12d512e636d84b89123221c4b58891189e1d644ca48918ec2263a446c665206d12ee1cd84ba910f0bcc4aa847d1161212623e894c89670bcc4a88953214a23b200cc0190965202623d8483112d12ee1b9832d2196216a1a3c13d10110bce1a3884905e612ec2a888df0376233a25dc2f310920d1c25d855111bd12ee17988490b2a12ec40388aa8977165417988070b2a0bcc42485a90aee15d44b284bb12e5201e2bc85a885e7142429582f3100d150636d864e85e715044bb83bf078a15b408882f31a61201e1a388e3037623523bec8070efa4a341db48498eb21502413c827089d20d62b983bf078a0444179869c8fef42046974589877e0f1444c454192860d1c0de88e28a6f20f441a4347868e15e442444b5986e0e4c0e04347911a) (ReplayFast.packedGroup 6 0x326c183823d0385083611c820c81a300ac3b491c8813b08042c480d10bfa02744ad45f7943627a44d4888713e5034606882010b3a26da068c2010b1202742ce80d1038622ec4ad45ad9376286c4f4877f13e5034610083831b4a02742ce82010b1206e40938521131a256c33386a5180a14cc7ba89950b3206945968f9b09fa140487b886d1ed6034478c4589813a11fe3af8a2488a71d0467b40b98b1218d2058ca2508fe285204ec201070602c447f83a70b3a027405c81c3119208f62d68239042a08144b0889b1276373c19140b98162326c04ec09d040202c447f83a704720e0c2ce8ddd047a037c0e189e3017225840188a3901b108f61c182391bba435c1d390fb08a62d4430c82151b9e08f40774485a38e1f0a04ec0b1013a037c1008b3911fe0e0c2ce8da50676070c4b7814d070608e41d3894501be1cf42c388b508ce2c9204ec20101622ce447f83a704720e0c221833b128a12141f385f7166a02741b545f7840202c422988ff067608e422190fb0d2218640dc814d11561d7c34a423b9e7a03ac731414d8ebe1d5c61440b38cd23012058c0b104020e0c6d280b30b3a053411d8f2b117a070c1c189e3017227f419d91dd219108ee1f388490b2e0e0c6d28361075206e44a3886d117a049c33e823b0bee141c86884ef098619a46e384ce8bef06141f38849094a27ec267860d0afb0204215423b8cde079c31885f6829b02c410080b30b3a08ec8fc814d161908ee0598361091505360dc8a4d0b2e11a40a692cf0c2a29da0a6c4350b2e1e342be83831b4a08ea058c0b10b3a02cc0e1858501724432058c201016627642cb8361075206dc0a3814d0162371c334848b890e1e2a059c48b0166231c35f45039606140a34aca8b18362ed44438b908b8b1d7c56844dd8c5e03ba0e6c6370c1a1372059cb39016608042ce87f912ee02040e686330d82199c24085ab8eae30320e6c0610706369423184690b2e13bc86881cd077a35cc436835906ba0ea4461873b0a0e461c2d541cd8706369427790d108c611a42cb82210676248c11e81cd0d2a2c6c96089950eee1712491c061070633ac0dc89a08ff302cc10083831b4a3d2459c84630b3a1fe41de8d7304620d7439d823b0c66122a11dc86d08d208ec29984a3228d1fe60598201070611a44bb842b0c1a088c11e86330d2908ee234859721a221b496740b38476231c10083831b4a02cc4bc823b13d61b043fc8922847b08f4570423b92f20804059859d070635cc11d860d0446466c3068b2904bd08ee3fc89eb0706369411d892384b62b623fcc9eb0b2e36ec01e843d1246020a11dcdcb13d60e0c4a38da51ae62ce43fc823b03860ee42778955057e01145f88d13045908ee01e823a92f308041c1859d016635cc504897912ed2ca611e869492f30e0c110808104ba0d644bc81c295e70e943ed40b3891602cc463c63312ed02ce2458b290166096c36040b3840206e424588bb16520e0c6d2868b0b2e2ce4032833b0d820c8c12c873f09462bcc5ac84a301662da400a8dd3010619f429388c696d3165c49d8cf307e2141a579c065067608b487b9109077200540378af296b31b3c38f4b298402122c0dc88bb12b216341c18da5141201d424085a312ee10240d1810916521ed43d08173026e2e8a594c94b227a2ca2431c3e70a0d0836106886301560daa4c9c2390706264a5a8c453040a02c259cc02b08221da63218768964b165c1d38239070625142af8b3501ba118c06c8b25060d2cd62cb90fb08a61a4c52291ff0a0d2c966e78b2490c70aec1078862964b44146a18506957f1b6c55f4b1b8e7a15fc89749799f66051c404843d12f12c3e2dd90d48917122c2408c0a961b323c0e14b0389461c12579c36b19c6141a572c1e306be432201fc49d007e2b94041403f807e1322572c06300ce411246cc4a311b110261f391268293052420448d98dfe236256cc22d240a4422561ce1704b9268611089a104c108ee110823a952346a44f58a90932743944c9825e8f1716743c58bf89523370c0a84a778e7e19743fc4a6f80d601841184a67a03e3ffc0b7816d1c5529462db8ff492ab0e0c1d48fb3028e0afc4aa4a4d835e070a521c0df038528e60c39112946f27ac9004a1d9eea412c0af8fc6942f15144bf8fbd09f927f67688e39025125162ab8ddb06d5025e012893b012d225e4a28897228d27ee2518ddb17e203ba100c9f51386199c947820093eb167443c49e58eae2ce2164c2c90215271e158810f1db5270e3b1875f17bd18b6316842a9347152c1f79232934300f411d4997823643e2448c1111801132e44884ca932b0e442a284a30e9a25ac8764993808a45fa4c8c45f09d9263e0c38bb088731bd436484fc816310e40588024931b1c2c4d1810f13c9262e917850693130af4951498586660cac4c246b98c5e1ae24c2c33116b1260e5ea8b6d0dae2d9a4bfc545236d1976337865d01dd10e621c802492fb1b5c25b497b87da18ac2134979829a09dc3e7809692ef121c2408be68b57151425285aa92eb128c28044398f9e10e24b7c23912dd25ce01f82ee815b04a401280ad05dd25c625186d292df0e3c64c493b815a24ea4b5c66d0de9259615c88b492c308e412e495f86462494008495b8eae289a4acc75715a525563e7836a8eb7289c3ad8a2492a7006412083871b4a)) (q (ReplayFast.packedGroup 6 0x1b5c3a348f98dc607ba464c1ef21d922ce07487830be20e1c2bc873d074e08e40688035126217341038306822f1b8c08b81830e7a22cc1e5843b0abd1d4e2948c468cdb0e4433685ed0ea522ce0c1873d03a61b8c08b83e90c560f2c215855f00fe2522457c23907562592448d04708923b823f5ca0712de0362240c48110b5193e09e81391549176688d8d8502a516ae2d58a4f022629d22d5c10f02222de22b2c0a104a90fe605885650b5602c41fc80b1157a2d440138c030c9e2dfc42285d88c9f02c45a88565004e300c55e839302822c922d5c1b907f115962b280b10c9e16ac1fc4147828e1e922d5c5110162009c2ce85ab14fa211429688910aa61c1c5d1813d0df63f9c7cd81570189193e2b280b107f202c432747758c8623c2327c5ab14fa0e1c5bf8567021e1ea43d088c51649189e4f680a115d5176660088891619159601380b118050ede196836f076d0a561b8839b052902c63b180b0828f20f427040b1828e02c2240c10f0fd5068e2ec81a2849f04f409c8aa2828f051c12781b912e511e61038d40851f0f2c00d801522361da2127c1470902093c0138bd9166a051c94786530eee16741478b6f108a074c29684791786189c1f48426851f1594198864f17ae044c1478cab0ee9193e23c864f178512060138b35115e120442284bb1376286c444855313e522be2408027166a0e4c25d89bb13d205046d289f28c9f4a3c329865f115e1dda0a3c0270c9e23244b98b350b3a0e1c4a38147090226a20a3c565028e1ea441c848121ce27a414788b3143523262408a2091670e1c2bf92a10e9a197c32988af8dc225440e248ad9b4a2b6a451c3510779193e4a98b350ca215fc29086a50daa199c94788a314d62f5c24c864f16de11e44598bc29147167459a86510afe148435286d50cce4a3c4db848113d2286c45189a890270c94457429d827a2aaa14cc29d05311fbe19b8cba8fc70cd4798477b827a04e44d7469f8662277a147c6db051d156e4e08815133d035634f85810ab606bc06d80d5099e074484c47758a22304a0edc32103b51dc637d8aac8b3f04f409c8aac804f009c2cf8b28804f009c0be89168edf0cac1ba82b1022635ea346c047045917de19d8d168b5b1a3467745a38b3a23e22cfc4810b3d168646d81c28b3f11fc013817d21cd14fe54a864d159d146e1d5916e8813266405389aa87bf26740528a328697080c4f084428523161c94781fd12a90836018820c849f1d8c55841ab8b1a146a0bec633249104d61c38d17026a199c11186c0828f216c40a8ae8804f009c5a580270902276a044c75f16a9012e3ab8b56804f16840138b29013a009c5858237142a0a5c5a889790a42245c2cf8487011229f40c181b90b0e4a3c3bb8945129a190c32f8bc116fe19bc3d987b506620dd421e87d50f42012c12a8c0101e2044c0bc408992ce028495c837b06821e943d587a90c861e643eb88392542476c127857f08121b546008891018e12dc6ac80f70a7e126c3f1802f00ee02243ba8812804f009c058413b83721712099c75f1629009e240897916a22d641c3809d08f2245c2cf85a3004e26a40c1858703724a3c3bb894d0ca6197c337843d0486012c52685ac809722f402588c8804f0f9c2cb88ad046e0e1c39e84d102fa062c053881506f603043d287ab0f521dec3d88839035626ec0c283a9028e286c08882910fde27cc2fb839f065647dc097813b026606dc06380db01aa28a43b888d106d6009c157876f0696205c1ef8c888fdf06142cb85631452094c1b589e9055e0cc43f741478a4e051a0d5c3e7074606b40d580c7025e11c42048b678d12262a5acc09d090227325a8cb350b5523e658b88f916292cde0dc8a76966b12044ad4b298ebe302a592cda517452c362a98ba296071d7c5454af38ebe2ed2570c75f172107de40a80a703ed2b6e3ab8bb695ab1d5c58b4a978eae2e4a53bc7571519146e28d877e9453024485d89b292ef15fc58d8453134125160dc8abc8c97029451446478c8e192c54b4149829e05242a4474b8e7a1cec21e857f0306114c1f783f1098f07144a242d786621d2a058c4810161051e24e8159117a15fc1c3873d030a0ea40a3814f1636114c21e824306d625dc67182d7098d293657986f4948b28144d480a7139927ee14b829f162925de2bf92cc922f25dc87340978f9e025a3fcc333122d00de2f4803689df15544fd429d853a1fe211ec4ef04791ae633186b88e77060c39d49c786ee271a50fc3892511244e39f8912861b0c3452248f98d2e23e24a9c09d12a5281e11c844291270eac44948858bb622124fdc5470991146612d851886830dec1a0407387ee01ca2e9c3930ba5232637086e7119112ce39e81850e7610f42cb814f0ac6036c25949a1812a090a4cac39b13b5262e2cb898a929b4a3c329865f0b0e19443bb8597129925e61fc89738902287a4aac38d03a61d324a2c1d10785248e37486e31193152c2df48c78ebe2cda259c5870e7a12740e8845305e612cc1e148c3814e270242ec11116cd1fe63fc8b37054a2b523fcc29f052e2bd23c6d13516750a76153829d05422b6a3c5c69110b91da62ec82ee8d2b07c4023804505dd1a4601e89728cdf165c58d8f0e8b1343dc884868b08e108f68c8800e840308ac5038230813b02742c482010b3a0e0c1d383bd0d1e) (ReplayFast.packedGroup 6 0x476013811c8a43009c43a419d804e0672286c0271445121e286878c88ff009c04d43f98d920f2a157c07f045909ee21a91f284a30ce4565420f871e060c10741ab84720eac3ed82db0355083e06b820d8d1e06ae11c83ab0fb6436c107820d0646097a0a6c33104a104ee089810f150904ce39d84ba811303fc094404b849e0062013c027009602243b18b6e8113009c044804b15c102264fd8027152e012e025859d01121f1207bc32d0ef9022602580f7160604ec02580f7160602240a683871a2e36941908af3111e06ac09b83a10f6a1e843f8804b15e60ac40a683f908fe1d7c60d88dd192217dc25d8bf90a4e25ea07bc04b029a0e1c1fc85830e9a1b542b387a90fd2271c6d28af28113012c0a683f9070e11fc04480f7160604ec025814d070e11fc1fc80f716060d840998297046e0dd43a88643129603241d187b30f6e1ed43ea87e70fba1e8412a827b013207cc17781090b1a012c0a6838707f2160c3a686d506c204cc1ba83310a420b2c8fa8175055e2bcc09783a506720c5207bc04b0ea20d8432180f68097012c55184868b0b28d4578404b92b6012c3478c390b09121e1fc804b0b3a30bc0e1404b80960fe42ce8c4f10f1012e02583f8842322b4543404ba3aa121c108804a890f323c2434211930e121c1c291d51b4a06e456a895915b60a5c0bf83a31296032415887b3042232a479581371a05233e89f9200890f47544c38a770096475424392a50c6602cc36088cf15a9261e1fc895b0b3a4af48ea81c892f3018c0a943df81220f7a13ec62f04f925de35e85eb0d7d259e1a7917491c71b840f744439a2e0d44221485d915e2172465c6fb172d22be087811314c922b637d8a5e873f2cec1cf8b96822b045436d89868f1b15ac4b3459b86ca25da2a7cadd0f19132e2a784ca877f166c1df48098ada346a0a4c3ad02911f164e18d628b8b0e742e2475b870e345a3abc58d175d19660c388ae8c971d5c58e42bf820a0afa313c3bb11c50bce2cb82f2865f0dcc19745478a86285a265c547099503f60c380fc877f06141df40358e7e00d21efc3df14b1101e2038ee704963b52203d02f080e41922fbc393251e196432a45c587462cea2d1c0a7137d156e76b823d245d14465228a148a07161c947865312a9128632589b115250f062ad89f68123028c31340278b3a009c0e382c101a602421afc4a1132d0d061bd91f685db100c84d423b9c4a08ea013c3f905820244013859d18da034c43c42938c5618c40774027804e270a0d9c185156d009e0a683f9058202442d98381030a1cf42c1874d004e134442281b31abd02c60f48d8906bd009e05882930eb60b040488293185e009a149c3f905260534160809101be160c39e8599058202441d781851ace10d44bc423f8a0613fa069c3810bed02c616080910b3a006401381c9075e0f045dc80d3047e202204ec7c51c8502464568553013a1d5c04888ad01620e8c25787b70fba13440aa83410e0e2b6c1d1859d12b6032419d89b715aa08dc14b827b03e60bb21a0c091013a13440aa8757115a02c409c85110b3a211429689fb07f20d0423f82971f8d02c64ac83f923aa171204ec0b1013a168c3adc9fb1195168e149809d813a279213ec6610d8102760588757012209f404e87568b0b121c952409d804e47544ad802723aa16345e087b70fba0274064802707462b5424584870cfe2124952448b852e467a13ec09d004e0e8c2c685850eb62f0406485a30f6e08dc14b87dd04fa19fc424848a8b0b009c2ce81c30b0a0e8c2c6834108fe4a843bb82971782032432c81d30f6e1f748cf867f086a0fbc67349e5816202442e2802723aa02444ac40b193ca02c44fa89e50ec62f1a4fac02713cb270c63689f4918f07e465d475793ca231c3ab875f164227ec58f49e5918e1d8c58c48c7918e2c1c04448c7918e0fe4636876313c902460488acf0111231e3b188c6959f02445678b0787f247540254acf81221d8c59d42bf8da20afa54acd6b045102460488ae101221d8c54b8b6f13f747541fc49d9845624547974147828e34ba4a9c6fb13e5233e11b82971649024604888ad07020fe459b8c3703722c0a456cacf13e91e6658692328c5b1bec5db4341871a0d8461b813281230fe4048838d06c21d4461b864308fe03de09989fb152902464ad859d0682254c467814d15aa0a5c95f87ab0f3202840c2859d10f20ea41c08487254a276442483e7018e024431680f6868310d45948ad5046e4afc14b83410f521e84321859d10f20e045838757183a044446288ac965316744db8878964b190c1a0462d8c7e01d4316854a961b1a2c21a891315f707545834aeb98061bec5d14acf93860e3461b83f8954b00f48cc4aa3a57a0fe254ac2370681243e48783ca949f28cc8c74a4d869e3eb2519c40b082e106473d49e180e2054a00bd017002e3d340b28e2a9383185407748698012048a3b5c1110ada333236fc76b10d21b7a4d7c34f15f507de1bd81f692fb44f40fa91f50f661c4c4be49ab8e32404a4ccc13706560a020d4c517035125f63f389c692f3157c27b86f685eb0ccc17a43b7865a431c1db405b8226016a1a5c3ab06951a561c98587252a1a5235dcc2521021aea4b9c4990a1a15024b3c49912f925962b490c292a30cdc172494d8c1a02e24a4c82d08e5251633186c0922f))) (q (q (ReplayFast.packedGroup 6 0x524236874d21da00d434c43ef8182049c4c2833d1ede3b8413bc98d140a16aa12bc74d21da00d44b541498b3201c40a4857925821d320a4c5250c8235248224071829206142fb8b1b087a01c43a584b307261cf42c0845307de14342c1859908fe1ddc32886550dc21b9c34585bf01b6037c51481b503a20dac177911b0b150526286847f0bee095c0a4866f1f560f9c03885870e7a06140d784eb186610f413b86910856073494741498a1a11fc12b83e725ce1f2c286807108fe17dc12b8fab0b0e0e4c39e85830b32061434884cf094a263c179843b08c61ddc59686c7075a052437a86b901f91f2e038825707ce17dc2c3839313161a24619466f87ce0bea12bc0710bee161c28681b908fe14842c18599030a14cc445878d0eee4a3c03d92c10b72197c2e9866f04ae480c0a7878b067a39ba2fbc071037221e21f7c43500e206e4286847f111a21e2038c50d0b0601c42fb814f13ca2a2445e87cb07de11fa3e5cacd0f9611f45274acd9b3a1ea43d0878d021e0532544c5830ace0cc42fb807113ca043c2c1812703921d0c3e9867d06723e122fbc9e50bee01c453f89a39b3a244e3d487e90db2271a431c661134607521f7c4350b3206144898b0d24660fbc57d45f78b06159a2cdc111146901c6286807108fe07248ea897a80e3261c286847f0b0601c42b343a98cce11f460287ca858708d411b8c710c9501c64f28863151225ec286837705861ea43d0810f0b3211f42cd81c907520e1c07a8d73064205c40bc812f0a1213241f380708993132414b85f68b372e2c0e443a98a1a0ddc16187a90f42043c0e483a9070e166c06380eb1f6604bc0b883211ae5166e39e84410a1a03040518583030a0ea41c38ead1d3e049c436849d0afe166c7f682f29513072463d897a90c7218c6df81c890c7072428689e50b0616644bd838306ee0b0c3d487e90bfa17bc3528d730a8a1b545968321138e29e423e8281151204bc43145838b060e040dc894695971d8451248318cd620c255fc69708fd0ca619b832895770e6c44a4ab9941610047484a0b85da105c1ff8e8685db106c20c82ec89a7134c83d401f9416103400f43eb87e20fac2974ab582722f62554ce2f081a38d2549d07308923bd2540c64f026e2ad2511cef9089241d2505ca0b081e0fdc7434a0b9cf6100c842493f86623fe229bc53709c1179e1b985e692532e440898a80919712742528128913b0ce418c47f38aa62e423dcc57912511d765058b4105362efa3abc5d11b6a009237cc8cb17b119263b08bc28c8f0dcc49f44878212121a29fc3a30eb9131e58a8755162d065e1bd819704a908f621a8593047911ce41b8808847b46bc11e8472878b3ae477a816d1e110f0e2db8c5286cb0d947ac8fd302d2391a1b2c3651f060574739436582c6057c71b409d86ca02740b7816d1c510d9671e8fd102d63d3a17cca45014229f217bc6471526192455d42718a7e2ae2099c187026603620f9c139027a2aa2099c00901570014055836506a600ac321827082330d8c01882e2821b07d42c7873d026610f43ab85870306114c192813707420ac4286810d03e60bdc3f987b9034e03244ac8205040e131a086c1f503061cf43ab810d0b0e114c24e8325026e0e84158850d03720f143c6852702b222f451186f919e60be408c87f307861ee437081c5034e43446bf43c588fa261a0fac325026e143489e81f50f6a1be43d08abf159622740ce8a65093a0f143c64acb8e3207d255fc51f0efd288e2c3847f013618cc34a822c8a430ccc198852114452ade23486be930301ec1bd8b26804f009c4c047d3804e1f4a3e5c0270f9518ee013863a93ff009c4ff4aa7804e3fda551c027188514e60138538953f009c5d4448f804e123a507c027141d1d9e01387668927009c2494a5b804e296a54ec02716bd2a5e0138ba09513009c5cc4a7f804e2eca53cc027174929de0138bd094cb009c60b4a59804e2a9a4dcc0271371294e0138bc8949f009c5be4a35804e2e02519c027170d288e0138b6a942f009c5c649fb804e2c424fac027160927960138a889387009c53c49bf804e294a4dbc02714fd269601389a4891b009c24649b1804e2f6a4cbc0271599261e0138c0892f7009c6134959804e2d4a44cc027162517de0138b3e8993009c57e425f893a132211fc47100c22262038c23f0d161162031c07100c610aa0d5c1ab1bae097c4ac8a07071e17da331c759151908363318e648357281c04581ab03060e3c10681ab11b616720d5ca07035617de1c1895a8b3b17dc2ce495b81be0702131c08b1b75097e3478dd68357281c045823904c606ac12f8045017906ae3218663005606aa131cdd7140e080c11c808b13d6372c8bf8dbb04c6079492085eb0459256611c8df92199247e1ac83188a1f163c09c850f0eba247c38a892c929f17ac920494b8e7e1d04077491b80ce0fca23bc4770492092c767446188c213b208ad0810229237646e8a9d0dae2a7a46ec6d9157d223e5278a330836103c8474875804e2dac36d8bd08fe339740788ee08fb703ac79c47cf9cba103c82347c5929e0a523c6c02717ed1df607680f51c3d1d8e1c787cf127609723afc5870137009c04d47518d1e246a39dc723215517de3ac875517bd16765f08761185116362c9855e8137194404d4583823a29b22b3c027171d) (ReplayFast.packedGroup 6 0xe34876864303ee31b45f341f78d460d140fb43758542063c3c6832f06e90e6657f83b307320f061e0878c84cb14ec29a811304ca22da239c4730e4a1c3c39d447388e642d438c90a888e71c5c39790ae85af0b5c38787231f3d0b5e7ce87171f49064e0df86f081bf16cc06f868f228611c20c7c2d717860bfc5fa858d14e60b5c5e1847306e615940c9818f17ce0d8450680a115fd15962fe8b7708e61e342bc837306661eac3d487a70fae1fa44008a0d0b160d141a187a30daa12a43a6864307222bfc15085648b17162c3c645fd88e61e342bc8373071a21143a68bef0daa15b46668d2e88e7043c0888bef108a2dda16bc58d14e62fd428b878d08e62ddc0878377066216ec55981391ff20b5c4cd83430f3e2fec3f385f7967a03a22ddc1bd0f1911ce3c684730b3706f45594473941a16345398bf50272163c3c680d3168625743d987a70b362fec07488450daa11cc5f7459b81a62d0c1d1833b1202475c57f810911d516363c6858d037e2f0a2c6c2ff17ea1e340dd8ab3073a0ccc8b087b10ffe28342c5c68115fe0f0685283c08ac3151450844a18b2222a2204c4a1081226d229ecaa9081e106c7c54539940a29d40508b0089930e2475a44b5a3aa12d2013c0270b3626fa259cf4d1eae3d4c29c8f108917328c5734479a51e476c23281c887831d845fc43a9853623d21bac41317dd0d1e4f28a7f0a1a047423f86970122268c2b3432586720242165c3810fc507d62598b90812302445368091059626c415181c703ea29fa165c97b012207243af82c393620a8444c42a3823a159a0fac071003206741a34135812a0daa086ca05078227d2048c97b021a024408e89b903720e1c4a340918b16024409a88bb0a1a27942f785610d4a1b548ea814d0752293a0a6cde1138d04d62c58091117617bc2b085fd0d4a1b548ea810d0a1a296454b8a9d14b629e4466810f0f5220e48618071153d0246048810d132e06e44f240918316070c2c5850d026a2a748ea8a97119a1ea441c87a1021e02440c580c100e22a7c0fa86d5101229e42bf86e70dc24a84383819d03de152c776814d08f230e426441f5870e1d342bf86bb14f104d644c858b0a1a04d48ea8a4f102a1ea43d0838703ea044451a857f25421d343218653038a11e4161864b052e07da0fac8c500e228ca09ac37b0b1647540c583c101820e1c1d982b1064a043c0c787a90fd20b2c36a91db0e9a15fc0938ead052e1d9c44188610d063aec90682a2821b162c91f897b034a122c09a83a70eb6070c1908a7f0a1a226408e856703ea0ac41ba853d02fe04343f2876f14c9122e286848b026e29fa245ca7f0742122c2c681a689170cac1d0811d23aa1ecc3db87b50f4e1f743d08c91130e25642c685670f1a233461c89e50cfe22ec24588988b1b1434064895882ff0e840bf87f5046a2bb22c5c47f1449161619c869a85db282c1768ab91d09160e119927f04511506540864f173d14463aa8ad2895b16ec25644b38db21b6c60c449b9296217a23bc47719e911664b88dd302a5114e2bb84350b190f061e08a0f014e26921e0c0a50142270a17cc24505f214421c4c38902d6058470343899d4e059470243678e7a167206dc0db08e10bce28f8bee81b706d406d401d943a00747a681671edd050e50285850142298a08ac85d115e292a06dc471035e036c0c2807108b214a428480df037606f41b3878502860454501858b073104561a8834f071a22d450682f3133e27e44fb83c1022a277a179c333132a26a450d90b71129050e23881af01b6061403884590a52142406f81bb037a0d9c1a8834f0f0a069426882f3071a22d40a1847d07122bc45b28bc514c60cc44c0438996fe153c6008b0b065e29f20a1c0c1024e1bc41c48ea71d763acc02e860307ba206c3cd845314c22eec5b188870a82126c0a1445386662fbc5398b430a9e2aea1c4ca0517cd0bce0388471035e116429481bd073211c40d780db06aa2a3c0c2859908da155417980710f0a0d9c0de81bb2176116429483890e021bfc077897708a50e2658784b3071219ec35e859c8967049c19e898509660e621b3c0710b32149441a904485c72e44087892882930cec17140db906a05241b380710f0a16640c281bd1f6606ec547846d08b2155417980db0c1e132c2ce86bd082614a432183990b06162e3ac8a2708fa30322c1c583140211f45e54583a1722f5c4e98a6a87332f0c17fc75917f5036e35f8367151e06142cc846d0aaa0bcc03884590a52104c2d990bb01b606f43c2859d025a187438082010642137417f8649173629c45df8beb0732225226ec45307af28943b08a0285ff1d7486f8b3314190526813814883af18a426e4149829206141b580710b3206f40eb85a708e211b40d7855505e61b3c1eb82ff0b050f5e0c2836b00e2075c23881af0b4e1664236855505e61b3c2928529037606f40a483d704a6160e382860f08d71afc2ce43d78d9e11c406f80db00e21e1426881270b06338c1eb89850e0a00346e5860f0106007c23586f11efa3abc7c088731ef5160e367859921761c0407789770b3912ce23e85ab1efa0fdc7bd41d788e206bc22c414983ae0522229c47d0912302a0ebc071030a0dac31f82530af21664238846d21761ee40d785550dd20b4c16a82f31a86075c115414980e215e40c2836b0b32)) (q (ReplayFast.packedGroup 6 0x16e20f810b00f600dc02d811308fa2d9202dc47d178900de71580ed1c3100ce03580331406276c3e289cc8067142401b4007883e14bc08591ab0a121184504806b000e00cc10e805b006f4ad450189bb143627a44f982650efd00ce14690b7137600cc0988fc4800f2824035841f021646ac01b805b043a42dc0199005000e3b8a019ca15079a286a003c0330396416c79d8fc5207609e4003406b86661a7a02dd0b70f9d00de504841f021646ac134828d256a08744c287cf006e01e42078eef202a3d0c7e681cb000d00de7278e6b01c6383a016c58d0eee4a3c2bc890d0b4a1cf40e983f50a521094319862b005a19dc2d785c90c720a3c2af402d837e006494786430eee06ec1c985790cb624c44aa86c90d9600b411c896f04ae0eac19e898502aa0f5c01b819906ca041c10280ac806f1fc407a859f1c7900b60df83d70af21ddc9478931228a10cc32d85d312aa06ec1c981bf00b608fc2bc8777251e24c48a2865b0ba6255412281bb072606fc0fd819904b2095c394801908c621ac8c3806b07620bac01b802d1a6e3db40ae8fc0805b429c8319043005a40aa01bc077006e09bc30481ff0f92446407a900705564152137c0f5207900de69b860709b63eec7a583e11f4e00dc40b405b848a00643bb928f0726016c11fc25b03f747640adc9fd1411016e36a805b043a056c07981fb0d66138a0fdc77d1bfa383a0adce5f1c9a39740ad848309c5016e114833d05d6073402d8e511a6e398202dc6b318162e4402d8e591a6e3a2a02dc05b1caa09bc0fd405ba05a394c72d8c3f1c9630ec423844509b2016a0e9d28f051208fc0e942898d6a25320e9c5a5037e0e4c0dd858d0216074c176852f0af242ec4a08ce708e2155421e850700d2468442089851ade440c8d48769143e02fa0e9c58d0eee14bc268810b251e0e4c0df85a50af21cf4113821d09ba48342cc86970ca618a40e981d70ba60cf425186cb228a0bac283830306d602541218269089a103c201904120aa422414486a8889b11340fdce551d16181414481fa889b0fdc7298e7f0c0a07ec02f844c8b3307f405c44dd8216429426e458d8eee4a3c0df85a50e7a130429586e10c72042c0eb84dc8b17006c091451b8a3629aa2b2c517066605da2adc09d121605840b28e2c8a9b1b844b143658452096c1b2453d85da042a218c88f0862042a1fcc46708c212f41fc453b8ec22ad4558447b88f6042a28dc11117ad13962ad85cd1dad059e0af816702c638ca271c331172112d62e2887c827704ec52b4491821614f48998b2a88b715e41794235a51e08d2217c5810e550f261f38426864b0a8c087818b021a03041988697023a07240938eaf07923af436c83248793062c08e81270546043c060810d03920cc475786970cfa1d0c19243c1852e1e5a1dfcb0d22010ea649991ce873b043c0888ae28737254c51043998cc207544a5874486eb12441ba8ed304923c121bac247049640a21b8c85b021e27421a4c88b0a6619f409387d3004e3e62193ca270eb2280a176ce6d1cd6100c836427f81da03cc750414b8efa1f3a08fc42f05da042a07fca93088e3bba046c7430d2e02441d6808d002a00240a58548803f10ac00f810a811b047c21a86650b0e1cf40468599131e02bc22d408d85e60e4c5a285b925821d0c34b8091241e0e4c5a283ad0b0e061439e81b3064e06dc2af9145079603fc08282ef13c60dac18f827f01190c9e2a68327015e066493143278cca30b208fc6650e861a5c048811f02960514057912c823f1d0c34b8091075a3ecc08f873d077d0bce08e850c859b0f34085429589ca14ec27141f7867a08aa0d1c38b0345042e0fb810b178508d687781268327248c3dc410b8326042c11a8a73052a28345f781110792342457f836117cd0a560c9823514e6042c5fd869d17dd042e3c6859b0f1a0b3407486d50f5220e43d287b1046a29cc085884517de0bcc088856d096e14ec89e82948217042c5bb42cd859a064e0c9878c859b2fbc5fd823514e60dfc2dd810b15662ddc4cc8295870236945ce418f83c616d2085c18f0f1a08d453987a90fd2042c5ce8887173a08d453989c70daa1b64074841317d9042e0858bf90eaa0c9a085c78d0216064e2ba85d5031d042e3c682c1046a064c53982950ae61a5c1bb87af10fe1ea441c87e90db22fbc0858d59066218ec1664295852a0c9e63d8bfa852b0a545ce82b1046a29cc1bb82c10f521fa43c68327110e0d240c985f717d90d2614a8b9d0f1a1ea43f487a1046a29cc2ba810f138e231436a80e90baa2fca14ac23514e6244c5ce4235846a0a5217fc1750a7634fc3cf429583ee2f0a11ac1bf0f1907de3b0823503ee1e345a18bf9141a0e6c14d829514e60bfc8528aff18da02842f38b76852b08d45fc92bd05fd08d6506823514e60ccc0fb8b4317ce1d645fd83c115fe0dc40528295100a1f5c3ba928e846b28345f38373186a1e9c400823507360ea211acb4303ef0ecc1ba875917f6063c3c68333096a2f9c2098bef0e7a07dc1ce81a507320dc41d98a0d03820a84052868103060e4c3bb928f0ffe20042f886430f621f543f38255046a0d2434787f916ee146c3718b9d0b7e04dc63344b58eb22fec0fb81a50ec212d45fc43758c922fe20fbc2ff0f1a2acc1cc8a0d054215e40dd8a730ec22fe4199837516ee) (q (ReplayFast.packedGroup 6 0x150c2a2845b08ba14742bb85750a9e0ecc0e085a7075a053c2b184a109fe11a438086ff0f120074235896d05320ecc02e86bd064601e42adc47d064d0a66159833710a20a6402e401d88d201b48e891cf066e1fbc64a801d043e1afc14c454f8aa6153c28e845d08b611ac26585a7064e070403d83ad029e39e410f87ee88d7154c28e85a708ba116c2a185450382053c2b184ff08d211aa2a7c5530a3a15dc5e6851d0aea0b345eb454d832a1d6453545239e620d3410f912880bb017482b840f1cc514762a9845b10f111762bd82f2885b043c1514427897a01ec0bb41e18cfa009c09387d31f09037687181e080b7164c2bb8d510d1e484447e80dd026623b435f92330cc219cc02d441d8a521ff21f0c209055d0f7614d895887ab040c67941cb81b2114c0e5878487a7118441643cf84de0b3473c43119d060fdc747426b87ee3a320fac8f906c907b62c986f724d6459a0bdc6cf0e0505be0fa82a71305059637d8bb480bb10641448e5e8003000480484cb000240244d5817b00ba0004216805d1c9a0004804816f200605947d481ed0f9a40420f6c0010e4a40220bdc0012012017472681651f5205ac7ae80fb02de400c0bd901309f60c2c490417b80021c64804405d80ba00040bd84231b5105ee000805d084e401c80486fd043e400c4378ff280bb000480482892009014e2b084948003014c80586ad000239341e980532016017479280eb200a00bc039c48d10661e1c0f6405d8002393403983d300ba14a4029900b02f63fcc1e78ecd04d6401c22e8311200a3ea40178523088222121e7c0011c9a014c80580f1089a40120bdc053201618040bd8ecd110240120bdc0011c9a014c805860107a6017429490050bb600bc249888510a61104427852302f63ea4134886a84d70004029810187b2007a000c3d300ba14a4029900b0842000c802900700c2176c2ff81011102124c766885510a600f404590eb22a20002080c0530f1d01ce80180530e62402a02ec073200a0f4c02e90070842393401780532016176c080885521d609ac8a483d51d9a110425583d3084239342918fa909e614b2188c5fb08d2403a080c07300ba401c029900b200a176c1e984691f62403c2fd849280e740141e9805d200e1084726802f00a6402c2ed8f2503da1e0487583d5095646ea02ed00500a60f6400f83dd00060184029900b0bfe0f4c040850d079e107442a90eb04d63b340458001804a0f841358ecd11f63494000805d00be01cc8a48fa91fe64034220810104c646d41c7825906220dac0da8154883b014c80585ff0bb60f4c2498fb507c2017402f8fa91fe6086c1439003230240021e7c5ff0bb6205c40e90eb10b2124c241852d09560f3a1eec053200a0f4c80584d10a1a10742ff83dc883b0f4c029900b0bfe176c40e8859157e124a1e9c05320161034802405380a63934212851d200e0fdc80240538a3a401c201854d0a52014c303860b20263fcc10e900302d2058c7ae88671f51014e28e900708061534294862b0c62401401780530f2a3c941f088171032207c87587fb0fa21e1c03e80f11d9a169c2d283d30882148c7d4886b04d2406c3e18ff287a734941e9841d0bc21794350900d2022403c31b80ef08c645122a6caa70a3a401c31984028a4746e4291451d883e147403391ab1f52107c113900302be473c7ae452382ba3d7228ece4d081e4012289c761179913564c3876118161d648528c0c89a71d94269907709b641f2269c4d509a5142e1fe913f11ed13e629483e705f900d68a289a100691056294841489c7185c8a144dd9a660f8226cc6c713810fd648690d880fb0fd403e449387ea1892247c3f5091d12361fa8492879f0fd41e743d587ea0f521e9c3f507a50f861fa83e087bb0fd41ee441d87ea1232085c41d021511f623e810a8997148c08544898912042a207c40f02151036206810a8833106408544bd8a26042a20dc50b0215100e201810a8803100408543ff87fe042a1fbc3f702150f6e1ed810a882f106c085436f882e042a07bc36f01ed038e52280e289530eb43ab44818a9e42da03cc0791389063e19d818e88eb165c431444d881a3cb20a4c381029111162ae84ca881715fc2a643cd8d6a253a1cfd195073d0ede22d8954876b13e449b411986aa04621b2c7b905e5045e22d8116865f0dbc1db43038672189a164c37905910be6150832e85ef252c32b42ed8eb23032154c75916ad0a3e00a88688513102c08542798ad615cc4db4271a09e1a9c826426f8a3a042a0a6c10f074204dc0a6853512f90536198814d09021c4c4264265a1da249c254425780324a8412041818492178c13682a90fc21f7c23a884f030108fe11c8383074e0daa0fdcfe10216103c724407b80f6042a0e9c2f704e1072e25385cc813b02742ad416d8efa1f6c72e416781da386a0a5c14b0fe104c65338131029703d4835413181ea04c40b690c0826303cc702409d82ce0272071c2f9161502b62d3846080ef2adc00f405b8c2200ce23083f2805b18342bc890d0b4a14ac31a86b50952228425e863c800f15e4486873d037e06ec94787770c861b542c6802d083e18448d5878b021614bc14486350cce140c34a800701320664230803300f600dc02d80770296087423e828d00f224e47288e6904f22d2a03cc2a115ad01de1da815f1c75) (ReplayFast.packedGroup 6 0x81c102896f071e15ec08f87ad0e9a167208fc027067a26140a581550b2205bc27e83e7023d05be0138529229613cc13f801e8297052c01340d7804e004410181bf067a26141038205071e08e40dd835706c60afc186816f1472035c1e3416f804e25bc1c781bb23b224ec15e8705029700842c885010a52047e041827f09fd008611480188023009c00880208173232c2804011804e004405c82e9037e06ec4c2833d023e278c0a5816f0a4a19f4193807b1cea11f426a898282df009c4f181bb02aa0c9c0b781e788fa15020a5c027067a2614294852b003205540a5816f027a04e41278759155505be71e80f51f85052e33e815513ce1dec7ea411f804e0ba40df833d130a004405c81bb23f6052c1934011804e0f7405c82e9037e06ec4b783490a5214ac2108425130a0cf400c81550cfa08ac0f3816f04e204a438383471ba61884008811e84e3009c05c867d03760ba40aa81bf00320cf44c2816f02521c1c1a38dd305b6047a0b7c027067a26141c791d904b61b040b78fc304e207ca0b7c67d02de3f5483f86ab03e50d264b78083017206fc3a8859c817302e417488b1069206fc19e837907bb00840134379804e1a441c781830a4a14a4041801511aa47640038519251d0d2601381bf067a261485281bb003205543838229868e047e3838155023e3f5c829824f054e07ca08fc1550df205942cf82a71f8502e645880b9023e009c0c18007003d047e01380b905d206fc19e8985037615ec1bc811f0cda25bc114834907ba1904307840b0e090f760138591071e46348ec825b12222cb421c4349804e16441a4809d208a04a21bcc01902aa1c1c26940b9804e15ec05c9210868f254c3bd8fd6817302e417481bf067a107c11840b9804e0ba40df833d130a42941a380b909fd0d1e19e89850c2213fa174c2e90cb21faa174c3ab05d206fc2ce432d8b4a0cb450a42e98d1e436a15bd10f004d06fe0df802684ff119431a427587020ba212fc62f1289071e81a8704838710d42cb839883730fdc82e4091856e152a013c50d004e071c2d08090833b1a3c3ec4027838e009c0dc417f84fe16ca0b8c6bf001e007a08ec3f71c8102461a38997038e11fc34b8091023a0d1c2b381c314fe0ac40ce84bb06f2106423d813702fe1e740b881770212044c2848a650b02097a0bfc1370e6e071c13a8959074e05fa0cec11d0ace11ec268819d132e325c53f4347838e06e60dc8346838f071c23f8697004e0f7404844958a222b4220cc8db01ea06e40df841902aa27fc03d8075154e18cc07580771e3d11ee198832b153910b6119816d029629bc12d924b230d106620c842d0a4e01ea216c1bf083214cc03a83e725ce2a9a20cc07b07ce175a0b5c16b080b03ac07a8f12870b06fc1c287431b4a10120b3c1671c751016553869701210f1e4b782050049024e049808b0fd90ea63568fc887231c3c38b8fe88693129424a432f8722491c87689310d8e25d2196c47b0a890c960c4818700490bb61768bcc85e7101c1e38b0a858710641ff82891ced0a8e23290d884f3163c27041e19b1a473a0e4c3a1080906a60ae8ec2821b168c4ce40f79426269c05389ca81ab04dc2658fae819715e446440a58496382202fc05f09b901c62949210804f03dc0528aa701aa0bcc0dc850d004e04340608071180a1434216853100f6032c75a83a91c25009e06a872d004d035606a889901ef02940dc8339070635ca06ac50d05460cc405281b913ca0dec321850d014203dc3d587d711e210b41798245067203540d480a5037214344ac8339148609fa0d4c3390a1a21dc4ac8a4301da3c5206ac0a1048a3662052c50d08fe14844d880d5113221e40d486430cca261c05287c510f625620d4cd3510f103de4f2842d105d03560e480d5004d026e39e8777251e1b8434c84c0811b48042de4027954e026c3a1808d13ca09e41bf82f3004e329c3d7887f0fa60d243a38643180902360dc808c81371434046809b01ee36fc4fd40f7811a06e44f291d51b7e0c9204dc08d03722794122809b23aa0c9204dc08d023a06e450b833106720782046c2f30ace07240e385b5011a29dc0e38a530ad201c404682f310ea148453b8113003232bc0d4408d839229940e3832f02260cb42868879011a161c1c9809b0e9a4a3c36a8643058603dc41d850d1132261c2b480a521861f1400c878912b10b0e161850c835314340d4852d02f201d4874807a87bb1d0c43c432f94fe071c34b809113620f745518a650562143436e8113065e326c16143dd94fe2a8c28682b107ba299436e8113065d16ee036801e8b6b023443c45b39dc2039c79c442d885a27922d7c9eb1b96054a145c21f05151696244847d1815166e1fe914a8b33017c473458d88be26443b6424d849a38322bfc755144905be0b789e688cb18bc55385eb0bda119431888ed0afe151455388ed091211ec509457f8eaa18c431785eb154e23b42a2cc0b08fa28922a1c54307ee100c73e4543a10e103c744451d88d2007a27fc4ff081e103473844ff9cd6105c83844a1881e3f72235c7611561117636a836488b7103c74b4135826a157a1cec40f08324242132c5c30b6e07f4132426b84d6422c2018e8084d7103c135416582ca308207fca93089603fa14cc111022628aa0a7ca83021e01e65c1811114a901761ce8a3c803b))))) (q (q (q (ReplayFast.packedGroup 6 0xa1421281c10e6201ac07380f3130a41646028f3f0892004410189fd0ba500464ec85d3002227f22e9c2ef0b7b0adc17645b581021a322b9c273206a1c0a2b7ceb70e463af20d0ca87151a2a140d08a56899329341f144478ae615bc53e43899186267a168c2d1024d06a61c484c90352384a203c5c9038a45cc1a7865487ff09842034289888e0ffc1448efa8b6711fc1ce41eda2fe07b22d4c2710f31101e20389cc8b4f1d6456941df83be447424945a594120c9a2d1c2cd14290c5638386150e061b3c18a45a1a4ca087c4d784d48b2f1004393852a8b2b007c29e87270e36119413590f3062107d60fa84fc851b019c14640f981f234522c9c43504e2252421645919be203ba2c3c53d023a058c0af8e3107ee38ba0f9c1f3175604dc562452781f6011c01242cf9f9e0fdc7e6414f829e149c7ec423982ae05540dd80c4823b0474201840f1fb10806033812b0e1208020a7c40d07ee3f8a03cc0790582044c0a74031870608e412e803121ca190c1d382cf120d1606138846c8af715ec62c840d189915ee20b840f1b5d14864f081550572468a250c521082e12822bcc71b0a79047608e8e3e8aef47542f780c08aeb12ec543455b8d1e38e22a1c0ff161514a629483f7081a417a154c0670551116e36086bf0c8600ac586440188020fdc20690788897394c2019040880341c4200906c87a71b5c37d8ba6855304ac146d2550d7d06060c083f7081e39820c0ce5f08064152043c0671322495202ac54300aa021c206845a827f0024009928f06c202ea02ac087027e01540c08289040a3a4a09fc40f18b901560c0828d0e12395c899813f00420f4c71391ab1c8e0154138861104fe0fac34b8e670d7a03b4136845f005a1a3c2af82a9093e1c0c45f80a8851b0084308813f05190e762ad82ec851b26441464181881e021e6d9818108be021c8498611051b1af413f41819cfa0e74043909323563f7c138813f03022524146815d0b1a3e32146ce7d040a0e720c0c13f040a13b2043c4171cf901060338083240201042ba80870256087c15b8057865a1a5c02b8eb11d363aac754828901da06041368eb5142a3ae415e82cd0d6a0a3202bc69701e6285422584491f1a3da47af8f170d6a015c12389ef1f1d021e7b18f1b1f163adc07380868aeb336466b8f771ee23ab4095828908920adc7ba8a1501ce02b478945678ace10042068f868acf3e5c1fb8f8a8ac33dc41fb8f728aa3154420684012119154685183f7212d0c46188840f08064232043c5e9048e021a223cefd07ee3c020c0c447030115167c48e7902ba3f6a299c759183904b60a5812c8a63183413f452d829643b211ac14b046914ae295840d07ee4282295d08b08024252294d05908024152293c4011fb9149675f83f71d81148671f840d1c8900ce0368032810f11240434519864208aa288c2730cf618e4452403f857e093c01f44b1951e0082049c51101250b0e16185191cf20fdc742441b8836420c7ca84b121391466201840f21050a3614689d485e70984179451186de0ffc14490848a1b2bd40508a688a0317c487940938126420c200908e81270fdc206909a804f024c013432f865e009a065c0cb004d13f6878802680e301c401344fba3be009a029c053004d016e02d8026882b105401341ed83da009a27cc4f9004d072e0e58026883b107401344ef8aa2009a0c9c193004d02b6056802689bb23b4013402d805a009a003c007004d0336066802689ab491c01342fd85fa009a269c561004d12968b3802688a7114c013423d847a009a23fc807004d11ee3a98026887322cc013442d8f0a009a20cd1af004d033e067802688271b14013440b901a009a1fdc413004d0b1e163802681d303a401343e3a3b2009a1e3c811004d0de61fd80268693227c01343478ffa009a186c783004d0ba6852802685b7238401342c58fda009a15fc591004d0af62928026850b14ac01342838a52009a138c593004d093e2ba80268453165401341bb8376009a0dec1bd004d081e2d48026840b169c013416f8af6009a0a5c579004d047e2bb802681af184413f403d804e474401e910e8173009c2bb866b0e41027639e867d07c6316204bc7410e7a3532044c55f097e0222010d211004d0046008838f0472060c10180211a861cfc367836b050a0a0c04b921508e1025e0138011040a080c0dd809d00420e3c6a180972206128c4b781bf112e47ec218821912c1025e013838f0472476449d84c31b9e13ec142828308e10086013809d004242940088205040625bc0dd80d70172025c103838f12bd025e013838f23b224ec39f8dd3012e13bc33e40b9804e164488180b881af009c04e8021214a0044102896f071e14940a5867d1ba624ec09491d8813b009c0108011040606fc1c781bb01ae02744b08219042a085c0aa8019130a10b41a3409d804e004401080d70376080c0aa8205037e0e3c49d811f02de0cf404e416f84060554103821711360c8c25382bd23f6041a08fc027214a047c0a5c2070646226c10c89250589047e25382bd0da6041c262867c81af080c383409da3f6027204bc0270b220e3c2bd81830abe263c465893b23b100860138011040e0814101896f037e0e3c11c81bb0306261419e80d7023e15542ab836b0506025c2528103094e1c34010411f804e06ec0df80110406) (ReplayFast.packedGroup 6 0x4c417480e91616256c14b8b4a824711f423c812281bf0f64036852f049e133400680470086037c10a823b88fa048a110c47d026108561ec810100021ad4238884b023a04e4193820f837a26ea06fc3d9020218a417480e90382037c2408180841b00640748240814b190c50a8433139a24ac00389a9102a15c44134001800209844e6400180aa100c000824904990006052800083e71d6414e8ac6835317ac1078007125505ae1bf8bdc82673c3476284db1e05040e0b886c081f3013c0e040d987761c7a04ec103020a0c62045cf7501e603b475a804f1e31016e0f982ea809f022c0df81bd00b603046e58263017a46e469c8477070610e4022899314a21a1406c830701f210c410288ff11e606a42f881330aae0d8c02784cd04ea02740b5815d05ad05ae66783a905c504ce099816a835304cc1d38df7093503e602d81a881b30f3428e405b837a06fc26e805b01f2018455291870d26036207cc05b08d2137400f860d0d6a083413f406d88520b0a02dc4dd086a047c0de81bf04e210b4156805b026601b48cc8aa5001a085407c85eb0ce6119c11084d281f3047c26e842d037e06f41388435055a016c099806d154a466400682150e6a275c21882210aae0d8c39e87411392133413a80f9109215ea07cc73d037a06fc2858241013a03e411d8ccf0d5a0b8a11dc73d02721252110c0ad08ce00cc1fc82c701d2243a10ac3c30c221cf407483f9086101b61d3806d04b2444406cc3a7037a0e0c05b91410cba373c06c420d84e206a408f8349086a107c066923708da190c2f582930d6a00ac39f91450abe03a43688675047e07320d4c1bd037e03046e58d3908ee034421c899311fe1704342816b9bee08fa0b0c28300a504c60988343181505063598d9082633034176816b0d821afc106813103520764119833b06722dfc7a48ba3037a2af450a814d028205842ba41d9885617cc10a90b121ea46220d4c643045a08c40ec832106760ce45bf8ba3037e1b641588447059105ae3198130802f005c07981a8806f101401b4161941206fc14183fb024a27ac6e5823b02d600dc0b085ab02ce154c0a8420d82620834110842508460bf2110c2ed026206fc16386c10c86303453e8c01088e0dfc34e90d3122d00a60148fea841b04c416382ed041a06f40df81270f22034c768420d85da06fc1318061015604c43198c050d7e039c2d5867d041a0ce4110824723122c3c16b4247870606f4561420d826219f417681bf0b5618cc35f8463123230140e3820d04e21a2c6fa820505ee0b5a0e3c1bd08c640d44ec8f49050e369476882711bea0d54102828319a1039e19d8ae501cd04c61768131038e47440ce86bf037a156a0cec227037a06720e3c13105da048c1fd81bf146e015c19d80f521920784073c381077a0d5c37982e7044a462c35f4057837e28dc50a81270b56039c3118225043e010402b856081cf2ce435f856700820dbc2068ce101ce3e22098c12307f60bb40df81310676049c2d581c7142a01ec01b41c785da048c0df83fb02620cec2d581270373285403d8e2b01e638140de8476826306e4314846512960bb409183fb037e06f450a807b048e11dc2ca8b3901ea06f41fd81bf057e11a435e80ad040e04c409385532192071c2a34247942a282409280c1006e23ac2d541b982461afc360801f0862190c015857b01cd048e17684170246007c17681230d82105c0de859b029e15046df8339089236920cec0f50339048e091822505da06f411380f5033a000c0df8a37043e285420b84710b361ad469581b9074a1504167852506560f7a0dcc2ed1a56105c18e83150a822c2c167852506ea091c38d81b8833b334c1d3868f0515048e17681bd092606fc20b848d0672154c07a819d10d63b442c38e39024512360aa848c892728540de8417141206fc06085af1b7e12362a0811c882f1234899882d025606fc20b8a14891b1c2435f861709c6246c0de823109420ce42a04477837e030446f8d38882f27ac50443a98d660ea21a1c75518190bae38381651c9105ae0b5823a855717c426c42458eaa289a0c6c17506860632101c64309f907fe141807a83e3445c02182b683d706f40aa40f781ee100c2078f4481ef388c1fb8e2081eb0d6445140c384de0b3483781631fb502a607b80a9140a028453d40a981ee281458440738946127c297403f857a00fa02cc26108ee150a028c2710abd00ee021858b018500a60148e490c4600ec7db8221040500ee0398fe50bfe17740288e491fc200ec356888509262204220885510a63b2488c91510556016412291b51e4101ce20f84211fd63924028c6ad0053105c01780291f6e01440548f2101d601ca014c07500521c8c7f8402f805e3f82028c8570ff6105c028848c815317740f584931fca17ec2348fee80a303d47e540299c92105c14286230bea174c16e867d005201140e781f101520ba47e586a701ea2892014ce49082e0a14764802901e201440df8127131a3d6a028c33d05d608547e080510c0207fa2e9cfeb082e0a147eb81691eb60b8491381271d9206fc078806a84073f5c3988fea83ff42b40ff40e7840a2642008c1c1050601fc0408421084a0a144c2806b0e6200447818c051dd203b475180e70406085c4fe886b1da20adc17783e30ec611262b9896681cf0cac7948ede8023)) (q (ReplayFast.packedGroup 6 0x6fc0de814f0aa627a40b4815e829f053c5d341698cfa18cc85a414f955a297c09c858f029d057e000852f00f642ac84f812b1d2902c601187330e361cc419081bd02be0e941de834f12ce02c48d1859b0621057e1958241037a1ccc393871b0e6207ac55681391fce3fac7f88285098a00047ad8fe502d204ac72440b18c660a14855402386620cac19987330e4e1c6c3988321172e2dbc02f80230162057c1fd81f9041e0a0c0fe90a8841f0fec15f854f040e13c429581fd8a021b020fcc3fb057e18cc4b6854f040e13c427a8595044a087c407415f86421cc438d833306562e5c1988b6f00be1ccc01180b107f62f5c15f872702be07e431984650a9e252c10381fd0622087c11285230a0a0c6a0fec3212356139c18d926f043e0d6c2298131059a3a0c0b18fe083f342ac6f68def040a0a0c2a881f393221afa0afc6290dde42d2058c3fb17ae105463681f5179a18a438082cd212d008e2ce83650dc613f42f8874902960afc1038071004613c43808689088a339a011cbdf112602c4105871d04fe008a058c31b09e6154418885310b9611c202fc33306562e5c1988b6f05661c9c1908bd900be210c3dd80b10d362cec0af859d06ca1b8c0fc81f282bf2cec42187bb107e20dc0af8bd7101229ac0dd81f282bf21145f0815f064d07ce7fe8ab08163017c42187bb107e20dc199832b172e0cc45b787330e4e1c6c19080b10b8617241db81f28163083c5588bd90162167427e83650e9221142f88bd7101229ac0c18499025e0acc89c8ffd0ab2031c59d839704e2281c2e6849b220207f2058c20f15622f6415980b117ae12644048a6b071608540fa91391ffa031c2d68b3a842b2f5c5f08487168d02c642280b0841f2f640dd8a6b10122f5c42281f38b3a02c65f081f3064d017e1998bd906562e5c1988b6f0e661c9c38d87310642017c2ce8bdf0e7a052c27e83650e921b8c4228bd7041e0614114825303f242fc04a86990ba2082c058420f88d614ec13c41f9875a231c45c405f97b22e5c1598321041e1a6c59d805f02c604e455881bb075a22e45358fb31976031c0fc820b1406172436383b710a22f841e08af880bf2f6414a80010c663fac7f486c7241e07e42fc805f1f7d083e5ec812f052a00041638bd709c214d42c78ab1037629ac28d8a03101207cc41d8be10f5e31b417492b91a122c2a0f9cbd9025e057c14a8001058e2f5c270858f156206ec66f8a6a82bf20fc42187a70f76057c53581bb156212bc43285c5018e28ea0afcca7120204241948af8829f14dc40440939a52159202ac637055500f6049852f003e00f402a814f01be07040d4839c809707cc025414f803e01542cd814f02be006409c820d88d62b420afc20d00aa024c297801f0b360ce40a7840102be159c2628596841b015400f8957029e167c0f3cac9026e2eb20e8c46305ed048e502810c80ab007c01e81bb146e0cb4000805501c6048c00f41c59722043c545413f86c21cf4900813f119e11440c184c10eed00f601e801e824700f406f82e9073904864c2833d0801037e06f86af037e040646782b681bf037c0de859b029e000408081bf146d040609c813d037e04040988055081236fc3bd80a3145904061c38da50b3d037e00084bb048228844a18a3705d2240c02acf03081a3bea000c3d90002015406f84bb003209045108a3705d20e1c0de89031b4a05540f3852481bf015400083d9097a037c2978093044a0bf4030920100422a3c35a82f281bf0f6413880550002093c08092370042037c113821f0d6a075c238807300c247440ce9201239e0034266884b0d8e1b9418d8985059e136c09e8a231745037e12780550042000409080df024606a6174877707261ce4217412380aa0e74090c05502020f641389237000206f42cd86bf029e1a2c26d88ab0aa21c1c6df857281bf037c02a8001239e0a3c422839c81bf040435f868b049e00841ec8271246e037c0e281ef00e6133208ec4ad05ed040602a8001020228dc36082250c521af434388a101be06f42cd822104c20f644e689bb02720fdc2928fc504963f7a080c1bf251e037e1ce805580020f6401ec271007a1bda000c3d90202000413892330d6a1372000c10107b201b429784650c520154000855500e6152c2c04055849e090412b88e30419000608083d90002060c2ae80ab0b0227ac35a8a9b08222852000c27102020f6403684650c52252c297824f0abe10ec0eb8001038a1b1c188805507360c9c19c857880ab0f6418884db023a060406f805507b204040368463037621ac35e81a902a9037e1ec831109b6047406f8463035e21ac0e084d702a9037e1ec818100ab03b407b400187b201b4297824f04e2040423286291296157c21d83db099a000400a800900aa037c14789eb108a048c33d8a09031e133c0e040df84e20f64036852f020218a404d823a80ab002400a843b03ae01540df812100d614f419e9019060a3c8c2a4811d027226ea02ac26b0876075c36184ab08ca0a3c4f5884500aa19ec0c7832680ab0b0450a805518c6177c4e680df0c8a229c36f40df942a24ac4e6864d00a900061ec806d0a5e093c266827102021194314894b0abe10f40e880df017a009408d80fb023a04e410a8181041e01ac29e822300020f6435a847112b60c9c1748480842b0f640c08a0908fa) (ReplayFast.packedGroup 6 0x19c1f8800504de0174314862f1296282450a82cd0a8a08148d88991087a16fc4c4802480cf09c402e83f10156070a02ec1f300e6017415b84dd0cd2233a02ec27b095607cc03981e1146e019c2b38113022207f435f85290d1e1a2c07382e903ea01743858297147d039e073813a83fb070406d868b0d0e04ec1db81c480cf01cc0f98a3705160a3c03386bf000a07f2147c1f300ce0a2c13d820500e628dc25581e102620b341ce86bf01ce00144c8867d1b720a3623e89e6851701cc0f984ab03c2050a143c27112961d142a5414384e211fc137807302620b347c4847d022226a2054c0a90eb2050a13dc1f3051a00f20f9c6bf095607cc360427984e20d242d941f38c8600ac218801f0af608144c8852e80e709c4255816f030601cc39e92bd08fe14bc00381f3011b09c423f92bd000e14bc174839302de007c348808d23a21ce4177819311a909d622b82f284cb052c13241cb83961062043c421010d07f621081fc800f060c00342618b86101a12cc283079108ee142835e82b30a0c0ac4187830e08ea0d4c2bd09f505c61868643005609c423f80e90dc217c432981d702e20a1435f82bd03fa00f2039c27102de026c103852f0306098421a903300e61cfc23a404b8272012a04dc27104b20f740c1827501364a3c0d480070b8616dc0b8427584b209860df839c84b309c41ee82bd03062c342c986be80e70a0c13d84dd00e611d20a1c143071228520c6c331127e145c09c833f031907fe2418a8a83f7018c8c94189831204d20f3c1fb03ce3004142832c83cf07ec0f380230a12144c0de8b0b14fa2af41bd81470f7e07fc60141fb8906079a08ac1150add079e1968c0b0cf22a2c1428a05183615c41418509022206443d4883903321264610419992d212dc22e8b9082bf152401284cf06b24a6a05ac01f086a033415b843504e211bc027842d0c1a17ac4a5815f039a02d44ad415f885a10d4138846f0c86073401581ca80fb06640f8404d805e079c2cf802f82aa1c1c7e581fb02be096472481ed08823c84017840f1fc100be026848f10661e1c017807c84b31c1c0aa8fcb03f6057c13882592202106430b806707e610841a442598e0e05547e581fb02be07b602782b682bf05543838fcb076607b47f586b1144a1afc0df868f1fc2057c764804f13d63c842c491d31f8107ee07980ed04b107b6383815503f60cb413a8261010204ac7e581bf01e607b476441fb8c6600047f2812b03f509d651281550e0e1acc7e542619c9203ac07882599e42013c764411d82de060c08e4257939a26a41a08a1a834705bc0d14253945e19f20d0c5a7156101e6259817700f21e7c3d38cfd034109361418c8280bf017c512424b86ba23a2124c08100fe00920a3c58f0272145c088856d0a1e0cfc02a91f70e2a051a123c3ab127908fe87b90b1113908ee39f84a708a508de2428598845300ac1cc415d9cd63dec0ae8fcc842b0b741b2420f9896103462b41fd8e7a052c043416b86e605aa0fcc68b03e9077e2ee81de838b198c5354197832e157a0e1c611023e137421a86b5038625220d6c42d08a614c40cbc0730a95061614284d321f1010e0219183017505a603085ba82bf1ac4079844c827f306c5ef8d311515022e49a8864807709c42ce814b0e7a081c045813f0a5e061401d84e708a60cb201dc03b02be018490082b70659057e13886f7065904fe2ce814b011600ec277852f03820e4c3c5869123a2452c5b38470811716740a58021007616741968271027e0ada02fcb1505422f7a01dc3d70f8216740a5836709120cb41b08435007609c41a3852f108a130425f84550eee44fc0e284908077052c1b382bf040e13b46738531003d008e01d87330e4e1c6c190805f06560cc4011808b070e20ac0af408b837e0fec0b48b6114ae049c4f4867d170a36fc6d2811115d20d3c0458f791f4a0a5c27a8585164505a60de855307022ab45d389f314be2edc68b83bd0ad61a740888b31072e1e943d480c90f6220e43b981ac82bf10548ea815f13ba11f45ae415f861a197c32980e903ea1b8c0eb86bf0c2a003c2a8405f80be057c1958bb482bf017c3aa8023029f0cac1988bb713e62d841868385108a034c3218a5f174e2cc4088856d053e053c577836109062e8a0a7c2370142065a02fc02300be0cc43aa815f06420e945a6405f80460cc43f9403b80be00ec38d832b0662053c3f9875518f6057e2a98b92829f2ed43aa8bad16c22edc06981bd108a2cc4556853f174d02c65ee8a6919be2f4a02ac7f7101100ee01180b10e0e1cc4393873300761c6c19081bd074a0cc40df8553077a0e0c02a824117262a8452b89e915d204e448086330f4a000441e829480ab1c1c1d283bd07060d541a984ad0d7e1b047d191890d9a114a01dc03b061a03a402a92650d7d00ee0a58321029e0ccc198803b0c660084142815f0d8e3e8c35f415f8eee0d9409381151f3900ee0a5802100021c1c174814b0a5e21145b28adf02be1ddc23c84d51496194c8f180a721423c1c0eb803b1379057e90792650c3600f20a7c6650c3e04363638fa324ca1ada058c7310e361ccc058802305d20c840de91d5070e0cac0df83bd01820e940f5814f144227b4086877b1d91053e1ef8f0b1e1a3b2477685411432109423e40b18e661c9c38d87310162008c120832b0662))) (q (q (ReplayFast.packedGroup 6 0x6dc05183570da61b542a6862d20ce03b47a3400580020f9c0b0400184e2004c00b802d023e0d2413e800107f600146df8da506720e942a980dd069e0d5433e88d9006626bc4b3820b09d21642019c11f09ea13ac18b8437097100161388005002e004c00083fb005a286c0de8ac1069214240df807b00462a1460e8ba7006604dc40984e713362e14084833b0232273c229403384e2001400981bd00020fec560802d174e04dc06a83a10f3a1ec463386f6800300b400082a900921062000c271002600b41a4852f000236fc6d28339074a03741a78033234616a2019c271002600040168dbf01ba0ce41a4852f10e21c242d4400184e2004c01683490a5e005c1208001037a055402c859f00f6059c720882d08b500b600981bf037a01040608dbf005a00cc1fd80588083005c110801300820fec0de80570e12016419c83a50a4221c202bc01300820fec0de805700b30e6c0264057802606fc50a804107f600046df8339139a26a401180a71de10126009819d01bd01060168033800a286a016c221002f09c4009817123aa06fc01980170c5207d41868643005611fc297814b0aee1cf40168461141211f402b4033802600140b88a1a805b09c4009830d0c8600ac074814b0ca6005c0eb9145087a11fc0b8852f09460e1c314812d0d6a134428491d5037e15dc17481bd000a141c238812f033a01a407082690eb60c8410e825700f6010429c82371c15005e1388013061a190c01583871b4a194c23f81710a5e197c07482e90e7a052c35f89910a961a3c00f86e3006a0ee4245401384e21f0402e8205002e1afc360802d0e7a197c02c8017002600f4024802d0382158c0c98120805b005c0098005007a0fec00e40178066005c009805d0f820184016847080c3005c00987c10b520e72019c6290c5e252c009805d0f8206b41388049038206bc314862f1296017410287c100661af402cc463032d00ce1ce82710092005c1fd80010c5218bc4a5801300ba08143e082e903de030424f82610abe00cc1138041139a28544d480a5014e103c708404180f639840798e108067005c1fd870700261684011853c802f18a4317801300ba0814024852f0082001400e8c4f002618a4002804903820174297801d03ea158c19e898508e21ad417480c10a7a089402c401384e20174102804903821f0400280670c5e18a48d58673006606dc1a683ad075e004c00e82e903ea30dc24083ee8027017410280670c5e19cc3e08629006601240e083fb226604ac0098009002e0c9c03080bd1411019e138805d040a01240e087c10d7e1b0430b8469232e06dc1ae83ad075e021c90a911f045a08c44c885f3067a0244297405d84e211fc103824f00b9018613883be809309c40dd87c1010a018495e800700921afa030c09b00bb001400e4049813614bc0b7873d1322023200ec53317ad005e138847f0a5e1cf40a59143006606dc3e3834d0e0e09840654005802e0174314801d040a001421a8271019a190c114400584e200741028509002e001402e86290c5e01cc25580490302018402080670b0242ec35e84330aaa075c321806d05d207d40748387024e1b1c6d28507025e21b43ad832104ae01ec0bb879f104602a42d581b8815315a41668a05089d01b6138800500ba005c00e82050092060403080730c5e18a402080670b02155435e81bd08ee12ac098892b1b7e237c43691a10a0e3634879826b06d20a32033c1bd08ee18a431786b508c60c341438a9b026101063e0804080c3005c002805d0c5201cc23880f70d1e1ad403081c10ac60e740fa833d130a14f2030c30d026211f40028131059a017425589db0b2a09b410e844a8093007400b800500ba01cc25581e1044e089451b804908e21ad403086f300ae008c07f4061802e01743148073038201642b1898503ea0e72024c205002e001402e86290c5e01cc03080ab033a01060e080db08c60a1a00ec00500ba01cc1a3806d044a28dc13782fd033a256c25881cd04e9005e138800500ba18bc03984ab0a5e000423f834700da09040f08227044a28dc20d82fd0512094c0ce80a8800b017431480730956001429783f31b1a0d1c0a1400580e612ac0338005024a050c0338073000a030406882e9013209bc1ec805d0c5218bc4a58623040a13b44c884330d7a04c43218569059a113c412882910421ebc085819100f626a2002c05d002e01cc25581e100ce0fc400286290c5e252c00e80ad0285007600b807309560784033814300ce005c03984ab03c201743118041044e0fc400286290c5e252c10284ed13221af400e870b004605fa00ec6290c5e07d4572892a802f09c403383f1000a0174314862f129601cc2558017024e07d4073801d14120124102858d0d7a0c9c288833b01ea4322024ca09142a09bc02e8049079e088c061401d81ce017431484ab00e6005c09383f1000a18bc4a58469015a008402e862903ea019c31784ab003a25fc35e90f30e0a40d40c7827881cf017431484ab00e6005c09381f500ce0fc4002826f0c5e252c27b84f3018a03ec0238049035e35bc00e8466809328241ff83cd06f1005e033801709e6050a00bc06707e2001402e86290c5e252c0398017226202b450480e7142a012447282cd044608640f2870b063605747a88f931d620bc4091401784de005c2d1854481cf) (ReplayFast.packedGroup 6 0x9c00080cf0006003400a801b180a190c015863312321afc00982050a1200140df81bb0976005c39e82e90eee0e4c88d86d507c6068c084808908c6117c0be801f01fa01d41cb802d064212d40bc8ac10f3e1e8424c8837100612dc2b48a1516161a04557402d821206ec0df85090022012450a84b5135a224200bc1bb037e000c00a801b0026000400b817d005a03840d18327002306ec0df8001141200440bf4017802e00b601380032236097c0df81bb23f6000431986bf0a96012c2539262802f06fc0008633002e01dc2d2401784e206fc00180150036068c19e8321000a12ec0dd8027000230140098509019e01d410d802d0ae6005c1238ed0805b06ec0df81ab071e0f8c08484b502f22b0446e8abd0f3e15a46624017800a12ec0dd81bf004e000460280130a1215cc1a58a4d0059000e1388027000218cc48c86bf180a004c00280cf0006005c02b8067006601a401a8573007202040304039806a01a40338057037e169201ac271000218cc35f80cf180a2464013805d002e015c00180050026019c01983370d1601a4321802b040a0bbc3bb839303de00e4180803480d3000431986bf00d2117c21e8249003d01a613880010c661afc3458c050006033c00280131232009c00b805700ce00cc19b81cf033e017481184bb037606fc321802b094a0474210822d04ce1cf404b81a102720e446904033800218cc345803300d2002c04784a5084208cc87f85031e5d01a600086330492039405f403384e2190c0158205000218cc0198249046643fc34a82ef022e1dda019c271087a4a6c019811d123d019e13880570376005c001805d004e00046028643005618cc48c86bf0026081400280cf08c62d6c71c80330d1601dc08e806106320c6c4b3835d042e0f8c2af89fd07961b241724061866e086c09484c880af005c00180270002030402b808100fe018419c806680c3000401380170182015c03f808100c2019e0af81c080c309c40018027002e03040008057049201840678c050c8600ac31986bf1b4a154c1c381c680c31f1c0e0833901ea4a6a02bc003004e000431986bf180a015c3e381c1067236944388233070e076202bc0010c6601da022c98d05ad005e138800300023014321802b0c661afc0098205000a033c6df801703821f1c1d68463006601142e7855f252e0c6418f821b00ed011601380010c66098c03b4017800600046028633002e24ec12d83e0802f09c41c7825f0006000431989190d7e301400280cf07c6005c022803909b218540bd81e312a1005e1c783e3021206ec00282e90482000c6df805d0026142410480570642005a02bc271071e0f8c0dd80031b7e0ba402e80130002033c02b89fd009205fc1934057800218cc0ee8c9503c61d8a024c0010022056c0354045871e0004319831b066e00e41f181cf055e24ea01cc0010c6616d4094402d805a0f8a001c05d000218cc35f800500060ba4022803900c200a60208271009606ec002824100021c1c0678029027a015c1cf89f114ba2cbc5ca829b0091018600086330a32078c4c24057800a09043838029027a1d645cb404b800a09043838057009600a6014801280af00140204039800a0ba412080270002301432181bd037e013402c8aeb0c5a0844051870f0329000e138805d004e00046028643005618cc48c86bf002608142848005019e000c120827321fe40d486e806507960c84022822d00ea02042108249087a12942af80c7099e022c0d080390099011600086330089000e02e80010c661afc0018045a1ee328c00f4003804e000431986bf00ba301432f80050e0e1a5c022834d09aa015c00c83b1037606d40608061067a234c16081f50dc608542fc86170206000c89281df01c604ca030c027008a000402e8057076206ec06086330462245403f815e80af000460286330d7e0ee40fc89d8808b09c40008c050cbe1cf402e8643005618cc35f8013040a001406780451f66015c0df80590aee03a41c38a09077a0924181833b012a3c3a02bc2710e7a190c01580010c6607043bb839300ae276411582310dc60b5412483cb0311015e1c987770e7a0cf416988d306d63cd4177404584e2000406786330d7e0174602865f0e7a190c01589190026081400289b308c601dc019808106d61d3c1c6838703ed009e13e80010c661afc6028027001e061c000802702fa09c413e80010c661afc30b894b000a11a40098421180a199405986430056246410280cf00ae10d41f58453056e01f401980af00c208b411880451e5e0cec19381c5003a044401b4061847e084c0e04027800202cc319805d003e018412480270831018600d80010c6615f403080bb056d01860dd8ed1083101760be800080af09c430a843505ed00a600086330d2e00a2024c8950a65010600c862d0eb21be2019c27106c62422016c109002f12d40d04013800200140168707002618cc60286bf002e003c2f88472805b09c4009820702de001400086330d7e3e8c00b84690f8e07046d2833912cd005e17d8000802709c4009847f00020d243198c050d7e40d46df80851bea1f1a009c271040e05bc002847f048200041a480cf180a190c0988013037a013402c88ad0c5a028c1e98194802709c423f8001069218cc35f8207000a30140988df50c861c1c0b7824109a6021419381c50a2e)) (q (ReplayFast.packedGroup 6 0x36348c390c8816f0a141a340a9829610d4477800380c6000a047c06f010702b4054842c80df10d43218283056e020c015806e8107023c02784a50b6215ea037c2b7086a047c14191b109da01bc0b4801f016e020a057c73d0ce201be21a811f05060adc03788cf003e13b403d820e80df0adc21a811f00de060c05781692361014e1f3805309f206bc90940c5837e06f407c84190b620f1c04cc07b01520502028c43f00a1000e05c873d08a6026441883e90796072c7684001800600040ff40c39016000a060c00103ce000a05fc0010331017e000805e817b000409f40b1800202c205dc00102d500ee000803a81670004106405b8002016a056c00101ad02ae000850d000502a60008530814f09c419740a580021252051c00104fd0286000832c813f109c001409d8002099204dc00102c9026600084e4806f00dc00140978912000a03dc07b0005025600082a2812300042c1408f80020d9a046c00105c5022600081d2810f000411e40858002131a03ec16d000501e6000859c80ef0004148407384e248da037c271131d01b617c800280d730d4001406999fa000a033c37d0005019613890be80c709c48a240618142000a02ec0c9000501660008bb480af00045ef404b800230a2024c00116a9011e0008c1a808b000433a4041800219e201cc0eb000500d60788002806700045e9402d80022d3a014c0011841009e0008b90804b000457a401780022c5200ac001148d004e0008a8a80230a94001400d854e000a005c001181500260008bdc800b120c001c0090016289c0de89bb037e26a40028a2100060fec50d4003800209c40018009142a06fc4d48571001a27a442d87a910720ddc198800b144e06f44dd8005144203a436a814b09560a046ac82db258204bc1668283065d00360048553000200240058a27037a26ec07486d50006285451289f3029e0e8409b81bf135215c40a689e9108a286c28f811105fe24b2004ca0300022b2a001c0011596000400183d70002002420e811f037e26a40058a2706c203a44e6837b07f600341fa827f0c260f94960400d943606fc4d484cb00461efc03a833909fd002e000857e801300045128a21037a06fc4dd89a9048a00160a38a1b01d2211436a89e9021e0632001ca03037a27cc1958059137604dc20e84cb037e26a41fd8a1b23ee0dfc12b8361144d000602e8003000200140b7807110d600241388005037e000400681bb034217140b78071003212bc3da87a1064e081c001886b025e004c00584130a1200440ed8a08801709c40098005001a00040dd816f00e2000c0aa80cf0c66002a009c271000a06fc000800d037606840b782070a1201c400c8109004612d2006c00102de01c40dd80030c660ba495e83930bb207ec1f1400b8bb20ca460286bf0cfa073c031919d02a6374c12f854a801309c40dd818302de000421a91010dee171c1f48687023a27846e981d509b9001600280090016026419381c5014616f2005c271000a002c1208003001207040d7812f0002033c00691cd064e071428b801d022206443d487a1080a05ca006c271000a002c1208003001200040678633001a08e407d80c50f22049c0238337045e07741898711002900361388005001609040048001019e003436a8013002b071457b80550039004e1388001019e001400686ef0016483c33e8003001207040d78329064e010475280ed1dd900360028009001a0da40008633038a004c088856e802709c400080cf0c6614cc08a400d84e200140048003025e00040678023038a2bdc140801c8017000c00481c1035e13e4000400980020024141866e801309c40008c050c661afc0de80050006033c0f583fd0672154c6df8da51e6619f44ec850b069e0c4c037861908b20754009871100463bda002c0030002105400283871b4a07aa002c2e9189e038c004800503821f04060802304e2000c0d88001082a1cf40a580cf0c663bcc39187171dee3be438383b5021a0c3c2e88749026900260008003082a00144358c4f05d203041388001010200240058003019e18cc50482330a4e07a44c6806b1d5d00160008c0504e2000c0e081b1000210543e08c4f10d60ba4060873d019e18cc3298005001600240ab808104860b64185833705a20dac3a48a090089001613881c1000a000c000841510d6313c17480c1019e18cc0318025001a4a6a009c2710002033c319827705ad003639e814b06a202540d984d4800b000c0d887c105d21cf400d800d002a051419e84fd071a194c12188d0800709c400b8003002a003400d802700023014321802b0c66246435f8013040a0014067817d0d1600b40198029006a00e42a981c0807309c425487c7095a074201ac0010c66027c8128064805309c401980050002033c6028003002e18cc35f868b005a05f4190833b066e00a2019c2710002033c6028003002e18cc35f868b005a05f400a800d0036190c0158919000a049c33e80331f46152c19185f3048600d42ab81050072019404e84a924e100e606c81c1072a247419e403584e2000460286330d7e000c0678017024e1a2c016867d0066152c2f98005048205f401380150c8600ac00982050a12041c931836315b2027c2af807508420c8419e8463037a013402c8aeb0b3e01e2019c4c31ba500b60fa81ef024e129c765401784e2) (q (ReplayFast.packedGroup 6 0x2c093824f0006008426280e90149002e0df8002800b000c0df80050016000c19a800d837a0022005c00500160b1c00882e1000606f40028d8d23260054021800f001a0274004920f1181003e00882e11b1a00540218003037a00148c98013001d005600180d3000e235c6df8a9480270c3437188310012082c1e8400f800e003c1194011800606f4002800b01d2063c1638d8d0086464c0068043056d003e23282c508ae10dc022400d8002001c204808900823b1c70a81631de9002e00181bd0016025446080088017000c19d800e800b001416f800b05c2003415e800700221ba404840118dde028c007400580020014001400f800e008c27f400d80f6132c003800300460cec737400b88f6001e0008003000e001607480050149001e000800b000e003c141800d0d8e0014001833b0026005437681bf002e006c08d82b5047636ec06580410021005e24e824f00fe02041928249002e03bc4a58050802f0fb43808151035100560068013000e003c4b682588027001c20a800e8017003c00680030016093c0388006801f001c163800e8023102404483c4801f000c0068707074a003c005d2c1001500360028003001a00241d28011002625e43de82b906720c5c10b82cb169a19f2009c011000600140068009074a0c242dc867d25820c342f880ef05762272008c2c7000d00360038515001a001c2058005000e0f540ac400d80060e94006867d001f0e0419a83bc801b1054003400b8cfa16e41c3812c800f00140018007007e00240028007007e166c0018339040221c410f803c8013013400087711591001e00181bf0002001456081e1000e00042b684cb000a01d400180230f7e0dc4550837b06761bcc0f18a98800f00045184005837a000e00080b3037600140018a6a800b0004059800303761d840094003801a0024005801900f2000c3b08005016e2f5c4b9805508ba2dba002c003000a001a006c00b003201e41b6837706e60dec29684d516de2be436a86eb0ce22f5c003876b0185002e03c84150013025c001c011001a002c001818b0066002408886d7004602c400780190506014a008c00b0eb2012a006c00b0176000c3cf87a71a5e0072005c057001a052c00183330016009c023856d0c8e34c428f89730db60dc409787a9003201ec3d0883905060044053400b801a000c1b0836509fa002c36a86e30ae201ac49887a90f4220e402380118666191c28f8111096e2024097800f092e006414183ed228d00360a580030316008c0068033015600942b6851f022206441bd87bf0f5201ec41c80bf093201c400c400d8046000c0c58373008e02f40068017112a1eac030806d068a1f5c013820304a9003e265802a80070b1c01d400180520694001801f001e071401682410272004400080151b7e08440174015858e008c15b850b01f2010c20c841f08420ea403e803706760232000c0030052003c0004011801e007c01682410272000c01481c50a12008c03d809f01161e743cf80c700ba1ec43ea84af120a0d1452f8dbf0672110c51e803114820054524801100cd00b600f8283005a023c26e402d803e0a0c050400f800606940e0802d0296003c0388096801f00b40148575012e007c186800300520b1c0078a85018222246df8a5e805b000c0148012803f000c01483470042052c000c0010261000e0df807900060e1401d40078a26002a001c16f00e212ec0df80210a12008c0d281390006042417a81750f3e20dc03c816f033604240df807109760b1c0c1823509aa1b540548bd712ca2f32001c16f00e212ec09c858f037e008428482c703060694001804907264a3c26a80a9000e015c016916100ea1ed400f877907b2137c24c8046809306fc03c400382de01c425d8139037e0694001807902de008403882c703060e4c94784d50152001c1d440038ec205bc0df807109760b1c0c181a502aa0ff403c873d07264a3c26a80490006019437185f100b210ec4974059a51e01cc194807680932f5c5b781130db60632016c13901264582015c07b02f100a6014818b034a00ac01681c0806310641e39255227e0ada016c0a10316069401884dd005a01ec15b913f018a4804027805b04a2021a018c347020202d4056806f09b900b628582b68057062c014802d005600c404d400d80be00340088af88063052c18680c1004100ae016809b001f0c3432180e9017210d40a581ed08320f1c007802b00c5000e21a814b000500b601682c7083a09040a380470eaa3072016c131010a0b1c40a87af10fe001402587930dae011a014c0990052032404d8131005200b4002804a805b00a403487550f4a1ec40168049048206ac0c581a500b2033c0e48031018e2a441264049920a06ac02c402d8f62012412081471ffa0b1c01640498f620a0c1f382fd018e01241d181a7025e0582064c099014100a6050814b00420a1414180c91806001401440c9828e300400280468137062c5a44099831606940e080c9016e0adc1fd80f91b7e10641e3804d0b62026404d40c98192062c0d281c11b7e033419d8755019f009c0a68058819b07041c1824b077a273c229835703e2032c06682b7039e1372066c1c101ea23fc1c18d2b04ba03e404340cb83c60522064c18b034a0d1c0e083611b7e2edc0a68b93031e078c069833b1a561bcc07a8087098a) (ReplayFast.packedGroup 3 0x2800100120a0c050808f08ad00060008003037a00840a580a4800b000400181bd000e2b0412780210002000c0de80071582001414280a0800b047c010800505060026005800d00050016000811f0042000c0de8009000a14bc05280af0619002600181bd00160fec0044005801e00140c28082801f000400181bd1582001e0078001000606f400281bf000e00dc0888a30801f013c001400b801636fc001400b8016093c00181bf00420fec14280a1056e013c018400b800606f400185530046000c19c80011582002c0028007000638b401a80391d5e013c78a400b8002000c0df8298800b000c0de8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33222 : (runProg 6 (evenMask 217) (s33222,get4 s33222 0) p33222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h60 h63 h64 h72 h76 h80 h84 h88 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33222 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7499,(R u1 Z3 1)⟩,⟨Z962,(R Z4857 u72 72),Z962,Z962⟩,⟨(R u40 Z1824 40),(R (R Z5801 u63 63) u127 127),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2579 49),Z6704,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3881,Z7725,(R u84 Z183 84)⟩,⟨Z1190,Z5174,Z1190,Z1190⟩,⟨(R u40 Z2045 40),Z6060,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2810 u39 39),(R Z6845 u98 98),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4368 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,Z5474,Z1391,Z1391⟩,⟨Z2238,(R Z6246 u88 88),Z2238,Z2238⟩,⟨Z3045,Z7002,Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4705 u63 63) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1527 93),Z5633,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),(R Z6482 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3352,Z7242,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,(R Z7524 u98 98),(R u65 Z31 65)⟩,⟨(R u84 Z1029 84),(R (R (R Z4893 u63 63) u72 72) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1853,(R (R Z5859 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2626,(R Z6738 u98 98),Z2626,Z2626⟩⟩,⟨⟨Z261,(R Z4030 u72 72),Z7784,Z261⟩,⟨Z1215,(R (R Z5246 u63 63) u127 127),Z1215,Z1215⟩,⟨(R u109 Z2116 109),Z6114,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 (R u40 Z2848 40) 64),Z6890,(R u64 (R u40 Z2848 40) 64),(R u64 (R u40 Z2848 40) 64)⟩⟩,⟨⟨Z504,Z4496,Z504,Z504⟩,⟨Z1413,Z5519,Z1413,Z1413⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6288,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3062 60),Z7066,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z715,(R Z4758 u72 72),Z715,Z715⟩,⟨(R u29 Z1565 29),Z5675,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u64 (R u40 Z2449 40) 64),Z6524,(R u64 (R u40 Z2449 40) 64),(R u64 (R u40 Z2449 40) 64)⟩,⟨Z3434,Z7284,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R Z7588 u98 98),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z5106,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z5980,Z1924,Z1924⟩,⟨Z2731,Z6770,Z2731,Z2731⟩⟩,⟨⟨(R Z297 u72 72),Z4151,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1307,(R (R Z5297 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2174,Z6154,Z2174,Z2174⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6923,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z531,(R (R Z4550 u63 63) u127 127),Z531,Z531⟩,⟨(R u29 Z1470 29),Z5547,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),Z6394,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7116 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4802 u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5715,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z6576,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3491,Z7330,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R Z7655 u88 88),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),Z5138,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2016 103),Z6016,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2772,(R Z6820 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4250 u63 63) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1353,Z5434,Z1353,Z1353⟩,⟨Z2212,(R Z6196 u98 98),Z2212,Z2212⟩,⟨Z2978,(R Z6971 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z569 12),Z4607,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1494 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6440,Z2329,Z2329⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7206,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨Z908,(R Z4828 u72 72),Z908,Z908⟩,⟨(R Z1788 u39 39),(R (R Z5752 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),Z6654,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3546,(R Z7360 u98 98),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7505 u88 88),(R u65 Z19 65)⟩,⟨(R u84 Z970 84),(R Z4863 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1828,(R (R Z5810 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z6717,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z218,(R Z3982 u72 72),(R Z7737 u98 98),Z218⟩,⟨(R Z1195 u88 88),(R (R Z5186 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2049 40),Z6067,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2817,Z6851,Z2817,Z2817⟩⟩,⟨⟨Z459,Z4406,Z459,Z459⟩,⟨Z1395,Z5479,Z1395,Z1395⟩,⟨Z2242,(R Z6254 u98 98),Z2242,Z2242⟩,⟨(R Z3049 u124 124),Z7017,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4714,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,(R Z6494 u98 98),Z2382,Z2382⟩,⟨Z3361,(R Z7250 u98 98),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3679,Z7534,(R u1 Z36 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5058,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5871 u63 63) u127 127),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u84 Z2661 84),Z6748,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z269,(R Z4042 u72 72),Z7820,Z269⟩,⟨(R Z1224 u20 20),Z5254,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2133,(R Z6123 u88 88),Z2133,Z2133⟩,⟨Z2853,Z6903,Z2853,Z2853⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4512 u63 63) u127 127),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u60 Z1420 60),Z5523,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2273,Z6358,Z2273,Z2273⟩,⟨(R u60 Z3066 60),(R Z7085 u98 98),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4767 u63 63) u72 72) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),Z5693,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6542 u98 98),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3454,(R Z7308 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3741,(R Z7634 u88 88),(R Z87 u98 98)⟩,⟨Z1108,Z5113,Z1108,Z1108⟩,⟨(R u40 Z1937 40),Z5988,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2749,Z6777,Z2749,Z2749⟩⟩,⟨⟨Z308,Z4163,Z308,Z308⟩,⟨Z1329,(R (R Z5302 u63 63) u127 127),Z1329,Z1329⟩,⟨(R Z2184 u98 98),Z6162,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u113 Z2927 113),Z6930,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z554,Z4555,Z554,Z554⟩,⟨(R u29 Z1477 29),Z5557,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),(R Z6410 u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3202,Z7165,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4809 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5720,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6584,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,(R Z7337 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3842,(R Z7679 u88 88),(R u65 Z125 65)⟩,⟨Z1148,Z5144,Z1148,Z1148⟩,⟨(R u103 Z2022 103),Z6024,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2776,(R Z6825 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z359,Z4318,Z359,Z359⟩,⟨Z1358,(R (R Z5442 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2218,Z6208,Z2218,Z2218⟩,⟨Z2990,(R Z6976 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4618 u63 63) u127 127),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1498 93),Z5602,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),(R Z6452 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,(R Z7217 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u103 Z1797 103),Z5769,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),Z6662,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3566,Z7385,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R Z7509 u88 88),(R u65 Z23 65)⟩,⟨Z981,(R Z4872 u72 72),Z981,Z981⟩,⟨Z1832,(R (R Z5842 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u113 Z2604 113),Z6722,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3996 u72 72),(R Z7749 u98 98),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),Z5211,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 (R Z2053 u39 39) 40),Z6082,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u103 Z2829 103),Z6863,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z472 12),Z4442,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1403,Z5501,Z1403,Z1403⟩,⟨(R u12 Z2249 12),Z6268,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3054 60),Z7037,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4720 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),Z6506,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3382,(R Z7254 u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,Z7553,(R u1 Z40 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5072 u63 63) u127 127),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5956,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u84 Z2670 84),Z6755,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z283,(R (R (R Z4047 u63 63) u72 72) u127 127),Z7835,Z283⟩,⟨(R u29 Z1255 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R Z6132 u98 98),Z2156,Z2156⟩,⟨(R u40 Z2859 40),(R Z6907 u98 98),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u12 Z513 12),Z4531,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5531 u63 63) u127 127),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6374,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7091,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4773 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1604 u127 127),Z5700,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2495 49),(R Z6550 u98 98),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,Z7313,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R Z7640 u88 88),(R u1 Z91 1)⟩,⟨Z1117,Z5121,Z1117,Z1117⟩,⟨Z1960,Z5996,Z1960,Z1960⟩,⟨Z2757,(R Z6806 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R Z325 u39 39),Z4184,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1336,(R (R Z5309 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2189,Z6178,Z2189,Z2189⟩,⟨(R u113 Z2939 113),(R Z6949 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4575,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6422,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3208 u128 128),(R Z7178 u98 98),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4816 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,Z5733,Z1734,Z1734⟩,⟨(R u113 Z2519 113),Z6592,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,Z7346,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R Z7691 u98 98),(R u65 Z129 65)⟩,⟨Z1156,Z5153,Z1156,Z1156⟩,⟨(R (R u103 Z2026 103) u104 104),Z6038,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2780,Z6833,Z2780,Z2780⟩⟩,⟨⟨(R u40 Z366 40),Z4335,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1370,Z5455,Z1370,Z1370⟩,⟨Z2223,Z6216,Z2223,Z2223⟩,⟨(R Z2994 u124 124),Z6983,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4666,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1502 29),Z5608,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),(R Z6460 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3321,(R (R Z7228 u88 88) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z934,(R Z4847 u72 72),Z934,Z934⟩,⟨(R u103 Z1809 103),Z5774,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),Z6674,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3575,Z7395,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,Z7515,(R u65 Z27 65)⟩,⟨(R u84 Z1019 84),(R Z4887 u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 Z1836 40),Z5848,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2614 113),Z6731,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,(R Z4012 u72 72),(R Z7761 u98 98),Z247⟩,⟨Z1205,(R (R Z5221 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u45 Z2084 45),Z6094,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2844,Z6876,Z2844,Z2844⟩⟩,⟨⟨Z492,(R (R Z4466 u63 63) u127 127),Z492,Z492⟩,⟨Z1409,Z5510,Z1409,Z1409⟩,⟨(R u60 Z2254 60),Z6276,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7046,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4751 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1554 29),Z5667,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6514,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3395,Z7275,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R Z7567 u88 88),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z5096,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),Z5974,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),Z6766,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z293,Z4134,Z7846,Z293⟩,⟨(R u93 Z1292 93),Z5281,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2160,Z6144,Z2160,Z2160⟩,⟨(R (R Z2888 u88 88) u128 128),Z6912,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z519 12),Z4540,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u84 Z1444 84),Z5540,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2299 45),Z6382,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7107 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4779 u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1638 80),Z5708,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2507 113),(R Z6560 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,(R Z7320 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R (R Z7646 u88 88) u98 98),(R u1 Z101 1)⟩,⟨Z1131,Z5129,Z1131,Z1131⟩,⟨(R Z1974 u104 104),Z6008,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2768,Z6814,Z2768,Z2768⟩⟩,⟨⟨Z343,Z4198,Z343,Z343⟩,⟨Z1345,Z5425,Z1345,Z1345⟩,⟨Z2206,(R Z6188 u88 88),Z2206,Z2206⟩,⟨(R u60 Z2959 60),Z6954,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4595,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1490 93),Z5587,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6430,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7183,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z883,(R Z4822 u72 72),Z883,Z883⟩,⟨Z1765,(R (R Z5742 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6632,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3533,(R Z7353 u98 98),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3876,Z7699,(R u12 Z156 12)⟩,⟨Z1167,Z5160,Z1167,Z1167⟩,⟨(R u40 Z2041 40),(R Z6054 u88 88),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2784,(R Z6841 u98 98),Z2784,Z2784⟩⟩,⟨⟨Z406,Z4355,Z406,Z406⟩,⟨Z1383,(R (R Z5463 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2231,Z6228,Z2231,Z2231⟩,⟨Z2999,Z6990,Z2999,Z2999⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4679,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1507 29),Z5618,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),(R Z6472 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3333,(R Z7235 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z957 u20 20),(R Z4852 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1820,(R (R Z5785 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2575,Z6690,Z2575,Z2575⟩,⟨Z3594,Z7492,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R Z7501 u88 88),(R u1 Z4 1)⟩,⟨(R u84 Z967 84),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u40 Z1825 40),(R (R Z5806 u63 63) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2587 49),Z6713,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3887,(R Z7734 u98 98),(R (R Z189 u72 72) u76 76)⟩,⟨Z1191,Z5176,Z1191,Z1191⟩,⟨(R u40 Z2046 40),(R Z6062 u98 98),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z2811 u39 39) u63 63),(R Z6846 u98 98),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4384,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z5475,Z1392,Z1392⟩,⟨Z2239,(R Z6247 u88 88),Z2239,Z2239⟩,⟨(R (R Z3046 u124 124) u127 127),Z7003,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4706 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z5636,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),(R Z6484 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3353,Z7243,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R Z7525 u98 98),(R u65 Z32 65)⟩,⟨(R u84 Z1030 84),(R (R (R Z4897 u63 63) u72 72) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1854,(R (R Z5862 u63 63) u127 127),Z1854,Z1854⟩,⟨Z2628,Z6739,Z2628,Z2628⟩⟩,⟨⟨Z262,(R Z4034 u72 72),Z7785,Z262⟩,⟨Z1216,Z5247,Z1216,Z1216⟩,⟨(R u109 Z2121 109),Z6118,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2849 64),Z6895,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z506 u76 76),Z4500,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1414,(R (R Z5520 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6350,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7082,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z722,(R Z4761 u72 72),Z722,Z722⟩,⟨(R u29 Z1567 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 (R u40 Z2452 40) 64),Z6528,(R u64 (R u40 Z2452 40) 64),(R u64 (R u40 Z2452 40) 64)⟩,⟨Z3437,Z7285,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,Z7603,(R u65 Z66 65)⟩,⟨Z1091,Z5109,Z1091,Z1091⟩,⟨(R u40 Z1925 40),(R Z5982 u88 88),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2734,Z6772,Z2734,Z2734⟩⟩,⟨⟨Z298,Z4155,Z298,Z298⟩,⟨Z1321,Z5298,Z1321,Z1321⟩,⟨Z2175,Z6156,Z2175,Z2175⟩,⟨Z2893,Z6925,Z2893,Z2893⟩⟩,⟨⟨Z538,(R (R Z4551 u63 63) u127 127),Z538,Z538⟩,⟨(R u29 Z1473 29),(R (R Z5550 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),(R Z6402 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R Z7118 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4803 u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5716 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6578,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,(R Z7332 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3821,(R Z7658 u88 88),(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),Z5139,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2019 103),Z6018,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2773,(R Z6822 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z354,(R (R Z4251 u63 63) u127 127),Z354,Z354⟩,⟨Z1354,Z5436,Z1354,Z1354⟩,⟨Z2213,Z6198,Z2213,Z2213⟩,⟨Z2979,(R (R Z6972 u88 88) u98 98),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z573 12),Z4608,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),Z5598,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),Z6442,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7209,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4829 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1789,Z5754,Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6656,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3547,Z7364,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7506 u88 88),(R u65 Z20 65)⟩,⟨(R u84 Z971 84),(R Z4864 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u40 Z1829 40),(R (R Z5813 u63 63) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2591 49),Z6718,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3990 u72 72),(R Z7738 u98 98),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),(R (R Z5189 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2050 40),Z6068,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u103 Z2819 103),Z6852,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z462 12),Z4408,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1396,(R (R Z5480 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2244,(R Z6256 u98 98),Z2244,Z2244⟩,⟨(R (R Z3050 u124 124) u127 127),Z7020,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z671,Z4715,Z671,Z671⟩,⟨(R u93 Z1532 93),Z5643,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R Z6496 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3366,(R Z7251 u98 98),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,Z7537,(R u1 Z37 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5060,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5879,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u84 Z2664 84),(R Z6752 u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z270,(R Z4043 u72 72),Z7821,Z270⟩,⟨(R Z1226 u20 20),Z5256,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨(R u40 Z2856 40),Z6904,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z510,Z4516,Z510,Z510⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5526,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2279,(R Z6362 u98 98),Z2279,Z2279⟩,⟨(R u60 Z3067 60),Z7086,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4769 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z5694,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R Z6544 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,Z7309,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7636 u88 88),Z88⟩,⟨Z1111,Z5116,Z1111,Z1111⟩,⟨(R u40 Z1940 40),(R Z5990 u98 98),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2750,Z6793,Z2750,Z2750⟩⟩,⟨⟨Z321,Z4167,Z321,Z321⟩,⟨Z1330,Z5305,Z1330,Z1330⟩,⟨(R Z2186 u98 98),Z6164,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u113 Z2928 113),Z6946,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z555,Z4556,Z555,Z555⟩,⟨(R u29 Z1483 29),(R (R Z5558 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),(R Z6412 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3205 u128 128),Z7175,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4811 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5723,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6586,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3501,(R Z7341 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R Z7680 u88 88),(R u65 Z126 65)⟩,⟨Z1151,(R (R Z5147 u63 63) u127 127),Z1151,Z1151⟩,⟨(R u103 Z2023 103),Z6030,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2777,(R Z6829 u98 98),Z2777,Z2777⟩⟩,⟨⟨(R u40 Z360 40),Z4326,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1360,Z5445,Z1360,Z1360⟩,⟨Z2219,Z6210,Z2219,Z2219⟩,⟨Z2991,(R Z6979 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4619 u63 63) u127 127),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1499 93),Z5603,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),(R (R Z6454 u88 88) u98 98),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,Z7220,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z924 84),(R Z4839 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u103 Z1798 103),Z5770,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2549 113),Z6664,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3569,Z7386,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7510 u88 88),(R u65 Z24 65)⟩,⟨Z988,(R Z4874 u72 72),Z988,Z988⟩,⟨Z1833,Z5843,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z6724,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3998 u72 72),(R Z7754 u98 98),(R u65 Z233 65)⟩,⟨Z1200,Z5213,Z1200,Z1200⟩,⟨(R u40 (R Z2055 u39 39) 40),Z6084,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R u103 Z2832 103),Z6864,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z475 12),Z4450,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1406,(R (R Z5502 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u60 Z2250 60),Z6270,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3055 60),(R Z7041 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4730 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5652 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6508,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3384,(R Z7255 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,Z7554,(R u1 Z41 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5090,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R u84 Z2673 84),Z6757,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z290,(R (R (R Z4048 u63 63) u72 72) u127 127),Z7838,Z290⟩,⟨(R u93 Z1281 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,Z6134,Z2157,Z2157⟩,⟨(R u64 (R u40 Z2860 40) 64),Z6908,(R u64 (R u40 Z2860 40) 64),(R u64 (R u40 Z2860 40) 64)⟩⟩,⟨⟨(R u12 Z515 12),Z4534,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5532,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6377,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7092,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4774 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1606,(R (R Z5701 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2497 49),(R Z6552 u98 98),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3462,Z7314,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R Z7641 u88 88),(R u1 Z92 1)⟩,⟨Z1118,Z5122,Z1118,Z1118⟩,⟨(R (R Z1971 u98 98) u104 104),Z6002,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2762,(R Z6808 u98 98),Z2762,Z2762⟩⟩,⟨⟨Z340,(R (R Z4186 u63 63) u127 127),Z340,Z340⟩,⟨Z1337,(R (R Z5312 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2197,Z6182,Z2197,Z2197⟩,⟨Z2942,Z6950,Z2942,Z2942⟩⟩,⟨⟨(R Z560 u76 76),Z4583,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6424,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,Z7179,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4817 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5734,Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z6594,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3527,Z7348,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R Z7692 u98 98),(R u65 Z130 65)⟩,⟨Z1158,(R (R Z5156 u63 63) u127 127),Z1158,Z1158⟩,⟨(R (R u103 Z2027 103) u104 104),Z6046,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2781,Z6834,Z2781,Z2781⟩⟩,⟨⟨(R u40 Z369 40),Z4336,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1374,Z5458,Z1374,Z1374⟩,⟨Z2224,Z6218,Z2224,Z2224⟩,⟨(R Z2995 u124 124),Z6986,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4667,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1503 29),Z5610,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2339 45),(R Z6466 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3325,(R Z7229 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z936,(R (R (R Z4848 u63 63) u72 72) u127 127),Z936,Z936⟩,⟨Z1815,Z5777,Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z6680,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3578,(R Z7489 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,Z7516,(R u65 Z28 65)⟩,⟨(R u84 Z1023 84),(R (R (R Z4888 u63 63) u72 72) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u40 Z1837 40),(R (R Z5849 u63 63) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2615 113),Z6732,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z250,(R Z4013 u72 72),Z7776,Z250⟩,⟨Z1209,Z5224,Z1209,Z1209⟩,⟨(R u45 Z2090 45),Z6102,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z2845 64),Z6884,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z495,Z4472,Z495,Z495⟩,⟨Z1410,Z5512,Z1410,Z1410⟩,⟨(R u12 Z2255 12),Z6278,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7047,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4755 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1555 29),Z5668,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6516,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3427,Z7276,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R (R Z7568 u88 88) u98 98),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z5097,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5977,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2714 113),(R Z6767 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4136,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1293 93),Z5283,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2162,Z6146,Z2162,Z2162⟩,⟨(R (R Z2889 u88 88) u104 104),Z6913,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z520 12),Z4546,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u84 Z1450 84),(R (R Z5541 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2302 45),Z6384,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7108 u88 88) u98 98),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1644 80),Z5710,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2508 113),(R Z6562 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,(R Z7322 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3800,(R (R Z7648 u88 88) u98 98),(R u1 Z102 1)⟩,⟨Z1140,Z5133,Z1140,Z1140⟩,⟨(R Z1975 u98 98),Z6010,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2769,Z6816,Z2769,Z2769⟩⟩,⟨⟨(R u103 Z344 103),Z4202,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1347,Z5427,Z1347,Z1347⟩,⟨Z2209,Z6190,Z2209,Z2209⟩,⟨(R u60 Z2962 60),Z6955,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z564,Z4599,Z564,Z564⟩,⟨(R u93 Z1491 93),Z5588,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z6432,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3278 64),Z7186,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z901,(R (R (R Z4825 u63 63) u72 72) u127 127),Z901,Z901⟩,⟨Z1773,(R (R Z5746 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u49 Z2525 49),Z6634,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,(R Z7355 u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3877,Z7703,(R u12 Z159 12)⟩,⟨Z1169,Z5163,Z1169,Z1169⟩,⟨(R u40 Z2042 40),(R Z6055 u88 88),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2785,(R Z6842 u98 98),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),Z4362,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5464,Z1388,Z1388⟩,⟨Z2235,Z6238,Z2235,Z2235⟩,⟨(R u60 Z3009 60),(R Z6992 u98 98),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z618,Z4687,Z618,Z618⟩,⟨(R u29 Z1508 29),Z5619,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),(R Z6474 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3337,(R Z7238 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R Z958 u20 20),(R Z4853 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1821,(R (R Z5788 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2576 49),Z6692,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3595,Z7494,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R (R Z7502 u88 88) u98 98),(R u1 Z8 1)⟩,⟨(R u84 Z968 84),(R Z4859 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1826,Z5807,Z1826,Z1826⟩,⟨(R u49 Z2588 49),Z6714,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,(R Z3978 u72 72),(R Z7735 u98 98),Z194⟩,⟨Z1192,(R (R Z5177 u63 63) u127 127),Z1192,Z1192⟩,⟨(R u40 Z2047 40),(R Z6064 u98 98),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R Z2812 u39 39) u63 63),Z6849,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4386,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,Z5476,Z1393,Z1393⟩,⟨Z2240,(R Z6248 u88 88),Z2240,Z2240⟩,⟨(R (R Z3047 u124 124) u127 127),Z7004,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4707 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),(R Z6486 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3357,Z7245,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,Z7532,(R u65 Z34 65)⟩,⟨(R u84 Z1031 84),(R (R (R Z4900 u63 63) u72 72) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1864,(R (R Z5865 u63 63) u127 127),Z1864,Z1864⟩,⟨(R Z2651 u20 20),Z6741,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z263,(R Z4036 u72 72),Z7789,Z263⟩,⟨Z1217,Z5249,Z1217,Z1217⟩,⟨(R u109 Z2122 109),Z6120,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u40 Z2850 40),Z6899,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R Z507 u76 76),Z4506,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1416 12),Z5521,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2269,(R Z6354 u88 88),Z2269,Z2269⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7083 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z724,(R Z4763 u72 72),Z724,Z724⟩,⟨(R u93 Z1580 93),Z5688,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2468 80),(R Z6534 u98 98),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3451,Z7290,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,Z7625,(R u65 Z67 65)⟩,⟨Z1095,Z5110,Z1095,Z1095⟩,⟨(R u40 Z1935 40),(R Z5984 u88 88),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2744,Z6773,Z2744,Z2744⟩⟩,⟨⟨(R Z299 u72 72),Z4156,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1322,Z5299,Z1322,Z1322⟩,⟨Z2178,Z6158,Z2178,Z2178⟩,⟨(R u49 Z2908 49),Z6926,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z550,(R (R Z4552 u63 63) u127 127),Z550,Z550⟩,⟨(R u29 Z1474 29),Z5554,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R Z6404 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3169 64),(R Z7128 u98 98),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4804 u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5718,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6580,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,(R (R Z7333 u88 88) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R Z7668 u88 88),(R u65 Z117 65)⟩,⟨Z1146,Z5141,Z1146,Z1146⟩,⟨(R u103 Z2020 103),Z6020,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2774,(R Z6823 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z356,Z4314,Z356,Z356⟩,⟨Z1355,Z5437,Z1355,Z1355⟩,⟨Z2214,Z6200,Z2214,Z2214⟩,⟨Z2982,(R Z6973 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z574 12),Z4615,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1496 93),Z5599,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z6444,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3284 64),Z7210,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4831 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1791 u39 39),Z5757,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2530 49),Z6658,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3563,Z7368,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7507 u88 88),(R u65 Z21 65)⟩,⟨Z979,(R (R (R Z4867 u63 63) u72 72) u127 127),Z979,Z979⟩,⟨(R u40 Z1830 40),(R (R Z5816 u63 63) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2602 113),(R Z6719 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3992 u72 72),(R Z7739 u98 98),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),(R (R Z5192 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 (R Z2051 u39 39) 40),Z6074,(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨Z2820,Z6853,Z2820,Z2820⟩⟩,⟨⟨Z466,(R (R Z4418 u63 63) u127 127),Z466,Z466⟩,⟨Z1400,(R (R Z5498 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u60 Z2245 60),Z6258,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3051 u127 127),Z7025,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z688,(R (R Z4718 u63 63) u127 127),Z688,Z688⟩,⟨(R u93 Z1533 93),Z5645,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z6498,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3373,(R Z7252 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,Z7546,(R u1 Z38 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5061,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1868 u98 98),(R Z5907 u88 88),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2666,Z6753,Z2666,Z2666⟩⟩,⟨⟨Z281,(R (R (R Z4045 u63 63) u72 72) u127 127),Z7825,Z281⟩,⟨(R Z1227 u20 20),(R (R Z5257 u63 63) u127 127),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2150,Z6128,Z2150,Z2150⟩,⟨(R u64 (R u40 Z2857 40) 64),(R Z6905 u88 88),(R u64 (R u40 Z2857 40) 64),(R u64 (R u40 Z2857 40) 64)⟩⟩,⟨⟨(R Z511 u76 76),Z4520,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u12 Z1425 12),Z5527,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6366,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3068 60),Z7088,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4770 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),(R Z6546 u98 98),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3456,(R Z7310 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R Z7637 u88 88),(R u1 Z89 1)⟩,⟨Z1114,Z5117,Z1114,Z1114⟩,⟨Z1943,(R Z5992 u98 98),Z1943,Z1943⟩,⟨Z2754,(R Z6794 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z322 u39 39),Z4182,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1333,(R (R Z5306 u63 63) u127 127),Z1333,Z1333⟩,⟨(R Z2187 u98 98),Z6170,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2933 113),(R Z6947 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z556,Z4563,Z556,Z556⟩,⟨(R u93 Z1484 93),Z5567,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6414,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3206 u128 128),(R Z7176 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R (R Z5724 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2517 113),Z6588,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3503,(R Z7343 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3855,(R Z7688 u98 98),(R u65 Z127 65)⟩,⟨Z1154,Z5148,Z1154,Z1154⟩,⟨(R (R u103 Z2024 103) u104 104),Z6034,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2778,Z6830,Z2778,Z2778⟩⟩,⟨⟨(R u40 Z363 40),Z4331,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1368,Z5449,Z1368,Z1368⟩,⟨Z2220,Z6212,Z2220,Z2220⟩,⟨Z2992,(R Z6980 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4620 u63 63) u127 127),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1500,Z5606,Z1500,Z1500⟩,⟨(R u45 Z2336 45),(R (R Z6456 u88 88) u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,Z7225,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z925 84),(R Z4840 u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1799,Z5772,Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z6666,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3570,Z7390,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7512 u98 98),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1834,Z5845,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6726,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4006 u72 72),(R Z7756 u98 98),(R u65 Z239 65)⟩,⟨Z1203,Z5218,Z1203,Z1203⟩,⟨(R u40 Z2056 40),Z6086,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R Z2835 u127 127),Z6867,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z478,Z4462,Z478,Z478⟩,⟨Z1407,(R (R Z5505 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u12 Z2251 12),Z6272,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3056 60),Z7042,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4731 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1552,Z5661,Z1552,Z1552⟩,⟨(R u109 Z2412 109),Z6510,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3385,Z7258,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,Z7555,(R u1 Z42 1)⟩,⟨Z1042,Z5091,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5962,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2675 u124 124),Z6758,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z291,Z4130,Z7840,Z291⟩,⟨(R u93 Z1286 93),Z5279,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,Z6136,Z2158,Z2158⟩,⟨Z2867,Z6910,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z517 12),Z4536,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1440,Z5536,Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z6378,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3072 60),Z7093,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4775 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u64 Z1624 64),(R (R Z5704 u63 63) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2505 49),(R Z6554 u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3463,Z7316,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3794,(R (R Z7643 u88 88) u98 98),(R u1 Z99 1)⟩,⟨Z1119,Z5125,Z1119,Z1119⟩,⟨(R (R Z1972 u98 98) u104 104),Z6004,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2763,Z6809,Z2763,Z2763⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4187 u63 63) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1342,Z5420,Z1342,Z1342⟩,⟨Z2198,Z6184,Z2198,Z2198⟩,⟨Z2946,Z6952,Z2946,Z2946⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4587 u63 63) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6426,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7181,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4819 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,Z5736,Z1736,Z1736⟩,⟨Z2522,Z6596,Z2522,Z2522⟩,⟨Z3528,Z7350,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R Z7695 u98 98),Z141⟩,⟨Z1160,Z5158,Z1160,Z1160⟩,⟨(R (R u103 Z2028 103) u104 104),Z6048,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2782,Z6836,Z2782,Z2782⟩⟩,⟨⟨(R u40 Z372 40),Z4350,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1380,Z5460,Z1380,Z1380⟩,⟨Z2225,Z6222,Z2225,Z2225⟩,⟨(R Z2996 u124 124),Z6987,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4670 u63 63) u127 127),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5612,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),(R Z6468 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,(R Z7231 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z953,(R Z4849 u72 72),Z953,Z953⟩,⟨Z1818,(R (R Z5778 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z6682,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,Z7490,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,Z7517,(R u65 Z29 65)⟩,⟨(R u84 Z1024 84),(R Z4889 u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1842,(R (R Z5852 u63 63) u127 127),Z1842,Z1842⟩,⟨(R u113 Z2616 113),(R Z6736 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z255,(R Z4016 u72 72),Z7779,Z255⟩,⟨Z1210,Z5240,Z1210,Z1210⟩,⟨(R u109 Z2110 109),Z6106,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u40 Z2846 40),Z6887,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z502,Z4474,Z502,Z502⟩,⟨Z1411,Z5516,Z1411,Z1411⟩,⟨(R u12 Z2257 12),Z6280,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u60 Z3060 60),Z7054,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4756 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1556 29),(R (R Z5671 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6518,Z2435,Z2435⟩,⟨Z3432,Z7280,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R Z7569 u88 88),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5978,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2719 113),Z6768,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4138,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1299 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2165,Z6148,Z2165,Z2165⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6914,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z522 12),Z4547,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5542,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2304 45),Z6386,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7111 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4799 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5711,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2509 113),(R Z6564 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,Z7323,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3811,(R (R Z7650 u88 88) u98 98),(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),Z5136,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),Z6012,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2770,(R Z6818 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z345 103),Z4206,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1348,(R (R Z5430 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2210,Z6192,Z2210,Z2210⟩,⟨Z2965,Z6956,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z567 12),Z4604,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),Z5589,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z6434,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3279 64),(R Z7203 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4826 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1786 u39 39),Z5748,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2526 49),Z6638,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3540,(R Z7356 u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3878,Z7716,(R Z164 u20 20)⟩,⟨Z1172,(R (R Z5164 u63 63) u127 127),Z1172,Z1172⟩,⟨(R u40 Z2043 40),(R Z6056 u88 88),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2786,(R Z6843 u98 98),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z440 65),Z4363,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,Z5468,Z1389,Z1389⟩,⟨Z2236,Z6242,Z2236,Z2236⟩,⟨(R Z3025 u63 63),(R Z6994 u98 98),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4691 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1509 29),Z5620,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),(R Z6476 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,Z7239,Z3339,Z3339⟩⟩,⟨⟨(R Z959 u20 20),(R Z4854 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1822,Z5796,Z1822,Z1822⟩,⟨(R u49 Z2577 49),Z6694,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3613,Z7495,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7503 u88 88),(R u1 Z18 1)⟩,⟨(R u84 Z969 84),(R Z4862 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1827,Z5809,Z1827,Z1827⟩,⟨(R u49 Z2589 49),Z6715,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3980 u72 72),(R Z7736 u98 98),(R u1 Z195 1)⟩,⟨Z1193,(R (R Z5182 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u40 Z2048 40),Z6066,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u103 Z2816 103),Z6850,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z455,Z4388,Z455,Z455⟩,⟨Z1394,Z5477,Z1394,Z1394⟩,⟨Z2241,Z6252,Z2241,Z2241⟩,⟨(R (R Z3048 u124 124) u127 127),Z7006,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4708 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5638,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),(R Z6488 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3359,(R Z7248 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z7533,Z35⟩,⟨(R u84 Z1035 84),(R (R (R Z4903 u63 63) u72 72) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5868 u63 63) u127 127),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2660,Z6743,Z2660,Z2660⟩⟩,⟨⟨Z267,(R Z4041 u72 72),Z7792,Z267⟩,⟨Z1221,Z5253,Z1221,Z1221⟩,⟨(R u109 Z2128 109),(R Z6122 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u40 Z2852 40),Z6901,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4510 u63 63) u127 127),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u60 Z1417 60),Z5522,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2270,(R Z6356 u88 88),Z2270,Z2270⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7084,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4766 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2474 80),(R Z6536 u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3452,Z7307,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R (R Z7633 u88 88) u98 98),(R u65 Z69 65)⟩,⟨Z1107,Z5111,Z1107,Z1107⟩,⟨(R u40 Z1936 40),Z5986,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2748,Z6774,Z2748,Z2748⟩⟩,⟨⟨Z300,Z4162,Z300,Z300⟩,⟨Z1327,Z5301,Z1327,Z1327⟩,⟨(R Z2183 u98 98),Z6160,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u113 Z2921 113),Z6927,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z551,Z4553,Z551,Z551⟩,⟨(R u29 Z1476 29),Z5555,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z6408,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,Z7156,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4807 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5719,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6582,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,(R Z7336 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R Z7671 u88 88),(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),Z5142,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2021 103),Z6022,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2775,(R Z6824 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u40 Z357 40),Z4316,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1356,Z5438,Z1356,Z1356⟩,⟨Z2217,Z6206,Z2217,Z2217⟩,⟨Z2989,(R Z6975 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4617 u63 63) u127 127),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1497 93),Z5601,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),(R Z6450 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R Z3288 u63 63) 64),Z7212,(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4836 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u103 Z1796 103),(R (R Z5760 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),Z6660,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3564,Z7381,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7508 u88 88),(R u65 Z22 65)⟩,⟨Z980,(R Z4871 u72 72),Z980,Z980⟩,⟨(R u40 Z1831 40),Z5838,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2603 113),Z6720,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3994 u72 72),(R Z7748 u98 98),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),Z5208,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 (R Z2052 u39 39) 40),Z6078,(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨(R u103 Z2823 103),Z6854,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4419 u63 63) u127 127),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1402,Z5499,Z1402,Z1402⟩,⟨(R u12 Z2246 12),Z6260,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7029,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4719 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2395 45),Z6500,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,(R Z7253 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7547,(R u1 Z39 1)⟩,⟨(R u84 Z1039 84),Z5064,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1869 u104 104),Z5954,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u84 Z2667 84),(R Z6754 u98 98),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z282,(R (R (R Z4046 u63 63) u72 72) u127 127),Z7830,Z282⟩,⟨Z1254,Z5259,Z1254,Z1254⟩,⟨Z2151,(R Z6130 u98 98),Z2151,Z2151⟩,⟨(R u64 Z2858 64),Z6906,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z512,Z4527,Z512,Z512⟩,⟨(R u60 Z1426 60),Z5530,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6368,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7089,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4772 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1593 93),Z5698,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),(R Z6548 u98 98),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3458,Z7311,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R Z7638 u88 88),(R u1 Z90 1)⟩,⟨Z1116,Z5118,Z1116,Z1116⟩,⟨Z1949,Z5994,Z1949,Z1949⟩,⟨Z2755,Z6795,Z2755,Z2755⟩⟩,⟨⟨(R Z323 u39 39),Z4183,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1335,Z5308,Z1335,Z1335⟩,⟨(R Z2188 u98 98),Z6172,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u113 Z2934 113),Z6948,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z557,Z4565,Z557,Z557⟩,⟨(R u93 Z1485 93),Z5568,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6416,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3207 u128 128),Z7177,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4815 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1733,Z5732,Z1733,Z1733⟩,⟨(R u113 Z2518 113),Z6590,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,Z7344,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R Z7690 u98 98),(R u65 Z128 65)⟩,⟨Z1155,Z5150,Z1155,Z1155⟩,⟨(R (R u103 Z2025 103) u104 104),Z6036,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2779,Z6832,Z2779,Z2779⟩⟩,⟨⟨Z365,Z4334,Z365,Z365⟩,⟨Z1369,(R (R Z5453 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2222,Z6214,Z2222,Z2222⟩,⟨(R Z2993 u124 124),(R Z6982 u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z585 12),Z4651,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1501 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),(R Z6458 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,(R Z7227 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z926,(R Z4843 u72 72),Z926,Z926⟩,⟨(R u103 Z1808 103),(R (R Z5773 u63 63) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),Z6668,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3572,Z7393,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,Z7513,(R u65 Z26 65)⟩,⟨(R u84 Z1018 84),(R Z4883 u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u40 Z1835 40),(R (R Z5846 u63 63) u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2613 113),Z6729,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,(R Z4011 u72 72),(R Z7757 u98 98),Z244⟩,⟨Z1204,Z5220,Z1204,Z1204⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨Z2840,Z6869,Z2840,Z2840⟩⟩,⟨⟨Z491,Z4463,Z491,Z491⟩,⟨Z1408,(R (R Z5508 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6274,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7043 u98 98),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z696,(R (R Z4732 u63 63) u127 127),Z696,Z696⟩,⟨Z1553,(R (R Z5662 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6512,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3393,Z7259,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,Z7559,(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),Z5093,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z5966,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6759,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,Z4132,Z7844,Z292⟩,⟨(R u93 Z1287 93),Z5280,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,Z6142,Z2159,Z2159⟩,⟨(R (R Z2887 u104 104) u128 128),Z6911,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z518 12),Z4538,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u84 Z1441 84),Z5538,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2298 45),Z6379,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7095 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z776,(R Z4778 u72 72),Z776,Z776⟩,⟨(R Z1627 u16 16),(R (R Z5707 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2506 113),(R Z6558 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3464,Z7318,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3795,(R (R Z7645 u88 88) u98 98),(R u1 Z100 1)⟩,⟨Z1121,(R (R Z5126 u63 63) u127 127),Z1121,Z1121⟩,⟨(R (R Z1973 u98 98) u104 104),Z6006,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2764,Z6813,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z342 103),Z4194,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1343,Z5422,Z1343,Z1343⟩,⟨Z2199,(R Z6186 u88 88),Z2199,Z2199⟩,⟨(R u60 Z2958 60),Z6953,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4588 u63 63) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5586 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6428,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7182,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4820 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R (R Z5737 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z6630,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,Z7351,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3875,Z7698,(R u12 Z146 12)⟩,⟨Z1165,Z5159,Z1165,Z1165⟩,⟨(R u103 Z2029 103),Z6050,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2783,(R Z6839 u98 98),Z2783,Z2783⟩⟩,⟨⟨(R Z374 u16 16),Z4354,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1381,Z5462,Z1381,Z1381⟩,⟨Z2230,Z6226,Z2230,Z2230⟩,⟨(R Z2998 u124 124),Z6989,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4671 u63 63) u127 127),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5616 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),(R Z6470 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,(R Z7232 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z954,(R Z4850 u72 72),Z954,Z954⟩,⟨(R u40 Z1819 40),(R (R Z5782 u63 63) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2574 u98 98),Z6684,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3591,(R Z7491 u98 98),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7522 u98 98),(R u65 Z30 65)⟩,⟨(R u84 Z1025 84),(R Z4890 u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1852,(R (R Z5856 u63 63) u127 127),Z1852,Z1852⟩,⟨(R u113 Z2617 113),Z6737,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z259,(R Z4026 u72 72),Z7780,Z259⟩,⟨Z1211,Z5245,Z1211,Z1211⟩,⟨(R u109 Z2115 109),Z6108,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2847,(R Z6889 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z503,Z4494,Z503,Z503⟩,⟨Z1412,Z5517,Z1412,Z1412⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6284,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z3061 60),(R Z7056 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4757 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1564 29),Z5674,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u64 (R u40 Z2443 40) 64),Z6520,(R u64 (R u40 Z2443 40) 64),(R u64 (R u40 Z2443 40) 64)⟩,⟨Z3433,Z7281,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R Z7576 u88 88),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z5102,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z5979,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),(R Z6769 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4149,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1304,Z5296,Z1304,Z1304⟩,⟨Z2166,Z6150,Z2166,Z2166⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6922 u98 98),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z524,Z4548,Z524,Z524⟩,⟨(R u29 Z1468 29),Z5546,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z6390,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7112 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4801 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5713,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6574,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3489,Z7326,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R Z7654 u88 88),(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),(R (R Z5137 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2015 103),Z6014,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2771,(R (R Z6819 u88 88) u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u103 Z346 103),Z4247,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1349,Z5432,Z1349,Z1349⟩,⟨Z2211,(R Z6194 u98 98),Z2211,Z2211⟩,⟨Z2971,Z6965,Z2971,Z2971⟩⟩,⟨⟨(R u12 Z568 12),Z4606,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1493 93),Z5593,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6438,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7205 u98 98),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4827 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1787 u39 39),(R (R Z5749 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2527 49),Z6644,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3545,(R Z7357 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3879,Z7724,(R u84 Z177 84)⟩,⟨Z1186,Z5173,Z1186,Z1186⟩,⟨(R u40 Z2044 40),Z6058,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2787,(R Z6844 u98 98),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4366 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z5472 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2237,Z6244,Z2237,Z2237⟩,⟨Z3041,(R Z6996 u98 98),Z3041,Z3041⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4702,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1510 29),(R (R Z5624 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),(R Z6478 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3351,Z7241,Z3351,Z3351⟩⟩,⟨⟨(R Z960 u20 20),(R Z4855 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u40 Z1823 40),Z5797,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2578 49),Z6696,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3614,Z7498,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33222 ok33222)
