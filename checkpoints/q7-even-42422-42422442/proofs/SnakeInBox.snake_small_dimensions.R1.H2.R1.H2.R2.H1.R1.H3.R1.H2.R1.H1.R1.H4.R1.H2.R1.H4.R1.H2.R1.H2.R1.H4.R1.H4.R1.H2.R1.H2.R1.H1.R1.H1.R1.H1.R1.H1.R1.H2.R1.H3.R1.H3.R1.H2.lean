import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s27897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878287698908119056) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 7896026205547059920926) (lf 1466531) (lf 1466531)) (node (lf 46734412128261) (lf 1044925283906158628) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 140751984918616) (lf 16040927463) (lf 16040927463))) (node (node (lf 40133315338247) (lf 1008900885470511148) (lf 40133315338247) (lf 40133315338247)) (node (lf 90673421184014633310388236) (lf 7084369473998944649260) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551710789) (lf 101164197019656) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 9445615772429915291704) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911367) (lf 6420178585559972954128) (lf 96217938911367) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 117659824472116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104419557713788950) (lf 738667307924226060) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3375389)) (node (node (lf 10671546503) (lf 7084324429206577840156) (lf 10671546503) (lf 10671546503)) (node (lf 1564827) (lf 85221546786828) (lf 1564827) (lf 1564827)) (node (lf 193520556802136) (lf 10066722838) (lf 193520556802136) (lf 193520556802136)) (lf 3375433))) (node (node (node (lf 1335435) (lf 774708756574732316) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 123155906297886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575462789314) (lf 108862053597232) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257865) (lf 1044925280483147812) (lf 15638257865) (lf 15638257865))) (node (node (lf 5033271307) (lf 900827139937992756) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 1008900880974053420) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 7305658325498614562824) (lf 15101206729) (lf 15101206729)) (node (lf 135805122822326) (lf 1044953874765250648) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 114908697059469) (lf 7379472327789397770256) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857885867424645268) (lf 7822320312737077985344) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603593) (lf 7305793435686459179020) (lf 48934106603593) (lf 48934106603593)) (lf 3326245)) (node (node (lf 14563860617) (lf 7896017197248293535772) (lf 14563860617) (lf 14563860617)) (node (lf 12685058205) (lf 747682759824424974) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 135250937036836) (lf 843877) (lf 843877)) (lf 3408215))) (node (node (node (lf 11074084997) (lf 878296495940796446) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128487) (lf 1008905279020367912) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101460469257547055112) (lf 1107993270875504708) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676909) (lf 8560181054193896308774) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321394720907) (lf 12885426211) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 100067235512366) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369429) (lf 8560172030501967134728) (lf 48933972369429) (lf 48933972369429)) (lf 17248821441)) (node (node (lf 1220629) (lf 7822239221555506102288) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 123158724870216) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 108861181181966) (lf 680011) (lf 680011)) (lf 3211569)) (node (node (lf 1286299) (lf 109961632350236) (lf 1286299) (lf 1286299)) (node (lf 12953575599) (lf 10403102742) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 15972810800) (lf 1990819) (lf 1990819)) (lf 3473761))) (node (node (node (lf 2617434119) (lf 107215269134376) (lf 2617434119) (lf 2617434119)) (node (lf 11745468587) (lf 14227767336) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 1062977065811017832) (lf 128106595131529) (lf 128106595131529)) (node (lf 17248919785) (lf 1153029265336860720) (lf 17248919785) (lf 17248919785))) (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (node (lf 11215908654132681342992) (lf 7084369478396991160372) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134704470204565) (lf 7969633027961332547596) (lf 134704470204565) (lf 134704470204565)) (lf 3293449)) (node (node (lf 14295474325) (lf 6715326497336932417564) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 85221278351368) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 1044913185855242254) (lf 6510321693) (lf 6510321693)) (lf 3375425)) (node (node (lf 1288046537603203086) (lf 6715389548831227346974) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1153027620231151800) (lf 13288824902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 140750642741316) (lf 16443613413) (lf 16443613413)) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 783715955024183312) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 864777994974527518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 1107975678689460260) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 135255768875116) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605864921497911300) (lf 13087637548) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 100067101294636) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052438445024641036) (lf 118756383326216) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443547829) (lf 936857587298123844) (lf 16443547829) (lf 16443547829))) (node (node (lf 783713206245908618) (lf 711647911062257680) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101716973740197) (lf 7896071254737473241142) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 8707601870102859120652) (lf 135804250415303) (lf 135804250415303)) (lf 3490077)) (node (node (lf 14429642887) (lf 7895981168451274506268) (lf 14429642887) (lf 14429642887)) (node (lf 855787295240175770) (lf 114359612309516) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123710025179345) (lf 135249997512726) (lf 123710025179345) (lf 123710025179345)) (lf 3490125))) (node (node (node (lf 872488965) (lf 878307490923020316) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 94563100622888) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 129752774836272) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960523) (lf 8560181053094384680996) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624254603) (lf 878307492667850806) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 117659287601196) (lf 25841409253391) (lf 25841409253391)) (node (lf 123159329702032) (lf 828737101985349640) (lf 123159329702032) (lf 123159329702032)) (lf 140753864720572)) (node (node (lf 936828446616682632) (lf 94567664025616) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772698647) (lf 963875879145537600) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549291054346960968) (lf 7969885229540465754124) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3326247)) (node (node (lf 14564139157) (lf 7379517370382741323804) (lf 14564139157) (lf 14564139157)) (node (lf 1548445) (lf 891797947900542990) (lf 1548445) (lf 1548445)) (node (lf 1925349) (lf 13960003622) (lf 1925349) (lf 1925349)) (lf 3211609))) (node (node (node (lf 13221601413) (lf 900806791725080606) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061861) (lf 1008906378532012072) (lf 31339370061861) (lf 31339370061861)) (node (lf 110514274869385) (lf 1044943975603830854) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960495) (lf 9445777892120896274470) (lf 7449960495) (lf 7449960495))) (node (node (lf 95117487743109) (lf 109956263641155) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 7896071250339426730030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 9076689871766028861448) (lf 64327403610133) (lf 64327403610133)) (lf 3195139)) (node (node (lf 29139004465157) (lf 7822284257551779889168) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 14362001484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 130851414065166) (lf 1810635) (lf 1810635)) (lf 3375413)) (node (node (lf 1286173) (lf 10469605404) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 882790749182656534) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 107764488110136) (lf 7852597349) (lf 7852597349)) (lf 3162467))) (node (node (node (lf 10134560903) (lf 1335336) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 7084333445201925619756) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 76974940848136) (lf 128107668906121) (lf 128107668906121)) (node (lf 140753462198504) (lf 1153030364848504880) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 2080497675) (lf 15033983072) (lf 2080497675) (lf 2080497675)) (node (lf 12282405043) (lf 7822284277342989189172) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 91268860657676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244301)) (node (node (lf 99516339626117) (lf 7895918118056491204636) (lf 99516339626117) (lf 99516339626117)) (node (lf 499763) (lf 114359612276744) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 1153035863346642958) (lf 15101305045) (lf 15101305045)) (lf 3522881)) (node (node (lf 855771350710796430) (lf 8264916051025648255006) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441906360) (lf 15570526312) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547813) (lf 129755660517446) (lf 16443547813) (lf 16443547813)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 963877532305375248) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 105563719991326) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 891803996086911014) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 747687701318516772) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907719) (lf 95662612267043) (lf 9731907719) (lf 9731907719)) (node (lf 130304812884133) (lf 7896071249239915102252) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449698375) (lf 738665108900970504) (lf 7449698375) (lf 7449698375)) (node (lf 7986896983) (lf 1107999870696734788) (lf 7986896983) (lf 7986896983))) (node (node (lf 9346855575561) (lf 864770297587630096) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 1008906378532192310) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 7969741114352389636108) (lf 135804116066455) (lf 135804116066455)) (lf 3440927)) (node (node (lf 100615985488007) (lf 783712102170083356) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 1062934733606715404) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474265) (lf 1153003976569258006) (lf 141302345474265) (lf 141302345474265)) (lf 3539279))) (node (node (node (lf 1409392645) (lf 954848888547205148) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 11543085096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 114361558589496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458493610) (lf 828753594659766310) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 24740957888523) (lf 12214362166) (lf 24740957888523) (lf 24740957888523)) (node (lf 96218744414351) (lf 7822230230848925761582) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 1044909887320358920) (lf 14430150867) (lf 14430150867)) (lf 210015311806574)) (node (node (lf 1543675923) (lf 7822203192758487072784) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 8265096213702441074752) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101272279) (lf 8707836057283482812428) (lf 15101272279) (lf 15101272279)) (lf 3457325)) (node (node (lf 118759605059732) (lf 8264961085922410414108) (lf 118759605059732) (lf 118759605059732)) (node (lf 4362592287) (lf 1062934733740933134) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 135251071254566) (lf 1925351) (lf 1925351)) (lf 3391835))) (node (node (node (lf 1105927) (lf 10940039198) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 12885426216) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906183) (lf 1107994370387132486) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911023) (lf 1044936275599491120) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 116561319460940) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622121) (lf 109962840309806) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632852) (lf 8560262102494514708488) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3350935)) (node (node (lf 10182981059645083369476) (lf 954842291477512208) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 123159664394326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 738668407435853838) (lf 1826971) (lf 1826971)) (lf 3408183)) (node (node (lf 10478164998020038606860) (lf 123155772080156) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11806208975238779568176) (lf 1071941933532561430) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 135252279214136) (lf 7315693605) (lf 7315693605)) (lf 3260777))) (node (node (node (lf 11208351879) (lf 783720897659125804) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131661) (lf 8264925065921484406828) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769480) (lf 6051171642093026263048) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140753327947984) (lf 1071975465952673840) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 3154370575) (lf 6420169578360718196752) (lf 3154370575) (lf 3154370575)) (node (lf 16308953267) (lf 7896107282434980642868) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 108861046964236) (lf 48934106488855) (lf 48934106488855)) (lf 3457297)) (node (node (lf 1237015) (lf 783712100156768284) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 1098963530357309448) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 107762072190996) (lf 14832803997) (lf 14832803997)) (lf 3227973)) (node (node (lf 8191210140077751713934) (lf 7379481342685233922078) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 16510050422) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 15570960488) (lf 7986815079) (lf 7986815079)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 1008893184392658974) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5839069255) (lf 1062940781927301158) (lf 5839069255) (lf 5839069255)) (node (lf 13282128667113555558440) (lf 8560036937906308562980) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13490069641) (lf 11678277678) (lf 13490069641) (lf 13490069641)) (node (lf 1062944631225090188) (lf 7896107278036934131756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 183625824419910) (lf 8560027915313891016712) (lf 183625824419910) (lf 183625824419910)) (node (lf 135805995245751) (lf 1107999870830952518) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1224988445433233416) (lf 6420241635954756255760) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 6936804533563976614036) (lf 116560447045686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 114358604922892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178789)) (node (node (lf 10134659209) (lf 95667980976156) (lf 10134659209) (lf 10134659209)) (node (lf 12953559213) (lf 698139315632504846) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 13959987236) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424597))) (node (node (node (lf 4630683653) (lf 10469531676) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 954858784151683112) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 972885282054144068) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941739) (lf 1107976775717486630) (lf 1941739) (lf 1941739))) (node (node (lf 24740957888517) (lf 107215269232704) (lf 24740957888517) (lf 24740957888517)) (node (lf 131404458746023) (lf 819750794793762862) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 8560117987306438590472) (lf 14430134419) (lf 14430134419)) (lf 2105473)) (node (node (lf 12013707411) (lf 7084360451406527102992) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 13422395464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 91268994875406) (lf 15101272265) (lf 15101272265)) (lf 3457327)) (node (node (lf 1269787) (lf 7822284264148849655836) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 738675560972320788) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1703984) (lf 1990891) (lf 1990891)) (lf 3539291))) (node (node (node (lf 4764803079) (lf 107213926793256) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128457) (lf 13422362664) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 130855843618926) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960209) (lf 1153022668266995760) (lf 16040960209) (lf 16040960209))) (node (node (lf 774704907479523460) (lf 1008922871206674499) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055115281) (lf 7896161322331974303790) (lf 26941055115281) (lf 26941055115281)) (node (lf 134704738771141) (lf 78074720927756) (lf 134704738771141) (lf 134704738771141)) (lf 3547567)) (node (node (lf 99516339626131) (lf 117657408552976) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558569) (lf 698140414741495816) (lf 35737953558569) (lf 35737953558569)) (node (lf 999920077649821850) (lf 9445480641351349747726) (lf 999920077649821850) (lf 999920077649821850)) (lf 3473723)) (node (node (lf 990895282651873428) (lf 1008893184392364062) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806492703664705568816) (lf 1269808) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15906709733) (lf 127556503011396) (lf 15906709733) (lf 15906709733)) (lf 3195245))) (node (node (node (lf 13356032135) (lf 900827139401121836) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 7822230229749414133804) (lf 59926672416781) (lf 59926672416781)) (node (lf 5167996939) (lf 8559964864919107715080) (lf 5167996939) (lf 5167996939)) (node (lf 16577896691) (lf 1153052355081388080) (lf 16577896691) (lf 16577896691))) (node (node (lf 87420906365063) (lf 8264843985735028801552) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579221) (lf 1008905279020564532) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426781003799) (lf 130851279847436) (lf 65426781003799) (lf 65426781003799)) (lf 3162391)) (node (node (lf 10256777044238822162438) (lf 1008892084880736284) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548459) (lf 698140415009931276) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 828743699055116308) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 417827) (lf 95668115193886) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 828752501791981604) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 17181573248) (lf 7449927751) (lf 7449927751)) (lf 3441023))))) (node (node (node (node (node (lf 90119) (lf 107212047712272) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 8264961087021922041886) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1062939682415673380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 130857453863016) (lf 16577798375) (lf 16577798375))) (node (node (lf 40134926016521) (lf 11543085091) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238059478307651596) (lf 7822239236948668891180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 107761266884616) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662549) (lf 8560181064089500958776) (lf 16443662549) (lf 16443662549))) (node (node (lf 6420178585566483398790) (lf 6641539514444890226704) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 123157382692916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419007622332438) (lf 7305649320498383061004) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3391773)) (node (node (lf 12282224791) (lf 7379472334386467536924) (lf 12282224791) (lf 12282224791)) (node (lf 1466539) (lf 828747552983023628) (lf 1466539) (lf 1466539)) (node (lf 1585337444088905816) (lf 108861718052886) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3391821))) (node (node (node (lf 1597579) (lf 878296495806578716) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 783720896249823272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963880284776317062) (lf 13959913520) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241481) (lf 1153011673150652452) (lf 15638241481) (lf 15638241481))) (node (node (lf 80396297311661228071944203) (lf 12080930868) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 26941189316623) (lf 11543347244) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085524113) (lf 7969741112153366380552) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443613405) (lf 1108013065641574504) (lf 16443613405) (lf 16443613405))) (node (node (lf 114908697059465) (lf 774698305845559312) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 8265042170506912530496) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 7969876222341210996748) (lf 53332287348809) (lf 53332287348809)) (lf 3162407)) (node (node (lf 14564139159) (lf 8264952078723155656732) (lf 14564139159) (lf 14564139159)) (node (lf 1548469) (lf 85221681004558) (lf 1548469) (lf 1548469)) (node (lf 942115) (lf 140748495257636) (lf 942115) (lf 942115)) (lf 3424599))) (node (node (node (lf 13221568645) (lf 810734798842003486) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 12080021544) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614661) (lf 1153029267149291588) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941677) (lf 1044949473900167206) (lf 1941677) (lf 1941677))) (node (node (lf 95117487743115) (lf 12886237248) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071952929991475342) (lf 7379562416274619760686) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 46734814781461) (lf 936857583271591944) (lf 46734814781461) (lf 46734814781461)) (lf 17248821441)) (node (node (lf 29139004465171) (lf 100065222246416) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 963886874261880908) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558296054108602394) (lf 13959806990) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3244337)) (node (node (lf 1302683) (lf 954848888547278876) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 738675561106538518) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 16375513136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490145))) (node (node (node (lf 4764917767) (lf 109964249595944) (lf 4764917767) (lf 4764917767)) (node (lf 11611234443) (lf 14362001448) (lf 11611234443) (lf 11611234443)) (node (lf 128107668971721) (lf 1071984265065775208) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709713) (lf 972886377069330480) (lf 15906709713) (lf 15906709713))) (node (node (lf 2080514063) (lf 14362894422) (lf 2080514063) (lf 2080514063)) (node (lf 11215908654132681310224) (lf 819754093328646196) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8117540287063797563540) (lf 8707502790911056789516) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3326217)) (node (node (lf 12147925125) (lf 7084261378811794538524) (lf 12147925125) (lf 12147925125)) (node (lf 12953526453) (lf 828747552714588168) (lf 12953526453) (lf 12953526453)) (node (lf 6241820749) (lf 1062927584633159694) (lf 6241820749) (lf 6241820749)) (lf 3408193)) (node (node (lf 1288063580369010710) (lf 7084324430306089467934) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1153027620231151800) (lf 1704091) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 13960265798) (lf 15906676933) (lf 15906676933)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780748316999696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 7822284265248361283614) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111478853765) (lf 91269867372582) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 135255903092846) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740205152082650513412) (lf 819750800632234030) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739125925) (lf 7379562415175108132908) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124496039062568972) (lf 127552476479496) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443416757) (lf 7969885260326791331908) (lf 16443416757) (lf 16443416757))) (node (node (lf 783713206245908614) (lf 86871082516496) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322573477) (lf 105565330604086) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 747674507178983436) (lf 119311441649815) (lf 119311441649815)) (lf 3522845)) (node (node (lf 14429905047) (lf 94568469331996) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 972862741059141644) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490649) (lf 747680004737122326) (lf 141302345490649) (lf 141302345490649)) (lf 3359055))) (node (node (node (lf 1409359877) (lf 89620667269148) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 954857684640038952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 130852286480432) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 8707755005684329529380) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 900819985864613942) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 123156845821996) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 882780298319101960) (lf 5839167571) (lf 5839167571)) (lf 140753327849660)) (node (node (lf 114358941237388) (lf 7084333429808762830864) (lf 114358941237388) (lf 114358941237388)) (node (lf 65424767508519) (lf 1008911876090331200) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509781) (lf 8707754992490189996044) (lf 123709622509781) (lf 123709622509781)) (lf 3375405)) (node (node (lf 14564139145) (lf 819740899189112860) (lf 14564139145) (lf 14564139145)) (node (lf 1564735) (lf 114359612325902) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 118758396592166) (lf 1990885) (lf 1990885)) (lf 3277145))) (node (node (node (lf 11074183301) (lf 900827138461597726) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 12214255656) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013063) (lf 1062958374113345606) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927727) (lf 9445804913718660546598) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293082253) (lf 13422362691) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365801) (lf 8265006131814288850990) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 972891877848842248) (lf 64327135043605) (lf 64327135043605)) (lf 3219847)) (node (node (lf 46731190509573) (lf 8265006115321614434320) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 15033172044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 135249460641806) (lf 1810587) (lf 1810587)) (lf 3391797)) (node (node (lf 10478020865789331144716) (lf 7896161312436369653788) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864796144030826654) (lf 891797948437413910) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258181) (lf 108863999754296) (lf 7047258181) (lf 7047258181)) (lf 3309923))) (node (node (node (lf 11208302727) (lf 1597480) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 783720898263105580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7969930299079227113608) (lf 630578717843881992) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130857723298000) (lf 127557308317744) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 3154239499) (lf 5829873768000938803216) (lf 3154239499) (lf 3154239499)) (node (lf 12148170899) (lf 7896071253637961613364) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 9395634188) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293453)) (node (node (lf 117108525670533) (lf 8264852999531353325596) (lf 117108525670533) (lf 117108525670533)) (node (lf 499755) (lf 972862740790706184) (lf 499755) (lf 499755)) (node (lf 1843421) (lf 8781623034677966864398) (lf 1843421) (lf 1843421)) (lf 3547567)) (node (node (lf 999886538786652302) (lf 94568603549726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 565315) (lf 15838961772) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 135253218738246) (lf 15369543845) (lf 15369543845)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 9663963152) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 900806791993557022) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 114360350629926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 6789149506826970382372) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490004103) (lf 95662612439086) (lf 13490004103) (lf 13490004103)) (node (lf 130303739076749) (lf 8265006130714777223212) (lf 130303739076749) (lf 130303739076749)) (node (lf 5033746447) (lf 6789140484234552836104) (lf 5033746447) (lf 5033746447)) (node (lf 7986798679) (lf 8560262135479863541828) (lf 7986798679) (lf 7986798679))) (node (node (lf 26939175854093) (lf 900799095143464976) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025317) (lf 12214435894) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 8707610877302113878028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473695)) (node (node (lf 118208171532423) (lf 7822203199355556839452) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 1071941932861472780) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 91270471270436) (lf 141302345474257) (lf 141302345474257)) (lf 3277139))) (node (node (node (lf 2483134469) (lf 954870333855924252) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 819750793317302312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 1071957876786708536) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 114360349753382) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 13087719478) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 8264952088618760306734) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309199059) (lf 1152996279987863560) (lf 16309199059) (lf 16309199059)) (lf 210015311806526)) (node (node (lf 5570224147) (lf 8264925050528321617936) (lf 5570224147) (lf 5570224147)) (node (lf 34638307581975) (lf 116561118134336) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 81373390077966) (lf 14564384969) (lf 14564384969)) (lf 3506477)) (node (node (lf 972878684649324680) (lf 100066027552796) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 532543) (lf 1071941932995690510) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 12348489776) (lf 1990887) (lf 1990887)) (lf 3440987))) (node (node (node (lf 1006706695) (lf 10603749406) (lf 1006706695) (lf 1006706695)) (node (lf 57727112224777) (lf 109956263641128) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 118761215713368) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407344877742) (lf 1062950674377408560) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 774698310208405636) (lf 123151745384515) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189333009) (lf 954858784151928878) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762974708232082422267924) (lf 9076770936559321677832) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3449251)) (node (node (lf 10537312403) (lf 1008885487811264528) (lf 10537312403) (lf 10537312403)) (node (lf 1515577) (lf 698134917183275016) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 747675606690611214) (lf 1728715) (lf 1728715)) (lf 3424567)) (node (node (lf 85837127663780156267462668) (lf 774706000279437342) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241712) (lf 1107970730551590934) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564549) (lf 108864805060676) (lf 7852564549) (lf 7852564549)) (lf 3309929))) (node (node (node (lf 13355835527) (lf 878297596391964716) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350181) (lf 95669054717996) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443753096) (lf 6124958618387998687240) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990771) (lf 1153040260453302320) (lf 1990771) (lf 1990771))) (node (node (lf 81604190059559036492267526) (lf 6641530507245635469328) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8929043885775664726162) (lf 109963242962996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 13959790604) (lf 65426915254295) (lf 65426915254295)) (lf 3490065)) (node (node (lf 47830836371475) (lf 819740897712603164) (lf 47830836371475) (lf 47830836371475)) (node (lf 11584834534455200006170) (lf 1107970729612066824) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810589) (lf 108861583835156) (lf 1810589) (lf 1810589)) (lf 3293509)) (node (node (lf 303139) (lf 783713201681711134) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 17181139072) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 15839395948) (lf 7047274567) (lf 7047274567)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 734173611149213724) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 10603823134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1071947981182058534) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 9445480653445977653284) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900799099506311300) (lf 13087653934) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062952877763674252) (lf 109962706092076) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 183623408467982) (lf 9445471630853560107016) (lf 183623408467982) (lf 183623408467982)) (node (lf 135805928259798) (lf 8560262136579375169606) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1225005488064806924) (lf 6641602564839673528336) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 9002857885867424759956) (lf 117659958689846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 1044912086343614476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195173)) (node (node (lf 12416376981) (lf 6715425576528734748700) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 698140415144149006) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 118758262374436) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473749))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 963865983540641832) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 1044942876092203076) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 1153012772662280230) (lf 15906726061) (lf 15906726061))) (node (node (lf 42334217805837) (lf 954870336271843392) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 7822239238048180518958) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 7305793433487435923464) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8657838145)) (node (node (lf 12013723795) (lf 810727102864588816) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 7896161336625625464904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905638600) (lf 9529851918) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3506479)) (node (node (lf 237595) (lf 7896071240443822080028) (lf 237595) (lf 237595)) (node (lf 516143) (lf 85222083657748) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 14496235568) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 1543626759) (lf 95668450738216) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999369) (lf 123151745384488) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 140751448268928) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248936169) (lf 891820483057057840) (lf 17248936169) (lf 17248936169))) (node (node (lf 1171471) (lf 14227767363) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 116559910174766) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307415701) (lf 639588116121894924) (lf 119311307415701) (lf 119311307415701)) (lf 3178761)) (node (node (lf 117108525670547) (lf 123154966773776) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542185) (lf 10402988040) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 882783596853985294) (lf 1810525) (lf 1810525)) (lf 3506491)) (node (node (lf 990895282651873420) (lf 10603528222) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806492703664571351088) (lf 12349300792) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16443580645) (lf 130855037943876) (lf 16443580645) (lf 16443580645)) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 94563100622883) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 7896017206044386557996) (lf 59926403915789) (lf 59926403915789)) (node (lf 614411) (lf 90169080578056) (lf 614411) (lf 614411)) (node (lf 16443662547) (lf 7305793459875714990136) (lf 16443662547) (lf 16443662547))) (node (node (lf 96216999387271) (lf 85771570872336) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638464533) (lf 12080218164) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 135249326424076) (lf 65426780905495) (lf 65426780905495)) (lf 3211543)) (node (node (lf 10671546515) (lf 10469310492) (lf 10671546515) (lf 10671546515)) (node (lf 1548443) (lf 10403020812) (lf 1548443) (lf 1548443)) (node (lf 123160269340830) (lf 1153002877057630228) (lf 123160269340830) (lf 123160269340830)) (lf 3260743)) (node (node (lf 1351843) (lf 810734799445983262) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 882795697320525860) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 127557845188696) (lf 7449927719) (lf 7449927719)) (lf 3473791))))) (node (node (node (node (node (lf 155655) (lf 774708755769425936) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 100066161770526) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 1071946881670430756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 135255500439656) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740061023700435124228) (lf 11544059948) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90673421238057828838834188) (lf 7896026213243641315372) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 108860778528776) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662517) (lf 1044949475108126776) (lf 16443662517) (lf 16443662517))) (node (node (lf 711647915559436422) (lf 6715326490739862650896) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337364) (lf 864791189114060854) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 936838891842076684) (lf 119311441748167) (lf 119311441748167)) (lf 3440925)) (node (node (lf 14429708439) (lf 774704902915325980) (lf 14429708439) (lf 14429708439)) (node (lf 1466523) (lf 882790748511567884) (lf 1466523) (lf 1466523)) (node (lf 193522637217884) (lf 118757322850326) (lf 193522637217884) (lf 193522637217884)) (lf 3440973))) (node (node (node (lf 7158066364012550996100) (lf 783715955829489692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 864785690750451752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035937878814244998) (lf 118757658394672) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108541542600) (lf 7231952429390097743908) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9597722763) (lf 12080144436) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 7896161321232462676012) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399313) (lf 8560036922513145774088) (lf 14027399313) (lf 14027399313)) (node (lf 140753864851676) (lf 9076843038133824847960) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 114908697043081) (lf 7822194185559232315408) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 109964048269376) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287332425) (lf 8560172032700990390284) (lf 53332287332425) (lf 53332287332425)) (lf 3211559)) (node (node (lf 12416360585) (lf 98966515908636) (lf 12416360585) (lf 12416360585)) (node (lf 12684992669) (lf 828747553117241358) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 11140464678) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490135))) (node (node (node (lf 10000375941) (lf 819741998096760862) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 100060658843688) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502125765) (lf 114362498113606) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676909) (lf 8560262118987189125158) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049483) (lf 12885450816) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 864786791067549742) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 7969885227341442498568) (lf 64327403610181) (lf 64327403610181)) (lf 3162371)) (node (node (lf 46731190509587) (lf 7379562399781945344016) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669463) (lf 1008922871206674508) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 118756785979406) (lf 1827037) (lf 1827037)) (lf 3309873)) (node (node (lf 1269907) (lf 963856087936237596) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 747682760361295894) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 16509747248) (lf 1876069) (lf 1876069)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 10939367464) (lf 4765048839) (lf 4765048839)) (node (lf 15772000427) (lf 15033172008) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013001) (lf 1108013062084804712) (lf 119311039013001) (lf 119311039013001)) (node (lf 17248919761) (lf 1044943972181000240) (lf 17248919761) (lf 17248919761))) (node (node (lf 3154255887) (lf 15033720928) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 7822239241346715402292) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 7231799293808627335180) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3457291)) (node (node (lf 14295408773) (lf 711654508132024348) (lf 14295408773) (lf 14295408773)) (node (lf 105565532897460) (lf 882790748243132424) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820701) (lf 1107963581577953294) (lf 6241820701) (lf 6241820701)) (lf 3473729)) (node (node (lf 1288063580369010702) (lf 774706002426953758) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 140750441922748) (lf 14496235547) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676901) (lf 118760544075846) (lf 15906676901) (lf 15906676901)) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 878307490117713936) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 7896071241543333707806) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276696404162) (lf 828753601303609382) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911015) (lf 140753461313646) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205152083120300038) (lf 864786796906020910) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130303739125901) (lf 864785691555921964) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153036) (lf 135249057988616) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1103514964915290292) (lf 8560181070686570725444) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 783713206178758790) (lf 774698303698042896) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 109963377180726) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 7231871351402665394188) (lf 118211661586583) (lf 118211661586583)) (lf 3359007)) (node (node (lf 100615985488019) (lf 6715398554930970476572) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 1044920335097200652) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490641) (lf 828744798566744086) (lf 141302345490641) (lf 141302345490641)) (lf 3408207))) (node (node (node (lf 2483101701) (lf 85767007789084) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652258) (lf 963864884028997672) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166964805) (lf 882806692436803640) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 8560262117887677497380) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 900827140072210486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 7379508373079091216430) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704933395) (lf 891787497708060680) (lf 5704933395) (lf 5704933395)) (lf 134156258083004)) (node (node (lf 114358941237384) (lf 7379481334988652527632) (lf 114358941237384) (lf 114358941237384)) (node (lf 65424767508503) (lf 12885524544) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441764553) (lf 9076689873965052117004) (lf 119311441764553) (lf 119311441764553)) (lf 3391789)) (node (node (lf 101165137297544) (lf 7822239228152575868956) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592311) (lf 972862741193359374) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 127554489745446) (lf 1876163) (lf 1876163)) (lf 3342681))) (node (node (node (lf 13221666949) (lf 86866519416862) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 963875879145439272) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 1071965573368102982) (lf 128107132035271) (lf 128107132035271)) (node (lf 909359) (lf 882806686598234160) (lf 909359) (lf 909359))) (node (node (lf 95118293049477) (lf 13423370312) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 105564793733166) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 1044949471886901256) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3260675)) (node (node (lf 46732801187861) (lf 105562780467216) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 117661971955796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 140747018862606) (lf 1827027) (lf 1827027)) (lf 3424565)) (node (node (lf 10478164980977407000588) (lf 116558702215196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 114359612391446) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 13960151096) (lf 7047258149) (lf 7047258149)) (lf 3178857))) (node (node (node (lf 13355786375) (lf 783720896249823267) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 7822203208151649861676) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 7305541231908302716936) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140753462198480) (lf 140751448047664) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 25840603750407) (lf 702640709391581200) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308936883) (lf 8265006135112823734324) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 101164465455116) (lf 1761367) (lf 1761367)) (lf 3162383)) (node (node (lf 117110136348821) (lf 86871887822876) (lf 117110136348821) (lf 117110136348821)) (node (lf 516139) (lf 1044920334828765192) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 9445804900524521013262) (lf 15101304989) (lf 15101304989)) (lf 3178821)) (node (node (lf 999903581552459926) (lf 6715398556030482104350) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 581699) (lf 15973179502) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 140750776959046) (lf 1892455) (lf 1892455)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 10939924496) (lf 1597573) (lf 1597573)) (node (lf 1026919682631049378) (lf 109961766567966) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276495052932) (lf 972868789379727398) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621353597059760200) (lf 7305658340891777351716) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731907717) (lf 1008901984982138926) (lf 9731907717) (lf 9731907717)) (node (lf 846771849111306380) (lf 105564659515436) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449698319) (lf 7305649318299359805448) (lf 7449698319) (lf 7449698319)) (node (lf 7986667575) (lf 972891882009591878) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175854089) (lf 1008885487810969616) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025301) (lf 7896161326730020814902) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 828739301008605196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490079)) (node (node (lf 118209782210711) (lf 7895990175650529263644) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 1098963530625744908) (lf 4094009373) (lf 4094009373)) (node (lf 141302345441489) (lf 11006246948) (lf 141302345441489) (lf 141302345441489)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 1008895937198424092) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 864786790262095912) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964745) (lf 891820488761327684) (lf 48933166964745) (lf 48933166964745)) (node (lf 1639370194860933164) (lf 972868784883105830) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 42333143965709) (lf 900827140743299136) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971407) (lf 98967723868206) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 7231952413996934955016) (lf 14295916691) (lf 14295916691)) (lf 210015311740990)) (node (node (lf 82814444134824463330082835) (lf 95667175669776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 117660629778496) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272277) (lf 666610813397794830) (lf 15101272277) (lf 15101272277)) (lf 3522861)) (node (node (lf 118759605059720) (lf 7379562406379015110684) (lf 118759605059720) (lf 118759605059720)) (node (lf 4228309023) (lf 1107970730014720014) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 13153894448) (lf 1892547) (lf 1892547)) (lf 3473755))) (node (node (node (lf 1543577607) (lf 13087522846) (lf 1543577607) (lf 1543577607)) (node (lf 31339370061833) (lf 963880277192015912) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595147913) (lf 127557308735592) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960233) (lf 1098979471933243440) (lf 16040960233) (lf 16040960233))) (node (node (lf 774704907479523466) (lf 622659) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416622097) (lf 1008901980485681198) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400518164) (lf 9076842994153359736840) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3482023)) (node (node (lf 12147925139) (lf 9664299024) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558581) (lf 698136016694919176) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 7969741115451901263886) (lf 1728667) (lf 1728667)) (lf 3359035)) (node (node (lf 846763051944411276) (lf 783713199668396062) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705601592) (lf 11007123492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 13960249412) (lf 7852564517) (lf 7852564517)) (lf 3342697))) (node (node (node (lf 11208417415) (lf 864785697394393132) (lf 11208417415) (lf 11208417415)) (node (lf 26941055082509) (lf 6715425585324827770924) (lf 26941055082509) (lf 26941055082509)) (node (lf 630859) (lf 639585917098639368) (lf 630859) (lf 630859)) (node (lf 7986896979) (lf 1153049056546455600) (lf 7986896979) (lf 7986896979))) (node (node (lf 87420906365067) (lf 7084252365015470014480) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 954862082686812212) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 127552744914956) (lf 65426781003847) (lf 65426781003847)) (lf 3522835)) (node (node (lf 47832446984211) (lf 900805692213231644) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564861) (lf 698136016963354636) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 134150351650836) (lf 15101321431) (lf 15101321431)) (lf 3342661)) (node (node (lf 319523) (lf 7895990176750040891422) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 747687708499165220) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 15973613678) (lf 7047274535) (lf 7047274535)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 89620666974236) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 116558836432926) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 101165472088112) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059530792) (lf 828752495148138532) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1138699) (lf 878307492533633076) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 954857684640301100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 183625824419854) (lf 747672308155727880) (lf 183625824419854) (lf 183625824419854)) (node (lf 135805928259766) (lf 9076770970644182138950) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1225005488064806920) (lf 6715389541134645952528) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 9002839869819446395028) (lf 123157516910646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 7231952416195958210572) (lf 1777753) (lf 1777753)) (lf 3227941)) (node (node (lf 14563860629) (lf 7379508363183486566428) (lf 14563860629) (lf 14563860629)) (node (lf 1581245) (lf 10403037198) (lf 1581245) (lf 1581245)) (node (lf 1153045214564909264) (lf 127554355527716) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3539285))) (node (node (node (lf 9463472261) (lf 107212987236382) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061863) (lf 1008901980485435432) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259970569) (lf 1062957274601717828) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726061) (lf 8560118003799113007142) (lf 15906726061) (lf 15906726061))) (node (node (lf 80999653353768227677749252) (lf 963877535526600768) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131404458745999) (lf 7896026214343152943150) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 936856483759947784) (lf 1744981) (lf 1744981)) (lf 2105569)) (node (node (lf 14161207443) (lf 8264952072126085890064) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 116561655005256) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 101164599672846) (lf 761939) (lf 761939)) (lf 3522863)) (node (node (lf 253979) (lf 8265006121918684200988) (lf 253979) (lf 253979)) (node (lf 516127) (lf 882790749048438804) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 15570108464) (lf 1925283) (lf 1925283)) (lf 3375457))) (node (node (node (lf 2617368583) (lf 107214061027368) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 622632) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 1044953871208480856) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927441) (lf 114362363183152) (lf 16040927441) (lf 16040927441))) (node (node (lf 17043571204107) (lf 14228676692) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416572945) (lf 117659421818926) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704738771093) (lf 7231763265011608305676) (lf 134704738771093) (lf 134704738771093)) (lf 3211529)) (node (node (lf 10537312389) (lf 6346391615862070296604) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719541) (lf 738675560167014408) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 891790796242944014) (lf 6510321749) (lf 6510321749)) (lf 3522875)) (node (node (lf 8117414155484147122316) (lf 6420241643651337650206) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197744825) (lf 13153894427) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 134153572876356) (lf 15638241477) (lf 15638241477)) (lf 3309933))) (node (node (node (lf 1122313) (lf 94568939356204) (lf 1122313) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 8264952087519248678956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772246155) (lf 91268592222216) (lf 15772246155) (lf 15772246155)) (node (lf 16443662515) (lf 8560172056890246201400) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938927759) (lf 711647908646338576) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 7896161325630509187124) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104419557713788998) (lf 140746884644876) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3277079)) (node (node (lf 12282159251) (lf 6420241642551826022428) (lf 12282159251) (lf 12282159251)) (node (lf 1564851) (lf 738675560435449868) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 936849887495389204) (lf 1843297) (lf 1843297)) (lf 3293511)) (node (node (lf 1368227) (lf 8264952079822667284510) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 891802896575283236) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 130856380121176) (lf 7986798663) (lf 7986798663)) (lf 3506559))))) (node (node (node (node (node (lf 286727) (lf 878296495001272336) (lf 286727) (lf 286727)) (node (lf 88255274414894044227608610) (lf 7379562407478526738462) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115941660810297348) (lf 1098968479434702884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 140753058660456) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740205138888510980100) (lf 11543273516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238059478307602444) (lf 8264961094718503436332) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285601153092) (lf 13959757832) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443547861) (lf 1098992670636671032) (lf 16443547861) (lf 16443547861))) (node (node (lf 783705509597364358) (lf 7084261372214724771856) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593222676) (lf 7822284278442500816950) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881991) (lf 8560027917512914272268) (lf 122610110881991) (lf 122610110881991)) (lf 3473693)) (node (node (lf 12282159239) (lf 7822194192156302082076) (lf 12282159239) (lf 12282159239)) (node (lf 1400987) (lf 891797947766325260) (lf 1400987) (lf 1400987)) (node (lf 193522637217880) (lf 127553416003606) (lf 193522637217880) (lf 193522637217880)) (lf 3457357))) (node (node (node (lf 1089541) (lf 864780749122306076) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 900814488306286632) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 127553751547952) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 8560118002699601379364) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 13087703092) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060943) (lf 116559775957036) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206673) (lf 9445480638052814864392) (lf 15101206673) (lf 15101206673)) (lf 140753864851644)) (node (node (lf 79724123619464) (lf 8264916043329066860560) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508531) (lf 954868679756578880) (lf 65424767508531) (lf 65424767508531)) (node (lf 1549287205854937160) (lf 8707745985290935238668) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3309863)) (node (node (lf 14563844233) (lf 7084369465202851627036) (lf 14563844233) (lf 14563844233)) (node (lf 1548461) (lf 882790748645785614) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 101166210285606) (lf 1892581) (lf 1892581)) (lf 3178841))) (node (node (node (lf 11074117765) (lf 878307491057238046) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 963870381587218472) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 972886381565771846) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 8781623047872106397734) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 13087801408) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 7822284274044454305838) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 8560181037701221892104) (lf 48933972254741) (lf 48933972254741)) (lf 3187075)) (node (node (lf 46732801122323) (lf 864770298393133072) (lf 46732801122323) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 14227767372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 127552879132686) (lf 1810643) (lf 1810643)) (lf 3326257)) (node (node (lf 1269899) (lf 1008892084881031196) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 85222217875478) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 17180917808) (lf 7315726437) (lf 7315726437)) (lf 3539297))) (node (node (node (lf 9597689991) (lf 13086851112) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 6641611587432091074604) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 1071986464089030764) (lf 128107132035209) (lf 128107132035209)) (node (lf 17248886993) (lf 1062958370958917680) (lf 17248886993) (lf 17248886993))) (node (node (lf 25840603750411) (lf 15033172035) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 90169349013516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195149)) (node (node (lf 14295670933) (lf 7822131141761518780444) (lf 14295670933) (lf 14295670933)) (node (lf 516157) (lf 891797947497889800) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 1152999578522746894) (lf 6241755165) (lf 6241755165)) (lf 3506497)) (node (node (lf 10551816850382935736334) (lf 7895981169550786134046) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 140750441922744) (lf 14496784472) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547845) (lf 127556637229126) (lf 16443547845) (lf 16443547845)) (lf 3162487)))) (node (node (node (node (lf 1138821) (lf 107212048007184) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 8265006123018195828766) (lf 99517413499013) (lf 99517413499013)) (node (lf 954873085387358340) (lf 882796796832153638) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781959) (lf 135256305746036) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205152083120300036) (lf 900827139535339566) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 103915460010125) (lf 7822284272944942678060) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285601103884) (lf 6125057697579801018376) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2023543) (lf 972891881875374148) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 783705503087001616) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 963870381587398710) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 7305658327697637818380) (lf 122609976533143) (lf 122609976533143)) (lf 3408159)) (node (node (lf 118208171532435) (lf 7084333436405832597532) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575901) (lf 1062926485121359884) (lf 4362575901) (lf 4362575901)) (node (lf 123709890961617) (lf 1107967979624464406) (lf 123709890961617) (lf 123709890961617)) (lf 3457359))) (node (node (node (lf 4630585349) (lf 107212853313564) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 1008900880973791272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 891813891691561016) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 9445777891021384646692) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 810743595539005486) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438002440724053245970) (lf 972852292208689160) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8658018415)) (node (node (lf 114358941221000) (lf 783705505100316688) (lf 114358941221000) (lf 114358941221000)) (node (lf 30239992635415) (lf 7896161332227578953792) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384981) (lf 8560262104693537964044) (lf 14564384981) (lf 14564384981)) (lf 3440941)) (node (node (lf 118757323341960) (lf 7896026204447548293148) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362592303) (lf 1044920335231418382) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 130853024677926) (lf 1876131) (lf 1876131)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 107212987531294) (lf 13221798021) (lf 13221798021)) (node (lf 31338833158153) (lf 1008911876090232872) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614601) (lf 1098987171132375110) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943791) (lf 114361557778480) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 116553870311491) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189365777) (lf 900815588086579246) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762089264516544363790356) (lf 1153035862943989768) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3293443)) (node (node (lf 10182981046450943836164) (lf 109960827043856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 123159530176596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 6125057700878335901710) (lf 1827019) (lf 1827019)) (lf 3473717)) (node (node (lf 10478164998020038606868) (lf 117658213859356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 70922862534705) (lf 1044920335768289302) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315693637) (lf 127555697705016) (lf 7315693637) (lf 7315693637)) (lf 3211625))) (node (node (node (lf 10134610055) (lf 783720904101576748) (lf 10134610055) (lf 10134610055)) (node (lf 26941055131685) (lf 7895990184446622285868) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 78074452492296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140753462165712) (lf 1044953867785797680) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 2080497671) (lf 6346382602065745772560) (lf 2080497671) (lf 2080497671)) (node (lf 12282388627) (lf 105565196386356) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 107761535320076) (lf 65426915254343) (lf 65426915254343)) (lf 3408145)) (node (node (lf 7822230220957683957892) (lf 774704900767809564) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516123) (lf 1071941932593037320) (lf 516123) (lf 516123)) (node (lf 1810645) (lf 9932505108) (lf 1810645) (lf 1810645)) (lf 3195205)) (node (node (lf 999903581552459918) (lf 7084333437505344225310) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 614467) (lf 16509747227) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 14497218648) (lf 7449944167) (lf 7449944167)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 9664225296) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 954849988058906654) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 1044926383417786406) (lf 1630279) (lf 1630279)) (node (lf 1621353597059760168) (lf 7969741127546529169444) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 13490004101) (lf 11677319203) (lf 13490004101) (lf 13490004101)) (node (lf 1062952877763674276) (lf 900814488574951468) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449665551) (lf 7969732104954111623176) (lf 7449665551) (lf 7449665551)) (node (lf 13798700558169410289718) (lf 1044949476047650886) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 26939175837705) (lf 9664004112) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 8265096208204882935862) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 891789696731316236) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522847)) (node (node (lf 7896026205551422750854) (lf 8264925057125391384604) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 1107970729880502284) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714764496) (lf 101166076067876) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391829))) (node (node (node (lf 2483200005) (lf 10940022812) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 900815587817930792) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 114362363895876) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429720636300764741676) (lf 1044926379994775590) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 42334217707533) (lf 105564055633984) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 7084369475098456277038) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309215443) (lf 7305739390291907379208) (lf 16309215443) (lf 16309215443)) (lf 210014640652350)) (node (node (lf 10134659219) (lf 6715425569931664982032) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 123158187999296) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368585) (lf 9076473702282449567758) (lf 14564368585) (lf 14564368585)) (lf 3359023)) (node (node (lf 118759605043336) (lf 864776895462899740) (lf 118759605043336) (lf 118759605043336)) (node (lf 516151) (lf 10403086356) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 13288128560) (lf 1892515) (lf 1892515)) (lf 3490139))) (node (node (node (lf 2617319431) (lf 94568939094056) (lf 2617319431) (lf 2617319431)) (node (lf 57728186064937) (lf 1008916274136809512) (lf 57728186064937) (lf 57728186064937)) (node (lf 119311039013061) (lf 129756331991148) (lf 119311039013061) (lf 119311039013061)) (node (lf 17248936173) (lf 1107986671322202160) (lf 17248936173) (lf 17248936173))) (node (node (lf 774704907278172292) (lf 1597516) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605737) (lf 11677564974) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 5534662810227242549260) (lf 117112149942421) (lf 117112149942421)) (lf 3514795)) (node (node (lf 14295408787) (lf 116557896908816) (lf 14295408787) (lf 14295408787)) (node (lf 31339772813353) (lf 698139315229851656) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 8560036925811680657422) (lf 1663131) (lf 1663131)) (lf 3391803)) (node (node (lf 990878240020267148) (lf 864777994169024542) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705601584) (lf 11141341222) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 6778560549) (lf 118760409858116) (lf 6778560549) (lf 6778560549)) (lf 3178861))) (node (node (node (lf 13355901063) (lf 878307491996762156) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416805) (lf 7084360466799689891884) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 8559928836122088685576) (lf 7181279307) (lf 7181279307)) (node (lf 13651122103080490516530) (lf 1108016358136594480) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 96216999387275) (lf 702640711807500304) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638579237) (lf 963869282075770932) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 129751768203276) (lf 47834326425623) (lf 47834326425623)) (lf 3195157)) (node (node (lf 47832447049751) (lf 85767007567900) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548467) (lf 698139315498287116) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 135249863294996) (lf 15101321375) (lf 15101321375)) (lf 3162439)) (node (node (lf 352291) (lf 8264925058224903012382) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 90170355744804) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 16510484598) (lf 7986864231) (lf 7986864231)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 107212853018652) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 117658348077086) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 107762541953072) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621353596925313064) (lf 891802890870849572) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1006739467) (lf 900818886352986164) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763625100) (lf 963864884029259820) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1504262753647902734) (lf 6789149491433807593480) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 135805928128694) (lf 9076843028238220197958) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 79724190736521) (lf 7084324422609508073488) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 900825483691229248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 8560117989505461846028) (lf 53332287348821) (lf 53332287348821)) (lf 3309861)) (node (node (lf 12416376969) (lf 7822230220953321111580) (lf 12416376969) (lf 12416376969)) (node (lf 12685058221) (lf 738675560569667598) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214430691536) (lf 129753378816036) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 774708756708950046) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 11677319208) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745161) (lf 1071964473856475204) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941733) (lf 936856485773213734) (lf 1941733) (lf 1941733))) (node (node (lf 81000834017446539126980612) (lf 1008911880586788928) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855780147877691534) (lf 8264961095818015064110) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972369477) (lf 7969876220142187741192) (lf 48933972369477) (lf 48933972369477)) (lf 2105537)) (node (node (lf 7748434236364146507923) (lf 98965710602256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 117661166649416) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 107761669537806) (lf 761931) (lf 761931)) (lf 3178801)) (node (node (lf 221203) (lf 105563585773596) (lf 221203) (lf 221203)) (node (lf 12953575607) (lf 891797948303196180) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 15838576688) (lf 1990851) (lf 1990851)) (lf 3408225))) (node (node (node (lf 4764852231) (lf 100059182333987) (lf 4764852231) (lf 4764852231)) (node (lf 3154485291) (lf 1008922871206674472) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 1071975468972752984) (lf 119310502109321) (lf 119310502109321)) (node (lf 17248936145) (lf 1044942872669356080) (lf 17248936145) (lf 17248936145))) (node (node (lf 17043571204103) (lf 14362001443) (lf 17043571204103) (lf 17043571204103)) (node (lf 11215841098488869093392) (lf 123156980039726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 7305550241306580729868) (lf 121510330671253) (lf 121510330671253)) (lf 3227913)) (node (node (lf 12147990677) (lf 6420178592157042720796) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 747682759421771784) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 972855590743572494) (lf 6510321741) (lf 6510321741)) (lf 3350935)) (node (node (lf 1302559) (lf 6641602572536254922782) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 13154607172) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241445) (lf 135253084520516) (lf 15638241445) (lf 15638241445)) (lf 3342701))) (node (node (node (lf 22541129293831) (lf 107213927055404) (lf 22541129293831) (lf 22541129293831)) (node (lf 90673421238059478307651620) (lf 98967589650476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128656485138570) (lf 9127198728) (lf 128656485138570) (lf 128656485138570)) (node (lf 1108019665060905138) (lf 8707746009480191049784) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 96217938911371) (lf 6346391609265000529936) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 116560312827956) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617969311018801217558) (lf 6125057699778824273932) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3326231)) (node (node (lf 14429642899) (lf 6641602571436743295004) (lf 14429642899) (lf 14429642899)) (node (lf 1564843) (lf 747682759690207244) (lf 1564843) (lf 1564843)) (node (lf 1585337444088905816) (lf 1098992668220751892) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3342663)) (node (node (lf 1400995) (lf 98966650126366) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 972867689868099620) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 135254426697816) (lf 6912794663) (lf 6912794663)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p27897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23627083150d1900060468001011d3ea61a182309f4f0fac01784069f430fcc7d047e98de61c3a3b7c7e90edd3e860268fa09f4b07d42ff82249f47181c2114fa188ba104a7acc1f506523d640464f9f8546088a7cec2a1021917f61f685fd09de106a3eac7d50e513e6e3dd87269f3316e43294f97854a088a28cc3eb0ba6131420345178a2e153428c4f1d80f23c727cac52f1f2712c428a4f91898e101a22fc5e709b2117a767c3f31d9d3e1619a8f848fab1d7c3ea86169a0b00b40148d049f1f17f427d841a9f1b3ddc02c87d30dc3022c1a7c7bb0dc10d361a6837d069d3e2e01e811f0d3d3e262ed86249e8307cc7a04f8583ea3e127c3c50b084d3e162fa8061044910861fa84208dfb1f8437e432180e6109218ec32106ee0c727c1c5690aea165a781c0791e053e060c285790a293dfe0b0857109c9142628484209efb07ec02382129ef70ec46e14f798d7a166a398c7e30e611cd63b587349eef17cc30d44d789ae15620f7c37b06ea15dc0f74233878e0f241194f75878a0d1a39cc739055d1a863af87d4841307cc019827b04111a7e05280d28b3f1a7c2d986a08b3b167c2a2859c8ebb1ffc1b9876b0eb93dce19d8f718ff21d4e3f587529edf0fcc2f384150ae213841ed41db8382076a7b6c5770b2d3dae05280d09ed3071c0e080d09ecf02940824f6583fe098c0124f638036170a7b0c3ed00ca106a7afc2e907113d761bd838705293d6e0fe860d0b853d661128f5782161b6a7aac60d00d608ba7a9c0890e371c6c3f4c7ef0db91d0e3f487429ea318641118f4f82161f3239fc7ed0e7d3d363bb87ed0db53d2e13082be8f331fac3cc445f87e6117c02184129e930ebc1e9440587d610127a3c7191e8b1fb43bb4d9d9e8a3d1c6d682351b393d1e12682411b253d166ca8dbd047636927a1c1f3041119ee33d85589e830bec2e6803704153cfe2e584390c353cf667981131a853cee34586a89e7311d42af848881b306142bc81f081ab035400780d89da30f1c7684dc39b86160a79bc1bd077203c40f24f138d0e1a0c2e14ef78b0a370e1eb848f8f861f143b341ed838607b2245c48b0a7e123a390c6a90d5619e42f085c287d307ec02085e9062608621f3c3e906ea0f9a365c04d081d1a8e00586cb0d9118be317847e815302a406945118b0a143e35a850d8fe61ef2214c5dd0819108e0fe8341046104de2f7861c800b016408b80051b6d02ae2e68208800b045c02a80051b0102061fa8720800b045c6dc83f5022e015c02c80511b4a184c2148f27088636d4002818b1e2501fe178838880133abc4e480b71315001e1fa8422800b184c0fe83f5022e01fc040805300a234ec5ec82bb1e123c9c2148dc11b7a112c276850f0a2214346dd8dc51dee121400280071b7e35bc6ca81370096009400480ab098a15643518dc29e6b0fcc0fd804f00493cce25e85269e63178c20647a9888e1ea2797c5e308291bde3f786f697672ecc2ac4f2d9e561f3a3b9c5eb009e10420a7c7bb0ee5001626380050002053a795c7ef0e35108e285844b08453c2622687a98c0a3c9a390c50b0896109a368c1390711001e2f785cb000e0004784861b016e1f5410484038da21c82056c1c70159002600480010b9617bc30d8ef5080d053e29384030f521fbc05a86f7029d1eae3f087aa9e530fd42114f2787ea1092792c61305813c5e0fe8f169e3b0fd478e46d98e2e161436c87c69e2f08c4303861308dd1c3678b870c9e47191c1624f2189363c7e36a87129d971ef42c2478f9d961e3a77bc5f11ded3c7630984249e3707f41194f19874a076278bc7f50f79056e0b5815b004905960ab816500493c5613082c49e2736dc7868da483b315c40ec4f1187ea10a2787c3f50c2610a2786c1fd0c2608ca3b8c39b07c91ba63b887e90dd13c2e1ce83e49e1317bc77b478b8fea1e2a3edc7e90fb53c1e2b583a30d553c163f7876e9e07184c1184f01801200042e78637080a1f6c3f487708f3f1fd43cf4eef9dde1e7a3d2c6f30f7d1b5636a878e8e5b1fc439647a38f8a1e92369c6d30f453bc60e08ef09dff1dcc3dd871e8807002400084031dfb149c3b787ef0f513bee3a687eb0e093be60c281b49de315cc7784ef7801200042e584050c363bd63b787ef0f9d3bce0e181c702093bc61d481da9ddf1fd43a44eed84c20b02775c39907bd3af61b18ebc9dd307fc10083889dcf098414d4ee580ce026c00781049da70eb476947038ec61bce3f887028daf1b5c3794ee38ec61d2e3f8874a9dc30fdc1fc85589dbf12ac2684edd8956140276dc2e91db309841cf83889daf0e840af83da9dab087c6d24ed385ce0cea768c1c3030607b2767c5e708253b3638c810b8fda1c8a084c109002e042a3e4c7ff07a61da636c87688e7b1b6439e46c78d8e1f242d247398e721ad2765c7e30ff51ce63fd87e30e711cde3fa87369d9304dc0124ec7838607ba762c4b109c93b0e3b08ec18fea1c3275fc7fd0e2b1f1438a47f38fea1fca75ec39707bd3aee1cf82969d730f5c75bc7f30fea1d8275ac6d70e113ace0dd80b303a23ac608d87030fe21bba757ceaf154602d44944eaf816602ec4aa4ead8b7216a41d4857307b60764356815f0d1907660e0816103b10f6e0e081d887b30f6c1b383d89d5706ec2b0838f039d3aa60de83b103c53a9e31883870ab1) (q (ReplayFast.packedGroup 6 0x412601982751e85411e03083291fc141162858fd8a08717a410c504185d20f141a5503f8a8a145281ec39f1dcd40ee0b38ec4a07305fc09f503784820a8c51b5035808201ac81450338bbe085a818cf2b0f9e1862364c6130d9140be3e9861ca05b15342cb44038076175c81582fb0eea100c105502b898e101a147c28f04253bfe2eb8f431dfe101a814c6070bbe409e7d5822f04321c2410b50258bd60862811c37f05354086021845b0135407e2f582169deb172c77a501d89be13c4293501b8082084a80cc06d08aa026a3d6c06d0f59405e02184610135291e1a9834d0652291a7c5c26d1f1540562fa824704453e6e2ff806502163e6c111501392b2256c808c51f12ad401e15d860d1e351f8e15d87e289bf018c26f462d86c20f7a146c28d0c5a401a142c285201f1cc4372500d8b061bd43df500b8c2208ba804c4e10829401e053826a9deb1dac30acef50c2940161e183e48dd3173c04f803504f202fc3748404a00715ac3524345868a167a800c37903b53ede0308fb69fff1f347bb45d38ba6101a7fec2a304453fee2fa85ff1c513fe630186249fef0e6c1ed4ff5878607a27f9c2eb027d3fc6035809a8fcb180c3d3461f8fca389c70982411c39187630f85a10c393fbe2bb81ea9d9f13847674fd980da3ca27e8cb3f02ee2c327e0c06d0f953e960218f9f8bba10427c7cbfd0ab13e367a885cb00721f3c78284069eb3017415185f504453d462e58618884f182c2134ed387b6035a3bec77d1f213ace13882f90d991fd62f184108fe3030401247ef8d860f9a3f6c5771d8d1fae2b681d68fcb1f94710823d1c311f9612282571c211f8e306822e8fc3184c21347cb8c0a109a09ecee102791f1621b8f8c8f87090c7ac47bb872a3aca3dcc5f51ea11ede2198fd08f6b014c7ec47b380ae3e7a3d8c0651f1d1dde0328776815707cc05541cf8376073a0f2c1bd03c9081e0f98206841b07cc106420b83e6082a0e8c1bb03a1074e0dd81d2839706ec0e541cd83760732204c3eb08111ebe1aa8ed283cf06f40f341e3837a078a0f0c1bd03c108860fa822088370fb420d422383ea088a3b5c4391fdd04d63b581348e2f1dac38b470b8ed61c2a3abc7c50ead1e263e287c28ebf1f143c447478ebe1d1a371c75f0dc51b3e3dd86ce8dd71eec37540a38fc6028a3c3c7e30f0d1bc63f186f08e9b1fac3a646f58fe21bd2366c7f10d991e0e3f887828cef1fd433b47598fea1d62257c7e1095d1b9e3f786e68d8b1fb436246778fca19da2d2c7cb0b49150e3dc85428f271ecc2a1475b8f6a150a3acc7af0a851d5e3db85428deb1ec42a144af8f2612ba1b9c75b06e51b963ac83728d9b1d5c1b941358dea04d2051c6e50145002e366800a8d8b1b1400546cf8d9e002a7d1c1c11f813db62b68f6c9f0714ac7c14f9180ca3e92190c3f5064108ce0fe82328413174410440d983860362317c3f70c5d3d061288f408d970fcc3654eeb87823baa003c077000d3cc61f98f309e5f0fcc797442987e610a2040c077010104fe0e2813e84d707fc135422f83fa08ba116c1fd045911fe1fb847e83ab07040ea41d78382075a0eec1c103b9086e0fd821a843307ec10c421583f6085210bc1fb042d08ae0fe822a881f0fcc207441587e61052213c3f5084d0bce10082f289770fe425d421383f6084a0f5c1c303d507c60e181f083d3070c0f4441187e61042206c3f308193cfe03a8fa29e1b01e4786477387e61dca1a4c38306fe0d223f3c17b00490a7e21c8f3e844b17d40fa8fe904490a6614c8379053d1b262248f268d2f10e47c845a38f9e1f343f787ed0d921f9c00585a30d2d3fbe01c8f909ea309047a84fed80da3d563058f269db7178c7da4709878a3b6a159c70906e61f143ad423180d607f47aa860d05660ae41184feb80d63ea2394c75f0e513ede1228fb6846308c419ec33d07113d460fa82a51ea13cfe01c8f3f1dea3e427f4cf4f0c350d0e0fe83430c2208b27d4c1fd1f51142630785089fcf13347f2c7bf0f2f1fc43cb415185ea05427c8c3eb0b963e427edc70307a1137e1f68fda827b19ec2ac813d0975135e26f84d6880f0fac2034fe38b92186a7f0c1f504493ede0fa85f51f6d3f7e08880889e0707f47814fdd8056022a7edc4f108353e5e0fa8f969e070d047814fd98bea3e7a7ebc0731e213f562e585ef0c313f4e08b80889fa317247bb408d8cf2179c0464fa98c223ea2350c6e30d4218627e7c6a10dc53f363b7808a9f9704c40bc4fc99eae02127e3c60508563c9a7c3c0771f0d3f16302842587ea01b421247d98fde1f62376c7ed0dd93ec613c85cf090a3ec2391c72305bd1cfe0fa873e9f4317747d04fc384f2121405f4fa189b63e823aac7f50eaa0dca7cfc1f5047e3e7a3d3c6790d351dde1948fa48a4f1ddc3f687a70a4d1eb61fa860508aa1092275c1fd1e05139e273854709d51bfe09884c702f2149c37f875f0f59104e1f984129f8315c40eb4fbf8b8609a432782c48e7f088c17187238e7e1c8a7dec3bf068e0ddc1ef4fbb8c0e023e230808e9f7300e42638131080e05e43b686f98fda1be27dbc32904493ed61f9804908213ece18a84dd0d193ec631386369f0f18141fa84511f0d3ebe2da85b700493e6e15081069f1f0fb419a8f8f1f4a1df67cd877c9f5b19f41c44fab83fa08c2047c5dd0c49) (ReplayFast.packedGroup 6 0x315e0e281c703fa00942d691a71722315c10b8c0298c3172c2834c5784ea315c8d5865d18c146ae1268858a34f0fcc1fa91a704ee174443f91ab170a2e1c01d91ad171a17cc21791b1849a46be81880aaa35b09dc43f91ab0cba2e228d5c3f30066121461b91ab0cba30ea8d5c27707ea0fcc61a85d10be6093405591a99e561f3c30b51a78b5a0fcc8d3827910fe121410b8bfaa34f085c5be4873838a071c439886f0049469613b8b7ca34707f40e281c7234a09645a98041234546960e381c50bde07f48ce91a3804a46862d68216a33f043c779519d838e071479a8b85004e01045a9843d0c32466e3e9834f1e77071c0e1800104e6043c0828b748bfb15bc1d18f3a8a4f13bc29385fca3330c4c10a5197817607428cac525129d464e2af80bb03a2433c8c4519183fe07f415f518f9de201148aa4193831e064c012518d8376158437a5163862e458a8c5c267058946262af90e6a30f18fc31c85c2a30b1a1434485c2a2eb097c0729174a3070f1c2bc819503d946062d985a70d1945fe778857307520f6c02284151ede18fc356517d88e611ac3028f10a2cf15848b3517b878e060c0f451798af206140f551778af206140f65175859e0eec3268738a2e70f1c0c881e8a2e315848b387a50b0545be2b0916722db1e942c2516b81c6079438685868aa7154c2a7851486d70794143c70d0b050a06143836b050145a6297915aa2cf0e5405981d0a2cb0ea435450ed8ae643b28aac57322a9457e1c682cd22bd458e2f4821a858f15cc76b42c3858e0dfc161516182c23e8a89dc3a12275457e12f8282a2bb12ac3ac515b82c2138a8acc56320d10d261a482c0a2af15b476b515587520f6a8a9c0f1055f193415751518f0e1c4a8a7c5750a62165a89ac56b22694536308822ca2970b2c89451498d720f9a8a3c153228b12e409f5143873618b28a0c39d0d55431e1ce90c683cf0ef434a81e6a27f01c4115513d877a1ad289dc15f03a944e62f28216a1a30abc868849ca26f0f0475e51358d821aaa899c39721c9079e0bb86b71d7e079a791c0db1e451cee39d82aea2530e441738357040a0c048948286a263179410a473b8e2a1cea897c397216944b635f83e6a1db0ea435540a98c7e02a4876512b87520762894c74d0e5d449e1b8826f060544962ba859aa247089c7ba51218c8218ee31d85c2a23f0254097511d87661aca88dc35b1e9118b61df862ca21b0e9c88651198192030c012511785d20c6a209c5e308251c463a98710a21b15ac88651158bce1042889c60d0459444603882c4896b12d409f510f847238da3cec70b0f39443635e90f8a2171af4881510987324392883c4b10a2544160658ef08673087c19c5103894e1672880c5750a62166287fc475093943f60b3831aa1f701c401250f98c861aaa87bcf1f093943d62bb8ed08ebb1a54173875ca1e70e7487250f1877a1acc75f81e48ff703c4326849d0f1a1e4436a86f50e2e1fec0f384f90d6d43be23a90e8a1db19ec34650eb8c9a1ad2874c6b50f1e1272873c47509191d5e3ab87fc8ebb1d7435b50e587820f92871c4190d2a148425584fca1c315b47fb50df8d2a1aca86ed067090d436e8678488a1b30e442b180bb21af05340e950d5a19e074a869c0fd0589434639e8790a19f1e1c38347a38f461ff2866c60f0849432e2f48214a19311fc2ac50c78d820f92862c6c12181430e02687f4a1830efc78550bf8096084a85ec1710d1e0d2a85dc5df042942e6006822ea16f15b40ed50b5877e0d841f150b3816e038416781e52163046c857c6f10e253d3602b84350bfe022c7a6841a9f83175c82446e58bbe11ee020821686670924824432f88aa3f02139c053022a0212051c1f307da1b7436d8f2b02163d147a18f91083609cc1378333065e05d437286a308f6028a764c06f1d9142b62ff8222a157412408b8f52a00f01c480350a9805a045c7a99088800b022c0028000a14f01cc7aa50a5805e3f3428c476f80563f743b786968ba7132c2e9475b9e0a015c0fa802f0b961a8c203840508f6158c24e86d50eb51f8e03887e2a1471d543a48304a14317d430d42ab87360f7a154c5cd005a17d402986dd0db63cac08580ab04161ed480a8fe105ce0e4415482ab213f1d543958282a13b00ac21d902aa137011c10b50798bd641e284cc24b0baa0bfc042871b041541960259064a12f003410c5095825a0352179c67d05e5424e0229008a12308bc3848faa884701d4211508f809617a418b8218a11b1e8427e508b8092103a844c5cd2091421e2f5804f08294216044902f869e40ba841c5f3086e00b4840c5cd0a0d09ae1358388a0ff00bc045507d8b7216a4346507b8b9a17bc81890489fbf00a40298fde888b142c22287e0a0f3013c20945078d420222282c5070a0a156283bc34f0fa604da83ac4431f6941ce2e5906c8d97136c36550718bae3d0c136869ea0df177422c8fb49d9f0134767506d880e1014835c563095641a624690678f0e1d6a7cbc5fb1f2d41962ef906386220862830c0790f51417617e905ca0bf175c20250538c0a414a82cc5fb0052044482c505d8baa082a82dc2e906953bfe2638efea0b30ab482bc0891eae088a82ac5df0c49414e226832088a318142288624a0a3181c312504f8c2608ba826c42b0c490a3e187828ea097019c08f80a51f35))) (q (q (ReplayFast.packedGroup 6 0x9e41bd838106a60954514865b090a0f8462183cf144902861bd83870536028412a8279146116e60e381c305760432050c0030c02045c41f8013002a0dec1c3829b07021f8c11782e10bbe02842dc8fbe8bdb121437442e18cba3662050c7e30c0200540e281c71e6a177c7ad80a1174a30b4242904d0dd102861c285551f521f62001c83f002600541bd83870536155c2a883810a960e142aa8ea70c6e0b0400182e10496096412a86730142301463185ed186519ce1c2855516fa2e345c185ed8bbe181c7d488408143152c2ab883f0aa215547538387070218dc160800305c2092c12c82550bda0b140138013002a0dec14d81170ce62fa405084852356414c61a40a184f215442aa892301422fec6168c350bbe3c0c7d48f0f08a21452050c279038627940e089850372173c7d887dd0fbe1bac0a7874701421022339c6731876173c7d8848508621b1e3ee814f080919ce2fc83ed04f2189c303874517f230b42ef85cf1f6212142e187d710f619cc36347458c0e0e142aa8f3f1f521d142ef88418b861f668cc867e8e8b154420b85550a362fec5e18c09090a13ec54f45ed802600541c28555009e30045fc86070bba3ea42e1867f1f1211646cc42e180060e1c1c086370582152c2a885570aaa3a9c41f8013002a0e142f682e107f62104126824916da2d8c30385dd1f52170c33f8f8908b22da2170c5ed16a609e41bd8387053620fc1c08637058a2fb401381b90382071c0e18b650b9e3ec424287dd0fbe26144f286eb029e1d1c20481050143159406d82a1021e02fc17080a107620e3c0f2870f0de61bd426181ce8bdb0e1c1c08637058a17b40918be28bdb071c0e18387070218dc08282c480070e1c1c08637058a0a8441f837b0536071c0e180030e8a009c2f687d916a6010c0208b8517222df42e782df1e862d8679587408fb309e416f87410fb23cac7d8820910832104027804316b921065b2804117f517b65c98b6f04f2010c60c8c3e80070e1c1c0863705820b14150883f004e000c5c885ed0ba23d0c38e874305be0e1c1c0919f0589000e1c383810c6e0b04162883f06f60a6c0e381c300061d1608781048007012c0e381c51e6a0a84013800310822d84601827905be1d14780c34f0109300e5c2843118052d860e381c51e6a022436e86df1e0a1d0c16f8279170a2ddc2e7909d0ba610145c58b952356468c5c6860708c63e22420cb93187e09e460c4003838e071479a80031082000436e86df1e0a1b9c3a18b6117263f0c61f4b6180aa01645b082df04f22e145bb8b870b9e42743098405171602048d54b618c4e2de45e48279090a3c02420c0590856300c5b088411899300e2158841170d2d8613c82df0e821f647d88c351083184c19045ed804e155c2a8854b0aaa2e445be81170bda0b7c3a2834f000a0214215805916c118de420863717a92d861908f8e8bdb17b4309860717fa300402c85c7086e141a535cfcf011118de31b884114d64684125824d045e181c5b64a6b94d621045f68b9104121c743a18c67038e070c0868b9c94d718dc4208bed17222df45a9824b06f60e1c14d81c70386300c511463796f620fc021837b070e0a6c4208bed0c4e2e440e381c314d62d842e882090e3a1f6c3a18fb10c6e46ac63391a7174d319e153811305bd2d860218c1917f529ae0218a6b16c22fea535c043049a08d45358485187621cc6074c19890a28a2420c84117d921ce303822e9083071c0e28f35107e0104013837b070e0a6c4398b8516a6173c4208b7f045e17b43038b8d04b24672420c23f108121ce13c887316c31214535c64d14d521ce13c8b65022e21cc607822f0c26181c61a8c3b086e0964513890d094a30da439c2a5047e288a420c1c703860a942fd805704461c9c1a7810d04e62dd241fc37b070e0a6c5d8883f06f60e1c14d81c50702071c5b08b9110820b040fe8889004921065c881c5038e21cc4208c67054a30640fe80250b6a08ba420c873038e070c08681c5038e315c0fe802507e62102601c2a7021a2dd25c8cc03234a2e42601c27504f2300a62bcc57054e0a8c60d4c578aae15442a5855517420a945d94c29838e070c0864b6186f60e1c14d8c2916c22e0241fc37b070e0a6c41f8c291702315c5b0cbf704f607140e391ad090a308c60f83f3004a07f42d78c0b0822116c5b0823910ad315e1bd838705362ec60e281c7236d20fe5d8837b070e0a6c0e281c7107e09dc13c91b716f9312e0e381c3021a3bcc150810f20ad21667ab8088907f2ec41bd83870536315c0e281c7189620fc8d691ab10b230f48d091b7842e07ec2d6802490b30dec1c3829b10b146d61c791b387620f528d6c1c5038e21f443f8024a3572e242428c36907f0e1c0e28381038e070c15f88731082009441f91ab10f921060e1887f108246ae0788ba7090a2dd242cc1c5038e215c42c802498970dec1c3829b18ae07140e383f31e6a009462588571f3a11848d0d1a1046a092c5af51a197ea08fc5ae4f9d9f3a09341208bf49f3b300411a8c169897071c0e283f3004a16bc2084c3d82463bca5d8c37b070e0a6c62b81c5038e2e4460c8bb1004a07ec6018275046a215a5d8c37b070e0a6c62b8c191722071c0e183f307ea30f462580350bfe01948d08c0304ea175c11a8f430e32042c7fe82231f3a2ec28d3c1230205) (ReplayFast.packedGroup 6 0x30b2284cb67085e2d9205ecb69038e071428c84d91e6a001c2158bd904b210dc5c48d051b32311484490a70e3e2eac1a78272800f14640e281c7000e02f479a84d996d210f461b40bd800e14645ec8b69087e096421e843714d630dc6298b891a0a31646cc8c4504ea422438e871f0e860d3c16f82a51826111405f8bcc800f14642158bd900060e1c1bd8007052a142421f843d086e02f45c58b7d170a2e1c01685e3218610347808b7709b22fe45ba8b9500a6426205ec5a317da3c0412c8741017a2ffc3738bac8e832fec3738ba6817b3c0412c837b070a178c41f804d081a136418f80bd17722e64373c27521122d8463340bd870e0e0478082c5022e00a412c81c1017a09d45cf809f00a60a9c4b880bb155e3a9c05d81431122224c35140bd822e00a412c87410dce3cac5b18b9f013e014c15380bd10da21c453381430d451d0608b80290dba1d0405f8c6705be2e6c2228c568b4709642ab85510a9615547c78c4d0b9a42242f791a88a13001c5ec8b5316de2d742f785cd049a46a484440078a3210ac5ec8387038a0e040e38f3518822d4c5b78b650bde10bc21c8b6716d63c045aa82c5000e09048278b5e800f071c0e281fb07ea00940258b57013e3cd45b280350b960fac28480071e523c9c5b98b5909da184c02d813116be185c19a85a2988702ec48c4c41838e071479a842b000610fc21e8437187230fc61a866518860fd428486af18813c061c38381038e070c0868f2506413a9e36e808480ab014c02a8bad01022e6a616cc390c6e30d260cc45709b21032604cc3517222fea28cc51900062f645ad8c0904b240bc0024c0994d609646048b7d005a3cec1a787d304b21872604c25918120fd40e281c703f6179479a8025170a009c0258b771e761b741a78f050fa6174c7ea8f51172a2e4c2f885f50c562e5c5bf86791eb530260e281c7170e300c2f980591e6a2e140178c6094d7045c5c4451996b62f6428c8a6b022e2dea535c0030cb22f6412c85570aa2152c2aa8a6b180630247c7907b18993026014825900b22e4404490771809300e5be8b87172301648414a6b800619645ec8259038a071c79a8b91170a2e4c5c3802f1faa01645354b91838e071479a8259180630fc62685f31721300e0e381c51e6a09642f78bdf172300a47a887d3069e022402c8be08a332f645ad82590a322f9c001865917b2112c5c84bf9822a045c5ba4b9183860e1c1c081c71e4e184c160810d18ae28da5b8c12f1de52db603287b896c70934844451997b207140e3851916c62d4c5b28f3516ba0934844907b1e562dbc3e781c7038a3cd45ae824d0b9a3ddc5b38b6d16d12d8e5ef8bd904b2000c0e281c71e6a2d8c5be802d2336071c0e28f3516fa173409b8f7717262e1c5c48b6d88863d525b1cb63038e071479a8259000a0d3c3e98137180a19646cc4005805200125b1c25921123cac5c84a29800a2e2228cc51917b1185602c841a8a33146412c902f0a32096451486151e0a2e4230ac259005e1dac5ed800516ee066c045805516f1146651485cb16a62d8c01a8b6d049a09045ae8b5f0c2a1dac28c8b57211e2dc230acfa916e617c430a4b6d96da17c42fa8b731f522d7a5b6c0350b9607140e0861b053e1f3c5ab8f051e56101c28c8fc1097a2dc45ae8315009605ba514c5cb038a070412b8b6d0c360a7c3e787d31e0a3cac1a78a2916a62d5c01a8fc1080e14645ae84bd16e2012c18b816e96db095c5b68b918f9e18725b6c5f50be6095c0e281c71e0a3cac3b5861d0fa60d3c5148b5316ce2d7c5ab8fc103fa2d7402583f5004928a601780051e7526163158f5a90f708ec5fb48418b96173460f804f17ed20fe2f1845708211f7e121808a8fb307140e38fae8e8f177422e90508ce719cc104400397b2000c5f5463788963d5205fc0550109028604f8113017d000e1bd8387053620fc00180a116b61d1c0218bdf04f218da3ebcbe1085e2fa23a3c02716a6010c020803f170a2e445be8b770e8e2e3432e91ab15451d1e2e7824d01561c7c795814f0f9e1a5c5c48b8b08ca3d545c38745885e3dda170c42b0c3902865bd8003107e009c1bd83870536045c05082e10e8a01643a38507175e30a415082bb182e08fc2ff822318961c942188f2b187608240278c008a0f01642e38259086e17cc283474780b2045c01387470fae30ec0278c0104960824780871e8faf045c21885ec8e8f171c12c84370be61a847ef4745804e1d1408b8279189209643a386dd0e820b7c1508c2904e62ea23a3c5c70aae07142a8854b0aaa071c7828f2b04123e3c79a8c35090a10f42024745822e182c793842b08861d143a384a51de51d1e13c8ba7090a12944914745822e17b461d82590dd340bc7ef42e18142045c13c883f004e0b848d58c55009e09646cc90890e3a1c7c3a1834f05be0a84614827317550b8608b827900fa0dec1c3829b05c119ce38f834f00090b86097892281430284001883f05c219ca31bc48515450b86170827906f60e1c14d8aa285c3092c2e8802705c218dc2158459088e42ac02c8c448c6f092c2e890490e3e0d3c21484d90cba314c0028273086a2eac8538c4485c319748d540a18142000c31b82e08ce70dec2a586ac8c6f000c1bd8387053607142a581c71e6a177c31b867323321ab2339c279181a30b411f8c188c6f)) (q (ReplayFast.packedGroup 6 0x1fd42fd8c1717ea302c5bf8803181d1fd622187f48bf7000c02885fb1856318c6028b93187e200e21e90a88bf714647ae800300a2001c2fd8727069e022440182ad144628a4438843d16cd28a6613843d183d17ee2fd8f97044621ee1568ba290db305c60d8fd5181d2196221877290072ebc21e8ba68fb3200c6138b81000601cc5d180791816014403e807b10ca41643ec8c2a90cb10ac21e8773183d200e001838100e60e1c03c82bf000e01f403d87d918ae22423ecc00300e61bfe03d8beb0cb218ee09488648593304c1518baa80f72fac03d82c910da18ec171800300f201ec164863b05c6000c43680710dfe09645d78c490ef7125c631865918a91bfe03d82c910da18ec171800300e230845d18497185619fe32c8c228c7718ec613825317ed18ee12c824b18010b261648b5a80f719541648b5b00f618ec6158255186518ee16486ff05c62d6c03d80030cfe01e43bd8071092e18ea3bdcc2104aa30ba31dcba504aa2e8a03dc07b05922d6c32a877b0fb101ee03d82c90dfe0b8c5ad800300ea01dc0378655181a18ec24b8c21047e304231dcba3047e2e8203dc6ff05c6000c16483870702070c31d86050c0e180403d82c10cc62fe233fc67f1006302a33fc23f0486307231dc6ff05c6000c00690330bb2086400e82c916b60e041c2863b069619fc3ecc66316ad19fe1c3838100e208b432a82c48c7707ec2ec83850aaa0c4c33f863a85c7011c17146ff85921bfc3318b688dff1bfc3318d988dff092c37f477b870e0e041a191111f511bfe3318c228dbf178c1f98bff087e07f42ab81c50aa2152c2aa81c7009a317c0128f8f00ea17cc5e184f109be1dec3d58f330829149e0c581b085c7179414982168593149c5eb806b05922f6400182e316bd149e1648bdb047a2f62164c5510aaa06940d5819f17360b240fe8fa91452145436f86ff0fc21f5c5e08be117ce2edc5ef8bf100c6149a37fc1fd1452067c0d581a5038a071c21580970fb200947d583f506462f045f08bb700c62f7c5f384f10dfd1b7e3318be28593067c0d585510aaa0b2436f85d908aa2d7419746df97360b241fa86df10f50b265cd82c91de6047c00142c997362d841648099012e2ed67b48002859317640cf85510aaa06ac289838707020e141644b9b833e06ac049806700d601b45b085510aaa144c1c38381070a1764164c6551ff20b241a88b9b17ae2ed45d48c51189a311c156833509e62af25dacbed092e2eb45da84f1066a193455e4b9b97362f2c24b8bd085c70a4c1714f0f801a00f4001487b9f3a309c43d8c0a9e0711847d24221847e0a8c19482731eae088260cc5e718313a9e0248f689a0b0e1c1bd81c1038e034406a8047052d319e0928c61807a026a62fc1c5038e07f403c802498b7175c01d8f531e8511462ef845098a708e404446df838a071c36f4c418fb23c9a61ec5c7048e186261cc4d918c230da618c95b185b1aec4a64c29989a2f4460d869718bd2f4e0bb869517a53036615823f1835300e76183d497f304bc0844bcd984e10dc6104bb1887a10fc61c4b7380f2413a5b8c76307a12dbe75788fa96af2d5c6114b6197b22fa41208bd690db21b46058259182d21b611f8247184d2196003891690c7300c5c642df96c62d8416f483d892e301240ec0f113a5200e12a8c0c8e470a943918f968d2f13c47a6400780062f645bd8113022e2e740338b5a8007000c0038be30e861a5a3ebc8030fae10bc21c8c46900730d461d843318711f5e5b88c488e87178c021845b08211a5e4368be3000e2f641c3837b0d2e07ec0fe82951f3a215c3a18275187a07f45bf838123222dd4151885a8e87070440e81fb16fa02ec4324697907a0dec1c380071006010414a803f004e2dbc4368be317b2218c5bd8bdf176e09d45b1871d0e3e1d0c0a7869717ce119451387d71eaa3c045f68c671739218e0208bd4907b001c401804116de2f641268bd490072dbc5ec81c7038a009440185ad0482093412b87d917aa2f5c5ed821906be3eaa401c3f510da2f8c41e8803094a218c433c7d717bd20f65f18007038620f40e0881f10ce30f405a80e316e92dc62168c5c96df2fa4436c86d17c52dae5b185cd20612d9e5c68275180121c64388b8496cb17643124b5f97aa09245ed4b598aae15442a58555170e09d47c74a6b97ea0a8c5cf4a6797ea3e747ac8c00945307140e383f3008600923a0c38707021d02438c27517f51f2e23486248dbf07ec020802485c701045d84007870e0e040e381c310e20b8c62286df18b2001c160810d092e2eaa003c871000e315430386df070e0e041178b7105891b7e001800710e2195462a42e3800e2fa400185d914ce21c42a885550f520b8c78184511f5214548be87ca85c73f1c0e381c507ea299c0fe802510e22f640018b590cc2413c1508c3104aa29ac0138a290dbe1d0c17183cf18b52d767fc851494cf299c5acc87116d1299e4388bd914ce2d5e11f8c1296a702247ab8f9694cf299c4388b8894cf299c7e38b5296ab015c7e48f9696a72f644388a6b14ce000c32a80291826015c04486db02163e5c62c4a6790e2001c62a4891824e243a438c00717d221b633180028e830b0461446e7805200bc5c24527898e149a28cc02d00522df205ec04b22c5001e00180070cb202f2284c42b1eaa142421f843d086e) (ReplayFast.packedGroup 6 0xb145b945a381b6155e7ea817480ab014c02a8baa82eb155c2a8854b0aaa2ecc0ba8c5889c32fec2e68c3f0bde1bb430c41f385c62fea079c08d17d603cc0f985a3004e00bc016802b0d2e01ec5f581c1038e17ec06b82931b322fec5dc85e3082a20fc2708bff0dbe301c5338f4f0f6d168e0e081c70c12168c08780d08b47182403d8beb0382071c373805901121b7479580d70b4609b405585fa8b4701ec02c80890db6042c36e8f2b1e0a2fac31580af0382152c2aa81c701ae09b414980ab0b4636645338bfb03fa18341f985e3082a20fc36f8f1309c91b9e03d8beb0382071c6228f690242035c5d4826d0526014c5fe80890e3602aa304c609008e003403d826d01921b9c79580ab17a91b9e37386dd01151b9e0e381c300b2015c0298c1117520aec0814609808e011402480af00f6070406a810f0c121b74000460980f630247958f0500f62fac2e58407097a168c5df8bfd0ba6082c62782f50bc20004346834f0cf21f4c62885f11ea1168e03d81b900b217cc04486db1e8a1ba420d41f380f62fac0e081c7184201642f981f30b46022436e834f1e561f4c30480d710821862304c07b17d609b414980ab17ed168e0e081c70b4507ce02c81c1038e043c0f9802701a107ce08781c1038e034408785f3015e01ec0dc81c10092011c4208c1f17ee035413680ab0e321c7c7a2814f0836101423a907281e70234079810f03e6308461580591ed2009c2f980af00f606e40e08049008e307c5fb80d504da02ac38c871f1e8a053c30441f3821e155c2a8854b0aaa04540f986e717663da40068ef28dcf17cc03d81c10dce3da406a80270092011c1368bfb0b9a46ba373c5f300b202bc03d81b9005e3f543e787cd1e0a3d14304c41b092241ca0f9c07b038231347b48ea701aa009c0238c3504da2ff47ea8f2d015503ce046807b01e607f40f98609189a17bc3738fd50ddb1f4c1a780008dcf01ec5f581c5038e30d41f98049004a1a5c02890808c1301ec5f581c1038e01642f980890dba1b6c1a78f051e563d143e9841b0dce1bb430480ab04da035a374c5cb0dd21012376c0af037201240238c3f180a172c82f86e988ea41b2373c07b17d6125c7ea8b910bf601240238c088bf707040e385fb01a2035c09086c5852636620f9c1fd00f62fac0e281c1038e009c017802d0c121a5c24b85fb00e200941f981f318111a5e2ab81c10aa2152c2aa81c703e63e3a304c1c1038e07cc60245fb8382071c0f98b9e8b47009c2d1417582423bca079c08d070e0e0416080f3184230ac24b81751745168e0168bf703e70a4c06b41758386308c090810881e703cc0468bed00ae01ec0e081c71f2e1c8c393826d069e022401380d681e7023403d8beb0382071c6088b9117ea0a4c02380d6811b01ec5f58003000e003402885fb01e601c403781f30b4618240468b7f18222f1401485f30112304c36d834f1e8a1f4c26f886d107e3052046c07b000603cc03881f317d617ec2d1860900de014400385f502ea1b9c014802b17022e1c5bc86c517262ddc5b687c30b922e0c0468b9482eb17d4001806f00a20034003807b17d6022436d834f02161f4c80a8175054a30845e386971846309441f8f51183d05d6001805100f617d400380890db6042c7f08f450dba0e1c1c08071058201bc06d800d00fa2fac0dc81c3189a2f4461483ed083613dc0ba8109025e20fc3ad8c3e8c13000c0288007184e2e3460b8c6300522d4a2d1c003001a168c30486ff1891182621b86e883e72fac315800301e601bc03885fb00a2003400386590c121bb462281f30542207403d800300a217ec079807100de31143bd8b8d16fe1b142f990150cf2042c5ca87cd1fc51dee0018051000e01ec01480890db6042c00180f300e201445f4901517ad1bb600185fb00360074003807d00f62fac0e085c30bc61794320846d0b46218c4ba8a270176294a304cbeb0cb21824622807b17d61b1401486ed0dfe305c5e787b118c91bb621b90848d8b2e345bc8b7f172e10dc3d841f381e62fac32c807d03862fe2079c5fb01e607cc6248b8717521b14374c42b087a1dcc61a46c580f61ba20f9c1f317d61b140148b75092e21c45c946c5800610dc028800700f6421231dc5cb080914662ff87b283e72fac3bd8bae81e717ec0018051000e01ec5f583870702070c7ae85190b46022436e86db1e563d1441e83ed0c760a8415f8227058a01d40798c2718022e345d78bcf03e642ac13a809f0d4616844e98173083503ce1f680070006014403d851901121b6c3768f450be6106c4488b9f16fa2f0c04f80f302e605dc42f86c49123001c001805100f6022436d8f450be6106c1f686ed0dba07cc4488ba317022f1c04f86a302e603ca448c07b17d642a4438c659171120f66248c2116b202ac5fe45a3800600345e685a3103b10dc37fc87118a9168e6248b87188a19642d1463b9eba17ec001800d00fa01ec5f581c30c761bfc401883d10e22d645d4881d144521c621b84350862317441f8c3a907b01ec00385fb0dfe155c2a8807d0a9615544488871107a3e3a438c8031eba000c02880070386218c8548275103a2eba41ec83d173d200e6108ba3092e30aa37fc07d0dfd1f6632c8bea8c7701ec31d45fb800601f403d80730c76000c03c87d9070201cc1c382bf00a2003403d8beb0cb2)))) (q (q (q (ReplayFast.packedGroup 6 0xf5a5cec31d0fea139a5cdcec303c92e662558608972f087c1ac8e30972b03fc0124b9382aa00925c8c2eb00491cee79b83b90e750b8e171831e97130b7416d8a2e8daf1b5c3b34b8385822e0c1624b8785aa0b6c5384b79875e2de25bfcb7f15bd2e0e0388faa9703076c1ed80450d3d2dfe10f82d31b492df679e8db896f30eb455f42ed85da0e225bbc0e103c92dd60848d3b01ca038c4fb4b69809210525b3c2dd05aa28f25b2c06b04552d8607181e496bf0c241c44b5d82da07725adc76907a92d6629b915a96af0ec40f24b558de6155a5a9c2650c6129ae0bb81e2891b0a0c246875f0e6508461cf821114cf098414b4a538c9e19442e14a37877242ca519c24b215528a601b909892eb179c849422180ae0882448c5f5187921ee1ca91928fbf015c3ef4673806619ca438c391224d21b612690a890cf179c206423380f208ca0bac5d502e9218e2589168817f00ac05f45ed822617b242fc2531721217601c902a837f01747fe4135837e04d2257c3f1095d216e1ca87b290b30edc86f438580da0e12420c03b20bd20fe03290ac907b17a48cc45d38072174a2efc5df04310a3e023828e888b01dc222481d84823d62401c3c30fd913861cd81d88437179410d430d861a1382164c5e705911fd6027901e8fc30e7489a47d98ae645923ebc0790fc11f1628685848f870f0c8bb47b58abe16123d9c567232d1ec62b38fdb232d1dee2bb85350b311dbe2b383d50e06465a3adc7731db60a523a0c1db231e034a0b5c16b03b91bfe1de86b28df33b043f981e3065a1aca2abc5670aad1ba635d85828dcf0dfc1ba82968dbf0e840ec46c58d7e3c2a34bc5830cff143435946378a3e3b72304c4750ac6150a2dcc183078e0d1a2d1c2c1058a029487d4557816a0742149c695167d086e0238293043515562f089848aa300bc2e587c48467184c7888579046607b2284c02d0b9a1f12270c13905e5136602b9014870b113c63342918bca0a4410b42c9809a4022154c4611f89089601d85d7080d088e111822504b2091c6a942259ac208fc6ab422398e631d41208c76841731cc11a8c7083e735446a9823918e906e651f82d514a103ce0e281c701e505d617f820a810b3fa4111407b86520892013c02700f62d6a040cbdf17ce10b45f0407b80f63c3c048800303722f8a03dcf0f176a024c03d808102ea000c003838100d60e1c03382bf121e02140368beb12261f5c3a182c8810b05d4001807b17d619540f9806d010907ce0018067070201ac1c382bf18ae07ca0bacf0f1ed102060ba808100da114c7878c408103009c5ad8be31e1e0e14154808117d60e1c1c087430372000c0358067057e138426c8bd889c3019c5ce44d980d6219c81b8bd6870b02045f442c98592308a154c17508ca2f8a040c027010211a45ad41f3800e243a0dcc1251ed105d60138b5a811b00ec2eb8f42810b3084615806701190206013807b17d60e1c2a88381070a155433186550102181c30182c1010a000c5ad806700d2146c1a8817518ae308a0bac1c313aa28ec5e98a32810b02043038beb0caa198c013807b010a00347b4809116d102163a080851005023624b8ba2810b1d041c383810582000c5b48c57007a07140e3885b10ba0092040cb6517d5009e0138be280ab00747b1402797d6198c03e807b17d60e1c0e08381011a01542158edb14522fa421b843d09b22ec461a8175001a009c02280470a122ef45fd8c3f1e020b142e68ba700a604541538971010a2d5436e86db181e3cac37c86130fc23c34105808109da0c8c0a18179179105d61fa807b17d607040e38c5f1ed2035c607812104da0a4c2fa8ba717f61ecc0168ecd015503ce0fd8047004901565f4808d17d607040e380f300aa009c017802d03e6035c15486c480ab03cc0468beb00aa05d40dc860917d60fd462f80490cb230da0dcc08d01e601540ba83f500f606e462f8049008e307c270810f022a3bcc5d341b9811a03cc02a817500f62fac0e281c703723cd41548d9918b2308c60985cd0b4506e6607855700ae307c5d3811503720222154c5e320e906e660f8c570b7105d65f580af00f606e40e081c7001a014403c807301ae3da431b8293021e1fd45fd8089181e0aa45d3405581e6023403d8beb0382071c1fd805502ea003402880730c6e19647b480d7021e09b4149808918b62fdc53585b88c6f308c31b8c1282eb01545f581750c13196460980570c1201ec2fa87d9189618de5d5811510b21ed2304c67f17d505d602a85cb07f603cc1fa808d00f60e1c1c082c102ea302c6118c2b00ae18240228bbb0ede30942258f0110f628da304c07b038a07040e38f69004a035c08781fb04da316c5fb41758aae315c0ba80530b7217ee08a80888b731b6c1a7810b0fa640544364175974205d42d1c0570f71155e03e80db1de605d408781210bde304c02b8c3880ab03cc1fa808d00f2317c02285a3021e2f6408a80551de62e6202ac5b9021e184c03c807b022a05d42ab85ef0fa63e341a784c701163bcc02a45b987ea317c023804500f216e42fd8609184604545d54609821e01ec0e0863701aa09b43048053022a1dbc6124609973e3bfc5d645fb977604545cc45a380f603cc1fa8c5f011a011c376807900fa070400086dd1e56168c2dc87d91b3202ac13690948b4701e41c383810b46) (ReplayFast.packedGroup 6 0x243616682d112193d6e16982cb123d2eee3f98ec104c20f145dd4f5990b61c0c6084f538b7e16b43464711829a1c446284f5185ce38da7a7c187044e0d327a6cf7d217e075279ec16103b93cee0ec868c90c715c4431471b81161c6c7a14f33819a05740ea4f2d99d631fc0888d3a9827003c6094f25a19644c43524e219a1631ac1238d1a86770ed419d4c1b81ca388219cc3b70d2a306c7b883389e4715bc3554f1f87263c7a753d15502a63a9c8bd4f1f8aca435a788c20514c925ae0dd81bd12d51f263e4885898e305dc1b942f783760bdc63881d29e1f0d6c59b416b8ae20e94066816a9e1b0edc60d4f0b9e3e43fa780c5791f2531561e28c549dff368c77dd0cb22621a9a779c0af1de13b761028d94988f0b9c6234ed9855a38ea182c38b06093abe1c5838d14f93a9e8c781009cdb3bc48c787410d3e462a71bc25f07221b32710c64d21fd37062d98f989b5b0e6c8024cb3896232ca5ebcbd716c13076010801b183935a61d383889ac7179c3464c478726311c62841038042006c0814d57803e00640834d538c8631143534c81966e320458e4b5b87662d6a667cd691cda04546674d51803e00440684d359d821fcc5dd4bd9871e2f62659c52f09c9311e0a68c46994b00f40684c9f85de0d2a648c3c3191f0e641f24c8186aa2c0a63ec0d519d531de33c869c86071a041814c7386ee0d2a0cac3c7032931c617d82f9201e09f217bc39105ed319633c91810d391ece1e186c486e30b9c15987b285ef1c0438387550e620dc417b827c97d3060c7de4373876e1a547b9885884df09bc1b945b9a2f6060c5f485b898c7089c15f4c5f85de0e2262ec2611dce316e14b8c59808e177a62bc17d0969315676087f317820e0c5dd430384060c0a628c3930aca05340e74c4f875a0f525ddc3bd177529ae1da8a6a989b1bcc0e74c4b809e4092388c7050e9a0c0219dc17706761c440f14c4987820f82623cefb0609311614d82971883011c8214c3f8042004c0684bf5808e011418c405597ea30dc02a4c3d963a30ee34a8b508fd31fa442d4c0998121d8261cc2670e8130de1e086c4986b005c00680d2832306443804c33876e1be43804c2f877a078a615c3a30d1615bc3564c29877a1be2613c3bd03c9309660780410631308e1d683d098430b645274b5b96b61ad260fc1ff03fa0b0219bc711066d30760829190981f0c64607821698371a5435b41918fe60644323913c83230ed40de8ec10fe6079419880db0eaa0974162418d832206340124c17982a01d415f4331876e1bfc19881e2982b0b1415f860d1f55304e0068106862b0c543ec405580aa0d8c5fa4c11871a0f5a0e5cc0f21360c6202ac1cb00aa1ae456f917515552f061de8ec10fe62f02607c3190bd20c6a02ac05507ce2cda606c3bb01ca302e326847521a12e1e5c38acb05aa0b3c5494c098fe61bfa0f8c3bb01ca0aba0cac579032a07c25d5cbab04f9301e1e18ebc980b094471b4be997d20d2a600cc9f191e09446524be797ce32046d382471b9d2ffe072811a862b0c548aa4bfd8e060f525bfcb7f1c42443c6584b7f96fe091c1298e108397072c5fac055166d2f460c3912286170e0c185829696cf2d9c52782d315952ede6598e3b0472388a184c39f06122fd25bfcc91047632720e5c6c503960dfc1ee8643073e120624086a683973bac0e54b77873e083c5db468987860f8a0e5c39f17a2072a18bc39f0d12191435341cb94422dfc0de839f021e1afc32185fd07c243b4353837f07560efc14b829b157e29241078317210e03845bb82d31ed634d438b8d630396356a5bfc32316fe08b488986070d7e190c33441cd816a07325fdc54f018a02b25fcc64d1a912dfe5bf8a648c830ef43204bf785d20d1a5fac28b07112fb6068829497d7369469d82ad1b812fa63088071045d2f0e1de885902ee2f0a5f3cbe7048a090c6454be79b5a096c63e464184c20afc77680db0c8e19040f24bd187860f7a5e6c06b1f55190675f913c842319041084bb7819a0a525aec57116b92c5e8a68f0d045601d428b4055858e0152240c313052d072e58b8b110ac6130c240854280ab01545c489d100aa072a5bac68f0dfd072e08780d51d5e33aa02acbcd00aa0d4c1d98bd080ab01540b1810f0c86072c6d9903d17523da438441cb80aa072c174864307462fac0e181830b720f1c1a581fd071218441329091003a01c48c281f10a8a1ab20e5c14107662ea45f389d1071e3f6c0e5405597d22edc1d18be905d20c6c344868500aa2dd25f5c3b313a22b7c5a58a21071e2f5c5bb4b75821e2dd25f4c3b317522f464e88b4b071e2f425f3c9d1016a2d2a5f0c63305052f6e5b080e321612f665d0855697af1fa42ab4bd5816633aa5e9c3ad17a33f6c2ab40558386060c2dc83c707120d2c308826500aa08ba5e7c38f0aad2f3616e8a649797068c0f64bc99d822f1e1d88b6096b72d6c3ff4bc58312107c28b4bc39d7e078a5e0c6ff217a078a5dfc6f305b62ef63b183d6977744f479181e49773036c1624bb797b21c223f3c1810fcd2ed6033809a97630b545d84bb382f612d2034c06901352ec60848d3a975f14bc2588f7e972b07141758ed8820304045ca4bad81c20ee40f24bab8e621c1a5d4ca6506b22c725d3c20f1ed52e9616a8d3a974705640b4802497431c0c1eb4b9f9d86)) (q (ReplayFast.packedGroup 6 0x244c698405f8a0a12847f684a701aa33ac32e86590cbe017c2948921008610443d585c51a56344c2f989828f573fb449087730b8e1eac67f8ffb130709043e8492199e210bc67747ab8b8e3fb412682770f56343c2fa87d08f5717cc21987ab1a221f463ea881c8f5716240d081eb1252038c4f5452999be10bc2198cdd19c230642c786a480bf129c06a84a100be09342e685290bea021430c8ce30f9e09dc79589828a5317341268d131a1e09dc2f990311305017e250805f1a26338c68480850ee6172c693405f8b8e017c6878cdf010b0174042405f99b2171c02f8ce9010b090415180848a0b12847f684a701aa33ac32c865f0a0a2e145c58a2719ce17cc06a824d0b9a18643e787cd0fa23c147958f450f56260c13b8b8f19c6017c20d84930a5200ec203906b108114a62be89211a4e34c4021840f097a14a24c1ca971306081c7a1808d08ea159c1c9803721aa1222513cb851a56340c13b824d144d2e2e5c6843308722e2c6904b8d99e210bc4908d231717010c208840f0bce15a43524b8580d6328a490c921008633ba490c535081e33ba489c0430a6a103a282d007057643d408444d7894e03546758d07094e035432e86590942191c26b80590a0a248412c85f31226045467b8b8519d1244e12c8912970b171c44880850f9a0b3c7a28f8d1ec12486253865d0c5f035467a4505886e33d226bc4a701aa1974250892119e2182c7aa8421002e00342ba862f170a2e342828d2f0876135c69245058b1e14125c2c43d087e2e2c2c7852b081e2e142824b8b8aea348c5c584d7881e104426b89458bce3b12490c4a701aa19642508d1f12421f844a282d71225347e08a8cf1214e3362683c4a701aa128478e8cf1094e035467584a1094e197c32c865d01aa341c67a8d1f022a1f8c66c4f8d952e260c23a856721fe06ec3c686f30f061bd40e6848909563e3268fc4371225341e8498d1b049609546838d1f107a400a849c25919d5424635d911c8e8b172c3a240858bea0212844c6bb0dd2123c627508587623bda841c0e31f3942062bb83c303d9175601785cf080d083601b85d504191c6e13b824b0e350c4e1898c40a0f708dc71d4fd3805208fc7e94c53805a314a7b0c5ff1ec11b1e24280350d8e3ec2743cd991d0e35f617f8d7c97432e8475547c58f8a447273ece7d18c141de1fe8a56a0eb1e942c050739fca1602838c6c10d513b162b4852b1d8941b6174835f21f9417e1cc862ca0b3158447d505786aa0f4a7dcc6050841397e1dd86969cb7397c21e84371cb539c6116822b0b4e425a723c213042a00342d38faa97d30d845f441cd8ace07325acc57116b1142612985089767055c5d9477b877643aa1c3c5690ef505d601b817486f70e1c013863306f60a6a051c065014538d601d90708b47307c2d1475d876e1d723fdc3bd0ff5291e0b88a469ad70fac7dc47b1872a1ec26afc3b7156d2ff61c78bfc8a1f143c2c14d559c6a35546b582a51abd38d67238e711c693f261ca81d09ee3005c00680d69e5b270429189ce85270a4c5864bfd97fa0742175c15505d53a0e0708f709cfb005c00680ce9c5b1efc2c24c6f9e5a38b4637811719b132de7e48d42996b32d42178cb69cbf397c2188e6499a339f42188e82997f3a2c65f4cc5871e3bda65fccbf198a3342655ccb1195610bc656505187461ab233fc67f0b09413e2428db4a09b12146794fc783f63f1a5d3c39f052e2e9c14d50498ae61ab281cc53708e140de1d9851096bb0e845ae476f872a1dba819c64318552e8e5d183daa05f0fe42df85b50d3a146a74dc0af1d270e3c0e84e8b9d163a4c2188e9a9f8f07fc14b4cc5885e3312745c437087a3a2a7aec55f0aba2c9a569c55f0aba2b4a4ebc9d71eba0b747e34f5d9eba23f2815c633004d0bae25c82eaa04b40944c082d512f9409616d82cf131d25462af855d12a1407e2b98b80a02b1a5459a500f9d863042804c859160d3ff62b0855f0aba270a7f4ca1d0a3e287a185c39f061523462af855d11a13f861ca82d70f613f7e05a895c90133f6c40482cd10093f6e16d82d510dd11ee2f2847a85d70bac81c4fcf97ea03427e4cdb9022a321a7e3c8ff05ae275a7e2cb2d152a216c4df4b93808a2e4a7e1c0d7025d3dce379885a9d433a54750843719952da62f18b689c8b28447b989da9c5b04540898c689c4f000c2ac4e1980da328e020809a850f0a1c0f14c99816e02cc4b24b9b87622e6a5afc04117690c3e1878b5e9803326470b8ca30476094c6004e179932096c1228c009947324c1238e12993332646518237049e3002651ce3d047232e264cce271c32090c64c4c979c5a325c11d82531945325e64b82471c2d38b67168cd1047239127dfc38306f20c7a7b4cf6916693ef6330846c9f5f0bac0aa813e9f53061429985129f4b01bc0388bf69ebb0b6c4e94911846e3652486c90d12212e467748b9107113d6e036812c9b5f0a9c1518dae946b1e242c24a25a32a255a495c57d202524464958f5b12222892495ca69146a0b644954e47854e0a8c723490d9eba2432738c2ad1ce13e761d88f998b0a1c340f24f8f814a00f406949d793ae278c16c89069eff2ccc2928b249ee70d645024f7187720daa488c2cb059e24427b4c51f16653d8e2a3813e92330ec41b5490d921a246416b890e9ebb0b6c16a82dd1445) (ReplayFast.packedGroup 6 0xecc35a87fd0e2a22a4613855f109d0aae323884b115216d42dd865301960aec07e80db0542043c1cb8647093a13d489b85ad07ea00546f18db91b5201942ff873f05720aaa27ac84711723c2c613449d8b6a16ec32980cb057a0aec07e839707ea00541f98023013211b4097865b01ae1dc442390930c810ae62da85ad046a09343128e42855708646cc40cb8b6a16ec32983970c8e04ac096809905560dd41d583c10572032c42590930a21032e2d6801507e6032c0ec821711a2366445488b510c2397411a8e3e855716d42dd8653072e04ac09686470b5a00541f98023093a22f410b80d709ea366443185451dae234415588a9113a2184102887685573fdc0d282aa916b22ec45a48bd825604b404c85b50b5a00740658261109630545f188a9116a1894835449d8b6a16ec3298397025604b424e80990afa15ec83188bd09e92f8e1b08eea917b16d42dd8653072e04b432383f51bc62f8c81788a98d7640da27ac01500463bd406b449d803a005401183c91aea45ec0f48545182a06641bc82611da5126628e8d1c872f197c32c909b212a191c1cb83bd0a210e5e1cb865f0cb2426c84a8647206e14442c288b9108e0dbc1db87bd0f7e22a43f9878b0d6211d424e84990dea036c27a81951179146e2a2851a872f428c1cb9096a147428c32f86592136425432385110b0a0ef43df86f311ae21546d6883b10b6328c44450a3a12a42663239098a13743b4425509991ae231c2af9036a12f197c2dd85b521ca194a717ce231c5e090470d5095a0fe424e35d88c6a0ff16ec2da8c370ca541c616c82051a01162e07e858a9aeb03f476344dd8fb213748aa430f861e08625f1c39917c635d2826c3af07ad37ce6ea904d1be535d66ba82311dd541b68b6885a96ab2d543df506b87ea0fcc6ea8de3085e37c2831c55b1096070477050458ac20e3c8425031a0ea3142817c8bd083222d2419c5610aba20ca810c7870f813dce16b8c109e47123c1ea4cdd9ee61efa651c3a70d4e190c7918f52915b129404c812c9143215479b889a911f337465148798e1a3cda3ddc5610f751c3638685808ee31dc400a80230132323c7e1484b8ac2157c41743158d7e1f6434090ed0c8615cc1d485ad0b7e008c8aa8d070e82050436283e71b5a0eac1df8353062a3ecc6908d1d10f2223c45688a110960e4412f82e7037a428a803c3f50af206148c1902e99a315cc1d48cd121d91a9e1d386430d4d3fee1d390f89fbb0ebc1e84fa9840a0b5c70e4cd18c861d023cecc510f3a134265accb519a232e239dc25f01e21cea7d3c3fd1ba93e6e2b78f8d8d7e3a36321914094cf190c5334e7b872e3a3265accb5086e10f473d4f5586c60f9a7a5c5791f513c5e1f983f90ade138a77ac1c10ae63b82766c703039d3a36174835d06353a2e42d87a50b0d3a161dd850e9cd705c434785169ccf1a3c848450d8a1a15fa68ec3f507e6129468e4e5b8376238c44488d711ba387e255885b1bdb1c2c3044823a21a208a6eecd23094234a635e859c87ef15ac1fb83f91a511fee23a87fa9a53070c6944d8589de36126e7c5750a25348e4668d219a463484219842d085616d42d683f30c4a37626e4ce671c3e09ec68b4d8386fe0a526bac3c11e9534861f98d2107ea374a690cd23085a10e41fa8d211bcd0f3e1e78db69ae337241e78db49a6315dc2b68598922717444894d2f84ee0232694c5770ab1349e1e49176917722e41fe88ba9a4b15141ed4d2387ea379421585b50b5a18941f98dfb085e375a660ce8b086a10fc21d8e8c97e710b42198cc08e37208c05a887e8b2310e4663458d9bae37942188c888b170f24763408187ea0fcc2c58bf30101162e38d83f707f21634691858b0b221562691c3f51a4233d22c6c3f707f216342c985588e371c6c1fa8ded085a2fcc7004d21885616d42d686249a2707dc0fc86cc8987130c3ac4bf397e62f8c6898df89a3f038c6134d1d813211aa5efc0b521b51c6e68e871b07e616342c98bdf1dc134761f98dd49a2716442c58ee09a231c143cc84ce9a1f0ecc1ea4bf38b2a2fcc2c4858f1dc11c6e1f98de08813132c20445f18ba21c6a19fc5f108723bd219ec33f067934362e686189a133c5c1e288729a0f0e6c8724cab9cb632aa67fc68b20d900d62e7803499eb33d46f744ef89de360c2798dea89df13c42778d88899313246b884c51ae9132626484c71bb933761268cdc99eb37c42198de299cb15a42cb4ce399c636f41288db299c709341248dce99bb328c1288e4e99473a141248e6a983300ec20344d78ad6135a5c7c4bd210d248615284d8806b00d44904b8d89221d625c5c0591fb92d7e0918b5e952f012c8314a278b9610f47d3498380e6041a3bec77d1ec11eae3e9834f0f55248624284048f5710f483f462f8b8e185a2e2c453208914a62d3869a8a0b17fc11a81bf1d9a023226bc39d20e1017e32e805f094e18ba02fc4d7094e035463484a701aa33ac32c84a11fda141402f8067204214a42e28d2b1a26349c12085cb0f5517162e380d50a5217141208cf10f57019c2f986190f9a3e6c0078bb48b8b0354674452980ce408429485c51a1e10bc68645c58b8a33c42fa82410b8e10bc3ea87aa922709dc7a147ab8bea09040d081ab19ca411c68e45c58b8a10bc2198d228b8b348421c8d288a5334ac21784331a4e))) (q (q (ReplayFast.packedGroup 6 0x548c2415b802a056a43bc015223121ae00a8f6490c300547894721802a1c822e1c0150b85009600a80248d4317d402b824f005a022c2e686a090ab048c5da484f809640a2425c84b190a10b4641484b887610d46e9483b8d7a13748854407880a456420348338086103a40cd00b069608aa408c7f30ef51fc60228e348fd31da437cc355189d1ac686685128b7f29e44cf80bb15e916d63038bcc8b5b015c629451b8be634321fcc5cf007609dc8d842df82260b7a1fbc38f0ac245b40e843f5802a0f1413082e90e122e540e3837b17ea00947d28c6285bf093413a82de8503081414043f3802a031c3f842ab96d2358c3564217a09e33aa079c0150bca2612065c01501e6000a05ec6bb165900761ad82d707b1005600e85ad017a085c15583f30d1e0fdc06587e90766005447486bb07ea0fe446e855d050e05c428d8ed6817b085c15583f30d1e0fdc3f483b3002a23a435d80bd1066160c14387bd0f8e05c47608769114220ec24c88010df222ca1f9c0cb003a16d210bc0cb0fd20ecc00a88e90d760fcc84886970ffa1e2410b886310d50aae065801d055616d62978d2285571a3c155801511d21fa445988dd114e157424ec38b06aa4222155c0cb07ea062c28b852f0556127227dc77b1d7e3cda24ec7e90766005447486bb11ba226c2ae881e8557032c1fa818b0a2e14bc1fb87e90766005447486bb11ba229c2ae838b0b061ef43e38769055512661af9040819702f442a87e9002a23a435d80cb21221ff43c488e30b0e007400a88e90a462332065c8e3003a005447487e90d76233429180cb109e2462065c0cb002a23a400e88cd0a461fa41d986bb01e2161c44d87bd0f8e2eec3b48889071a0aae1ea802386a6315200ec7e9002a23a435d849d003a347424c853711a20fdc48c80db05550076011801d017a21da24ec01511d21fa435d83f5094a12742c287bd1d821fcc27d853310460fda27dc7e9002a23a435d83f71d5213ec841881089f71fa400a88e921220ecc35d84f322d6206224ec01511d20fcc1fc88d116b2212a1fbc0bd10a90c3e27d8de4842f005446888e881030b6c60840159bba14d4358801507e6008c46e88cd010221fc41d910d01ae222446b83fd017633ba05ec217017a23a429a8ddc817b070c10b856f1dc215e43f4849d0ac20fdc05e85b5003a00542df86bb07661ba4423830f0d2e1ef43df83530d3614dc06587f30de61dec1e3818306963aac44d838302820b1407e88b4893b127441d43f7893a0fdc41d449da256085a1fbc7e90d761474187c7e9042e34841d9838f1e2e23340a08ba1061e347440c430f90c21fa210bc21707ee23a4849830e862b0f1c0c1835f20b50c3e44e83f711d220cc8038315078e3b440c18545107623a441983150fd20ecc18785830f8e1da43df86f30f7a16d42df869b03760e3c4238eab03a20f5c1a981410696416c0d881ad05ca0ddc7a9853b01321d5435682710c86127245ac09b03590c563f483b3061e0c5244ec3f711d2085c849889d07ee23a480383f5116a0c3c6f248b5a00e238c1fb88e9113a237405e855d0a3e12ac6fe8be50922403244ec3f7200e14ec8aa81a7075215cc16383f507e63d4c3ec86ad0cca3ef23ccc0fd22f51e163cc878490ff1ae48ab856d0a6a3d4c8b246b18a7237721b7c4ab0aba15fc3de87f30f3e1acc35884fd06de2e3243bc105055521ae42586e890c30b74435484f8abe235a423c5610dd2123c400482f8f7e160a414c3c91e29208e76087f31d5239ac848481f8c9a143a407c3c921a5203648c8f7b054e143a403c5790b1520061c78d0e8d8f37d43638de28fd3085c463461f81b6187a1aec3bf06b91dc66b38ed91cf11cfe1e08eec855b359471c82ad1ced187e6d78bea842f085c35f8f55194516b628e8d2286bb0d7482d42b58c3e0ad4124824d046a38f215ac2b5046e3012187c8dd0a3e238a10bc30f0f8600542d682170b6a16fc34d873f0ee2032c6d08db110d608d46e2477186c2060c1a6473f878616d400e8fab06c2060c320430f861e30dc46b88191112226c51b88548e3734d4765431581961a5a187c30f0d7e1f0c2da83f5003a00542df802321820f9c34e8315186e035c08681270356067c28b430f8b6a16fc34d839d0d7e30dc316900501960c3a363c4971a851906639862c8b771fa461344f585b2346224ec71b100d0e5e2e786c686cf0eec32680e521d10c3e00e8023021a02f41fa8deb1c160af624b8d4a85570aac1fa8de28557350c05e84971be9032e459869511c502f606588e9055615b46ee85ad0b7e443477a83a90d7a43b42c483db0d52195405e8fb31b32338c43542ab8556032c4748ddd0a7214d429884a70b6a16b400a8023221a035c0958625042e396c3f18d9d103d0ae67098e1d047e324a15ace3104763942155c023002a034406588e905560ad440788010176443440342b5819623a415a882f0166443443f42b5819623a405a80b710450aae6ee8cf30b1e16245bd8ee08197191c15a884b1152191c065907f05560ad442588b91052424c288858506ce2d5215ad07f21260ad2155c80f0556203215ac31521310aae2af88a88197043c1cb86470b7616d432982a10196036c07e82bb056a0af415581c1057216b41fa80151bc636e46d480650bfe1cfc11a823d1b320c3c6e642b98d76) (ReplayFast.packedGroup 6 0xbbc178887701e52df61e28261057e089c1d38b7d10ee071462f4b7d874e0f14130837b00fe03ca533c38f1b8501ee1aa8a7880c3018403d4a478a5e314a204c039081128d621a8bf29467015c7e9462f8bde18ba46ec05711b9231e2bc8b90905720ac46342ff874633fa106c2ff04190bde2278fec814708d40514245872a0bda03dc24500f5261610e8a46916b0e8445a4971806628ca45fc3531c2d22561df86c4911b157c52e488b87620202442cc5512e12206791858290fb26143de4103874e040a1b8c3711ada0a8c7254835910a20d41d38fc6906b190c4424825984e0a9c89e461f8c3e28d2410c0611f2e382c7c28e029037159c5fe423b83fa32a440d8e3b047639d240dc235049a3922404ccbb00050a761aa82e70609006e00d83a90ae6043c01087410207190c7e3401b96fa040c087801303f6008400d80d1019e0a7441b8ceb03f6043c0098021019e20dc673880905b609dc45b887b104d2026410887d10ea159c5e786bb22d90a7608780130042033c45f883511020b6c5ea40d1874e299a00dc10f002600840688b7d02060a7440d801b112a0394446882511163f6c1d686bb10112256072889480370a74087801b004220dc0838cd8853b07fc0fd83a70c860a725bec10f00422df45f6800296fb1afc1ce85731d1a1d0251acd391a920a9469d48e3816a238a459c38f17411eee16780e50f7520262b08cc487030ecc1c045c18de61efc3da45bd8726155a1c0c6bb1ded040e08780210ad6040c1d4910d0e810b062d785c122ae3cea0f7c0b722bd04f625d90c8820730fc35e910d146a15ac087801b004204f41c086a90d4a040c2cd857719d1040e08781fd03fe006c01086590582041c0f781028703043c51a8c3f027a0e0435e910d0b5e07f400d85c100421a341c38105183a040e0818c6310110e06886801303fe006c01083a319c622ca09ed10d10361af42b5810f0b7a07f400d802106ea1aac354847f027a0f2408283cb0b360e042ce43cb8cb20b0a1c0c58916f904f61c0801b0042041c1e58fef22f215dc1c3813c987f28d40ff81fb073a0a540014a35821e30fa471cbad01c242c2451cca10476331a44cc38f0ace073a42bc0b318d51e76255879c90a3328c67b8c9310ae339a19ac56107aa28d43b34319859a1ec2100c57303ad000e42883630b82000c1df85b70d3a228c42883c106ea08040fd831919de2264434432b993a0cd41958d8c866b0cd44718e30993b395c4718d8e913307f40fd8899043e384471c8e31065a093c6c58199193933be00183c11132221416588689147228c00148af83fa07ec711907b1cb1228e1df88ae90a3000c45183c310a1228e00188a307822262451cd0b00060efc45780030756228c0de8cee9a17000c1d5870f03ca0f042de85b703fa194c30f41e78c9a03c40f34cf3840a0b2c7114cef85ce38dc44243718c8e1dc415382a51ab10ace15990d881af097c1b84003802607fc00d820100420e74415838901ae000a635c1fd03f6342c63582391a01326e64d823f1c3532a60fe81fb1c5d0ae615c8ca9047238c2674c10516f9338e009801b004207040678002997707fc10083991f8e40ac1c44bed8732004c0ff81fb00422fb2639c77b10973adc7a4458d9096163219dc69506752dc60de8b708ff7158c3fd4bf98ac62dc623a906890df1b345b8485784ee33aa415c1c107523ba2404cce919b233ac40482a31119206e415810f1036215c5fc835310dd2fe642b8bf900260084069481b90d2206c16c8911922231ca5fcc1fd03f6339c674823719d9206e434810f06460b6464241038b7a16dc329810f0206206c5fc88249057221405980b7015e20aa5cdcb9b07b1328e6498d9f04ea36fa649c27b04f23652415cef11055206e071881a90df043c0fe832318e6321416e886f17d221d2642c1fd1b4a07ec6ca81fd1b3a004c00d823918fe067c0d5809b2032405c6c08dbb085606946db8db500c213c46b785d71ad521be08782dd05a621d443783c1183931ce0fe81fb1b2e369c11a8db2922307f40fd89111b4920de41b8c6381662212623c355188d314e345903a989f2fcc65d4c1f858a307c0804c198cae168a602c017001a0342601c3c3218d2fd660181e286370ba41af831a97d7159c05a8bfc8a8312242a084ce97cb0ebc1668f58973f0ec416a8b9f17591fb61e487ec97c726143804bbf8abe42125ddc3c901fa07a25dac2cd1e912e8e36c8d1e8ff706f43fd4803873615b485b880307b52e4e0578118972312e40c78514971b3adc4004b7b8ac21ba2401d081008a200a5acc38f01662efc7e448e98d7623a25aac51f095616047f284d081e7098478a82bf1dce03cc14a4a79871e3b344004a5387461aa24c2cec11e6d23a61d986968f3b15940a6879c91c70cb41948e388657363c1958d8a91bb08fc7cb4045814a011400a48d788760002468cec7119b0dd40ed48c78ad615dc1d483db216e463c3f681ed014a00522aac6830aa922f62eb84c7183117ee02985fa917701cc79448b98aba160a34fc1210d3d179e0248b69082a179c3564015802a3b2245ac015174522ce00a8b90914f00545c9418d802a06323f3c0150fcd228600a8ea68203005408045a3802a168a2aac0150aa9227600a9120913700545294193802a064a0b2c01502c9222600a918690ff)) (q (ReplayFast.packedGroup 6 0x1f4c7a2834f09be125c0028d890156352a0bac03308ae37da055c04519f5026e2218032807709646e240338056013404d82e11bfe0aec0ba80ab00563b3c70785c9065200ac7678e0f05fa4174103803319f63b6c01d8dc486533cac3e787b704390b86365802a857736c401582bb09b641e416fc0651b410aee6d8802b02ea02ac6ff82df087e10cc6468deb1bee1d0c17b8e091c1618bc3e6810b1f6e06646c441758056374415d81751b410aee6e882bb191a01946d882df086e087216fc0ab14b10aee0d2802a854701946d840ab805602ac6e881751b42094c150c1a5191905d62f58a96815700ac0268251013736842f5907902ce0862015c02b1b89013e78e8db0806f095c151402b806e02fc0158328806f32340278e0504b200ac6d08037069e1f4c1708772806f013c7028259005636846bb8df710ca1dcc6f5842b171500ae0158d4b009e38146bb8037049a026c1998e0902ea1f3c7958b63015633ec13680490d3e37da0bacc8d1c0a093415081751bd50a860168db11c0a093430982a105be184c15d862b0ca50cce646802d1b623814126803712263cac3e781751bd6184c1508d0d0bde0232150c42b064105d621b851a813700b46d88e05049a026c79587cf02ea0a846f5417580e21b2204dc24d16c602ac7c58cfa8057026c0158c8d017f116c6fb402b813610ac0158da1005a36c40278e05049a35dc01b8053022a17ec43680bf0dba0d3c67d8e091e561f4c5b481751c1e155416fce0b0bde343204dc02b1b4200b46d8804f1c0a09346bb8037013638244898f2b0f9e013c702821d054317342f98616817f013c702802b1b4209346bb803712261c7c1a7802d1b6217ec05f885f087e36246f584451bfd026e0158da1005a36c40278e051aee00dc04d82a71c16183415085e32172104204dc02d1b620b7c67d809b043b3c746f5409b8be609342e68edb1c1246a4489402b9aee17ac04d8031005633ec6468df708b63ed204dc09b191a37dc22d87728137013c7028773013605462218dea8137045428384970a31013e6bb821d1a96371404d8deb088e0aa4646802b022a41846d8802d047e368402787a920f201dc25e8d89026202fc36e86f702a2177a04dcdc51bee41bc22c8cfb066636c47818773191a36843a3809b1bfd0cce22c802d06531dcc6d042a38356374210ec21d1b4237dc22c8772843b01946d88dc51bee41bc829845919f637ac3a38dff0136323402188548137092c21a8673080502363f18e0a80cb00b46e2403b84ee3822016c02d191a01946f5803b1bbe0aa470285f50b9a08d404687d11a9502360168c8d00ca37ac01d8ddf0086112419085a7082100ee0168c8d011a352c6fb8123011a352c01d802d191a01946f5823520a60bdc7028e0b013602ac38c8f2b02161f3c4108fd51b1210e42e28dfe813709b413a8f8f19f502360328deb005a3234036832919f600f4046810f1bee113c04d408d9bee00b4646832919f6017415180db07f601946f58235043a113c17b81251c160b0c7cb892d0e4a3cac046826d125e03541fe893110c63f62194c05d005a32340328deb046a3f0438c810b1f2e37dc051c2f71c1500b61fc8e050146377c01680651bd60ca419943f98146377c2eb80570bea10f41fc87b90a333824282ce0b0cb237da051c05700ca37ac11a80a31c0a17d42828f97103a382c6a590a70887110c6fb4505805a1c940858f2b0efa2d8c489842b19f63b6c70443339a96414c6fb40a3814637da194c2a3046a0ca44898e090666381426cc6631bed0cce11a85f5087a1364085877c8653015c38c810b1f2e20747058e05041319746fb40a380ca37ac8298d4b046a0aa48378c6f19f609d40df805d0e45019611a8065014608241948c8d086237dc6ef906f19f609d408b865d0e46382a194c209014617fc11a83291bbe00ec2168df71bfe06ac6e883330e4a3cac48984038cc63822199d04703423622194cf03014508260518065046a14146468df70652377c3a1906f1c1233ec10484030e310ca60518505191a37dc2338417046a0ca4199819f1ba1141605180651bee141467d8971022e17442d68e090caa382a282c02d014608d48378ddf0bae141436d87190bf63d0c6a5826d0e891416032840382163e5c0dfc65d1c15028e70281bf0bfe37dc5b580a2837f38142ff8235085610dc2178c8d1bee377c20180a30086026c5b180670e32352c08581be8147381467d80a3085610dc2178433191a377c6ff8403007a026c6028c35211615c41d284db07b5028e67d85cd0bfe019411a8bef0a0a3234016877d0216146426c8d4b05420484052810700de3624051808a8efb17343e686188a0b173411a8fff09ef042c825881d1a95100e2ff8235024a048c67d8d4b04ea00cc0df85050e4a377c7958f0301563812199c1991aee100c0d08dfe865337ac11a8329035637fc28b84ef14a90ca66c485d7046a2fbc6e8877706521c943be8f051e5613dc11288411a5e0ccc5fc45ad8b5a3d5c46e47458d3e04848c780d4853f17cc3a2829f0f9a35dc7a2819909be3622629c00d1e5130fe1d49048983b176c2ec86a497e70d842cf48cd83d607a42a288cc97db10ec8524bd582620cb40bc4b6b849a2daa5d0c0c310ee059462b4b91838a21dc1bd4b7d878a46445be488f911e3662079c3c506ee) (ReplayFast.packedGroup 6 0x2d9415b8d4a805300140148e04807337140028e0517e20964120824d04ae32346d88da11ba2010414882308067001470280011bbe371412c8241049a095c6468db11b4237440198cfb0bda0e5c0468d4a80670fa4707801517e20a3c1188e0b006637ac2278df68067001470285ef002a00046ef8df708ca37fc0cf84c5203a362200ac0051c0a0054646803b006637143e9834f0f9a042c01c8deb0002377c00a8c8d005e001470285fb1a96429c1908e0b0c2624846d840398002377c00a8c8d000a154470240338002377c0028e050b963ddc30d8deb005b001470285f5009d005652c80051c0a0054015cda1049a371200ac015000a38140008dc504ae00dc6e88dff07d2067c0d284ef09ce132428b8b3a802b013c0028e05002a00a61208dc4802b005470480051c0a00046ef85cb1b8a00a46f58b6d0a0900a60328da11b8a01040148d4b10aa37da014c0011bbe001470285cb00ba37dc3dc80a2802b001470285f50002377c2e586190f9e3c1401a8cfb002a37ac1c28df6802b00046ef80051c0a17d42e586190f9e3c1401a8cfb0f9a13dc6e24005800a36c416f80290c02382c00a8c8d0f5a37ac0208df708ce215415e4029a0aa00540158c8c802b00146d880011bbe0054218843b1bd637fc6e2802d08a2368200ac0051b6200546e288dd0412382a00ac0051b620b7c393834f0e4a3c140028db1002a37440008ddf20ca35dc2e98e0f062633ec5198dc4802b00146d880570002377c0178243005200543708726805300046ef802f000a36c4218843b1bd637fc6fb8f8720a600a46c44015800a36c412180570002377c0178fcd002a37ac0198d8900ee3c246fb4033802a37ac0028db10002377c0178df720a600a66e282211a9500560028db10486015c0008ddf005e00543bf86e3011500560028db104863e44192883f0eee00a46d08f61002a382432a8e0b11ba371200ac0570002377c01781f50b9e175420280150dba1f7a00ac4751b1207ec0008ddf07d62fbc25583ff0ac61e4c369850110ba35dc019804b0d46027407580151a9500ce25681350c1100a615180059b8a00fc6d080331bee00a464680011bbe00146bb8039022a352c8298deb086201642f88402807f00cc0148c8d17e2371408b811519f6352c0238071205100ce0148c8d0002377c0028d77007237140198d4b00a600fc3ba86e304e6021c1258431087636846f584511bfd00fe6e28df7080600a464680331a96014c6fb80051aee181c0008ddf17e2173c84e8dff08c63e2470784090ba628a424284311b4233ec6f5804700f240a2019cdf7005232340008ddf000a35dc01c8bf100e21f8c8298e0b1bd610c402c84d91c1217c41cb8da119f6011c8144029800a35dc3038bf1206a36840148cfb0066352c6fb84670cc638246e2827b0002377c242803901421bac38f8f89041a383a019c02919f600046ef8bf1206a36842eb8607000a35dc3f18dc51c1637dc23386631c1212147d887dd029e3e242048e0e805301ac6fb846718cd00166fb80290002377c5f88085191a00bc019842b08c611346ff8deb09de016479f80751ba2213c0028da101161b74795806080670214646802909da2fc43eb8deb006636844278071007e352a042c02909da069c1978dff033213ba014c02920ca36846fb8033054101860008ddf0cc63714704824b1a5d00ce0008ddf0bae198c704865d1c163714313824b04ee34bc38e87db0c6900a66fb80291a9600cc10e803f892e06fa014c029191a37440008ddf17e201c43f1884f1b8a382c0028da11bee414c3318deb1c1210c402c85f91a5e3d1c20d4033806637ac2268df6806700a46468059085637440008ddf17e2001401980710fc6213c6e28e0b1b4217e42eb841b12e21de46fb8cfb1e5604843f840339a9637dc0148c8d085637442318dff00b200046ef802f17de124c6e2811504aa235c5f686dd0db6383c7828f2b1e8a423c30a8da10b4217c41128fc1097e101a014c19900d621cc3038bcd078a41041a580290057119c6fb4029807e07f40358607179a0bbc012887317e240d46d081a71bfe00046ef8ff101ee03cc10e8417085a145c52a8af1040a2a62000c001191a00cc70280291f7636c2014cdc5005200ac0198e051f4237fc0008c8d033213bc28b8d89005a36848328dd1047a2612019c001191a02fc019402980023234154844900663812002c2551b89000601580011c0a01342ee841108b237da000c09b1bd600042848da0800300040148db0800300041a787d3048e00cc215802b0592383c2e490a080030b7c019842b1b8a28cc67d81fb00560004188821b1c12171c019842b1b8a02146a580451b1222443e68f450bea421c26d8dff09be0542000cdc5006610ac6e8825b0056000467d80051b6217d43508a331b420d3c84780aa800b00cc215809b1bd6016443680291b410006019842b0056001404d8000800b37446d886a11b4207ec8478e0f0b9201840428d89008a352a000cdeb1ba207f40028e0b04b61f8c00040299b8a096404d8deb00b217cc0fe8033085600ac0ba8cfb0052045c09b808882eb37ac2f980330856081c6c481751bfe2e3c80e420784b200ac02280019a9604546f585f3006610ac0158001026f0d3c16480ab8fa63f8c707400584b217cc019842b005605d46ff81370f9a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa62ba8028842f085c46a425989e61bfa10cc4211e52169c0068410842f085c10c8d28842f086410b82578aee08ea10bc4a710a6205c1d9821684ab45e40c28f950962090e289860f064108ee2b5823a847b1c3c68f421781c6085a11dc6bd0b3108de1d78318846304dc846421d8646087210cc2310d7a0fac429910d110e00dc40b82db043220e426e917f1b6908c611b86b9046206f428e83eb07e20fbc2b187590e021e542668681221a1f64443885b107108de29a82370a6a08ec2b38563106108ee29a81bd076614741f883ef0eb204dc0f187010ec21e543fb86ff07d60fc441c88db1132216c4008c51099a05044438353065a2294340839f222e22c211bc20b07d61af48768f311bc108c629a88da8437314c207420b843600dc2508539041508762cf86950001082e1058231043a205c10c88d484670b547a4423190a63db441c4225826e1e8427f42218d86323a10ec8c51806086e105885284330fac1f78bcf0ace2f7a10bc3ed07de3c840f2420d8c6630fa105c5390d7a167410584a3102d082e1f683ef01c6126c3c88717184d08268338488840f0fc41f686950a05078e0de83f107de150c38b81e283ff0b545ec41fd813206ba0fdc141036d07d61c78bd6837f0fac26b8681037e0504870882c83b715e488341bf89a614f426a419398561a2c171418d8766097c1c6886e82eb09841bb82ef052e3b9c023801a82cb3b043f9882482b703ac29f836682a31ed40a7c7a50b7904de1f783f10de904d61d485731cd9045e23a81e50e1e1c4c3c186f10daa122408c84310935042e59f85251699041e04790010159040e0a9808e820308dc1248e3281e7060c8bd81ad01ea03e403040eb8776193428840d38752407a067c6330d7243b205fc38d070102ae12f82cf1819028e1d281da8007000c5d040a180062e4204ec0031005026e00183f4811f000c1f9408d800622d2045c003114d0226001818c810f000c3f340858006228203cc003020101de001889c80d7000c44d40658006064a030c00302c90176001888880a7000c43f403f8006056a01ac00310ed00ae0018860804b000c39040218006170a00dc0030049004e7d686a8800721a4009800300ba2442001c8c30206000a009c01b10d2004c0ff81fb0042019401a80530cc2199c75d806b00ee033c01f8875101600ac27a403f8036014c2db866100d600d40fd81ff1d76004c0108077019e16bc312806108c201746df8ceb007e085c41b892280c301ac01a81fb03fe006c02986611d7601dc032806100260084067886910ea202c41382d910ad01de03288c30b6e16bc02986250132018602e806080d70b1c01ac065006a01744614035806a230a032c01b07ba202201ac03500c321a40fe81fb1b2a369411c8c7e809f07540eb83750a8a07b201ac3cd10d20d94191806b190900be326873a803700d4081801b10d200bc0328061115e069402740658b6e16bc434802f0476189404c8034805f01940818003003600bc885881480d721a42db85af03fa07ec04c86251b390196434803500ca07f40fd81ab056901962db85af0f95017643482d7106900d602e801b006a205202ec86903f607f402e8103000600bc5db405d8206006c030805d006b040c0098021094e00d47e1405d80ca040c02e406590d207f403282350496329a032c86903fa07ec64d4061800621a440582d710090176001802e80b3082c11f824b1a9d015e250859c80a721a40fd81fd1b39013e6bd886903fa07ec5db88af047638ec71185b70b5e1894047842b08d211547308e731cd222f42ff876d1e8a137c0cf8d9080970e2c1c0404587761ce201fc1fb10a100e62bb83870a6a199c67240378aee00ca01ac3a905821af43ec40338ad6129c7bc402f91861aec472402d86b63f82015c875104e02ec45b4029896214ac28a4015879235a2002c7f50096139a000cdc50052001470280011bbe005421e8c8d087200dc6ff4029800a38140008ddf002a10bc6f5842b005a172c3ea80051c0a00046ef8015087a32346fb842f1bd600a46d08dc505ee10e46ff842b0056142c6c488211b62184c5c28321179a2dcc24c8b7d203500ae0028e050002377c00a843d191a10bc6f5842b1fb100a60148dd1002a10ac0008ddf000a38142178deb005a10e46ff843d191a06840d38d891aee3d0438c810b208e013a014c0051c0a00046ef8015087a323421c81ab1bfd00566e28df7006636c4014802b191a00046ef802f00721f4c1a785fb1a9601c43e78f051e5607f45f88015006a34bc67d8da1014a04847b38047020e0f240808f6b01a60ac41d28389027604e401dcd2503d900560198db1005200ac64680011bbe00bc01c87d3069e17ec6a58071000a38143e78f050c76289c3e68f4503fa00542e58bef1c12129432c8e0b0bde00ec6f5844b1bfe21746bb803f022e33ec7b38045046500fe01c802900561bb4646403b8ac600bc02c861501121244255811720d100e601480050c3a3812019c0011bbe00a40028e050b9642840158c8d0002377c0028e0500ae00a43d5402b805200540028e050002377c6fb8465089e37fc14f8dea805300ac0148c8c8057001401d8e0480530014702802b006638240148db100d600e470580051c0a2fc42f2804108f6371410c902705220a2c12b86131ba237ac184833d092e) (ReplayFast.packedGroup 6 0x3421f0c3bf191d0cae1fb81371f1a15bc135844512b2273c1958b4907c63fa456e840711c50cae4ac834b07ee09ac4e7859f026e1a9c321839d06c60c2c1f0837f053630147e7822b003e065c203832b161e0cac55e88e314010fde09b834b19210f8e1f1858087df0e4c5eb43e98db22eb21f1c7bf0de616f4580434b8d7e04da135c1370ae63e3461b834b07de256209cc01f027209aa1a5c573026e3fdc1e1839d0d7e3e3406981f587c6066c7fa4137869644344ac83f708260fa420282db026e2a7c4c481f513cd101650680e308090fa62098959069644341fb83eb08a22d2488683eb08ae2f3c1f4870088af0d3c4b44451869e2832209c34b0aee256488683f707d6035435e856b21ea33f42cd859f00be00043578cf8880b2ca454889bb0b7628321fbc34b221a25641fb844f080a287c55484131691113e35e910d1a624554069819d1fdd104e05b834e87ef0d2c886895916522a4405b83f7141a0d3c2098a4c87ef20ac1e383f6889b038c5cd4441879220aa1a5c34b16a104d63ec8c3f0cae04d21a5c4410695112e81482c288831aec59a43ed8abe14941fe85812042122a1a5c34b166a25641f683b30f8e1da42028c1115510f762ae855f16850d2e59a8959074e190c1a584450b0a1efc37984411dce02bc74989ce86972cd41d9895907da1ef476083dd12b2190c61f83a708960344773834b1881112e0ad8adc819b033400d444982f2111e37e800a888b15842af89c48887123c3da444195ba2d240df89ce88571f1c1c587e888270b7416c8a9088132ee40f2440795ba0b4c531440585b62aa203cc3c904c20e941fa803b04f601e40438bfb1d8d00ee0bd815300750c16771830488070e4c0e843f987fa12221fbcb090b3e405400043f5874a3cca1f9c385070d0fc607180e513e90fbe56e8aa9143e28dc5a443ed8f6a2d221f5c3eb016e02d44c443eb953e02cc4e2434f81c60d3a1f4cec1143e0ec41eecb61143d0e5e09f801a822f038c08b41378762287a005c13700150e1e09b85a4870b04dc3674367826e1a8a08ccc27215e04621a7d0b1184d0d2e13083a50792070c10882ed16ee01ac5ca8c1e86670b6c05f433187662d62194c59f18760002192cc1b0f1e1dea18cc3f7208a044c7ce43119e9a0b6476e4309861229bc16c8a3a86130b3c1698a2c85ef0ba42dc42e386ee16e20bac07702e90b8632690ee85bf15cc7c642c988ea3cdc078864d21ed0b061d9838d0ef60b3475c42bd80d60b12155c64d11510aa61d882cd201e3cda109c3bd037a3b043f983310ea9001610990cb00090a2e3618d06841733743da41ff8ace0ef440d8c331d2504de10581ff026e15841f883ef231a38b2103c51d036107fe09b81ff0e16081c46a86b910b6221c7c6856f11b631447aa88a4847b0dfc36242318ade00ac352420784161aec46241ff826e082c2b081bb07e20fbc2a141bf875e07fa09bc1bf026e239a0f1cee3053904de41c820722560aa4895823122560af40f1818f07d60fb48aa8ef1231e054c09b9179014a006c0398dd2826f214c0de81370479078e103912b057a0ea42b9851d07d60fb477882c705820a2c35c81e310a63d2c25b82ab1ba5078e0de83bd03c604dc0b887f716ea145a160d15502a6463c77883eb083e006c052917f22f2214c0718d3e857b44ac10382a907d60fb446d85251196205c8aa8ef1020645fc20f8dd2851743b41f583ed1de22da46e9418f831e219c14582008577023c77842b78bb6176461f42b58fee1e0c7798f38856301247b742a991c2147c46d42a183b245841bb8375018e0304151404f809e45e40ae8153051d013e0c2917722f2013c1be837501f20f6c7b1808e831f01347678413187d05b62588571031e1a2c615816d16ba3b6c274428b96d230fa0c7c57309621a2c0b6852d09c9056625c818f02b23fca103c8390416081c8aa83eb07e205040b082a10516233a103d1550282058477880af040e236a0c3c17d030e023a151cbb3051e021c0f442a1837e08c446c856311a50a7e466828f81f20a3a148d17b044a0a3e07a801a851741cc267427b879201e40f442318aba236a112c0f922e5085e35d83d4841706fc473420787d60fc41f7828e837f085c14583eb07e209ec0df81bb0aca0a443ca829f040e14841128231099e13340b88695028205343409081108a39ec4214207826e1e8410b820b109242040b8820721ea22aa14fc27b051606fc2b281bb026e1c3c1488701053e085c10582a114d63144455912f113d0a860df827b051615940dd82910f2a1e0410b83eb07e20fb42908441044a133c03e8171028205340d68363114906fe0df827b042e0a2c25e820b07d60fc41f787e10c663cc4150852111922f7486e42a1842e135c34087e10c660a2c1f583f107da0fbc26687950f361e7c148878709fe06f42438171210221320dfc27b05420a2c2b1829f042e0fb41f7882d013a341c0df884d11261e54078864d0f16127a150c28b0ac6082c29088c8853f1b0410b427b84f62382118c3f107da08c2145c2170516138446d428b9072085c46d85350d82440c40b828b11a90a461f883ef0eb10a3e2b184890f0a133a13dc53104f50a2e2b3828a84f7085c2ba827a85170fac1f883ef037602d4104427b8ad61b042cc4217842e2312112c3f107da0892139c6bd0bf9)) (q (ReplayFast.packedGroup 6 0x11d43c686d5231a1bcc3e081cd09821602176c02b0d720e9c32186a702be014401586b90c8643b405e82ed15de2b344df8a1107760fba176c02b0d72190c87686a71ff615bc2a3918318ca2bbc4df8b3302322c942998f8082bf098462241198ac2149481840518d7600aa025c06b023100ae025903300a22534176826100a2012c1cf802b1ffa01bc3218c051a0a2e9c3848c1507560f242c287bd0f7e3b04379878302be2d844b1831914110bb6025903300a22534028802b1ffa16143de87bf0de61e0c0ad8ac7131e0c64562426590fa1612108c56f148d0466130839f207a0a5c5d38669180a083c225405182320144025802b073e01bc05790590b0a1efc3798e9311f50466108851d0056014408c421184221a3c015805120b20e041329183082d0996132835912850846176804b0056014410884178922242a108c18504210bb602590330afa12a40288a251bdd046682c804b073e190c176918302310e06155890e85db0ecc82c85870f7a1efc379869705da06ec1c788471d2602bc14d825d0eaa0c9c4a142eda0b21162132c8fb171a4242108c64320b211ec2a9851720a2107402982650c62191c4544051809640cc028856100960e7c2c287bf0de63a4c057806f00a20e3c2b085850f8e1da415a81958f7e1bcc5e78ad680a300ac7fe908300a225b20bfc3c904220bb403582c50c862e9a06cc9c10a4a2732025c0d9129a036402583810a5a05fc1c58195090e11943df87c70de61da475583f70282250c485852706a646ca0cac17f070212c401580d920b2012c2c287bd0f8e1e2c3b483f7032a036c7a5841712aa11d424d448781b200ac47d4465805603642324381805603640bf88fb0702119682c858488b30aac478417f927e036622c80d9005611942b083930b0a1efc379817f03a1119601580d9137d116606c8aee863315840dd80b508ea07342618f38856b0b5482640d98056036415a8561063216143df86f3179e286a1fac7bf0de6314450e42b592da062484140d9809601442b085850f7a1fcc15a84b10a5a036215ac0510ac216143df86f3179e0ad46288b46856b01442b085850f7e1bcc5e78afa80a300ac0ad8051133103667338f808097012c4a6802b0096416406c85850f8e1da449f838b23660d6c48b40d98096242c15a802b009623ec06c8a250b0e0e063df86f318a2255a0cac19512850ad649f804b80560ad402589bf064715845d1404b856a012c50842b580560ad41d8916b074e076c1d889c1134a420c0718b61071614fc3898b9f0de21b544cc849b00de10d45c942b58056012c4b6838f0ac216143df86f30aae286a0edc561063105b62b0855d1371057e5d18a0a8097012c01580d98386190c2b783a70d5a14bc0c2805103b5012e01580510096056c566404b8056012c028c3a707920344037816d01b1012e0158ffd02be161c3df80510de6012a121c1850af2090c7c0401584c200520dfc5610313157c4e4417f965a02d44df416d808e3daa0b5c95718a223ea025c16b0b0e1efc3798c5100960b544cc416b934a0e3c5e7838105aa2aba028cffd00a22bd455881bf133d057e7fe815f0b0a1efc379816b05aa2b3c4cc85bd155905ae1c0804b071e2672028c0510095057e29280511efe14940258afe82332534485893501e22462049c18902fe024a051c63d00eb41f461f405185aa2b6a015c051090e01d422280a30a3a1a0c0b583b310c6058423483fb040203140ee8955056a424435a868f0c8e154c28b841d005601dc5a940a380ea05b40b5848700a21114051855f12a9028e1d9850f0c9a24d482180d081270334778407580a2254424384450646147451280930146242c08c8075092104664a1893f09261612051d07d0ae607042bc8ed1030a45e422c8c650145024e2b9868502be04640068189178a107c04981b308ca0d7c34e432380a22544243848f058e0c8c4a18075126a254437488110f790c8e374832307ea24fc249c38b08f9124627d8934891f121c02889510766143c03c864d1269122e0578f38890f01444a6447d87661ef43e38c290ed2085a051c51708f601cc06680a288d311a44314119874a057c175811888f7151c81f4469a22a2eba232c5a70c06105423744638c9a2b3222dc3b30776357a0edc57909623c040ed86830ab2183c34e802b032a11f44c140ad8a9202b222cc01f0972432220dc7b514350fde1c586f887eb27fc24e8a0483bb06241fb411983ba033606280cc80eb0e940e08261078a01fc32180d1187e17a4346406f8c863b9a028c3f51746156c05180c5015e0e941ed83bd08a200fc8b5853f0a3a01441de84ed01c6347c5ed90f1023243a4389868f0bee1b5424d8417086a106c28b877f00ea01bc39488dd1a71115e1778d6888a315742af8b4683730b740dc44458c8630fa209c55d0abe285a202c53317890fd61fa83a5080a284450d83b30abe161428887bf0c8e1d2c20989f904c215cc8aa8ef1058e190c356814102a6168c4ff8681078a0a74502441385aa0e041c582c713fd10161d281d9230645dc03c91790756036c202855d088a1144163841288a316143e3876907163bdc10b82d506aa2b02222cb2d05c22b32209c15b156910160ad8ada87ef05fc00d43e3883e11aa1f0c3b901e20b82195c34b026e0e7432186a707c20cac7738c490626) (ReplayFast.packedGroup 6 0x4604030800317660a8c14c8f35012a138c09785370cce3ca456f8a6516820b44655422f8f4e08bc1a842698d7213ec56f424585ae0bd47d48f7d1a2908de5558237048a09a413782a8858b167c61e800085532c741948a2084df17541d88ba90ba109a655582f5190209a41d981bb071609bc6938bbb187a05c458e82e70f5e1d443a986cd0ff2097435b8647101d09be51083b303760e2c17a885b0f621c04382874d163a0b9c19d826f0eaa2d440a081f9055221c2134c2f519020d9413489791f52406c85d8e4717cd09a617a857322560ea48bf83db1de23d34081809101f604b425282c51f5209a2162ce251c9a35c474082770cca39fa134d07714bd091611b824507962aac3cc83b3078a17441a98b0314420e8c174885b0e023b043f98c2f184e05c406d849917ee448c34782290d6e191c162918b04d20554029831a8ba33f8453243cb955609141d9802d14c90aa6340856f196509164e882278ae60ea41ed8ef10206024407d8227025a0f2c161423795be2aac12282a90baa2ea411b459b88ea4572154caab05ea09141d782cd0ba20aa2157c64d0eb90aa615482af0d720e2c17a89d119022c742b983a907b61f6477981410d02033c14e42af859a0e2c17a89d119022c7451085cd009e2d42154c25f059a0e2c1d781bd05521ae44e88b1d1de243b417380af0c66427a154c1bd05ea320458e812b093e1d8a067c25f059a1d3c3a587310ec60a0c067812a848b0aa41228aab03760ebc166825f0b36288458182af23060bfc39e8b5117322d3a122caab075e0b3412242af944245ec06d82ae85530aa44e885730752463c1ed815305222882154c2a90bab27442e9c2c716050aa655589d1071615cc1d483db1de2050405785c705521ae487687d90c661a048af872f0e9a3c4418345d199021ec20ebc63f0d190116022917a811b0984046415d82ba075a2e7c4ab0eae3c322e6c3b30f910bde1e382f68b970b9c1aa8c708653349c1944035806a049a2e4c2d71eb109be2b380bb1f921c143a68eb506aa0b9c180826f0f6102363cc808c8b8f3c3c5324303874e0c0a2e2d10513a105560aa81630035170e8d983d5075e27da0fccb03029a2d3a0fbc1f703f21d52086c12f1ee2029408643f98ac611d41fc45bb837643642558dec8b730e545eb44e58ad21392285c50b14d516de0718d4c82cb0ecc38086f302ca2ef22d7c379187116b6342805c8b4b02dc2d1c2db069d150e2a184208b433cc421486708047216c38083b300461dba19dc2e7067500be166802e848b097c122459b97c6216a2acc0bb1756216a122c567017609143d8418d859a0d54173818c8aab1b0487945538ace3a4a26cc3a709b115466dd8dbd087236d2190cf2706423d6a2a1c8bb0a79115e13083c508ad14fe65f8cc1189d14f6305852d9e3a0b0a295c6bf1b59149e133801a8a3711d43ac45199516216c4da45158f662cd2289c20519cd142e38a87fd1e190c0e14b83030d59142602385a2841b1a0410691888993099c264408d87920232283c2d712f5141616b8a628a07247c42d88f48a0321644a144ff8afe1ef43f9877b1331022634a8696807f3bc48c7803f018202245dd44f7a02a2c2a1e5c3cb0cbe43b227ac55f03a904e634a836e811b03f460b8bba80eb21643bd898c807f3bc40609155075215cc0e083c7044a023c01f808d027218e403a44e98c8619aa26fc5830f7a1fcc26ec77b1599136e16b8a5c89b310748198c4489af00d4037442b88561ed226ac2db071a2efa269c6bb152913261e28f5e898b23ac05d88fe81ef03dc07d801a8987276c10289ea89831ae489944b984be0b2c60543138d7e0e74353864305360c4c14b44afa0ea216a256c2cb1db9128e1658ed4893f0eec7a8449d816e02d44c5449b816e3f7a249c78b21fd0a966dc8df5054a36a2248cf71024d002e257800a81d7157c075448f891e02d405b897c891f310c47842e18d761f1210bc3bb05c107ce1d9821683270e8c0c9405980b207ca1a0c341162d121e28f88b8843b13b410e44818d76211a037c3a700dd0cae015832a88cf119c5af4007821e001a232c55d16a911661d88bf486df147c1b7409b873e026a225c5610b01011606d8044883b0e9c32186ac87e715841c7888087430e8c02986a886f70b2405e433f8abe2b5a155c40107fe0fca0b4c3af02d10a7e2b080ea82d30b3460841598abe0aaa095c38d176902b601a812a80cb15e40ac80ad018e0304147806503d502b62bc815902d20a7c032828f01590ace1ca81bb05ce0aca0eac50d0ef505a61d0816903a902b6763837f015a2342178cd6f1b6a36f419f8dba819709840654027804e0bc41bd44179a6a242a1f2c34312150e161f2837f1aa500ae1c2802b0732323c1f3837f082e190c2404417870a00ac647837f0732354a1c2c6bf00550d0e078893486832dcc1a183410a2d0e066dd8dab047e32221b8c7730eb60a5a18cc3710ee10bf607280e313f1044665681111a2d037e6b08cb10222346a06ec0df01ba0e120bac2fd1af9032e113817501960e22003c027000e0bc63198d0482eb0bc4114817485db0e0c09f886a8483316c14d41cd9bf636ac1208dba838b071436840518e1a2eb2015c57d005630c401586b905da014432186a71ff60c5c2fe90ed0d0a152c2ad80bd009626fc5998acd1836))) (q (q (ReplayFast.packedGroup 6 0x2b6c2ae852515a20cfc1638099133211e4560835f031606cc0a0916d1d5511e61638999071e2b6c2ae847788fa161219fd0831269052e031814b13f20cfc225c6bb15990cfe5668add067e0ec40de8919050e05dc56082ff15b6143c25584952019052e03189f909da084444b8acd15b60ec42ae86bb0d2e160c48c82870f7e016c37982c713320fcc7558e9302622f540a5809f088d0c0e1ca8fc90162073c018830287c712548ae40658c5a2fa41bb881880c701940318ab5180e2b32031c7b300c50b8e171862c83db07b48bc43698b3e0004109c69515cd018e031806515dd083e038917281871efc243406380ca018c60380c2828b2cd42918b248187084c061859f09ee0002061c3bb01160f8c061820f22f2147406d816d03aa134c05e84b914a1018e0328c07129a12d42b081bb07761524015832b0b8e171435c86a72066230434080bd16663da4255844b08ca1ef43df81450fe61e7c3ac86f30f2e1adc31b84fd08f211dc2ab84cd0c96018c1b486770555171e347831509ed17162b0867e8a9312d40ad87bb09a514f628f9170896b301c25a44d98a3e273225ac2c7137d120634a89b2832b1a544a14065832a019455a43af8a3e2bfa0f6c0db042d0656032815915f5030e29783e280cb030c0ca83af00ca07b21d7c213055f2b7410e8ac083db0abc0c283e3012a058c28e8999035a0d4c24040c3832a1aec25a9033220a3ff432183a3075e084c10781ed018626cc4e68139139d030e1c780c2896b1aec25a40c3815e07445fe86f306a61efc061851d16f5083e1cf82af22ee03241078d828187030c0648087036206d4048815481173b5c89d80c70182022a25ac2c102b22a8a1f1c2af02c60abc0c28095035d06561f18ab50d760f8c49a83e3058e26642b081950b09115e28f8ada87c71aec1f1815b127d0f8e1e6857d07c630c41f1845700560b1c82c83af206615f4809881e88af0b0449443e38d76056a1e9caa70a4a2a6a1cbc69510b21e8c31b43858d2a19fa198c5610d760cc219ec85912810cde2b08a66862706047fa430787363d32176c095034a0e5a154d131217619a20bec17d193d09be173821f14d605dc19b422f88da40e47974227999a3a842198cc2809b013420841219802171a029c31704c2190c03786a71ff61a142a4806b0c6219a433680530c0e048416142038c8a1a1c61f4003844e0e9c00186bf051a0e12001cb37044e000c101806f015e03448199087045e0bac26b824305522d2c5a78b4107f2433c2a942438122129429983e2845f089c0018203220a02344b5806f015e40cc1548b4b169e2d442558ded0aa5080e59b82270006190c1d3820304860aa45d4838f144207b406180c901160abc7fd8c3d0d720ecc88e87ff0ed20f4c56f82d114c907b614c829b041e0dfc131808703da07a42a680f902aa0bb2101c0030426090c1374003844e000c03780af05de320404682030ade2cdc113910512d60ecc1138ffb0d7244141838b030766089c7fd86b90c860e2c173822f05521d8c40043079362206c5884203844e000c1778c8101a2080c59b8b0307160aa45a78b1d05ce1c42177cb7d01f6135c050845680072cdc5818003169509be1378a0e856715bc26c423d8d7e0f9c11e8312855f45e4175828e8117021c2a3854503da07ac1be80f9051e022c09f424384862d2a137c3cd1432000c13742a98b8a089a11bc565072a1d843b18ec10de6309c6178e93039e016c05c80b10605089e1138237051b1afc7aa42858fee1c3c412427f8722097c157422795562c0c113856f22560e4411b87b30d7e0e7436290e5228218b44b583ab0c66274413f82e715be2d2c532825f01760814142427f8d7e15bc8a086330f660e445018abf1492097c10282cb04fe1cac39b844884fb14f4793415785de055c25a4227844e08dc35f839d0d8a439431683ab1606274456f825f163a2d3c1598b4a848b30244004237966e08dc5a54227875245540a082270f661afc1f386c521ca18b41a983ab16062b7c1c88b1d05ce0aa42e78748844f07242ea827d0546089c6408ef122aa040c04880af22fe03ec09683650ba21294122820516462cc459583fd1c4909f65a58003166d089e15185d31de2455408185d1044e02440578141075207041c88adf04be081478782cb04fa1cbc3a683070d021f6461f8e1d0cc20a3419e8b7e8ba3293c11b8a5a8b9f097c3aa81bd1441171e65a8a568b8746043ec44498776454a0fdc0990a6e06da0e9c1fb03a50f2e24f87f684e309c43aa432984521e9a181c14508910c061e682f78b8e2c0a154cf1106010a8e1d48f4c84df2c0c1098a2084870b2456f421386be0bda0fcc24322f1000e11b800303f2171435386811ff615bc58e8c47169d07e617a800319022de41c58237220a190c35c821313a206ec0fc856f15be2c74173822f04d31fdc3bd422f8e9608bc36641f98ace06ec17a8c8107162b7c58e81f9169e288417384750c9a1dec2e787f716a21d2c8bb830104061b9a117c25d0605084e35c8b7907160e9c32181df13a2206c2e180af0ec20a6c12e82131639000e11b85c500063fec2a28ed114423fec2b782f515be07e45f18898800708dc35c82690b8e000c8c1838b13ee27641688c7280070bd41d3864314420894768818322f60f1c2a6854501ea10746228383045e) (ReplayFast.packedGroup 6 0xf540c1835306b6160c28e8525036d09a68bb83ab030a45e41ea8353223a1ba4347851d118e06d411bc095051d06de0da809914a903ae1fb8abd02d22a12032c07b0aba06dc3e180eb00ca08da075c99501d627120dbc07b0aba09ec8c18269036d09ee03d855d046e06dc8bc80db133209ec10b89b684f701ec4c582c1133106de4dd89950582262203dc55d036e01ec17f831b042345b4628407b836e349c3cc80fd01fe157401881ed00f6084413d85c118a109ee018820b14f501ee2ae821115ee2c3c0a6807a8423157424387bf0de63a6c09341b78aba09ec693879901fa03fc01881b7042226ec4d7842b13890cf64c09175131d0cd601889a483a706ec0188ae9151e02ec19a851d0a462c8404c81d3158e085c13f80db22f62c1a0e9c39317761e640b88b0705ce21641b987f706a61bcc0e9433583aa15fc56387bd0f321fcc804431f86aa173218dc0310f862c0217fc51f05fe0c6c0a684ab0a3e06ec2bf87bd0f7e1d6437987971e3e133c24181d515ad0c6e07f80fd024e02bc2bf87a51e3d0bfe255851f0062018c5dd879902e215fc3df8397231a11d457141ed85fe0c7c0f6917b2306036c5948217159107b6018831b03760cd419e8a9103da29a219ec45b21b21c043f984630d690cd65828a8d158a0cb61e5877a863f00c418d81bb1a4e2ca454880bb21b211d438087070de61d643c387bf1e7212fc2bf431b80c6349c57542ff863600c417f851f03aa2b142dd8a68863700c417f8bbb0f3205c41cb8b050b762a0217fc0630f3204e4570406583060d8411283c300c909ee5dd879902e209ec146c7c3139d09ee28f857f0f7a1e7c2408636808b097c3268217008a0b344db42698a3e13fa11bc51f0a1a01d2108cffd0a3e04b409384a5015e15fc3de87bf0fe61e0c42c89ab07f226a20dbc0631a4e1e644d08139133506ce4a083cb0679062e09c8936827f04fc134417984be0b340b3c64d008904fe547849f160d04c616682d112dd044e0bb839680830bd4146403185ea0a34089803100821b7c4b68131079a044c018804105fe27ac50283ad1c8a1dbc50d411380620bfc0988113071a04fc01886df02ce0e8c34585fd1856195c0c5851d037e05e20c5c3b1173a139c1a987f523663efc18f876106fa3b042044179871a0ec46e18881050e23a416b832d12e504fe01882ff006204c4089838f0762059c345813f0ac20ec42c1833707e60a1c0db87bf05ae0cb4379885b1489044e01882ff022504fe28e8b9d06a60cd2089c11315122f0c554413180620bfc01886df226e26fc89b8113152a158489b85850f7a1efc3f986f310b616445944113842200c204fc5611315025e761888a80630b1c02081b313d606cc018898b038e06cc01883d307460bac04f82e906be2f4409f81130316025c00d409f8ac206cc544823704f61612018c1b3131615842c187c70ed21efc37987bd1d8244dc1d18031152a3aa475591b504f605c40a0835306362a22018c5610b061efc37987bd1d8244dc2768a9512323aa47558e9304f6016c0988031013e05e437d888306cd09ee1c7847c846f09ec0d9c1b3046e06cc020820b143508de020896c836706cc11b838d068e0c5406c83a3070611b44d94383846e11f43da89c8868f06cc4e681b3046e0ec41c6855d117222043de835308fa31544d94237a26e26fa0d9c1b308f20ec41ca823716320ba41af83c5178229843b082d707ad08de1c18478836f158447441b388f20ec41ca83030a3a147c1c181b311be08dc28283d683670e8c194835f031604fc0db81b28653082c589430387620e542b081bd0b06246428782870f7a1efc23e805b0de6344c1f1830286370ba41e2831b09320ca41a34479a26e2cb42e08fc488ef158423b446d85d20d7c0c5813f012e303a1c1c561071a11da1c0c8f511da0ec47b9431589b2273a0e3c1c7155106de174835f036d09ee89b8a94838f147c55341b7827e30920d6c2dd03470b6c518419d97921d820c9c49b193227920b1c0e31f3105562758fab0c0e11c209fc2e917a20554089c1c70991022e2998fd708d90106020808b01ff2eec0c0817b0f3203f41e480950229022e1d18041177603fc0cd81a30f320f248bb81810b16151407e808b0702305c09681270706129405781930bce3ca47fe858d0b0a1efc37984791d26273c10e89b281ff01045dd818102f61e6407e83c901fe0e8c0208bbb0f320f2407e819d182e044c09340ff836e058c08a4041858e0f2429f82e903060c541af8bd11eea08a48bb8ed122f6153407f8155035a04fc13d80410f4e0c7204bc533012e06ca2c8c859160914fe1c083c922ee08d409b45278aba121c2558fe68a07140c4a345198d521994356438187923af211ac21d13662a248b78942839b36ec6d581cd070208d43728d9a86f731343df41cb997e14fc6608a350b2104562938c1482270e0c0e541118222044c08a8c6c851b0a341bd44b5946e262a1bdc37b0d7612d428c45c5968e149459c4549877220321bdc51908ae0dec22b851907c22cb21f6c0af07da2c9228cc06308ae14640ac8a1a8a33018c50844fd8ac215744b344b9812a006a25ac4fb08ad11e628c8b1e88af052c55a433f80b60c0a0a5c28d00c6052c4fc833f08f21ae42fe845715b911e656e851f15b60bfc5e18ac0867f2b3435d82110a3a)) (q (ReplayFast.packedGroup 6 0x148c5548aa30f6a22a43de86470a5a208a093c3b107e603f61ad8a3081f3158483684db2089008e0188a7f15f602ec01181ff15cd0116076898b066a01144e440ed807603ac07680ce80c316143df87c70ed20182076c0310b0a1efc3e386f30ed203b44f580618de63a4c75581bb00c103b64ef885b13f503ae2b0855f12c9025601d89ea80f701ec599807b02da0254018821115dd02c676087f304b230ba04ac9bf00f703ac07c807b00ea0254553407b81f201ec04a80fd01622b6c0938b4700462c62058c127071e15841d881bd02d20b340b287611166074476087f303ee05240a180b11d52079435984f301da111c7e54127871e11da07fc35b1f5103f61c78561076206f419b83f30b061ef43df86f3039e074417c8270812b1584108407b81f21584018807b0b7e025457a407b8606147c03d85610b0901ee1c78561076206f43de87bf00f63b040fb86f31d520cfc0f240f981f2262a022c7b5008a1ef207cc33501f21d843de801d0f6a25da07cc3351ffa1614022c38d07621f1c3b491b3182200741fb8353008903d637987bf083503ae01d80eb09fa033c1fa858481d700c44ff40cf807625b2022c131110a25ca004c00916dd00ee022912b0075011607580cf008a00c453f892902a22a8a079c14f0b0903ae4c580cf819e45bc2b0804520da2552067c7b3008a23ec4df81bf066502fe8b78561127624e405d8095a2da154a042c0ff136501861c883b3017e3acc0f94045810a00ec07580450ac203e4079917b044a060c06780f502ae018400d8095035e147426f40f98f3203ce3d98b0a808b03ac042803b054203e4079917b019e036c4c08045131d03e63cc80f38f66269a075c085076603ac07980f901fa041e0ac8a7281fb17245f28a3e81f32a8c56b825f059a041a079c79906522a22075c03b054203ac4c5899902f226ca075c7991365033e8bd822503060d8407a8157097203ca042c03b00ca0a8410e80850a2a00ec03280cf1551021601880eb134202143d989ba80cb45e407c80f500c20192042c085132903ae40389ce80cb061429781fd00c9033e2b0807b0b09023e1ab8338810b273c0dd818d1551019625881f8807f0e2c18f403b80ca00fc01d818b22ea2b6a01dc03f0076255a032c03b00ca00c4027c3c9038645542b980850752054c3a0826707120bcc09a403f80ca00ec069917904d645ec01f851f0aba15fc3de87f310b20754560403f80ca00ec693826b0956147c2ae857f0f7e1e5c1e491550ae6463c77883a90282054c3a084d104ce1a043ec8c19187d00ee032804f011e00fc06780eb07860e6c01d918f05760a3c18940eb9ed23d740ea8ac6819f157401f8065011e013c8aa918f1de2054c0608291051e021c7fa8f69019e13dc72f40cf959204e455b403f80ca013c04780eb15b6018c8aa8ef1028202bc01f80cf038e13d454e40cf819e2c62075c065009e03f40e380eb0aba0752083c167162503f60758065011e018c02791551de20504057803f019e2c6c2ae851f03a903ae032808f00c6013c8aa8ef1028202bc01f8add0aba147c56b8ac10afe1efc3a58783041a0a72067c25f059a0e2c1aa80cf02560a743b186810e5a2f8461f408f8b162eec07e85450a9e06040bd808f020e057400d4075806229fa032c0650f8603ac03a8127036e15841d98331198a0b74515406581d601d40e9806522de062a032c1d300c604fc0758561037601d403280311262256449289490366060c1b0917b1aae304c326816f040e3a120e9c13f01d601d409381b707921b120dbd16f151d062e0ad8a6c827f03ac03a812706622a9a093c07500ca255a075c9cd00eb01942ae8075024e084403183c903a606dc0c5818301d61a3c1b7813e83a700c43e1893922de29da0c5c0310316074c8b78a7a83a700c428f9171027229d20c5c18b12b106de0188137127214f453b413f86964302093c0750aba019410883b30aba00c40938b5914fd049e018893e80f70ecc1c781bb0f7a1efc3e387f30de61da484881d110023044193827080eb049c03d8065027e0cf43e1889500f6157418a85830f7a1fcc3bd8075132904fe2ae88f511e219343e183151d09049e03d83b300c60e2c1e6855d00ca049c8128ef6824f23bc16088f080f70194693807b051a04da03dc55d1a4e019418a823500f626fc1e4818301d61a3c1b740eb86c2190203dc98b0062019403d85830f8e1da400e83b3010223b203dc97f066623ca032c07b024e0f1c032836105c50196093918301d601ec032813f154a2b641608b2e827f158409f81d3164d04fe031839315b60b043268b5b06b628aa093c0eb037601ec0318065024e1f0c09f8b15154a0cb456c413f80ca087458c41278376018c0db8127027e2b1a093c06303da0d5409341eda2ee0eac1be818522f2158453c83f3028214748a28237035d06de03181bb036e2b1c5478b2f04fe2c1a0dbc1bb036e2c54552818d15b106de07f812795060b0455d40ff90b23adc1fb40eb80f601944c3899301d626b410e89cb0f860b044dc40eb80ca01ec4c9917b01b6085c4e1407b80ca00c469380ff01fa1e6403d856101d6049c05785850f4a100a075cae515fa0edc1c2407b935a08744e540658aba01ec031806518a20e4c38086f30fe61d8c3df80eb0f6607b2075c48700c6157413483b301d6) (ReplayFast.packedGroup 6 0x147c2934107878a0d22077c3b10059031e1ca8558807715e401d401583860052058c4571565027e17a814a812b0e9c6a9403b8a5e095200ec08d00c5002e005801d0076138404f800b012a0e7400e856f007600c461b86c50d7e0eac3558dc71f3202c46fc86590cc6383470382a7049a288a04ac0950077002c01880c70076002c018912d06c206f435f8c370162371c1028a4b147e127c14240c794861afc61b8dc70596115a058c39d0d7e3bfa01dc00b003a00ec018839d0d7e15bc61b83e70d5220f44ff89db19e627e200ec0b1003a002c61b8aa307c229ca05cc393017102c601d89eb003b03bc00580c7003a02c401d803105461afc61b80d3143a368c6a680e108ae081451c40ef8162255c00ec55d0162002c01d8031073a1afc06381c122aa3bc46838cd10fb242d461a822b014e0c341c483ab01de058c01882a313fe130c4ed89f9003a2812077c93f1de21afc1ce9155216a43b431980af0282341c074c935122e452c4a140cf920623f4480914b1209031e00586bf016203540048cfc817315740a680ce8163002c01880b10a3a02e48a180c701de026425288ad060e03a408640ef8162002c06380ef021600c457f80b92286147415191551de230dc0818a61162e024408340c7801602e48a180b10a3a00c428f81130132129445680c716020c1c074810714c5044e058800b017200c407ac2a3186e03d2086caff14c2041e1028c7b1b2608fc6ca40b9801602c401d8031073a30dc35f8efb01fa03d457f80b914c103d629280f481fb0264252810d115903d65688a59095a2bca077c523167903b64b4851f12cd031e04c8533094a22b409780a5018e07740d781030486107c20a862308e103a60388154819f0dec2c140b9840a368a058c00b00620e7461b86bf0c5a0f9c77d83530162033c05c8e8b12f612b44cc40cf95f63a2c4d240b987222c4c4e48a5d168e0b9c1028710816345540d48e0080c32d245a381131625007610f8e1a801702c4005801d0076157c5088ba31299002e00e800b006202e407481611f46031c03080cf028903a605c800b003a3da405f8f7e80c3018423440b9801644ac058801d001645547788141015e03a405f8b3301722c92074c00b016200747ae85830f7e1e0c3cb8ef1015e45540a08b35166612ac10684d0819f02640b08fa30a6e07ec0d7818706c902c600e8b2c80eb08bc335401d81da02c400e80750f6a0e2c3e38769019d01d62af80750162007407440ed803a2a8a074c0312106246a067c0fd236501d600580b1076200748958aa30abe01d41c580e9017e0f4c06740e987160ec40e380cf81fa220203ac01d00e902c600e809480c3058443180cf1f46102c06081dc803b03a4058806109aa00c40768443003903b626a893e81d30184058855f00760ccc48540cf82c214bc25881d91f4606c40d78377018202441764061801602c42af8061071a00c489591551de2050405780cf017e03a4076838d210a0b5c53040ed817203b422191b281db0d6c52c40e995fe02e457940cf801645547788061015e050489580b1007602fc50e80b9142902fe8aa8ef1020644ac8bf82428173157c1fe8525105e1e0c3cb85408163002c05880b9017e058410080af0762255416d8bda817f02e405884512106255205cc00b22aa3bc4081809102a60504895917f231e02c41d883a9006215cc030838d0486171457d80b906a6114444040b98b8a02e4228854915ad02e607b812d0a32161c34087bd0f7e1d2c14e80ec816300ec50d407b83c601ea040c51f168d01ee1d6905680c3018401d807b076602043b387890835018601880bf026e02e403089550abe160c058893f0ec2007600e8916817f002c895800b00760e3406780bf07ba002c8bf91551de2040c04880e90a3a042c778915502060244252846b00e622b205fc4510076002c0679155231e3bc40a9810301220e34074851f0a4602fc56d8b3d01ee22b2074c3b10afa2464143888101b605c41a988ad0a7606d2067c38d08263fa42c187c70ed2455477881690206287c10e88e903e628144fc868f06a63d3a05fc3b1071a05a440680b10ec101861c687bd0f8e1da40b487f323660d4c2808c551269008e1d98880801700ec0118061024e158400580db077a3e6204bc55f07d101864df80238046002c03080db0ac23e72030c023012a00ec02280bb1435008e00580cf01b6262c1d881e51d821d842838c10801700ec0058061012e158401185850f7e1bcc1918502812f23d44b189b70abe2e8a030c03b001603a403081db017e025c49440bf806202fc48d40618ac201840c980eba2da3a4a030c5610062240c03088fe81d303a40758189174503ae47788f70f6a1f1c3b4838081d323ac4ae80eb066502e601d890a812f1584030407b812e2f1a011c9e322de241a005c10701ea008c03d84bd152a0e541de8561037a16147cc867f0a221ef43df80ef01d2125476081f70de646346178fc90cea13e409980b90015049e4f1820b1411041e01189be81eb00ec5088023804600ec09380f5020e13ec56b40f581ea157c1328998824f049c0958107820e1ed2095c9f305822792093c96502b2257a083c7bf0de6216c08340f989f62b3a07ac4fb1321008e456802281db3154589404581d625b407a8e92804703b40228561004603e40938a9b0a3a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ae16982cf13a5026635c809921da1f641ce82f501920074270915501a642d48c0822d07ce187c0d28659196d026600e80d5073a1ae417a8efb0192401404c81930986276c1698d0081b312044e7409981b22eb438786f3003a158404c40d9896a2722064c01d0afa0324618839d003a1ae43e18689216a25645f981950001035e10e894281930074063c93512160b244aa40bf8ae23cf2050ceb10805027e1da83ee81330024201408d87160d6c16e83d080cb0e2c1ad8fdc80a70e2c611401d80ca014c35c808d14861ae4029808d07ce0194879823d2182007404c845714fe128c573408da266010200ec01d16010196032914900a50196032805305ea1ae486087c3186e08f436283ab0132023451f89db037a027c4bd839314ba292c06b8a30813f430461b823d0132138405f809f14c203d41e94099868208b404c852f0b850236029839d0d720bd461b823d1df601946ce808d014226645398ad7040a02ec6ca8d931b32339c11f812518f5028627087d9017e46047c4408d80a60e7435c82f5186e08f477d8d9d00ca1f0c256808d014203f40e683d30ade4504331865505490286299852f13162a9c08c8a9a811b08f427080bf07a6023204fcc37218213843ec90ed1de2455463291810206066c0d4851700ba01cc6e08d5481332d9489f8491045502361ce8c37047a3bec86084e10fb243b405f9155230218fc0d281a9045a189464b406580a600741ce82f50d72430461b823d1df60abc53184ad1551014e35d806515de0b1c4df80410d72014c2698075817a17f401dcb33072a157c05d81d10e0e1e1c38581bb0075019605e86b900ea26fc0328a11011a15bc7fd84d31f8a1c047608c2701b60b2443d8acd0c661aac352837506f21a1c34182bc811b01945088075137e06ec05e855f1666314438087070de61c2c76087870f7e309c06d8119164a129404c86090b0212fc050406580ea26fc00e80bd166a06142bc80651a4e07ac5998acd01b6314432684930e0101d600e80bd166a1ae4876912b017e3bc431983ed1665006e0ee9147003500b616b802d040a0db4063403b811a00ec304401f92f625b400f89b280c3147c3ce401f86ae007a00ec01d186e007411e86b9003a3d5400e86b9218200743d9839d09da1ae41f383531df6167c157800104260184276859f000201d452586af0a1501d6256801f151101862618d9513d60b2c4ed401f877209ba00ec6bb0d7201d405e85fd003e3ff417a84ed1ed226fc04584d300a6007404f80611421022e25780bc80eb1aec35c80750ade3fec06484a50115032635c80750ade3fec269801f137e13b40a280bd011b1584257408b95de134c35c8a51040a366410a91310b4e16a411840758d7201d4252808b09a60e9c353864320fa4604336867118ba194a045c01f137e2ccc05e85bb15dd01d600f89bf03762ccc25584ed1ed202f40b68b250116134c03a8aee81172ccc59283fd0d721a9c34084cd0a361e5203ac14d07fa344486c40458f3a2cca00fc6b921da1f64276857d008a1ecc31c801e808b01d40ef86b921da18e402287d880eb1aec508915502a6463c14786b922563bc40818091058e1f641d482b121da13b42be9181115a04b429d8421164a198c0e540618abe21e2022c4ed0afa007e2bd912b058e17842b981c10d1a19ec23f8017003e0aea01dc4bf1e7100d6022803b0016032413080350782036201ac00b0192011401d80350132129403780d105de03e4057908701ee022c03a8061011a07fc5e18b34811b15840758b0a8117158462c84e908e6191c28e850e80eb0bac04540458016032401a8045226e01d2022c00b019202340228a1081f3098408940458016032401d808d039201bc057804481ef0ed41d88b0a81b3158438d4035806a30dc06c800b006a023401d806f05de02bc50a8b25161a07fc59c403581b200d407c8a14806b002c07b80d9006a036c5688217167103de06c80f701f603e607c83e115a103ee50389f102b2284a07bc0d901ee2b440ac8b3881ef00ec2b08ac303aa05140328f7e81b3032461b800b019200ec2b085850f7e1bcc3c185610c8601bc05784031d262bbc6158b2d07f22cca064c0c908ae0a7c01d40c9801600ec321823d00160e9c1c98561037616143de87bf0f8e1fcc379876903a2073c057829b04ba13741d983d505f21d5201ac39907860f7c7fa818102f6067c01a403b8016441401d40a1891604a2045c24309ad00ee4e4803b115a036c08689bf042e266489b810d01b2002c01d84a5013204bc06488ad01b601d423a812680eb22b407d80a1094a026409780c901ee09841cc905f21ca0f0403a86510cb6195c14b8389038a312c09d808b035d01d61e082610e7e2e0c275862100e9049e4b183bd21d2191c27485df01a1043606c855f007622b406d8f9d12d90366005803b115a036c0468217133100ee4e089c9007604342af800b04c201bc08980af01b215fc3df878307f2273204dc35f0135044e32182b2821b27244cc83e112d900ee005808d00763ff406c810d03aa2642086c10d02261f0c4df403b80762724089cf2d001602342af84fe821b002c046801d079a0e2c086855f024e00ec0898f2d0afd049e2af80d90afe044e3e38769133225ec1c582d1223504364c889b712ee1dec168835b1095023e173808e8217) (ReplayFast.packedGroup 6 0xe6c35f90b509da167c77890ed0c6615cc16f8b81015e00d4070804115120e44167804584be0a0c395873703e101060bb86951a6d00d61cd86bf216a455477890ed0c66050405782df01d2079c48e4031800a2d3a016c00512b500ae8958ef1015e009c88686bd21da00ac4838a0913de02ac4f1402b8c6625340158ac500462b1a015cb2d0ff602ac5474027800a2cda011c4ab0ac62dc200ec0051656252c5658b31152611d42b18391059e097c246400b8c9a023a002c005008200b40058031073e098401a801d038605fa00ec0450046009c00e806a804f002c0228005006a00c402091371786026c585838f03b601d2011c005001600c401a802b008a010489b802d0046258c04d9033076613f40304023800a002c0228bc30062010401a802d004e1c244d9401d80160014018809b0081002e002803500a20014005801d0de61efc3da8afa803b00740058afb15de2f3c49f401d801600b44d2400b803a008c022800500160e9c03180410096001480881510101018e022800500160e9c011802d00821364025c56f00b5008e00e80050016008c2b783a70111008e0168ffd000a01042c187bf0de60114025838b076623a4011850f0d1e191c031800b00de02bc201808480c70d4c020810704520f14002800b02fa0e9c130802700fe01dc14d8509052d012e020802d186e012a028cc37008100b6016808b00c601441d98041000a002c03c80970abe104c81989fa812f0104002800b00f2011433f86951409022e2b98041000a002c1d281c10e12016a044c05b008101460208005001601e4022805100d708745024051800a002c020807922862842016c02d00a201140028bc300d6157c5894051805a0ef4035855f00820014005826103820f1444680510e1234d43b0808d15f5014602080050016450c016806b074a07047ae80bf04060314028406b800a2e8a028c261078a01fc0358261078a01fc7768229019601dc14b402d800a00d40318041000a002c028807909c200b2028c1c1000a002c02280510f7a0224819893e81130014243901112a21ba44a4405180821fcc0288709127d018e17a8005075215cc020800b00b7190c0af841c80a30014280402d800a254401687bd001601041e0800504c2105a020c041008b00140058035065501060228005006a016c028804100c600144cc815115ad016e0288934808b0114002800b00a215cc8aa841d02821a042328ada80a300140ad8051000a002c1cc8035065618b406b405180a2016c002803502b2255202dc005006a2532020c005006a010402d89f880c30014076808912c1016e0638051800a056a022c00500a10106020805b008a00140308f9b0015018600289351332076c566405b8082011422b800509c224d4566838b15ae06e45df4045800a13ea020c041000a002c195804500b6115c4cc806115b5016e002800b06563ff404b80811d050116002800b065601040228457126201844784045800a002c1958ffd077200145e189432022011447d836b050e1a5c287893f02e21a3c153835d066e2532020c04104d615cc0de800500160b7c20e83bd0d02016c045845715a62b6c56b8897159a147c255810b16aa2464170850f201a0ffc20081470d261a4431480dd070d022e002809701c20204228836a80b70ef4020800512a224ac1b582870d2e143c49a895512ae204c02d81730d261a4432480e7011502661c582b481170aac0854075800a00c4195894302ee11641ac891680c3001428f80b880a33c64005404b837e00144df894d01e62cb2022c00512ae05ac37980c280830014015800a805b00142c2401d800a00d200ac2fd07c9001604c86bb0d720184002801d002a010403a84d2802b1a9c321830b0029007635d801c800b1aec0028063003b00740208a10803b1ae403085fd008a0104002801d017a157c04584d300561a9c3218ffb062e00b434290ed0a96014402584568117022c04cc2c700c1022e022804101ea459c3808ec1178e01d602080f50d7201d4030c041000a1aec57740458082007461640418082011400289ff186e018a022c045008313040204045808a001400e86b900c209b461b8ffb0656022c22b855b00a10186022800500c230dc22b8a3715f5022e1d78f9b14fd01860028a7e808b001400e893e8077181c1a6401f9dde438a002c01f003a1ae400284d300560cac35386431ff61a04876856f0d760112016c6bb1ed1001600e801f185a02f405b855f0d72026416c800521da18cc07c8280800b007400f8c2d01320b6410280bd016e157c13682f501aa03d4016808b0a3a00ec0028d00803f30dc00f844b0d76007407b832b003e032435c86a70c863fec34090ed0ab615bc07e851f00c226dc2c080fb0f7903f64dc8b270b7a1c0407dc78b183501167b48045137d03de00f844b003e134c1c880c90d720b3c12f80f721da02f4319855f016e0a0c07cc7330ebe439a07bc0c9003e134c3dd80f58d7626fa04cc6bb14a1007e00e86b9003e02647cd82df0d4e0cac340899900c22b6a04cc0c9003e29cc17a8099073a0c4451f4099803e29cc00e8ad7091e03541ce82f50d723bec2898a3e803f0e7406486b901323e6c7c682df0d4e156c340801d065600ac35c8c91216a03d407b85bd003d03de38086f31d821efc5d68fe90b0103d64e48061168d)) (q (ReplayFast.packedGroup 6 0x442c35e85350a722d3459f803f1691008601b8021006a010403184a722161af429a85390a86019c6fc8075168e013c59c407581de16ec530406783762bfc70f8afa8083008401a804100c727fc8858535143a16ec50d4041804200d4020806301de00bc51f4063805e2ad201ac96d00c62664253910b0d7a14d429c8543139a270420c89c90b4200d2031c2cd04be06f48858535139a112425589c90e7a1822027c14d083235cc1e781a91b9501060178ad6807f16847d3403587fa3a22012c4ef061e0002010c0050006443401b910b0a6a29fc4f581bd154e2a8c4c5856318a21c042cd8aa88037002c13580130aea14c411d4013806a004c005826b22aa3bc415b912b034e066400d87d900ea018a00dc2b70cc230fc03a8076802700d415b912b0026006c3ec91810c49006e01a801b0cc230fa00dc035002644ac8c082b70c49004e8c7912b006a0adc77883a90ae6002c13581c10a6600843ec90ed230241f43468b69004a12dc33e84051f02006c7b38655014e198c0098d09007e32dc618403f800a0b0c18c8ccf12650086005826b0a663bc48aa918f006a0adc01183a903821ae4330865b0c423ab461f8067004212dc33c867d080a3e047b3801b12ea029c1c48d09058600fa01ad155006a06a48958041031e008c013805b005a01cc2a840419de202bc8958023075215cc005826b0a6601e43ec90ed230241f42f080250d1a12dc7c0803506a6009c020800518622e240274079801609ac01186b9006a034c8bc802700830d4c020403580460a8c0338027006a01cc6d94035800a24f401a892680c743b43ec83a90ae6008c005826b1db6218c8c0907d004a145c61a8f26809f0014618804f00e20ecc1e887611d822f1c5104041805a01cc002844d144100fe0318041007e00b203bd1810d1a19e4212851680eb188422a84610a2e218c63b86990d1901ce0028b8880c7018c0028b86809f0014027894a80e30014757406b800a2a4c610894a80cf001417b4063800a252c49382cd1265016e0028b4080470b7c011403f87b2067401f404f800a0d3c5074023a21a008c13083a5088a190c62240238ae6008c35c8ffa80473bc406283a503b2028c005826b005a009c23f804f004600fa027c005088a45540a98ef1019a0e940ec917f012615cc0e091830af245e46408c650cf601cc03880670a2e101434681a9056e17a40904041800a2b2c27d8a0e807f00144fb83251431008e0028bc71d821d8456f80991605007e0028b1c8017002c8ab804a8017002c027801f09da1af40318368803f002c01f86b91a0e013c01f86b900d6015c00584ed088244ac8aa8ef100ea1f648768cd1221a05040a980af07561a043198c35014a065c0208023140a287450a801f0539008e011805b16322c4c5868563022d008e4ab802312a90106276859f161625340208a1080d700fc35c804f00c6002a02bc53900ad018e1e2856d03820ea489587d921da1784346807f04c216ba01fc04f00160a2c027800b00ee018c035807908824434502803f13d501e6220890a80d701ac2b683a9221a1af45c085b680c7018c03bc00b009e0f1403ac56d03820ea4895910d0d7a16bc00987d903ae43b2035c5cb1285018e027800b16162534220885914221ff40bb871501c60782027c00509da013c1624061800a2992027d143009d00fe16d803e80bb0014555405b86aa0cea027c00b00b601e4027405b800a016c1d48027005a288455582db00ba02fc057834e80bb00140de8b4f09562f1c38b86091695016e1d2800b0ae6016a015c0051441002e005805d22ae2ad402e802b013a455c00590c513fe079c573402b80ba113c02e800b00c2018c02e9157001600ac4ff4063a2ae2bba030c05d22ae002c49f405d80160074025c00500aa256a00ec0051605002e005804b000a2b7c00e800b00970bd42b68577038244ac778918f0d7a44343ec80a921d90076030801d00160b5417a84ed0ae60ea48958ef100ba1ae47fd87d9170230d483e918122f6194c0128f1b00960ab202ec00500160f341c582f509da0174031804b190208cc3b087f32239018e069917a80bb00148aa8141225615cc16a838b05ea13b420e8681230201ec3d38b1d000a15cc20e8681231e3bc4062808722aa054c066814107160bd41e3820f06a20c04172830504650076030800b00c61ae417a81c10ae60ea48958ef11ff633443ec90ed015e029c8c0863300ba004c1e1801c80c7018c8aa83a90ae62e0401383c30d7e07d2031c0050ae63e341928b2a80c3002c227802c80a3001456f404b800a30f2005c06100a2012c005910d1de202bc4fc85a314e50186002804b15bd014649a804b8096002c35e910d22563bc408490ed015e18cc02882fd174901464aa8957125212ac8af8735121606f4304404b801600b40028a210ae60e2c5cf8bad0d721c3c8768ffb0e5a18cc0028b4b03de2aaa01ac0ff122900ae0708bb0801700ac270839b09da15cc77891550d7e0b7c057814102a643b485a8b81186a18cc0cb800b009624044f689d5006a2772025c4ed0b3e24d4025804181c60102025cabb00462ae2022c005147a24cc5388abf006b0b64894400ba2aa0e6c35f90b51de243b416f8c3502a613b40cb8633028202bc17a8035009603ac00583910089002e4f0800b13a5012e06788fe806b) (ReplayFast.packedGroup 6 0xa603e84ed0cce00a441980e300d5033e6a28d4101a634fa060c10f026e02cc0ef8fd91dca038c0498d408167007435e805680fb15d407d86b1019d00a62ba8029220d015600e8055034a15b41ed83770fd606ac09280c101f602ca02cc0e71b0d0076001802d00b20d84013806105ba0d7c00e807d076602343b087651d821bc408e80db22f600ae5e3802a811f02c47fc405981ae0484030801f011e0d8c00f901b00c201646ca412180820d92017c43b005d046621e802e822f10e40174083810600ba08ac521005d043621b802e821710d401740ff886600ba07ac431005d03b6217802e81a710b401740d1887e00ba05dcbcf0175033e29880f48197038c1a140a788ba029a032c2d100c9006e087801a8193442c001407184e601c205ec0d300e100de01b8002805315a401484b11d8a183c2718f27001a4452055c34b228204da012c0251b09029e29a8428814b33d401740a38b1a00ba04fd10d0005024e20c802e811f0b6402e4079832a2562037cdc900de340c13b8d2a80df09d413c8e2a80b711c407f802e807f072c017403387fa00be02d86bd007e253c2538033164a00bc6fc403f807e27040198b25005e0ecc59c806f17b100fe0198b25005e016c01f8a1516720c942208ad0807f00cc03c8b24806700cc02d856b1f1a300c59c8a9b142a0ef401f85b9138100fe02d856b1f1a2a6c59c8033051602ac5684033929e016c36283bf006600fa017c05b221a2a6c59c808f15a200bc50a80370156253a017c05b221a2a6c047802f15a1023e02d910d1536023c50a8441006e2704076894e811f016c8868a9b0ad61ae404987010f2a023c2538b3910b627043ec883b22aa1a0459e8141221644942b1851d1dbe2cfa049cec101262f1c4a740939d8230bc02d80931fa200ce2ba80328127016c2538ec1184e036c8868a9b0ad61ae452c82d70126194432783a115e63c9476e4093858619bc1148c1d0c49023e03c894e802f10842d985b1002d00660c984c51211005e7948017003204f2040ccdf19ae13c467040799672016c88685a5153501be16e8a5880a310444a2840e807f167c14980008047017400fc06f0046417c028803f000600b403883c1003d014601f806f0d7200ac27d8050807f1f0c01f401f8d72007c00e802b006a03341c981910b7901c6001804a807f417c01f402380060b1c011406f873242d4018406b9a7a351469f8d47034a033c6994047804214c488140458d86015a018c0d7008a08f406b810f008201140118643074e0384029803100f201bc0688261015e30146a88047012a31147b581150d7210741d5855b004e2ff416e807e80a7014c054838f0109014e1c58393011100c606b8041021e0114011803101c2026c047807b00fe022c02985568063035c02080e1021e0114011864300620a64037806b189639c41b28e531c9a1214064403181c2190c1d38c051aa200c406882970456098c6528365057100c607086431896011c1449043056605bc1b28d791c9a3954265803080d70d9468a40458082043c0498045003603840358071020e0354040809f20e2406c85d8e471c41027e04e80a701462f4c4c540458082032c05180bd008a262c053839d0d7e401404f80a481970104022810f01260b6406540938082025c03d8099008a01fc1ce86bf011e026c802809f0125011635f8d07008a0f9a083c0b9013202f2075cbc7012501c60388089072602a2074c0e900a10206087808080e7043c06a808119d9019e072806680d701cc03540cb81aa33ac040c49d0102028a05dc0410b7a02a205bc475091102ce04880ea816316ac2944099821e006c04c8027006a0b6c1d987b08133043c0024087813202c41ad80668103021c06580bb0101021e05b80b3010d03c61d983bb00cd03a616780f081af000c01640cf898e03a2063c0cf0aca031a067c38f179e073c05c814d018d01e606e80cf01ae0b4403c40c9817e01dc5cb80c880a71c0c02941038206390411c8e288207094c1238e1481ff089c750843f086a3a5a07ec4531fb103ee2a3902c81f303e464a825b1c5103e6128824f198d03de531821d149503d623d914e81e737cc59640d38ad6294a062c0491f3d016602e82050039011635f80f301ea0e6c2b986bf0d5618e4354863301e60a8c29581d906c23bc48aa80d3005a02bc61a9181028206941158653008a026403d80ab012d011602c80c50c3e011207ac57321c206a400585990aea09aa079c57300063fdc0d4910a81e30b4c04b40ef81ca0262062c0c501e202c2002c02700960012076c0b305b631f2075c19f05d903a621c8efd0ed5039e6fd84f11bcd0016002830081c3001464040dd800a2d9a06bc0051265033e002894a819b00145a540cb800a254a064c0051621031e0028b44818b00144fe40c3800a283a05fc005165502f60028a7c8173001457c40a9800a2bb2053c005150d029600289e881470014550409d800a2a4a04dc005148102660028a3c812f00145174093800a2762047c0051491022e0028a4e811300144de4087800a271a042c0051345020600288f880ff00144bc407b800a296a03cc005122901de0028ad480eb00144cb4067800a2b2a031cc0518cd01562b68ed70035013e1ba90228083001402a403f800a0b1201ac00513a100860108003800a000a010c021094e))) (q (q (ReplayFast.packedGroup 6 0x2a60ba80c880a31ae4028403f807e37ba03bc07700b9027e04f83a3181d007601981151bad001600e8004814f3c1c00240a1a006001203bc077000901460288004813b029c002409b89ca0012023c0470009015e02b8004813308ec00240398072001204bc7ed000902563f08004811b43d4002408b9f060012044c5750009021e2c4800480ff14d400240798a620012038c5690009018635e800480bf15dc002405d8b3a0012029c5970009013e2ca80048097163c00240498ad60012020c0031bdd00fe6f180d31ba900ee6f180ff1be100c68868004805b11bc01f402b8c0a0c82013c1011c9d008e0218022800b035c06e80410009006e0688e64800b00140168030800b009c00d805300c2043c00283b307a21d84760802a806f18947fc803a8047012409740198b3e01e2009c023006e000c361804f001200dc05780230fde00641b0836300061b0c0ef801304420e64884804b06fe0dc408482951ce2017411189170122037c63a81191ab5017601186c32212000c06540378046443401b404b8cc6030201bc0230d861fbc001804f01aa006463480230fde000c361804f01aa0d8c02f82a919d600dc0438ce6806f008c00186c3009e024401b8c7d0d864424065403780461fbc048801900061b0c02781df002600dc110839922120dfc1b881091ab601fc63a8cdb023230147848d60806f008c04880030d86013c63e40238046000e2538002806b125c69f402d912a000c0168037006a1ae4038856f1ff6017404c80cc806b009c001802d0096006c0018005005a0ecc01a8beb019900de01b810f01120f1c3624037806e00b2044c027009600b400d8053006a01841d9800507a21d8c3798bcf018d01e603c8000810f092c48b4085821603fc0698c7f1b7a3c0c6da407b80f6375203fcc751ab603d46ae407d80fa3a3c65e810b1d1101f603e802f01ea3a5203eccc301a6332a03dcc8701ea378a03bc0650b2a01aa03ac07d14c501ce05e8c8680cf322c0568c8880b3422c419812e80a301442c980591be101966f18dd501da37c2011c4a90027128406e84a1094a012c00984a1019a1284252802300ca019c01a804b005a0d4c02985570de61d8c1d983d080cf012c016808b017e02a404480750ace02d403380a104c2036c07180c3079220a415f8651084607a2032c4a1019a1284252802d01ce1284252804b005a019403a807300f6026404b4075813a026405f407389421294025802d00ca041c1ad807280cb1284252804b004600b403f808d00ce0224042807517fe1b5c0324067809600b403b80bf0152019c2b380a080ef012c029802d012a1bc408d80f1010e1d8c37980bb01ca01da043c3d117fe021a04ac7070eca02ec05c806500ed023625284a1004601fc025802d04c2025408d86ef0de21bcc3b2808d017602fc08980c6811b022404283b30119025625084a50096008c04a80e11b65025625284a10096098406d83c5012a3c5203fc04b00a600b403d809b011601fc2ab85670e02028476080db01de03ac4148261012b197c04a40e7816a00d206ec8950061008e25284a1004503660d68a5105b22a52064c2fb1afd02b608b8c82812302b4030801f021e1fbc3618019009e443404840ad8aaa0182040c06101021fbc298808106c203245f985550159032686383c1080d002e005826a8183323c1cc837f048102f66f881191ba902ce2d680bc8123043c06a810918dd0206030808114a244340d1408185ba0b648868a94803f024400f90f50102030429881a1210202ca040c0c10102007c87a8577012214c45e583c30165030612b801e8103007c3f780810a623be2059c59f055e000416a84f6815b0abc00082d300f9007e04880ad003e0372056c0e9012330dc03083c922ee020687a810f026e167c00084f705ba01f634a8a4a80c3043c011c061005a0b7416c8023004d01567ec88bb0259013e2b6800b220209aa022c04f1e29007688680088033007400c8045005300640d2801d21c2067c84081ab0d86440c2ce8ee500c604747ec823d186e00a44ac83f106120fac66d40298012005404040198356032400e80b300fa00a402a910d1cfa275c00c8cea80fb00740d5825680d702446f38dfb01a6376202ccdd5022e37ba028ce011bc2045c7034029805202cc0ef801d035601640288ee50246047c8818f030cc203ca028c059016601440cf81ab00d6016405980511fb200740d581372206129c32d86c680d73f64047802480b302cc0288fd9033e06ac0358059004a024402180b1082101ae02880291669014601480b303be00740cf81ab034a0d4c276807d01ce129c8808ee50cce014403580e3129901460218050805302cc0ef81ab005203247724091812203fc08b8dd2812337940768dd6805306ac05980c11fb2007404891030052015400e835311f6245c1d889551fc244344944091805201541a986b901221a3c2cf835f0042091447d4091803a0ec402a819f03560d4c0128001026e0244253802101f60d7c7d780f701b22d240568fe11551030601480b300aa00740cf81ab034a15d403e84a700c6039c88086b90cbe199c33280c10a2e3e4c000806d1c3209f441982f105322432060c3530d1e3fac30f82c3048a23c2014c0b303be00740cf81ab034a0d4c08780c11dca00a408ed10101cf151c23d90cd1b9d) (ReplayFast.packedGroup 5 0x25c1e485b508ce3bb4428801d1249006600f80d91dca011200ac0750002004c7dc8003002a023400c801f010900560848015019d008e03a80131f720212010c07500ce004a00dc0930d5e34b2009c075002608647ec802e8027000400180750026006c01081368037006c0354021805244b200dc00100ea000c0098043082202c403480248027004c02f80988027000400180750042004c09b80910035004e0498021005a0fec03a80010006002c0118a5d12f6276c05a85670026038c05b8a5122a22d5a011c021005a1dcc0418c95198e093400d4021800200b43b980750006002c4ac89550042009c0118195112a23ec04980f9121625341d88fe1006224a2013c02b0159008603a800100062564011868f005a1dcc058804d081a01dc34d86110042325c45f80ff09e2042c03640238002000c48b4021820601ca000c00100c20172000c00100ea01fc01e812f0052069c8968201004641e422f8d99063a01bc0108aee8047008c0328001007a04bc0d380750052068488f807f00aa00dc2da804900c200c40298f251b9a03dc6cc8249004d00f603a803d0032018401e8895129a01fc4ab80230b4201ec0d58df900b235c201ec0811b71008e03a8fb900810006011807f00ea00fc038805b035606840d3803d225a01240308c1d22aa014c023803709ee0002038c07500163014630805b804600fc04e807b007e01d47dc403f807e008c020c075008201c201fc065004601fc84540238046029402d80231e0600fa02dc02300fa031402d402380ea008c0058023017501d603c8089013101660198954806b024c01a8cf1090a37a2029c0030062014c02c809f014e022c17491390b3e3664047888f00e9023e0018dcd0c0e040407b4001811e000203ac0750171022e05980a680ef12cc33c809a80e7228c64a407181fa01ca037c0a91d0d01b663c8cd5068a32e2029c06d00a5015602480611839014e001832f084e19ba028c29900de24a2008c07900fe422c008404180fe01e410d403b809202aa015c02b199203fc66a402b8216034474f4023804601447ec802b000600ec020402b80463c0c0154051804600ac41980030115008e0158003004604bc02880531f3e016a028c071211500ae015800300ee017402880528057000c015803e80a7000c029808900a9006e00d80ae810b36dc0428dba806b376c01a8dd28037028c085801a814732b407f8cb08023103420785ab0b52004425d80870096003c006847f1c4d019e7dc80a2805f019c017811901a2375a05dcc051e5102e674c8ea301da3a42057ce6f195e043473140ad99a63a940868e9c805f019c6fd802f1bb1)) (q (ReplayFast.packedGroup 3 0xcc0028208800f0024040800d0002012c043807f00ea004400380171b6a36f40768db6801b0004004804b009e01d4001800b0cc619747dc80ab0062001405080d50fca33f400d8cf88013000400180750026198c01d80090002004c00a80030cc61dcc83780751f72024c02840098002004c00a8f9f001e000c2148039001a04143b9866320de0a6478180751f72002c00480930222337a00ac001002600543318094802b008c00a80010026197433180750006002c01080630032008403a80010006002c03180131f7219743318955003a3b9401a401d8002000c4aa802100ea002c031801500261974331808d0072) (ReplayFast.packedGroup 1 0x806100ad000603a80010006002c004807f000e25644aa88fb12ae06ec2b384750956))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27897 : (runProg 6 (evenMask 217) (s27897,get4 s27897 0) p27897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h39 h40 h60 h63 h76 h80 h84 h88 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3980,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5252,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1730,Z6378,Z1730,Z1730⟩,⟨(R u113 Z2602 113),(R (R Z7473 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z148,Z4350,Z148,Z148⟩,⟨Z1118,Z5443,Z1118,Z1118⟩,⟨Z1930,(R (R Z6782 u16 16) u80 80),Z1930,Z1930⟩,⟨Z2946,Z7696,Z2946,Z2946⟩⟩,⟨⟨Z343,Z4770,Z343,Z343⟩,⟨Z1328,(R (R Z5640 u60 60) u124 124),Z1328,Z1328⟩,⟨(R Z2212 u47 47),(R Z6947 u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3451⟩,⟨⟨(R u76 Z543 76),Z5091,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1491 93),(R Z6054 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4130,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z957,(R (R Z5304 u60 60) u124 124),Z957,Z957⟩,⟨(R Z1812 u103 103),(R Z6458 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2660 120),(R Z7506 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4432,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1148,(R Z5476 u102 102),Z1148,Z1148⟩,⟨(R u120 Z2073 120),Z6809,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7797 u40 40),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z383,Z4803,Z383,Z383⟩,⟨Z1359,Z5710,Z1359,Z1359⟩,⟨Z2244,Z6992,Z2244,Z2244⟩,Z3496⟩,⟨⟨(R u76 Z600 76),Z5121,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1532 93),Z6118,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4196,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z996,(R Z5347 u84 84),Z996,Z996⟩,⟨(R Z1840 u40 40),Z6562,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u120 Z2773 120),Z7599,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z275,(R (R Z4541 u60 60) u124 124),Z275,Z275⟩,⟨(R Z1196 u88 88),(R (R Z5529 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2140,Z6842,Z2140,Z2140⟩,(R u126 Z3306 126)⟩,⟨⟨Z459,Z4842,Z459,Z459⟩,⟨Z1394,(R (R Z5780 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u45 Z2306 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3546⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5154 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4272 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,Z6654,Z1860,Z1860⟩,⟨(R u120 Z2877 120),(R Z7651 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z308,(R (R Z4683 u60 60) u124 124),Z308,Z308⟩,⟨(R Z1225 u56 56),Z5587,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2182,Z6894,Z2182,Z2182⟩,Z3357⟩,⟨⟨(R u76 Z498 76),Z5061,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1445 76),(R Z5982 u88 88),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2333 45),(R Z7112 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3614⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5210,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1654 u88 88),(R (R Z6314 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3994,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z906,(R Z5259 u102 102),Z906,Z906⟩,⟨Z1737,Z6394,Z1737,Z1737⟩,⟨(R u113 Z2612 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z164,(R (R Z4360 u60 60) u124 124),Z164,Z164⟩,⟨Z1127,(R (R Z5451 u60 60) u124 124),Z1127,Z1127⟩,⟨(R Z1946 u40 40),(R (R Z6786 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u126 Z2990 126),(R Z7733 u40 40),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4775 u102 102),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1335,Z5657,Z1335,Z1335⟩,⟨Z2223,Z6954,Z2223,Z2223⟩,Z3456⟩,⟨⟨(R u76 Z547 76),Z5096,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6070 u40 40),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2466,(R (R Z7305 u16 16) u80 80),Z2466,Z2466⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4148,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R (R Z5318 u84 84) u102 102),Z980,Z980⟩,⟨(R Z1817 u103 103),(R Z6474 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2693 49),Z7533,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4472,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1160,(R (R Z5496 u60 60) u124 124),Z1160,Z1160⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z6818 u88 88),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R Z402 u88 88),(R (R Z4810 u60 60) u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1368,(R Z5719 u102 102),Z1368,Z1368⟩,⟨(R (R Z2268 u12 12) u60 60),Z7002,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3506⟩,⟨⟨(R u76 Z607 76),Z5128,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6134,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2507 113),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4215,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1000,(R Z5358 u84 84),Z1000,Z1000⟩,⟨Z1848,Z6578,Z1848,Z1848⟩,⟨(R u63 Z2802 63),Z7622,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z285,(R Z4555 u102 102),Z285,Z285⟩,⟨Z1200,Z5536,Z1200,Z1200⟩,⟨Z2152,Z6854,Z2152,Z2152⟩,Z3319⟩,⟨⟨Z476,Z4852,Z476,Z476⟩,⟨Z1408,(R (R (R Z5804 u60 60) u102 102) u124 124),Z1408,Z1408⟩,⟨(R u109 Z2315 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3563⟩,⟨⟨Z671,(R (R (R Z5162 u60 60) u102 102) u124 124),Z671,Z671⟩,⟨(R u93 Z1593 93),Z6254,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),Z5420,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,(R (R Z6716 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7659 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4700 u60 60) u124 124),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1281 93),Z5601,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R (R Z6933 u16 16) u80 80),Z2187,Z2187⟩,Z3375⟩,⟨⟨Z502,Z5067,Z502,Z502⟩,⟨(R u29 Z1469 29),(R Z5998 u40 40),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),(R Z7151 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3619⟩,⟨⟨(R Z771 u80 80),Z5217,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6326 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z5265 u60 60) u124 124),Z927,Z927⟩,⟨(R Z1761 u102 102),Z6414,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2616 113),(R Z7489 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z172 76),(R Z4385 u102 102),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1139,Z5458,Z1139,Z1139⟩,⟨(R u39 Z1989 39),(R Z6794 u88 88),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u63 Z3011 63),(R Z7746 u40 40),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z354,(R Z4788 u84 84),Z354,Z354⟩,⟨Z1347,(R Z5675 u102 102),Z1347,Z1347⟩,⟨Z2235,Z6964,Z2235,Z2235⟩,Z3463⟩,⟨⟨Z555,(R Z5106 u102 102),Z555,Z555⟩,⟨(R u29 Z1505 29),Z6082,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2473,(R Z7342 u88 88),Z2473,Z2473⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4163,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z986 u84 84),(R (R (R Z5324 u60 60) u84 84) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1822,(R Z6502 u40 40),Z1822,Z1822⟩,⟨(R Z2731 u125 125),(R Z7567 u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z255,(R (R Z4503 u60 60) u124 124),Z255,Z255⟩,⟨Z1186,Z5514,Z1186,Z1186⟩,⟨(R u109 Z2110 109),(R Z6823 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩,⟨⟨(R u1 Z408 1),Z4819,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,Z5733,Z1376,Z1376⟩,⟨(R u76 Z2275 76),Z7017,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3531⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5133,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1556 29),Z6150,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3735⟩⟩,⟨⟨⟨Z88,(R (R Z4242 u60 60) u124 124),Z88,Z88⟩,⟨Z1004,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1004,Z1004⟩,⟨Z1852,Z6594,Z1852,Z1852⟩,⟨(R u120 Z2820 120),(R Z7637 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4596 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1206,(R (R Z5548 u60 60) u124 124),Z1206,Z1206⟩,⟨Z2159,Z6863,Z2159,Z2159⟩,Z3328⟩,⟨⟨(R Z483 u12 12),(R Z4869 u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1412,(R (R Z5854 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R Z7083 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3574⟩,⟨⟨(R Z695 u16 16),(R (R Z5184 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1627 u16 16),Z6278,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2529 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4315,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1098,Z5426,Z1098,Z1098⟩,⟨Z1869,Z6734,Z1869,Z1869⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7669 u88 88),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4754,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1293 93),Z5611,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,(R (R Z6937 u16 16) u80 80),Z2198,Z2198⟩,Z3395⟩,⟨⟨Z512,(R Z5074 u84 84),Z512,Z512⟩,⟨(R u29 Z1477 29),Z6018,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3635⟩,⟨⟨Z776,Z5225,Z776,Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6342 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4040 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z933 u84 84),(R Z5280 u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u39 Z1770 39),Z6430,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2651 u56 56),Z7495,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4410 u60 60) u124 124),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1144 u88 88),Z5467,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),Z6800,(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨Z3041,(R Z7774 u40 40),Z3041,Z3041⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4799,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1354,(R (R Z5690 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2240,(R (R Z6974 u40 40) u88 88),Z2240,Z2240⟩,Z3488⟩,⟨⟨(R u76 Z593 76),(R (R Z5112 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1528 93),Z6102,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2484 u80 80),(R (R (R Z7403 u16 16) u40 40) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4179 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,(R Z5333 u84 84),Z992,Z992⟩,⟨Z1832,Z6542,Z1832,Z1832⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z7576 u88 88),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z264,(R Z4520 u102 102),Z264,Z264⟩,⟨Z1192,(R Z5523 u102 102),Z1192,Z1192⟩,⟨(R u109 Z2122 109),Z6833,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3264⟩,⟨⟨(R u65 Z440 65),Z4827,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R (R (R Z5758 u60 60) u102 102) u124 124),Z1382,Z1382⟩,⟨(R u76 Z2286 76),(R (R Z7069 u16 16) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3540⟩,⟨⟨Z618,Z5141,Z618,Z618⟩,⟨(R u29 Z1567 29),Z6178,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4256 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1008,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1008,Z1008⟩,⟨Z1856,(R Z6614 u40 40),Z1856,Z1856⟩,⟨(R u120 Z2869 120),(R Z7642 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z299 u102 102),Z4655,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1213,Z5566,Z1213,Z1213⟩,⟨Z2176,(R (R Z6886 u16 16) u80 80),Z2176,Z2176⟩,Z3339⟩,⟨⟨Z491,(R (R Z4891 u60 60) u124 124),Z491,Z491⟩,⟨Z1418,Z5966,Z1418,Z1418⟩,⟨(R (R u109 Z2328 109) u125 125),Z7106,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3594⟩,⟨⟨(R Z720 u80 80),(R Z5203 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1631 u16 16),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2549 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4332,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1111,Z5436,Z1111,Z1111⟩,⟨(R u45 Z1880 45),Z6773,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2921 113),(R Z7684 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z331,Z4763,Z331,Z331⟩,⟨Z1310,(R Z5620 u102 102),Z1310,Z1310⟩,⟨Z2205,(R (R Z6942 u16 16) u80 80),Z2205,Z2205⟩,Z3422⟩,⟨⟨(R Z536 u12 12),(R Z5083 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),Z6038,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),(R Z7227 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5232 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6358,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R (R (R Z7467 u16 16) u40 40) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3988 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,Z5253,Z883,Z883⟩,⟨Z1734,Z6382,Z1734,Z1734⟩,⟨(R u113 Z2603 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z160,(R (R Z4357 u60 60) u124 124),Z160,Z160⟩,⟨Z1119,Z5447,Z1119,Z1119⟩,⟨Z1931,(R (R Z6783 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u126 Z2978 126),Z7699,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z347,Z4771,Z347,Z347⟩,⟨Z1329,(R (R Z5644 u60 60) u124 124),Z1329,Z1329⟩,⟨(R Z2215 u47 47),Z6950,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3452⟩,⟨⟨(R u76 Z544 76),Z5092,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1493 93),Z6058,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2458 u16 16) u47 47),(R (R Z7298 u16 16) u80 80),(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4132,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z959,(R Z5313 u84 84),Z959,Z959⟩,⟨(R Z1813 u103 103),(R (R Z6462 u40 40) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2666 120),(R Z7511 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z218,(R (R Z4458 u60 60) u124 124),Z218,Z218⟩,⟨Z1154,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1154,Z1154⟩,⟨Z2074,Z6811,Z2074,Z2074⟩,⟨(R u126 Z3201 126),(R Z7806 u40 40),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z386,(R Z4804 u102 102),Z386,Z386⟩,⟨Z1360,Z5712,Z1360,Z1360⟩,⟨Z2247,Z6994,Z2247,Z2247⟩,Z3498⟩,⟨⟨(R u76 Z601 76),Z5122,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z6122 u88 88),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2503 49),(R (R Z7410 u16 16) u80 80),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4203,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z997,(R (R (R Z5349 u60 60) u84 84) u124 124),Z997,Z997⟩,⟨Z1845,Z6566,Z1845,Z1845⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z7606 u40 40),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z276,(R (R Z4542 u60 60) u124 124),Z276,Z276⟩,⟨(R Z1197 u88 88),Z5532,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2145,(R Z6848 u40 40),Z2145,Z2145⟩,(R u120 Z3310 120)⟩,⟨⟨Z465,(R (R Z4846 u60 60) u124 124),Z465,Z465⟩,⟨Z1395,(R Z5796 u102 102),Z1395,Z1395⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R Z7074 u16 16) u40 40) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3547⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5158 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),Z6238,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4276 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1861,Z6658,Z1861,Z1861⟩,⟨(R u120 Z2878 120),(R Z7653 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4684 u60 60) u124 124),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1226 u56 56),(R Z5589 u102 102),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2184,Z6896,Z2184,Z2184⟩,Z3359⟩,⟨⟨(R u76 Z499 76),Z5062,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1451 76),Z5986,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2334 45),(R Z7113 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3615⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5211,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1655 u80 80),(R (R (R Z6318 u16 16) u40 40) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2554 113),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4006,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,Z5261,Z907,Z907⟩,⟨Z1753,(R Z6402 u88 88),Z1753,Z1753⟩,⟨(R u113 Z2613 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z165 u12 12),Z4374,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1128,Z5454,Z1128,Z1128⟩,⟨(R Z1947 u40 40),(R (R Z6787 u16 16) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u126 Z2991 126),Z7734,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4781 u60 60) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1342,(R (R Z5660 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2224,(R Z6959 u88 88),Z2224,Z2224⟩,Z3458⟩,⟨⟨(R u76 Z548 76),(R (R Z5099 u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1501 29),Z6074,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2467,(R Z7320 u88 88),Z2467,Z2467⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4154 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z983 u84 84),(R Z5320 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,(R Z6478 u88 88),Z1818,Z1818⟩,⟨(R u113 Z2708 113),Z7534,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4475,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1165,(R (R Z5500 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u45 Z2084 45),(R Z6819 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4815,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1369,(R Z5720 u102 102),Z1369,Z1369⟩,⟨Z2269,Z7004,Z2269,Z2269⟩,Z3527⟩,⟨⟨(R u76 Z611 76),(R Z5129 u102 102),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1553,(R Z6138 u40 40),Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4216,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1001,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1001,Z1001⟩,⟨Z1849,Z6582,Z1849,Z1849⟩,⟨(R u63 Z2805 63),Z7629,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z287,(R (R Z4579 u60 60) u124 124),Z287,Z287⟩,⟨Z1202,Z5537,Z1202,Z1202⟩,⟨Z2156,(R Z6856 u40 40),Z2156,Z2156⟩,Z3320⟩,⟨⟨Z477,Z4854,Z477,Z477⟩,⟨Z1409,(R (R (R Z5808 u60 60) u102 102) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2317 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3564⟩,⟨⟨(R Z692 u16 16),Z5172,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1604 u127 127),Z6258,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2525 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,(R Z5422 u102 102),Z1091,Z1091⟩,⟨Z1866,(R Z6719 u88 88),Z1866,Z1866⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7661 u40 40) u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u39 Z316 39),Z4751,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1286 93),Z5602,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2188,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2188,Z2188⟩,Z3378⟩,⟨⟨Z503,Z5068,Z503,Z503⟩,⟨(R u29 Z1470 29),Z6002,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7154,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3620⟩,⟨⟨(R Z772 u80 80),(R (R Z5219 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6330 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4037 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z930 u84 84),(R Z5268 u102 102),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1762,(R Z6418 u40 40),Z1762,Z1762⟩,⟨(R u113 Z2617 113),Z7490,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4387 u102 102),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1140,Z5459,Z1140,Z1140⟩,⟨(R u39 Z1990 39),Z6795,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u63 Z3016 63),Z7748,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z356,(R Z4789 u84 84),Z356,Z356⟩,⟨Z1348,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1348,Z1348⟩,⟨Z2237,Z6966,Z2237,Z2237⟩,Z3464⟩,⟨⟨Z556,Z5108,Z556,Z556⟩,⟨(R u29 Z1506 29),Z6086,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,(R (R Z7398 u16 16) u80 80),Z2475,Z2475⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4164,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,(R Z5328 u84 84),Z988,Z988⟩,⟨Z1826,Z6518,Z1826,Z1826⟩,⟨Z2734,(R (R Z7570 u40 40) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z261,(R (R Z4504 u60 60) u124 124),Z261,Z261⟩,⟨Z1187,Z5516,Z1187,Z1187⟩,⟨(R u109 Z2115 109),(R Z6828 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u63 (R (R Z3234 u47 47) u61 61) 63)⟩,⟨⟨(R u1 Z421 1),Z4821,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1377,(R (R Z5735 u60 60) u124 124),Z1377,Z1377⟩,⟨(R u76 Z2277 76),(R (R Z7038 u16 16) u80 80),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3533⟩,⟨⟨(R u76 Z615 76),(R (R Z5135 u60 60) u124 124),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6154,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2512 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4243 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1005,(R (R Z5373 u84 84) u102 102),Z1005,Z1005⟩,⟨Z1853,(R Z6602 u40 40),Z1853,Z1853⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7638 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4603 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1207,(R Z5552 u102 102),Z1207,Z1207⟩,⟨Z2160,Z6867,Z2160,Z2160⟩,Z3333⟩,⟨⟨(R u76 Z486 76),(R Z4871 u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1413,Z5954,Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z7095 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3575⟩,⟨⟨Z696,(R Z5193 u84 84),Z696,Z696⟩,⟨Z1628,Z6286,Z1628,Z1628⟩,⟨(R u49 Z2530 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4316,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1106,(R (R Z5428 u60 60) u124 124),Z1106,Z1106⟩,⟨Z1870,Z6735,Z1870,Z1870⟩,⟨Z2893,(R Z7672 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z321,Z4755,Z321,Z321⟩,⟨Z1304,(R (R Z5614 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2199,(R (R (R Z6938 u16 16) u40 40) u80 80),Z2199,Z2199⟩,Z3397⟩,⟨⟨Z525,(R Z5076 u84 84),Z525,Z525⟩,⟨(R (R u29 Z1483 29) u61 61),Z6022,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7193 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5226 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6346 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R (R (R Z5282 u60 60) u102 102) u124 124),Z934,Z934⟩,⟨Z1789,Z6434,Z1789,Z1789⟩,⟨(R Z2652 u60 60),Z7500,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4412 u60 60) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1145 u88 88),(R (R Z5470 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),Z6805,(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7776,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4800,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1356,(R (R Z5695 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2241,(R Z6976 u88 88),Z2241,Z2241⟩,Z3489⟩,⟨⟨(R u76 Z594 76),Z5115,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1529 93),Z6106,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2485 u80 80),(R (R Z7404 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4180 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,(R Z5334 u84 84),Z993,Z993⟩,⟨Z1833,Z6546,Z1833,Z1833⟩,⟨(R u120 Z2764 120),(R Z7577 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z267,Z4528,Z267,Z267⟩,⟨Z1193,Z5525,Z1193,Z1193⟩,⟨Z2133,Z6839,Z2133,Z2133⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z446 65),(R Z4829 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5768,Z1383,Z1383⟩,⟨(R Z2289 u124 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3542⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5142,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6186 u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2516 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4258 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1009,(R (R Z5385 u84 84) u102 102),Z1009,Z1009⟩,⟨Z1857,(R Z6626 u40 40),Z1857,Z1857⟩,⟨(R u120 Z2871 120),(R Z7643 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z300,(R (R Z4663 u60 60) u124 124),Z300,Z300⟩,⟨Z1215,(R (R Z5569 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2177,(R Z6889 u88 88),Z2177,Z2177⟩,Z3351⟩,⟨⟨Z492,(R (R Z4895 u60 60) u124 124),Z492,Z492⟩,⟨Z1424,(R (R Z5970 u16 16) u80 80),Z1424,Z1424⟩,⟨Z2329,(R Z7108 u88 88),Z2329,Z2329⟩,Z3595⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5205 u60 60) u84 84) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1632 u16 16),(R (R Z6306 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2550 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3813⟩⟩,⟨⟨⟨Z139,(R Z4333 u102 102),Z139,Z139⟩,⟨Z1114,Z5437,Z1114,Z1114⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6779 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2927 113),Z7688,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z332,(R (R Z4765 u60 60) u124 124),Z332,Z332⟩,⟨Z1321,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1321,Z1321⟩,⟨Z2209,(R (R Z6944 u16 16) u80 80),Z2209,Z2209⟩,Z3424⟩,⟨⟨(R u76 Z539 76),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1487 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7237 u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5238 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z6362,Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3990,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,(R (R Z5255 u60 60) u124 124),Z894,Z894⟩,⟨Z1735,Z6386,Z1735,Z1735⟩,⟨(R u113 Z2604 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z4358 u60 60) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1120,Z5448,Z1120,Z1120⟩,⟨Z1943,(R (R Z6784 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u126 Z2979 126),(R Z7706 u40 40),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z348 u103 103),Z4772,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1330,(R Z5654 u102 102),Z1330,Z1330⟩,⟨Z2217,(R Z6951 u40 40),Z2217,Z2217⟩,Z3454⟩,⟨⟨(R u76 Z545 76),(R Z5093 u102 102),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1494 93),Z6062,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u47 47),(R (R Z7300 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u47 47),(R (R (R Z2459 u16 16) u40 40) u47 47)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4134,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,(R Z5316 u84 84),Z960,Z960⟩,⟨(R Z1814 u103 103),(R Z6466 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7512,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4459 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z5488,Z1155,Z1155⟩,⟨(R u120 Z2075 120),Z6812,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7821,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨Z392,Z4806,Z392,Z392⟩,⟨Z1362,(R (R Z5714 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2253,Z6995,Z2253,Z2253⟩,Z3500⟩,⟨⟨(R u76 Z605 76),(R (R Z5124 u60 60) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1534 93),Z6126,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4207,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z998,(R (R Z5354 u84 84) u102 102),Z998,Z998⟩,⟨Z1846,(R Z6570 u40 40),Z1846,Z1846⟩,⟨(R u126 Z2778 126),Z7612,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z281,(R (R Z4543 u60 60) u124 124),Z281,Z281⟩,⟨(R Z1198 u88 88),(R Z5533 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,Z6849,Z2150,Z2150⟩,Z3317⟩,⟨⟨Z466,Z4849,Z466,Z466⟩,⟨Z1396,(R Z5797 u102 102),Z1396,Z1396⟩,⟨(R u109 Z2313 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3550⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5159 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z6242,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2522,Z2522⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4278 u84 84) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1862,Z6666,Z1862,Z1862⟩,⟨(R u120 Z2880 120),(R Z7654 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4698 u60 60) u124 124),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1254,Z5591,Z1254,Z1254⟩,⟨Z2185,Z6922,Z2185,Z2185⟩,Z3366⟩,⟨⟨(R u76 Z500 76),(R Z5064 u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5990,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2336 45),(R Z7116 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3617⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5213 u102 102),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6321 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4008,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z5262,Z908,Z908⟩,⟨(R Z1759 u102 102),Z6406,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2614 113),(R (R Z7485 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z166 u12 12),Z4378,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1131,(R Z5455 u102 102),Z1131,Z1131⟩,⟨(R Z1948 u40 40),(R (R Z6791 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2996 u124 124),Z7735,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4784 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1343,(R (R Z5669 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2230,Z6961,Z2230,Z2230⟩,Z3460⟩,⟨⟨Z550,Z5103,Z550,Z550⟩,⟨(R u29 Z1502 29),Z6078,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2469,(R Z7332 u88 88),Z2469,Z2469⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4155 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z984 u84 84),(R Z5321 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1820,Z6494,Z1820,Z1820⟩,⟨(R u113 Z2714 113),Z7546,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,Z4476,Z244,Z244⟩,⟨Z1167,Z5511,Z1167,Z1167⟩,⟨(R u45 Z2090 45),(R Z6820 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4816,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1370,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1370,Z1370⟩,⟨Z2270,Z7007,Z2270,Z2270⟩,Z3528⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5131,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1554 29),Z6142,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4219 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1002,(R Z5367 u84 84),Z1002,Z1002⟩,⟨Z1850,Z6586,Z1850,Z1850⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7633 u88 88),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z290,(R (R Z4580 u60 60) u124 124),Z290,Z290⟩,⟨Z1203,(R (R Z5539 u60 60) u124 124),Z1203,Z1203⟩,⟨Z2157,(R Z6857 u40 40),Z2157,Z2157⟩,Z3323⟩,⟨⟨Z478,(R (R Z4856 u60 60) u124 124),Z478,Z478⟩,⟨Z1410,(R (R Z5840 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u109 Z2318 109),(R (R Z7081 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3566⟩,⟨⟨(R Z693 u16 16),(R (R Z5175 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1606,(R Z6262 u40 40),Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4313,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z5424,Z1095,Z1095⟩,⟨Z1867,Z6722,Z1867,Z1867⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7666 u40 40) u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z317,(R Z4752 u84 84),Z317,Z317⟩,⟨(R u93 Z1287 93),Z5603,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,(R (R Z6935 u16 16) u80 80),Z2189,Z2189⟩,Z3382⟩,⟨⟨Z504,(R (R Z5070 u60 60) u124 124),Z504,Z504⟩,⟨(R u29 Z1474 29),Z6006,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),Z7169,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3632⟩,⟨⟨(R Z773 u80 80),Z5223,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6334 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R (R Z7460 u16 16) u80 80),Z2575,Z2575⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4038 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z931 u84 84),(R (R Z5274 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1763 u102 102),Z6422,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7492,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u76 Z178 76),Z4402,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1142 u88 88),(R (R Z5461 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1993 39),Z6797,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u63 Z3018 63),(R Z7769 u40 40),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z359,(R Z4794 u84 84),Z359,Z359⟩,⟨Z1349,Z5687,Z1349,Z1349⟩,⟨Z2238,(R Z6971 u88 88),Z2238,Z2238⟩,Z3465⟩,⟨⟨Z557,Z5109,Z557,Z557⟩,⟨(R u29 Z1508 29),Z6090,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2478,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2478,Z2478⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4170,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R Z5329 u84 84),Z990,Z990⟩,⟨Z1827,Z6534,Z1827,Z1827⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7571 u88 88),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z262,Z4516,Z262,Z262⟩,⟨Z1190,(R (R Z5518 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u109 Z2116 109),Z6829,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u63 (R (R Z3235 u47 47) u61 61) 63)⟩,⟨⟨Z429,(R (R Z4823 u60 60) u124 124),Z429,Z429⟩,⟨Z1380,(R (R Z5740 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u76 Z2281 76),(R Z7041 u88 88),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3534⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5138,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1565 29),Z6162,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4244 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1006,(R Z5376 u84 84),Z1006,Z1006⟩,⟨Z1854,(R Z6606 u40 40),Z1854,Z1854⟩,⟨(R u120 Z2867 120),(R Z7640 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4611 u60 60) u102 102) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1209,(R Z5554 u102 102),Z1209,Z1209⟩,⟨Z2162,Z6872,Z2162,Z2162⟩,Z3335⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1414,Z5958,Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z7100,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3589⟩,⟨⟨(R Z718 u80 80),(R Z5194 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1629 u16 16),(R (R Z6294 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2531 49),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4326,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1107,Z5431,Z1107,Z1107⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6736 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2907 49),(R Z7677 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z328,Z4757,Z328,Z328⟩,⟨Z1307,(R Z5618 u102 102),Z1307,Z1307⟩,⟨Z2203,(R (R Z6940 u16 16) u80 80),Z2203,Z2203⟩,Z3410⟩,⟨⟨Z528,(R Z5078 u84 84),Z528,Z528⟩,⟨(R u93 Z1484 93),Z6030,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5229,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6350,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4126 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R (R Z5295 u60 60) u124 124),Z936,Z936⟩,⟨Z1799,(R Z6450 u88 88),Z1799,Z1799⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7501 u88 88),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z194,Z4428,Z194,Z194⟩,⟨Z1146,(R Z5474 u102 102),Z1146,Z1146⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),(R Z6806 u88 88),(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7780,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4801,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1357,(R (R Z5699 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2242,Z6982,Z2242,Z2242⟩,Z3491⟩,⟨⟨(R u76 Z595 76),Z5117,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z6110 u16 16) u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2486 u80 80),(R (R Z7405 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4192 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z994,(R Z5335 u84 84),Z994,Z994⟩,⟨Z1834,Z6550,Z1834,Z1834⟩,⟨(R u126 Z2769 126),Z7582,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z268,Z4532,Z268,Z268⟩,⟨Z1194,Z5526,Z1194,Z1194⟩,⟨Z2136,(R Z6840 u40 40),Z2136,Z2136⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u65 Z447 65),Z4833,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R (R Z5771 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u45 Z2298 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3543⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5143,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6194,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2517 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4260 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,(R (R (R (R Z5387 u60 60) u84 84) u102 102) u124 124),Z1042,Z1042⟩,⟨Z1858,Z6630,Z1858,Z1858⟩,⟨(R u120 Z2872 120),(R (R Z7644 u40 40) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z302,(R (R Z4664 u60 60) u124 124),Z302,Z302⟩,⟨Z1218,(R (R Z5574 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2178,Z6891,Z2178,Z2178⟩,Z3352⟩,⟨⟨(R u76 Z496 76),Z5058,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1440,Z5974,Z1440,Z1440⟩,⟨(R u45 Z2330 45),(R Z7109 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3596⟩,⟨⟨Z722,Z5208,Z722,Z722⟩,⟨Z1639,(R (R Z6309 u16 16) u80 80),Z1639,Z1639⟩,⟨(R u113 Z2551 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3816⟩⟩,⟨⟨⟨Z141,(R Z4334 u102 102),Z141,Z141⟩,⟨Z1116,Z5438,Z1116,Z1116⟩,⟨(R u109 Z1917 109),(R (R Z6780 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2928 113),Z7691,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z334,(R Z4768 u84 84),Z334,Z334⟩,⟨Z1322,Z5632,Z1322,Z1322⟩,⟨(R Z2210 u47 47),(R (R Z6945 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3427⟩,⟨⟨(R u76 Z541 76),Z5088,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1489 93),Z6046,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R Z7240 u40 40),Z2435,Z2435⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5242,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,Z6366,Z1723,Z1723⟩,⟨(R u49 Z2589 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3992,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z905,Z5258,Z905,Z905⟩,⟨Z1736,Z6390,Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R (R Z7478 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4359 u60 60) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1121,Z5449,Z1121,Z1121⟩,⟨(R Z1945 u40 40),(R (R (R Z6785 u16 16) u40 40) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 Z2989 126),(R Z7709 u40 40),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z349 u103 103),Z4773,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1333,Z5656,Z1333,Z1333⟩,⟨Z2220,Z6953,Z2220,Z2220⟩,Z3455⟩,⟨⟨(R u76 Z546 76),Z5095,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1496 93),Z6066,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u47 47),(R (R Z7301 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u47 47),(R (R (R Z2460 u16 16) u40 40) u47 47)⟩,Z3675⟩⟩,⟨⟨⟨Z35,Z4146,Z35,Z35⟩,⟨Z979,(R Z5317 u84 84),Z979,Z979⟩,⟨Z1815,(R Z6470 u88 88),Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z7516,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4460 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1158,(R (R Z5491 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u120 Z2076 120),Z6817,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4808,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1364,(R Z5718 u102 102),Z1364,Z1364⟩,⟨(R (R Z2266 u12 12) u60 60),Z6996,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3505⟩,⟨⟨(R u76 Z606 76),Z5127,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6130,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2506 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4212,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,(R Z5357 u84 84),Z999,Z999⟩,⟨Z1847,Z6574,Z1847,Z1847⟩,⟨Z2787,Z7614,Z2787,Z2787⟩⟩,⟨⟨Z284,(R (R Z4544 u60 60) u124 124),Z284,Z284⟩,⟨(R Z1199 u88 88),Z5535,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,Z6850,Z2151,Z2151⟩,Z3318⟩,⟨⟨Z469,(R Z4850 u102 102),Z469,Z469⟩,⟨Z1407,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2314 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3551⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5160 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),(R Z6246 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4280 u84 84) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),Z5418,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,Z6674,Z1863,Z1863⟩,⟨(R u120 Z2883 120),(R Z7655 u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z314,(R (R Z4699 u60 60) u124 124),Z314,Z314⟩,⟨(R u29 Z1255 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2186,(R (R Z6932 u16 16) u80 80),Z2186,Z2186⟩,Z3373⟩,⟨⟨(R u76 Z501 76),Z5066,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1468 29),Z5994,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),(R Z7117 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3618⟩,⟨⟨(R Z750 u47 47),Z5216,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6322 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4016 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,Z5263,Z926,Z926⟩,⟨(R Z1760 u102 102),Z6410,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2615 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z167 u12 12),Z4384,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1138,Z5457,Z1138,Z1138⟩,⟨(R Z1950 u40 40),Z6793,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2999,(R Z7741 u40 40),Z2999,Z2999⟩⟩,⟨⟨Z353,(R Z4785 u84 84),Z353,Z353⟩,⟨Z1344,(R Z5674 u102 102),Z1344,Z1344⟩,⟨Z2233,Z6962,Z2233,Z2233⟩,Z3462⟩,⟨⟨Z551,Z5104,Z551,Z551⟩,⟨(R u29 Z1503 29),Z6081,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2472,(R Z7341 u88 88),Z2472,Z2472⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4156 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z985 u84 84),(R Z5322 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1821,Z6498,Z1821,Z1821⟩,⟨(R u113 Z2719 113),Z7556,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,(R (R Z4502 u60 60) u124 124),Z247,Z247⟩,⟨Z1172,(R Z5512 u102 102),Z1172,Z1172⟩,⟨Z2107,(R Z6822 u88 88),Z2107,Z2107⟩,(R u63 Z3216 63)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4817 u102 102),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1374,Z5732,Z1374,Z1374⟩,⟨(R u76 Z2272 76),Z7016,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3530⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5132,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1555 29),Z6146,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4220 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1003,(R Z5368 u84 84),Z1003,Z1003⟩,⟨Z1851,Z6590,Z1851,Z1851⟩,⟨(R u120 Z2817 120),(R (R Z7635 u40 40) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z294,(R Z4595 u102 102),Z294,Z294⟩,⟨Z1204,(R Z5542 u102 102),Z1204,Z1204⟩,⟨Z2158,(R Z6862 u40 40),Z2158,Z2158⟩,Z3325⟩,⟨⟨(R Z481 u12 12),(R (R Z4865 u60 60) u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1411,(R (R Z5844 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z7082,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3568⟩,⟨⟨(R Z694 u16 16),(R (R Z5180 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1624,Z6270,Z1624,Z1624⟩,⟨(R u49 Z2528 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4314,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1096,Z5425,Z1096,Z1096⟩,⟨Z1868,(R (R Z6733 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7667 u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u39 Z318 39),Z4753,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1292 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,(R (R Z6936 u16 16) u80 80),Z2197,Z2197⟩,Z3393⟩,⟨⟨Z510,(R Z5073 u84 84),Z510,Z510⟩,⟨(R u29 Z1475 29),Z6014,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3633⟩,⟨⟨(R Z774 u80 80),Z5224,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6341 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R (R (R Z7461 u16 16) u40 40) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4039 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z932 u84 84),(R Z5278 u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,Z6426,Z1765,Z1765⟩,⟨(R (R Z2650 u56 56) u60 60),Z7494,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4409 u60 60) u124 124),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1143 u88 88),(R Z5464 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1996 39),Z6799,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z3023 u60 60),(R Z7770 u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z365,(R (R (R Z4796 u60 60) u84 84) u124 124),Z365,Z365⟩,⟨Z1353,Z5688,Z1353,Z1353⟩,⟨Z2239,(R Z6973 u88 88),Z2239,Z2239⟩,Z3467⟩,⟨⟨Z564,Z5110,Z564,Z564⟩,⟨(R u93 Z1527 93),Z6094,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2483 u80 80),(R (R Z7400 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4178 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z991,(R Z5330 u84 84),Z991,Z991⟩,⟨Z1828,(R Z6538 u40 40),Z1828,Z1828⟩,⟨(R Z2757 u56 56),(R Z7572 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z263,(R Z4518 u102 102),Z263,Z263⟩,⟨Z1191,Z5521,Z1191,Z1191⟩,⟨(R u109 Z2121 109),Z6830,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R u65 Z434 65),Z4826,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R (R Z5744 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u76 Z2283 76),Z7066,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3536⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z5139 u102 102),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6174 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2514 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4254 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1007,(R Z5377 u84 84),Z1007,Z1007⟩,⟨Z1855,(R Z6610 u40 40),Z1855,Z1855⟩,⟨(R u120 Z2868 120),(R Z7641 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4612 u60 60) u102 102) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1212,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1212,Z1212⟩,⟨Z2171,Z6885,Z2171,Z2171⟩,Z3337⟩,⟨⟨(R u76 Z489 76),(R (R Z4886 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1415,Z5962,Z1415,Z1415⟩,⟨(R u109 Z2326 109),Z7101,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3591⟩,⟨⟨(R Z719 u80 80),(R Z5197 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1630 u16 16),(R (R Z6298 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2532 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4328,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1108,Z5432,Z1108,Z1108⟩,⟨(R u45 Z1879 45),Z6742,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2916 u61 61),(R Z7683 u88 88),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z329,(R Z4759 u102 102),Z329,Z329⟩,⟨Z1309,(R Z5619 u102 102),Z1309,Z1309⟩,⟨Z2204,(R (R Z6941 u16 16) u80 80),Z2204,Z2204⟩,Z3413⟩,⟨⟨Z531,(R (R Z5079 u84 84) u102 102),Z531,Z531⟩,⟨(R u93 Z1485 93),Z6034,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5230,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6354 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4128 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R (R Z5300 u60 60) u124 124),Z941,Z941⟩,⟨Z1800,(R Z6454 u88 88),Z1800,Z1800⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7503 u88 88),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4431,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),(R Z5475 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6807,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7785,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z380,Z4802,Z380,Z380⟩,⟨Z1358,(R Z5708 u102 102),Z1358,Z1358⟩,⟨Z2243,Z6986,Z2243,Z2243⟩,Z3495⟩,⟨⟨(R u76 Z599 76),Z5120,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1531 93),Z6114,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2487 u80 80),(R (R Z7406 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4194,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z995,(R (R (R Z5337 u60 60) u84 84) u124 124),Z995,Z995⟩,⟨Z1838,Z6554,Z1838,Z1838⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z7589 u40 40),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z270,Z4534,Z270,Z270⟩,⟨(R Z1195 u88 88),Z5527,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2138,Z6841,Z2138,Z2138⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z455,(R (R Z4835 u60 60) u124 124),Z455,Z455⟩,⟨Z1391,(R (R Z5776 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u45 Z2299 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3545⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5145 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1580 93),Z6198,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4265 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),(R Z5398 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,Z6638,Z1859,Z1859⟩,⟨(R u120 Z2874 120),(R Z7646 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z305,(R (R Z4681 u60 60) u124 124),Z305,Z305⟩,⟨(R Z1224 u56 56),(R (R Z5578 u60 60) u124 124),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2180,Z6892,Z2180,Z2180⟩,Z3353⟩,⟨⟨(R u76 Z497 76),Z5059,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1442 76),Z5978,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2331 45),(R Z7111 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3613⟩,⟨⟨Z724,Z5209,Z724,Z724⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6310 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3817⟩⟩,⟨⟨⟨Z147,(R Z4336 u102 102),Z147,Z147⟩,⟨Z1117,(R (R Z5440 u60 60) u124 124),Z1117,Z1117⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2942 u125 125),Z7692,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z340,Z4769,Z340,Z340⟩,⟨Z1327,(R (R Z5635 u60 60) u124 124),Z1327,Z1327⟩,⟨(R Z2211 u47 47),Z6946,(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3430⟩,⟨⟨(R u76 Z542 76),Z5089,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1490 93),Z6050,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2456 u40 40) u47 47),(R Z7269 u40 40),(R (R Z2456 u40 40) u47 47),(R (R Z2456 u40 40) u47 47)⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5244 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1729,Z6374,Z1729,Z1729⟩,⟨(R u49 Z2591 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27897 ok27897)
