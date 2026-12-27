import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s35998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 7969930279830390702118) (lf 57349)) (node (lf 15637749927) (lf 7527091322972686172188) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769480) (lf 109962840309806) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1067481769849749676) (lf 972867689868099620) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 110512261111941) (lf 100066497314846) (lf 110512261111941) (lf 110512261111941)) (node (lf 3691421747) (lf 918829986595848222) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 9371810780636921724982) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775538359) (lf 1130537661385048152) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3556941843) (lf 963869287243235380) (lf 3556941843) (lf 3556941843)) (node (lf 136352328237224) (lf 6715389554328785485864) (lf 136352328237224) (lf 136352328237224)) (node (lf 2072797) (lf 117661435084876) (lf 2072797) (lf 2072797)) (node (lf 9335178535360133824700) (lf 5534689831825006821388) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1843393) (lf 1144031964036055126) (lf 1843393) (lf 1843393)) (node (lf 17114325167) (lf 9371756731943835041836) (lf 17114325167) (lf 17114325167)) (node (lf 1876133) (lf 747682759690207244) (lf 1876133) (lf 1876133)) (node (lf 3522847) (lf 1153035863748902932) (lf 3522847) (lf 3522847)))) (node (node (node (lf 729663413244969092) (lf 3219847) (lf 8560262136579375169606) (lf 729663413244969092)) (node (lf 1417261) (lf 9371846795140289593372) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 9150593962542034059310) (lf 14027432077) (lf 14027432077)) (node (lf 909421) (lf 1044926383417786406) (lf 909421) (lf 909421))) (node (node (lf 9887797121270128132100) (lf 138546787147806) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12148170917) (lf 1144013269854748702) (lf 12148170917) (lf 12148170917)) (node (lf 6510288969) (lf 139650191573046) (lf 6510288969) (lf 6510288969)) (node (lf 9372063017957162926262) (lf 1099008061853302892) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 2080563207) (lf 1144014369366499382) (lf 2080563207) (lf 2080563207)) (node (lf 1564851) (lf 9297969753449839362088) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600517712) (lf 136353804124246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358969537) (lf 8560226075896518934540) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 88255274414894044026257412) (lf 864776894657314844) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1876173) (lf 109962706092076) (lf 1876173) (lf 1876173)) (node (lf 16040911047) (lf 140754333827084) (lf 16040911047) (lf 16040911047)) (node (lf 3506485) (lf 7674737329858134196246) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1220741) (lf 756694358065217564) (lf 1153040265822011472) (lf 1220741)) (node (lf 1062952877763625100) (lf 9150593952646429409308) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728659) (lf 8265006135112823734324) (lf 1728659) (lf 1728659)) (node (lf 68727597867123) (lf 1130522267014070342) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 112711552966797) (lf 783720904101576748) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512780695877238806) (lf 1135012667535654942) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778315) (lf 112163071557696) (lf 778315) (lf 778315)) (node (lf 16712130793) (lf 5534653800828964536328) (lf 16712130793) (lf 16712130793))) (node (node (lf 963870385950048390) (lf 918844280247222339) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 9371846801737359360040) (lf 4094074925) (lf 4094074925)) (node (lf 827459) (lf 9372081019704308629600) (lf 827459) (lf 827459)) (node (lf 3293443) (lf 8781388847497343172622) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120682653817520134) (lf 9297915703657241051164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 126458200121478) (lf 9150548925446248644652) (lf 126458200121478) (lf 126458200121478)) (node (lf 136904835670185) (lf 140754333843470) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162439) (lf 1153052356557783062) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 1153051261475323992) (lf 13355786375)) (node (lf 855780147877691534) (lf 1144006672784883742) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254343) (lf 139650057355316) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 1062963871671484496) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14026924169) (lf 1144008871808360492) (lf 14026924169) (lf 14026924169)) (node (lf 135802505322647) (lf 15033171998) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728667) (lf 9371954901322555981888) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 7674737322161552801800) (lf 2089211) (lf 2089211))) (node (node (lf 10478020865789331144716) (lf 1144026466477916236) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 6641611587432091074604) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1044920334828765192) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 9076861011850404134926) (lf 3211535) (lf 3211535))) (node (node (lf 1384489) (lf 7895990175650529263644) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 9371756733043346669614) (lf 15638012103) (lf 15638012103)) (node (lf 8389501035) (lf 1130517865746268182) (lf 8389501035) (lf 8389501035)) (node (lf 3391835) (lf 8707800041680603316260) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 90119) (lf 3482023) (lf 8560262118987189125158) (lf 90119)) (node (lf 128104447385737) (lf 9150404801462079504412) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772246155) (lf 7896125293534955274286) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 1130533259848810532) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 109955995164702) (lf 2885787659) (lf 2885787659)) (node (lf 16308936883) (lf 1116988373152940062) (lf 16308936883) (lf 16308936883)) (node (lf 8191327264458147414166) (lf 9150485880549023481910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775440087) (lf 140754334449752) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29139004465157) (lf 1135006073083625524) (lf 29139004465157) (lf 29139004465157)) (node (lf 499739) (lf 94569274638376) (lf 499739) (lf 499739)) (node (lf 16980353181) (lf 139651667968076) (lf 16980353181) (lf 16980353181)) (node (lf 141304358953199) (lf 1153003977374351372) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 319523) (lf 1144037461594194016) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 7896026213243641315372) (lf 1581245) (lf 1581245)) (node (lf 7047274535) (lf 972862741059141644) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 9076861015148939018260) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 8781695123058330501190) (lf 2483101701)) (node (lf 7315234853) (lf 9150503880653881835548) (lf 7315234853) (lf 7315234853)) (node (lf 15906480269) (lf 9372080992216517935150) (lf 15906480269) (lf 15906480269)) (node (lf 7315726417) (lf 1071947981182058534) (lf 7315726417) (lf 7315726417))) (node (node (lf 13758472331) (lf 774711499381112872) (lf 13758472331) (lf 13758472331)) (node (lf 12685058197) (lf 12214255646) (lf 12685058197) (lf 12685058197)) (node (lf 14564384969) (lf 9371909859828724056118) (lf 14564384969) (lf 14564384969)) (node (lf 66528440393817) (lf 140753327317100) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 30238650327059) (lf 12886237248) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466539) (lf 9297978760649094119464) (lf 1466539) (lf 1466539)) (node (lf 1585320401457315920) (lf 138553498501216) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224555201) (lf 8707836057283482812428) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517413499013) (lf 963856087935860764) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664485213765386246) (lf 112161729380396) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15503777959) (lf 891797947900542990) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 7969930271034297679894) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1543577607) (lf 783715955829489692) (lf 1153049061915164752) (lf 1543577607)) (node (lf 3154436111) (lf 9372080982320913285148) (lf 3154436111) (lf 3154436111)) (node (lf 1777875) (lf 7896107282434980642868) (lf 1777875) (lf 1777875)) (node (lf 139104933028083) (lf 1130533262130511942) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 25840603750407) (lf 819749694678155308) (lf 25840603750407) (lf 25840603750407)) (node (lf 16577388723) (lf 963880277192015902) (lf 16577388723) (lf 16577388723)) (node (lf 104576584825608356753915930) (lf 9298077853035035983936) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641238745) (lf 7674512142180183867400) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5972860937) (lf 1117002669690388552) (lf 5972860937) (lf 5972860937)) (node (lf 8389107757) (lf 9371864816135868874792) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 698136016694919176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 1153012773601722382) (lf 3482023) (lf 3482023))) (node (node (lf 127005338443943) (lf 6715389547731715719196) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 9298167914032467279916) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150634525732254580904) (lf 891797948303196180) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 7674593222366639472676) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 1116982328255512604) (lf 9076861061328427384936) (lf 11208417415)) (node (lf 1071961176664227982) (lf 864785690750451742) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151174) (lf 9371909858729212428340) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827109511283) (lf 1098992668690514000) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1712269) (lf 918829992434565166) (lf 1712269) (lf 1712269)) (node (lf 12282405033) (lf 1008923970718318622) (lf 12282405033) (lf 12282405033)) (node (lf 1810525) (lf 9371864833728054919240) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 7969930263337716285448) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684861589) (lf 14362001475) (lf 12684861589) (lf 12684861589)) (node (lf 8523358271) (lf 7895990184446622285868) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 1071941932593037320) (lf 7852630117) (lf 7852630117)) (node (lf 3473689) (lf 7674521155976508391444) (lf 3473689) (lf 3473689))) (node (node (lf 2751782921) (lf 9371729701549977747484) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614601) (lf 8264961095818015064110) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 1071941933532561430) (lf 7315497005) (lf 7315497005)) (node (lf 3375457) (lf 1153035864822644772) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 9076861025044543668262) (lf 1204357)) (node (lf 3154485291) (lf 7527136358968959959068) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285802504266) (lf 117659421818926) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139654017663206) (lf 140748495478820) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13624500363) (lf 1335326) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 864790088797028382) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 8265060179407863906358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 1130534363923857512) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99516339626117) (lf 864791194952532022) (lf 99516339626117) (lf 99516339626117)) (node (lf 1007679) (lf 9297933724652820332584) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 9371909871923351961676) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099734106302) (lf 7969732107153134878732) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1368227) (lf 1144050653250650179) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 9371765739143089799212) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1062934733606715404) (lf 7986798663) (lf 7986798663)) (node (lf 3260711) (lf 7305649325995941199894) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 1153051260267364422) (lf 9463472261)) (node (lf 130303739125925) (lf 123155772080156) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223437) (lf 7896026217641687826484) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479568) (lf 1107976778201088038) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11610988677) (lf 819747502097350696) (lf 11610988677) (lf 11610988677)) (node (lf 16443154581) (lf 1135007169977434142) (lf 16443154581) (lf 16443154581)) (node (lf 15101272265) (lf 9298276005921082507318) (lf 15101272265) (lf 15101272265)) (node (lf 1693419988264583256) (lf 1108016360619688046) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 47832447049751) (lf 1008911880586788928) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 7896071247040891846696) (lf 2056363) (lf 2056363)) (node (lf 17248821471) (lf 139654889193596) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124213952) (lf 6051207674188580175886) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8412526040113757855906) (lf 1144000075715035164) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023060679) (lf 9298077842039919706156) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121032745) (lf 1044920335231418382) (lf 8121032745) (lf 8121032745)) (node (lf 3350935) (lf 8560262110191096102934) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 819744752848519196) (lf 1153052360450097232) (lf 2617368583)) (node (lf 61026049810471) (lf 819747494782369822) (lf 61026049810471) (lf 61026049810471)) (node (lf 2007257) (lf 7896125296833490157620) (lf 2007257) (lf 2007257)) (node (lf 139104664576181) (lf 1107994370387132486) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1215997190170861574) (lf 11543085091) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12282290327) (lf 1144024264971190302) (lf 12282290327) (lf 12282290327)) (node (lf 2056413) (lf 136352327729216) (lf 2056413) (lf 2056413)) (node (lf 17249018089) (lf 7674521149379438624776) (lf 17249018089) (lf 17249018089))) (node (node (lf 153937533632520) (lf 1144024264971190339) (lf 153937533632520) (lf 153937533632520)) (node (lf 16980123837) (lf 8265105207707556298792) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 747682759421771784) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 1153030365788028942) (lf 3211529) (lf 3211529))) (node (node (lf 100617059360903) (lf 7895981168451274506268) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333810761) (lf 9372080991117006307372) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 1130531059751780372) (lf 7449976939) (lf 7449976939)) (node (lf 3490125) (lf 7674737337554715590692) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 1144000075715338268) (lf 1153052362329145452) (lf 1122313)) (node (lf 4362461225) (lf 1008900880973791262) (lf 4362461225) (lf 4362461225)) (node (lf 103367511432038389123694614) (lf 9298276004821570879540) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528440148023) (lf 140751448268880) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1543675923) (lf 1135002774548742190) (lf 1543675923) (lf 1543675923)) (node (lf 16711606441) (lf 1117015860944044062) (lf 16711606441) (lf 16711606441)) (node (lf 8389369933) (lf 138551887888456) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719085) (lf 8707836055084459556872) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414155484147122316) (lf 16643981379) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 7084360466799689891884) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 140747891343368) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 7305649324896429572116) (lf 3391773) (lf 3391773))) (node (node (lf 7046766629) (lf 98966515908636) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 7527136368864564609070) (lf 14564335817) (lf 14564335817)) (node (lf 139104127639725) (lf 140747555692566) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490145) (lf 1153040262869221412) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 8707800060372300988486) (lf 1335431)) (node (lf 11611234443) (lf 9150449837458353291292) (lf 11611234443) (lf 11611234443)) (node (lf 15906480331) (lf 139649654702126) (lf 15906480331) (lf 15906480331)) (node (lf 139654017630382) (lf 936839992360697894) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 24740957888517) (lf 123151745310750) (lf 24740957888517) (lf 24740957888517)) (node (lf 11363464594523139899412) (lf 963869282075574302) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6510288983) (lf 117659958689846) (lf 6510288983) (lf 6510288983)) (node (lf 9372063017957968363734) (lf 140753058881640) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1237015) (lf 1116992774085738550) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 95668786282536) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 9298276018015710412876) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002361) (lf 7969885229540465754124) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 29140078370853) (lf 774704900767727644) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369609417) (lf 7896071249239915102252) (lf 15369609417) (lf 15369609417)) (node (lf 16577798375) (lf 1098963530625744908) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 9076536757075279380502) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 8707836094666878156880) (lf 10000375941)) (node (lf 1062952877763674276) (lf 8265105201110486532124) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206729) (lf 9371765743541136310324) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 936857584546742342) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758734477) (lf 1008898686447255592) (lf 13758734477) (lf 13758734477)) (node (lf 65424633159703) (lf 12885426206) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 7896107289032050409536) (lf 778333) (lf 778333)) (node (lf 16712130805) (lf 140753864188020) (lf 16712130805) (lf 16712130805))) (node (node (lf 117657878806662) (lf 1135012670153392192) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362575925) (lf 109962437656616) (lf 4362575925) (lf 4362575925)) (node (lf 17248821457) (lf 9372062999808240975958) (lf 17248821457) (lf 17248821457)) (node (lf 3187075) (lf 7674584203072756809742) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 92369446043676) (lf 1368103) (lf 1368103)) (node (lf 126458200129735) (lf 136350985551916) (lf 126458200129735) (lf 126458200129735)) (node (lf 136904835915945) (lf 1130534357884059662) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473729) (lf 9076843001849941131286) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 900809546141335580) (lf 9003056061838852423768) (lf 4765048839)) (node (lf 131403384971431) (lf 11274616862) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810581) (lf 117659824472116) (lf 1810581) (lf 1810581)) (node (lf 139104933028021) (lf 1130522267685158992) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9597722761) (lf 1116987276527599660) (lf 9597722761) (lf 9597722761)) (node (lf 135801968418983) (lf 1117004865827602462) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056415) (lf 9150548936441364922432) (lf 2056415) (lf 2056415)) (node (lf 2056315) (lf 7674584199774221926408) (lf 2056315) (lf 2056315))) (node (node (lf 1286299) (lf 1008918477656555596) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 9150593959243499175976) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 936833943771676680) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 1153035863346249742) (lf 3195149) (lf 3195149))) (node (node (lf 8486322024707362447522) (lf 6641611578635998052380) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12101532535098593321030) (lf 98967723868206) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16040943819) (lf 738675561106538518) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 9076689887159191650340) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11342520455) (lf 95668450738206) (lf 11342520455) (lf 11342520455)) (node (lf 368681) (lf 810743593928343582) (lf 368681) (lf 368681)) (node (lf 135804250415303) (lf 105565330604086) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 1062968269717995608) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161207443) (lf 12080021539) (lf 14161207443) (lf 14161207443)) (node (lf 16711688361) (lf 1144050653250650142) (lf 16711688361) (lf 16711688361)) (node (lf 15101305037) (lf 9150593976835685220424) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131228) (lf 9076861008551869251592) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960982613777399822) (lf 1117010366271782998) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 7896017206044386557996) (lf 12953575599) (lf 12953575599)) (node (lf 1941733) (lf 1130484879725854732) (lf 1941733) (lf 1941733)) (node (lf 3359007) (lf 1153012774004375572) (lf 3359007) (lf 3359007))) (node (node (lf 11342766245) (lf 9297969746852769595420) (lf 11342766245) (lf 11342766245)) (node (lf 14564270217) (lf 9150449847353957941294) (lf 14564270217) (lf 14564270217)) (node (lf 130307497500845) (lf 891802896575283236) (lf 130307497500845) (lf 130307497500845)) (node (lf 3260771) (lf 9076861023945032040484) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 8560226090190170095654) (lf 90117)) (node (lf 128104447402121) (lf 100066027552796) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 9150485876150976970798) (lf 1663051) (lf 1663051)) (node (lf 1135037413930401964) (lf 1044925283906158628) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13490266249) (lf 105564055535646) (lf 13490266249) (lf 13490266249)) (node (lf 92487031301390908245950482) (lf 11677319198) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804653068439) (lf 109963377180726) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204444672231) (lf 1130538760896692312) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 29139004465171) (lf 963869282075697204) (lf 29139004465171) (lf 29139004465171)) (node (lf 136352328220840) (lf 7084324435803647606824) (lf 136352328220840) (lf 136352328220840)) (node (lf 1810589) (lf 123158993305676) (lf 1810589) (lf 1810589)) (node (lf 14093884496544902529086) (lf 7969660049559096819724) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15033958556) (lf 1144031961552699459) (lf 15033958556) (lf 15033958556)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 891797947766325260) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 1153040261795479572) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3375485) (lf 8707836089169320017990) (lf 1089541)) (node (lf 3020251173) (lf 112160655638556) (lf 3020251173) (lf 3020251173)) (node (lf 130306155323533) (lf 9298167915131978907694) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944145) (lf 1130531060959739942) (lf 7449944145) (lf 7449944145))) (node (node (lf 9887797121271134789636) (lf 139648916504606) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12148170901) (lf 864791188308672542) (lf 12148170901) (lf 12148170901)) (node (lf 8120967257) (lf 8265105215404137693238) (lf 8120967257) (lf 8120967257)) (node (lf 9372058511608756486326) (lf 1130537662727225452) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3691241495) (lf 900825489529700416) (lf 3691241495) (lf 3691241495)) (node (lf 1564843) (lf 100066832859176) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 138552827412566) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358772929) (lf 8707800028486463782924) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 99517413531813) (lf 900805692213149724) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679493) (lf 7896107278036934131756) (lf 1679493) (lf 1679493)) (node (lf 16040911015) (lf 698140415144149006) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 7969885235038023893014) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1351813) (lf 756690503801831452) (lf 8707908152260916215888) (lf 1351813)) (node (lf 1433647) (lf 9371954881531346681884) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 9298023803242437673012) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867109) (lf 1044943975603830854) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7527046286980775231620) (lf 810742494416699427) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512784544503480342) (lf 1144019866924613662) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007711) (lf 7896125303430559924288) (lf 1007711) (lf 1007711)) (node (lf 16712130777) (lf 7969624018563054534664) (lf 16712130777) (lf 16712130777))) (node (node (lf 1543675913) (lf 13422362691) (lf 1543675913) (lf 1543675913)) (node (lf 4094074909) (lf 7896125290236420390952) (lf 4094074909) (lf 4094074909)) (node (lf 827427) (lf 9372081032898448162936) (lf 827427) (lf 827427)) (node (lf 3326211) (lf 1153011674090078222) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120685952352403462) (lf 9371702679952213475356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 9298122878036193493036) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 698140415546802196) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211591) (lf 1153055655092715542) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134610055) (lf 963859940924637212) (lf 1153052360986968152) (lf 10134610055)) (node (lf 1071961176664260774) (lf 783720896249823262) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106488855) (lf 8265105214304626065460) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 1130533262801600592) (lf 16980549813) (lf 16980549813))) (node (node (lf 1712271) (lf 810743593928343587) (lf 1712271) (lf 1712271)) (node (lf 135801968320663) (lf 16643981342) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 9298276011418640646208) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 7969885227341442498568) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606868) (lf 1144026463994478659) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 6715398563727063498796) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 1130531058946473992) (lf 7315726437) (lf 7315726437)) (node (lf 3244303) (lf 1153052356020912142) (lf 3244303) (lf 3244303))) (node (node (lf 2751782949) (lf 8264925057125391384604) (lf 2751782949) (lf 2751782949)) (node (lf 13490512009) (lf 7527091332868290822190) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478797) (lf 1044920335768289302) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490139) (lf 8781587017975575740452) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178869) (lf 8781623047872106397734) (lf 77978150488493595035746308)) (node (lf 15637749897) (lf 9297978754052024352796) (lf 15637749897) (lf 15637749897)) (node (lf 128656552321162) (lf 8265060175009817395246) (lf 128656552321162) (lf 128656552321162)) (node (lf 8523735087) (lf 1071946881670430756) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 112155286593566) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 1135002771930857502) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 9371846809433940754486) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775440055) (lf 1062977065811017832) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 99516339626131) (lf 1135006070465912884) (lf 99516339626131) (lf 99516339626131)) (node (lf 1007677) (lf 7895981175048344272936) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 8265105227498765598796) (lf 1826911) (lf 1826911)) (node (lf 141304358887647) (lf 6125057699778824273932) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 352291) (lf 1135043456478969976) (lf 352291) (lf 352291)) (node (lf 17248559293) (lf 8264961094718503436332) (lf 17248559293) (lf 17248559293)) (node (lf 7986864231) (lf 1130522263121756172) (lf 7986864231) (lf 7986864231)) (node (lf 3162407) (lf 1153051256911921172) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 9076843028238220197958) (lf 1409392645)) (node (lf 7315234829) (lf 9298077833243826683932) (lf 7315234829) (lf 7315234829)) (node (lf 8707854109071898132620) (lf 7084369478396991160372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893033) (lf 1130534359494672422) (lf 893033) (lf 893033))) (node (node (lf 112710479093899) (lf 783718705078321192) (lf 112710479093899) (lf 112710479093899)) (node (lf 16443220149) (lf 963870381587218462) (lf 16443220149) (lf 16443220149)) (node (lf 16711885015) (lf 9150593966940080570422) (lf 16711885015) (lf 16711885015)) (node (lf 66528440295513) (lf 140754334613612) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 47830836371475) (lf 12885450816) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466523) (lf 9371765736944066543656) (lf 1466523) (lf 1466523)) (node (lf 1585320401323098192) (lf 139653010145376) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1157564759124410592) (lf 1153040261258608652) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 125906229502117) (lf 1008892084880654364) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 7896125292435443646508) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266164902) (lf 936833944174329870) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 8781587010278994346006) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 783712101566103580) (lf 8781713142954398154832) (lf 2617319431)) (node (lf 7449468967) (lf 774711497837576222) (lf 7449468967) (lf 7449468967)) (node (lf 2007251) (lf 8265042163909842763828) (lf 2007251) (lf 2007251)) (node (lf 16712114419) (lf 1071965573368102982) (lf 16712114419) (lf 16712114419))) (node (node (lf 9961448981879698046982) (lf 864785697394393132) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12819292327) (lf 1008916274136809502) (lf 12819292327) (lf 12819292327)) (node (lf 1827037) (lf 9371864829330008408128) (lf 1827037) (lf 1827037)) (node (lf 16712114409) (lf 8781316786604770230280) (lf 16712114409) (lf 16712114409))) (node (node (lf 153933104447496) (lf 1135017068199903304) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389107741) (lf 117659019165736) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 698139315229851656) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 7674737325460087685134) (lf 3514795) (lf 3514795))) (node (node (lf 100616656707719) (lf 7379472334386467536924) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745223) (lf 9371954890327439704108) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117020816129196200) (lf 1130512368053829652) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3457353) (lf 7969741127546529169444) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355901063) (lf 1116978477548462108) (lf 1153051262549065832) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 918828887084204062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 9150593965840568942644) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827109511271) (lf 1130537660848177232) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1712265) (lf 11678277678) (lf 1712265) (lf 1712265)) (node (lf 16711606453) (lf 1117010363385823262) (lf 16711606453) (lf 16711606453)) (node (lf 6510321741) (lf 117661166649416) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675216444) (lf 8560226073697495678984) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12684861581) (lf 15033720928) (lf 12684861581) (lf 12684861581)) (node (lf 4228309039) (lf 8264925065921484406828) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 1130534357481406472) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 7969669061156398088212) (lf 3490073) (lf 3490073))) (node (node (lf 7046766631) (lf 6715425576528734748700) (lf 7046766631) (lf 7046766631)) (node (lf 128107668906183) (lf 9150404811357684154414) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792429645) (lf 1130534358420930582) (lf 68726792429645) (lf 68726792429645)) (node (lf 3408225) (lf 8560262117887677497380) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3277175) (lf 1153052357631524902) (lf 1335429)) (node (lf 3020251147) (lf 105563585773596) (lf 3020251147) (lf 3020251147)) (node (lf 12249052440094493458444) (lf 123156980039726) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1144045712696983726) (lf 140754334023716) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7453250302387237781643) (lf 548894) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 900818886352863262) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 9150503894947532996662) (lf 1777753) (lf 1777753)) (node (lf 140204310323415) (lf 1099005862830047336) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10537312389) (lf 918834384642531382) (lf 10537312389) (lf 10537312389)) (node (lf 417835) (lf 9371720700947792756776) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 9150593979034708475980) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099733975230) (lf 8560027917512914272268) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1400995) (lf 1144052854756982908) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 7379562415175108132908) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1130533258238197772) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 7674584207470803320854) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 1153052359779008582) (lf 10000343173)) (node (lf 130304812884133) (lf 136349911810076) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223433) (lf 8264961099116549947444) (lf 6510223433) (lf 6510223433)) (node (lf 7986913395) (lf 1130538757541249062) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472325) (lf 900812295390167080) (lf 13758472325) (lf 13758472325)) (node (lf 103915996881045) (lf 1144014369366392862) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950553) (lf 9372062982216054931510) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264484952) (lf 1130538762373087342) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 118209782145171) (lf 1008911876090257472) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 8265006128515753967656) (lf 2056347) (lf 2056347)) (node (lf 17248821469) (lf 9150593984532266614870) (lf 17248821469) (lf 17248821469)) (node (lf 1157564758855778496) (lf 1153003977508569102) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 8412490009117514285188) (lf 6346436651858344083484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118210990497927) (lf 9371864818334892130348) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047028777) (lf 1130531059349127182) (lf 7047028777) (lf 7047028777)) (node (lf 3375425) (lf 8781623039076013375510) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764852231) (lf 819740898585133084) (lf 1153056758496673872) (lf 4764852231)) (node (lf 61026049810447) (lf 864783491727163422) (lf 61026049810447) (lf 61026049810447)) (node (lf 1777813) (lf 9150503893848021368884) (lf 1777813) (lf 1777813)) (node (lf 16443662517) (lf 140750777180230) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222795) (lf 11544059948) (lf 11745222795) (lf 11745222795)) (node (lf 16577388711) (lf 13690830878) (lf 16577388711) (lf 16577388711)) (node (lf 1810587) (lf 138551351017536) (lf 1810587) (lf 1810587)) (node (lf 17249018073) (lf 7969669054559328321544) (lf 17249018073) (lf 17249018073))) (node (node (lf 1269787) (lf 13690830915) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 9150548923247225389096) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 1130494775062216712) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 7969930266636251168782) (lf 3293449) (lf 3293449))) (node (node (lf 127005875364007) (lf 8264916049926136627228) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 6715425586424339398702) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 1062934734143586324) (lf 16040960235) (lf 16040960235)) (node (lf 3539277) (lf 7969885242734605287460) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4899020807) (lf 92369915805726) (lf 9076897092324469669996) (lf 4899020807)) (node (lf 385065) (lf 1116987273641295902) (lf 385065) (lf 385065)) (node (lf 135804250415315) (lf 9372062981116543303732) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975260759) (lf 140754334384208) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10134659219) (lf 819754099167117364) (lf 10134659219) (lf 10134659219)) (node (lf 12953493673) (lf 1135030259721961502) (lf 12953493673) (lf 12953493673)) (node (lf 6241755165) (lf 139651399532616) (lf 6241755165) (lf 6241755165)) (node (lf 141304224719037) (lf 8781623031379431981064) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10551816850382935736334) (lf 16912769148) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341871) (lf 7379508371979579588652) (lf 8523341871) (lf 8523341871)) (node (lf 1908965) (lf 140754333794312) (lf 1908965) (lf 1908965)) (node (lf 3440925) (lf 7674584206371291693076) (lf 3440925) (lf 3440925))) (node (node (lf 57727112224777) (lf 7896017197248293535772) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638077641) (lf 105564793733166) (lf 15638077641) (lf 15638077641)) (node (lf 130307900154029) (lf 140754333909014) (lf 130307900154029) (lf 130307900154029)) (node (lf 3514795) (lf 8781695104366632828964) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 8781587036667273412678) (lf 1204363)) (node (lf 15772000427) (lf 9298023790048298139676) (lf 15772000427) (lf 15772000427)) (node (lf 13758980237) (lf 8265105211006091182126) (lf 13758980237) (lf 13758980237)) (node (lf 1144045712696983726) (lf 1130517866820010022) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 42333143932933) (lf 136350381572126) (lf 42333143932933) (lf 42333143932933)) (node (lf 11363716799950764785700) (lf 1008905279020367902) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5973401673) (lf 123157516910646) (lf 5973401673) (lf 5973401673)) (node (lf 9372063017957968363702) (lf 140754334580840) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 2080563219) (lf 1135007172595253302) (lf 2080563219) (lf 2080563219)) (node (lf 1548459) (lf 7895990182247599030312) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 9372062994310682837068) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002337) (lf 8560181039900245147660) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88253503491431971867082756) (lf 783712100156686364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758963845) (lf 8265006130714777223212) (lf 13758963845) (lf 13758963845)) (node (lf 15638257863) (lf 1130537656284774412) (lf 15638257863) (lf 15638257863)) (node (lf 3277107) (lf 1153011674626949142) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074117765) (lf 136350381572163) (lf 8781623070961850581072) (lf 11074117765)) (node (lf 1062944631225090188) (lf 9150548916650155622428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123159329734856) (lf 7527136372163099492404) (lf 123159329734856) (lf 123159329734856)) (node (lf 16309182643) (lf 936857582399258694) (lf 16309182643) (lf 16309182643))) (node (node (lf 95118293049477) (lf 1116985077504344104) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437260579116744491030) (lf 963875879145439262) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761939) (lf 8265042170506912530496) (lf 761939) (lf 761939)) (node (lf 141303956300009) (lf 140754334679156) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 117659959222418) (lf 1135012667535679552) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362575917) (lf 7896107275837910876200) (lf 4362575917) (lf 4362575917)) (node (lf 9445746397716005191888) (lf 9372081014206750490710) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195139) (lf 7969732108252646506510) (lf 3195139) (lf 3195139))) (node (node (lf 30239724216359) (lf 7895963154052764991516) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661167575174) (lf 138550008840236) (lf 117661167575174) (lf 117661167575174)) (node (lf 128108608430249) (lf 1098963530759962638) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506497) (lf 1153049058022850582) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 900805692213452828) (lf 9076843038133824847960) (lf 9597689991)) (node (lf 105015105872015) (lf 1008898681950502942) (lf 105015105872015) (lf 105015105872015)) (node (lf 2007189) (lf 123157382692916) (lf 2007189) (lf 2007189)) (node (lf 16712114405) (lf 1044949473161969744) (lf 16712114405) (lf 16712114405))) (node (node (lf 1171597) (lf 1135001675037114412) (lf 1171597) (lf 1171597)) (node (lf 135801968418967) (lf 1135019264605519902) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826971) (lf 9371909865326282195008) (lf 1826971) (lf 1826971)) (node (lf 1024123) (lf 1153011673687425032) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 1117004865827602499) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 9298167911833444024360) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 1130517864806744072) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 8560262105793049591822) (lf 3244301) (lf 3244301))) (node (node (lf 8486285992611741450374) (lf 6715398554930970476572) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101532535098593320968) (lf 7896017207143898185774) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 15772246187) (lf 747682760361295894) (lf 15772246187) (lf 15772246187)) (node (lf 3490135) (lf 1153030367264423972) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13490004103) (lf 95662008287262) (lf 13490004103) (lf 13490004103)) (node (lf 532525) (lf 819750793317302302) (lf 532525) (lf 532525)) (node (lf 119311441649815) (lf 7896071254737473241142) (lf 119311441649815) (lf 119311441649815)) (node (lf 113038991888536552793096246) (lf 1130533263338471512) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7748434236364146507923) (lf 12080930868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565331554472) (lf 1144052852273938462) (lf 105565331554472) (lf 105565331554472)) (node (lf 16980386013) (lf 9371954905720602493000) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131196) (lf 1153051256106614792) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1581213) (lf 1117010363385823299) (lf 1581213) (lf 1581213)) (node (lf 17114341567) (lf 8264952087519248678956) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 698140415009931276) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 8781541973183208931348) (lf 3408159) (lf 3408159))) (node (node (lf 92919941079177) (lf 9371756723147742019612) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012041) (lf 9298023799943902789678) (lf 15638012041) (lf 15638012041)) (node (lf 139104127393965) (lf 1130512369127571492) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309923) (lf 1153051257985663012) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 8781587019075087368230) (lf 286725)) (node (lf 11342749833) (lf 7896026204447548293148) (lf 11342749833) (lf 11342749833)) (node (lf 15772262603) (lf 9371846805035894243374) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 1130531060825522212) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900812293645844612) (lf 105557613084702) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12282405043) (lf 963865983540641822) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 7896107283534492270646) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672215) (lf 140751985139800) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1946329093) (lf 1008905279020367907) (lf 1946329093) (lf 1946329093)) (node (lf 516157) (lf 7379472340983537303592) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 136353133035596) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 6051207673089068548108) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1335331) (lf 1117015863829921888) (lf 1335331) (lf 1335331)) (node (lf 175926223028284) (lf 7527091331768779194412) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986815079) (lf 936833944040112140) (lf 7986815079) (lf 7986815079)) (node (lf 3195173) (lf 8781695095570539806740) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3391869) (lf 8781623065464292442182) (lf 872488965)) (node (lf 59926403964965) (lf 7896125283639350624284) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906611405) (lf 9371954891426951331886) (lf 15906611405) (lf 15906611405)) (node (lf 909417) (lf 1062940781927301158) (lf 909417) (lf 909417))) (node (node (lf 10537246859) (lf 139646432993310) (lf 10537246859) (lf 10537246859)) (node (lf 99517816152213) (lf 900819985864507422) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901705) (lf 9150548930943806783542) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 1108015261108060268) (lf 2039929) (lf 2039929))) (node (node (lf 5838725143) (lf 918839888039215168) (lf 5838725143) (lf 5838725143)) (node (lf 1564827) (lf 7896026211044618059816) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348696) (lf 139652339056726) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224751841) (lf 1153035863212032012) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 95119098552453) (lf 918820090991067164) (lf 95119098552453) (lf 95119098552453)) (node (lf 125358017413252) (lf 9150485875051465343020) (lf 125358017413252) (lf 125358017413252)) (node (lf 16577781959) (lf 738675560569667598) (lf 16577781959) (lf 16577781959)) (node (lf 3408183) (lf 8560181045397803286550) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 774708756574732316) (lf 8781695128555888640080) (lf 1105927)) (node (lf 3154468903) (lf 9298275991627431346204) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 9371810779537410097204) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867061) (lf 1130531063107223622) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171471) (lf 810742501865848876) (lf 1171471) (lf 1171471)) (node (lf 12282388647) (lf 918844280247222302) (lf 12282388647) (lf 12282388647)) (node (lf 778267) (lf 8265060184905422045248) (lf 778267) (lf 778267)) (node (lf 141303956283625) (lf 5534689829625983565832) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5972877333) (lf 963880282359513160) (lf 5972877333) (lf 5972877333)) (node (lf 8389107765) (lf 8265060171711282511912) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 17181925403) (lf 843843) (lf 843843)) (node (lf 3416479) (lf 7674593210272011567118) (lf 3416479) (lf 3416479))) (node (node (lf 100617059377319) (lf 6420241642551826022428) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852103) (lf 9371909854331165917228) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117020816129425576) (lf 738675560972320788) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227975) (lf 1153056754604359702) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 963856087936163868) (lf 1153056759033544792) (lf 11208351879)) (node (lf 1071952929991475342) (lf 810742494416699422) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254295) (lf 9150548929844295155764) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298276040563618513076) (lf 1071971070926241872) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1155209) (lf 819750793317302307) (lf 1155209) (lf 1155209)) (node (lf 9076653868811560468630) (lf 16912449566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 9372062987713613070400) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 8560181037701221892104) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606860) (lf 14362001443) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 7527055302971760164908) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 1062934733338279944) (lf 7852597349) (lf 7852597349)) (node (lf 3408153) (lf 6051207677487115059220) (lf 3408153) (lf 3408153))) (node (node (lf 22542605918217) (lf 9150368772665060474908) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013063) (lf 100067235512366) (lf 119311039013063) (lf 119311039013063)) (node (lf 8389501005) (lf 1130531059885998102) (lf 8389501005) (lf 8389501005)) (node (lf 3539291) (lf 9002947946860493013028) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3195253) (lf 1153040263003439142) (lf 1106053)) (node (lf 1044928033423917192) (lf 9371765730346996776988) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679437) (lf 9150503890549486485550) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 1098968479434702884) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624254603) (lf 112161125400606) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 1144009971319816222) (lf 16308953267) (lf 16308953267)) (node (lf 9076770979996205891734) (lf 112162400469046) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775308983) (lf 1130533264412213352) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10537312403) (lf 1144013272338382900) (lf 10537312403) (lf 10537312403)) (node (lf 516147) (lf 8264916056523206393896) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 9150548943038434689100) (lf 6510338135) (lf 6510338135)) (node (lf 141304358887615) (lf 7305649320498383061004) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 417827) (lf 1135043453861691459) (lf 417827) (lf 417827)) (node (lf 17248559293) (lf 9150404810258172526636) (lf 17248559293) (lf 17248559293)) (node (lf 7449927751) (lf 1044920335097200652) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 1153052356423565332) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 1153049061244076102) (lf 2483134469)) (node (lf 59926403915789) (lf 9371864809538799108124) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 7527091336166825705524) (lf 1712209) (lf 1712209)) (node (lf 893009) (lf 1098969578946330662) (lf 893009) (lf 893009))) (node (node (lf 112711552835723) (lf 810740302842593320) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148056213) (lf 1008906378532012062) (lf 12148056213) (lf 12148056213)) (node (lf 123709622509769) (lf 9298167919530025418806) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528306077785) (lf 1099009161364930670) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 47832446984211) (lf 963875884313002048) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056371) (lf 7527136365566029725736) (lf 2056371) (lf 2056371)) (node (lf 15101321433) (lf 138555109113976) (lf 15101321433) (lf 15101321433)) (node (lf 1157564759124410560) (lf 1153049057351761932) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 125905692565637) (lf 1116978477548159004) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 8265060173910305767468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1130517865209397262) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 9076734915458884042774) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 810737553593761820) (lf 9076861048134287851600) (lf 4764803079)) (node (lf 7449468943) (lf 783718697226534942) (lf 7449468943) (lf 7449468943)) (node (lf 1728661) (lf 9371846808334429126708) (lf 1728661) (lf 1728661)) (node (lf 136905641320629) (lf 1130534361642156102) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1215988393071165446) (lf 900814494413422636) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12819292311) (lf 1117002666804314142) (lf 12819292311) (lf 12819292311)) (node (lf 1810643) (lf 117660629778496) (lf 1810643) (lf 1810643)) (node (lf 16712114393) (lf 1153002877594271752) (lf 16712114393) (lf 16712114393))) (node (node (lf 153937533648916) (lf 1135017065582231619) (lf 153937533648916) (lf 153937533648916)) (node (lf 12953559221) (lf 123156577386536) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 698140414741495816) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 7969885230639977381902) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 7527046286976412385308) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964745) (lf 9298276000423524368428) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117020815994978472) (lf 936833944576983060) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391821) (lf 8560036937906308562980) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 1134996726765027356) (lf 1153052362060709992) (lf 13356032135)) (node (lf 4362461229) (lf 11543085086) (lf 4362461229) (lf 4362461229)) (node (lf 103367511432038939215151126) (lf 9298167918430513791028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827109511255) (lf 1107999867945271376) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114358739894408) (lf 1008901984982138926) (lf 114358739894408) (lf 114358739894408)) (node (lf 12953510057) (lf 1135024762163740702) (lf 12953510057) (lf 12953510057)) (node (lf 8389402717) (lf 123158724870216) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050138345532) (lf 1153035862943596552) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14832345229) (lf 15033172035) (lf 14832345229) (lf 14832345229)) (node (lf 4228309023) (lf 9297942734051098345516) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 1098963530357309448) (lf 7852564517) (lf 7852564517)) (node (lf 3522841) (lf 8781325800401094754324) (lf 3522841) (lf 3522841))) (node (node (lf 57727112241161) (lf 7084360458003596869660) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 9297978763947629002798) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792233005) (lf 140747554906134) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440993) (lf 8707836070477622345764) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3309943) (lf 7969930297422576746566) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 7896071240443822080028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 136351119769646) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877742) (lf 891803996086911014) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1155085) (lf 117658683621406) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 918833285130780702) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348809) (lf 9298077847537477845046) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323383) (lf 1108013062084804712) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12147990677) (lf 12214255651) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558540946620442) (lf 6715398561528040243240) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 9298167931624653324364) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099197104318) (lf 9002749775282748817420) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1466531) (lf 1144052852273938499) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 7527136367765052981292) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1071941932861472780) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 7969732112650693017622) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 1153056757825585222) (lf 11074084997)) (node (lf 130303739076749) (lf 138548935098396) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 9150404814656219037748) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 140748629696550) (lf 16577896691) (lf 16577896691))) (node (node (lf 11611119757) (lf 11275624488) (lf 11611119757) (lf 11611119757)) (node (lf 9002857884217955877012) (lf 900825483422728222) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930377) (lf 9372080996614564446262) (lf 136904298930377) (lf 136904298930377)) (node (lf 1693419988130267224) (lf 140753461534830) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 118209782145159) (lf 1116998271643877440) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 9150449844055423057960) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101272273) (lf 9298167937122211463254) (lf 15101272273) (lf 15101272273)) (node (lf 1157563659344150720) (lf 6125057700878335901710) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 8412526037914533249156) (lf 6715371533333206204444) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007083520135) (lf 117659287601196) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500509225) (lf 1062934733740933134) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408193) (lf 1153040261929697302) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617434119) (lf 864780749122306076) (lf 8707908156658962727000) (lf 2617434119)) (node (lf 61026049777679) (lf 900812289282998302) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443449493) (lf 9298077846437966217268) (lf 16443449493) (lf 16443449493)) (node (lf 139104933028069) (lf 140754334302278) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 963864889196724268) (lf 11745222791) (lf 11745222791)) (node (lf 16577388695) (lf 963882476215304222) (lf 16577388695) (lf 16577388695)) (node (lf 1827027) (lf 139650862661696) (lf 1827027) (lf 1827027)) (node (lf 16712016089) (lf 8781325793804024987656) (lf 16712016089) (lf 16712016089))) (node (node (lf 237595) (lf 963882481382768716) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 9298122875837170237480) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 891797947497889800) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 8560226076996030562318) (lf 3326217) (lf 3326217))) (node (node (lf 127005338427527) (lf 9150359765465805717532) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874249) (lf 7084360467899201519662) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 1071941933398343700) (lf 15906726091) (lf 15906726091)) (node (lf 3359063) (lf 8560181053094384680996) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4899282953) (lf 94568939094046) (lf 1153056760375722092) (lf 4899282953)) (node (lf 532527) (lf 1135001672419213342) (lf 532527) (lf 532527)) (node (lf 119311441748119) (lf 9372080995515052818484) (lf 119311441748119) (lf 119311441748119)) (node (lf 65428660084791) (lf 1044953871208480856) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12013707411) (lf 864790095440904244) (lf 12013707411) (lf 12013707411)) (node (lf 16711688373) (lf 1144037459110920222) (lf 16711688373) (lf 16711688373)) (node (lf 8389369885) (lf 8265105225299742343240) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653533) (lf 1153040260990173192) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551960965571011592206) (lf 16912449603) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 7527082324569524437036) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 698136016963354636) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 8560027921910960783380) (lf 3490077) (lf 3490077))) (node (node (lf 7046766601) (lf 8264952078723155656732) (lf 7046766601) (lf 7046766601)) (node (lf 14027399305) (lf 7896071250339426730030) (lf 14027399305) (lf 14027399305)) (node (lf 139104127590605) (lf 747687708499165220) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539297) (lf 9076843009546522525732) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 9076734941847163109446) (lf 1335435)) (node (lf 11745452171) (lf 9371810766343270563868) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 9150548926545760272430) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976937) (lf 972868789379727398) (lf 7449976937) (lf 7449976937))) (node (node (lf 42334217805837) (lf 136347495456798) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950764785684) (lf 1116991671687872542) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120901719) (lf 136351656640566) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957968232630) (lf 1071986464089030764) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 3691175955) (lf 1135007169977540662) (lf 3691175955) (lf 3691175955)) (node (lf 1548443) (lf 8264925063722461151272) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 9372081008709192351820) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002305) (lf 8707754992490189996044) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88255274378863047984037892) (lf 810733698323562524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1876169) (lf 9371810775139363586092) (lf 1876169) (lf 1876169)) (node (lf 15638257831) (lf 1107970729880502284) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 9076545764274534137878) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155205) (lf 89620666892316) (lf 9002983999846767853648) (lf 1155205)) (node (lf 1062952877763674252) (lf 9298122869240100470812) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761491) (lf 105565196386356) (lf 1761491) (lf 1761491)) (node (lf 9224480056519836713138) (lf 1130517868967493702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112710479093893) (lf 1134999476013858856) (lf 112710479093893) (lf 112710479093893)) (node (lf 11437512784544503578662) (lf 1008911876090232862) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1007709) (lf 9150485886046581620800) (lf 1007709) (lf 1007709)) (node (lf 17249018103) (lf 140754334695542) (lf 17249018103) (lf 17249018103))) (node (node (lf 963870385950048390) (lf 1144019869408149568) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 9150485872852442087464) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 9298276029010826690656) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 8560027918612425900046) (lf 3219847) (lf 3219847))) (node (node (lf 88858040197222780681601030) (lf 8264898035527627112476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 126457260597382) (lf 139649520484396) (lf 126457260597382) (lf 126457260597382)) (node (lf 136904835899593) (lf 1107970730014720014) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522881) (lf 9076861016248450646038) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 918820090991370268) (lf 1153049062452035672) (lf 10134560903)) (node (lf 131404458746023) (lf 1116985074618007582) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098999269854691476) (lf 136351522422836) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16712114357) (lf 1044949471014486096) (lf 16712114357) (lf 16712114357))) (node (node (lf 14026924173) (lf 1135001672419401772) (lf 14026924173) (lf 14026924173)) (node (lf 105015642742935) (lf 1144026463994478622) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 9150593972437638709312) (lf 1728715) (lf 1728715)) (node (lf 1040507) (lf 8781397851398063046664) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 1135019267223158860) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 9371954888128416448552) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 972862740790706184) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 8781623034677966864398) (lf 3293453) (lf 3293453))) (node (node (lf 8486322021408760414342) (lf 7527055294175667142684) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399367) (lf 8264952088618760306734) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023324234301610) (lf 891797948437413910) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539287) (lf 7969930278730879074340) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11342520453) (lf 98966985670686) (lf 11342520453) (lf 11342520453)) (node (lf 532521) (lf 864786790262095902) (lf 532521) (lf 532521)) (node (lf 135804250415255) (lf 8265006136212335362102) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672243) (lf 1071975468972752984) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (node (lf 136352328237236) (lf 6420241649148895789096) (lf 136352328237236) (lf 136352328237236)) (node (lf 15101304989) (lf 9372062992111659581512) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345000124) (lf 1153052355618258952) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1843357) (lf 1135024764781297750) (lf 1843357) (lf 1843357)) (node (lf 12819292335) (lf 9150395803058917769260) (lf 12819292335) (lf 12819292335)) (node (lf 2007269) (lf 738675560435449868) (lf 2007269) (lf 2007269)) (node (lf 3440927) (lf 1153030366190682132) (lf 3440927) (lf 3440927))) (node (node (lf 128104447402149) (lf 7084369465202851627036) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668971721) (lf 9371810776238875213870) (lf 128107668971721) (lf 128107668971721)) (node (lf 1135037413930598604) (lf 936838892849070116) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3178857) (lf 1153052357497307172) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 1153035864956862502) (lf 548869)) (node (lf 15637749925) (lf 8264961085922410414108) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 112161863598126) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413527748780) (lf 1062939682415673380) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1006739467) (lf 109955994902558) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 1008901980485435422) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 8265042165009354391606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672183) (lf 140751984877656) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3557007381) (lf 1008905283517022260) (lf 3557007381) (lf 3557007381)) (node (lf 499763) (lf 7527046293573482151976) (lf 499763) (lf 499763)) (node (lf 14832738461) (lf 138552156323916) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544365527102) (lf 7969669056758351577100) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 303139) (lf 1135030262339436640) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 100067101294636) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 1130517865075179532) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 1153049057888632852) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1153040265150922822) (lf 1409359877)) (node (lf 3020201997) (lf 8265060165114212745244) (lf 3020201997) (lf 3020201997)) (node (lf 14832738445) (lf 9298276001523035996206) (lf 14832738445) (lf 14832738445)) (node (lf 909393) (lf 1130533259983028262) (lf 909393) (lf 909393))) (node (node (lf 11610988683) (lf 774711505823563816) (lf 11610988683) (lf 11610988683)) (node (lf 12685058213) (lf 918834384642424862) (lf 12685058213) (lf 12685058213)) (node (lf 15101272279) (lf 9298122883533751631926) (lf 15101272279) (lf 15101272279)) (node (lf 66528440393833) (lf 1130538762238869612) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838921751) (lf 918839882200670272) (lf 5838921751) (lf 5838921751)) (node (lf 2056383) (lf 8264961092519480180776) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 136354475212896) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224751809) (lf 8560262104693537964044) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125905692598437) (lf 10469228572) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 9371846803936382615596) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 747682759824424974) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 1153030366324899862) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 774704902311346204) (lf 9003056057440805912656) (lf 1006706695)) (node (lf 3154468879) (lf 9372062967922403770396) (lf 3154468879) (lf 3154468879)) (node (lf 16309182611) (lf 109963242962996) (lf 16309182611) (lf 16309182611)) (node (lf 13724918087124272316468) (lf 1062958374113345606) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 25840603750411) (lf 819749701120606252) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282388631) (lf 13422362654) (lf 12282388631) (lf 12282388631)) (node (lf 680011) (lf 9150503900445091135552) (lf 680011) (lf 680011)) (node (lf 17249018101) (lf 7305577260705321746440) (lf 17249018101) (lf 17249018101))) (node (node (lf 5972877321) (lf 963880277192015939) (lf 5972877321) (lf 5972877321)) (node (lf 4094009373) (lf 9298077839840896450600) (lf 4094009373) (lf 4094009373)) (node (lf 843811) (lf 698134917183275016) (lf 843811) (lf 843811)) (node (lf 3449251) (lf 7969741115451901263886) (lf 3449251) (lf 3449251))) (node (node (lf 96218610196615) (lf 6641602571436743295004) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 9150593961442522431532) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 1130494775867523092) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293511) (lf 7305658340891777351716) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 1008892084880957468) (lf 8781713156148537688168) (lf 13355835527)) (node (lf 1071961176664260750) (lf 819749693805658142) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426780905495) (lf 9298122882434240004148) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 1130534362313244752) (lf 2023543) (lf 2023543))) (node (node (lf 14026907785) (lf 864786796906020910) (lf 14026907785) (lf 14026907785)) (node (lf 12953510069) (lf 17046683678) (lf 12953510069) (lf 12953510069)) (node (lf 9224371956932425629850) (lf 9372081002112122585152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 1153030365385375752) (lf 2072701) (lf 2072701))) (node (node (lf 10537312397) (lf 14362632278) (lf 10537312397) (lf 10537312397)) (node (lf 4362592287) (lf 95669054717996) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 1130533257969762312) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 6124994653782087483412) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241189) (lf 9297942725255005323292) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 7896026214343152943150) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389500973) (lf 1062934734277804054) (lf 8389500973) (lf 8389500973)) (node (lf 3318163) (lf 9076734923155465437220) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 1153049059096592422) (lf 1138821)) (node (lf 1400875) (lf 7379562406379015110684) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 9298077843139431333934) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 1107975678689460260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13624270987) (lf 112155286855710) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 819754091852234782) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 7896125297933001785398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421719) (lf 1071984265065775208) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12147925139) (lf 1144013269854871604) (lf 12147925139) (lf 12147925139)) (node (lf 516123) (lf 9150359772062875484200) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 9298122895628379537484) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106334) (lf 7674584201973245181964) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351843) (lf 1144050655733727352) (lf 1351843) (lf 1351843)) (node (lf 2105537) (lf 9297978762848117375020) (lf 2105537) (lf 2105537)) (node (lf 7449927719) (lf 1130531059214909452) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 6125057705276382412822) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 9076861042636729712710) (lf 2483200005)) (node (lf 95119232770189) (lf 117658213859356) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448841) (lf 100067638165556) (lf 5436448841) (lf 5436448841)) (node (lf 860241) (lf 1130537658029604902) (lf 860241) (lf 860241))) (node (node (lf 10537246853) (lf 819747494782369827) (lf 10537246853) (lf 10537246853)) (node (lf 16443154597) (lf 1116992771199516702) (lf 16443154597) (lf 16443154597)) (node (lf 136904298930391) (lf 9371954895824997842998) (lf 136904298930391) (lf 136904298930391)) (node (lf 1693419988264583272) (lf 1130537662861443182) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 30238650327047) (lf 963875879145463872) (lf 30238650327047) (lf 30238650327047)) (node (lf 1400987) (lf 105564391079976) (lf 1400987) (lf 1400987)) (node (lf 15101321425) (lf 139654620758136) (lf 15101321425) (lf 15101321425)) (node (lf 9482770506747171569856) (lf 9076861010750892507148) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 6641602578041397330052) (lf 1134992876326076444) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504384708614) (lf 9150503889449974857772) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121032777) (lf 972862741193359374) (lf 8121032777) (lf 8121032777)) (node (lf 3506491) (lf 1153035863883120662) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543626759) (lf 810733699330375708) (lf 1153051260938453072) (lf 1543626759)) (node (lf 25841409253391) (lf 810740295393411102) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810649) (lf 112162266251316) (lf 1810649) (lf 1810649)) (node (lf 16980549875) (lf 1130537660177088582) (lf 16980549875) (lf 16980549875))) (node (node (lf 1215997189164187654) (lf 918828892922937388) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16577454263) (lf 1135017065582231582) (lf 16577454263) (lf 16577454263)) (node (lf 1810635) (lf 123158187999296) (lf 1810635) (lf 1810635)) (node (lf 141303956185305) (lf 7305586267904576503816) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 153937533648904) (lf 1144024267454660680) (lf 153937533648904) (lf 153937533648904)) (node (lf 12953559213) (lf 138549740404776) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 738675560167014408) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 8560181040999756775438) (lf 3178761) (lf 3178761))) (node (node (lf 127004935774343) (lf 94568469331996) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259986953) (lf 9372062976718496792620) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1044920335634071572) (lf 1925227) (lf 1925227)) (node (lf 3457357) (lf 1153012775078117412) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7305658333200028598407) (lf 1144003926019784732) (lf 9076870070726705397868) (lf 7305658333200028598407)) (node (lf 385069) (lf 963864884028997662) (lf 385069) (lf 385069)) (node (lf 103367511432038939215052822) (lf 9371954894725486215220) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827109511223) (lf 1130538760359821392) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1204243) (lf 1116988376039227438) (lf 1204243) (lf 1204243)) (node (lf 16711688375) (lf 1144031961552699422) (lf 16711688375) (lf 16711688375)) (node (lf 6510321693) (lf 136352864600136) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 8560262102494514708488) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832607389) (lf 16644333688) (lf 14832607389) (lf 14832607389)) (node (lf 8523341879) (lf 6715425585324827770924) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 1107970729612066824) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 1153003977911222292) (lf 3375389) (lf 3375389))) (node (node (lf 2751766537) (lf 7527082315773431414812) (lf 2751766537) (lf 2751766537)) (node (lf 128106595147913) (lf 9371765740242601426990) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639757) (lf 140747891458070) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473761) (lf 9076770951952484466724) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3342711) (lf 8560226107782356140102) (lf 1204359)) (node (lf 11745468587) (lf 8265006121918684200988) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323595) (lf 138550143057966) (lf 130306155323595) (lf 130306155323595)) (node (lf 139654017663150) (lf 1130512369261789222) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 42333143932939) (lf 123156241842206) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987297813) (lf 12080021534) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769431) (lf 9371864823832450269238) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310192311) (lf 1130538761970434152) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 810733704834072708) (lf 963870386754863158) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564861) (lf 7379481348182792060968) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 9371954907919625748556) (lf 8523603999) (lf 8523603999)) (node (lf 9408965512754617893054) (lf 1153011673955860492) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 756690501989810204) (lf 1351717) (lf 1351717)) (node (lf 1679561) (lf 105564659515436) (lf 1679561) (lf 1679561)) (node (lf 16040927463) (lf 1130534357749841932) (lf 16040927463) (lf 16040927463)) (node (lf 3506473) (lf 8560027923010472411158) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1122437) (lf 3506559) (lf 8560262142076933308496) (lf 1122437)) (node (lf 846771849111306380) (lf 139648446742556) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206733) (lf 9297978767246163886132) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 140754334040102) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758603405) (lf 1008898681950502947) (lf 13758603405) (lf 13758603405)) (node (lf 1499191) (lf 918839882200645662) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570696) (lf 109964048269376) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141303956300021) (lf 140754334629998) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 100065692762246) (lf 1116998268757762112) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548349) (lf 9371810772940340330536) (lf 1548349) (lf 1548349)) (node (lf 17248821465) (lf 9298276023513268551766) (lf 17248821465) (lf 17248821465)) (node (lf 3162371) (lf 7305649321597894688782) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113556504708) (lf 7379454319987958022172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 123156845821996) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751456828358694338600) (lf 1071941932995690510) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440961) (lf 8781695096670051434518) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764917767) (lf 864776894858919964) (lf 8781695132953935151192) (lf 4764917767)) (node (lf 96218744414351) (lf 918826688060915742) (lf 96218744414351) (lf 96218744414351)) (node (lf 2007261) (lf 9371864822732938641460) (lf 2007261) (lf 2007261)) (node (lf 16980582645) (lf 972891879123910736) (lf 16980582645) (lf 16980582645))) (node (node (lf 95667109314694) (lf 1008900885470511148) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617327796375) (lf 1008918473160097822) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 8265105220901695832128) (lf 1827019) (lf 1827019)) (node (lf 9445854497302812360920) (lf 1153003977105915912) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 253979) (lf 963882476215304259) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 9371909852132142661672) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 1130512367248523272) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 8781587005880947834894) (lf 3178765) (lf 3178765))) (node (node (lf 6715398561535624495238) (lf 9297933718055750565916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745161) (lf 7527082325669036064814) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 140754333892628) (lf 15906726059) (lf 15906726059)) (node (lf 3408215) (lf 8707755005684329529380) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205152082650513412) (lf 94562496643102) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362444841) (lf 1144008871808172062) (lf 4362444841) (lf 4362444841)) (node (lf 122610110881943) (lf 7527136373262611120182) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975162455) (lf 1130531064315183192) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12013723795) (lf 918833285130903604) (lf 12013723795) (lf 12013723795)) (node (lf 16711590057) (lf 1135043453861691422) (lf 16711590057) (lf 16711590057)) (node (lf 1843421) (lf 9150548940839411433544) (lf 1843421) (lf 1843421)) (node (lf 141304224653501) (lf 1153049057083326472) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10551960982613777399830) (lf 17046683715) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 98967589650476) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 698139315498287116) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 1153011674492731412) (lf 3522845) (lf 3522845))) (node (node (lf 10920940888539839889416) (lf 9150395794262824747036) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15638143177) (lf 8265006131814288850990) (lf 15638143177) (lf 15638143177)) (node (lf 139104127590573) (lf 1130494776941264932) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195235) (lf 1153049058962374692) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1153035867104346182) (lf 1335443)) (node (lf 15772016811) (lf 109961632350236) (lf 15772016811) (lf 15772016811)) (node (lf 15906513101) (lf 9298122879135705120814) (lf 15906513101) (lf 15906513101)) (node (lf 7449976913) (lf 1130522264866586662) (lf 7449976913) (lf 7449976913))) (node (node (lf 9887652997285959254020) (lf 138549404860446) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363716799950764670996) (lf 1135006070465789982) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 66526963769417) (lf 138550679928886) (lf 66526963769417) (lf 66526963769417)) (node (lf 9150697582724241866934) (lf 1130534364192292972) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 1144014371850010678) (lf 5838659603) (lf 5838659603)) (node (lf 2056381) (lf 8264952085320225423400) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 123159664394326) (lf 1843297) (lf 1843297)) (node (lf 141304358969569) (lf 7969930265536739541004) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 88255274414891845003001860) (lf 819740897712521244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646725) (lf 7527172396562072010796) (lf 1646725) (lf 1646725)) (node (lf 16577847527) (lf 140747891376140) (lf 16577847527) (lf 16577847527)) (node (lf 3424565) (lf 1153012774138593302) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 85766403506204) (lf 9076770976141740277840) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 9371909845535072895004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1990867) (lf 7896071253637961613364) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 972886381565771846) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835717) (lf 1144006675268616232) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 1116998268757737502) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761883) (lf 9371846814931498893376) (lf 761883) (lf 761883)) (node (lf 136905775456473) (lf 5460866824533992112136) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117659959222406) (lf 1144019866924638272) (lf 117659959222406) (lf 117659959222406)) (node (lf 8389140541) (lf 9298059825442386935848) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 9372063005305799114848) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 8707601871202370748430) (lf 3227907) (lf 3227907))) (node (node (lf 88859811084653856798556166) (lf 9150341751067296202780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575462789254) (lf 8265105209906579554348) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108474212521) (lf 140747891392526) (lf 128108474212521) (lf 128108474212521)) (node (lf 3547567) (lf 1153051257046138902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 9076861052532334362712) (lf 11208302727)) (node (lf 131403384938639) (lf 1134999473395925022) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 138550545711156) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 1130531063778312272) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171593) (lf 1144008874291871788) (lf 1171593) (lf 1171593)) (node (lf 135802505322663) (lf 14362001438) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 9298167925027583557696) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 1153012773199069192) (lf 2072827) (lf 2072827))) (node (node (lf 1286173) (lf 1135019264605519939) (lf 1286173) (lf 1286173)) (node (lf 9298023808193998979228) (lf 9372080988917983051816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1089999768121016482) (lf 1130522262853320712) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3162383) (lf 1153049057485979662) (lf 3162383) (lf 3162383))) (node (node (lf 8486322024707295297670) (lf 95667980976156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270279) (lf 9297969756748374245422) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 936833944711200790) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 8560226089090658467876) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13490004101) (lf 98960543219742) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 900815587817930782) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 9150449851752004452406) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775538391) (lf 1130534362850115672) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1946329107) (lf 963869282075574307) (lf 1946329107) (lf 1946329107)) (node (lf 136351657132200) (lf 6641602578033813061672) (lf 136351657132200) (lf 136351657132200)) (node (lf 1810637) (lf 9372081006510169096264) (lf 1810637) (lf 1810637)) (node (lf 9445872513899808129212) (lf 1153056753664835592) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15101075613) (lf 1135024762163740739) (lf 15101075613) (lf 15101075613)) (node (lf 17114325175) (lf 9297969755648862617644) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 1130493675819008012) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 7969930269934786052116) (lf 3490079) (lf 3490079))) (node (node (lf 11342766217) (lf 7379517370382741323804) (lf 11342766217) (lf 11342766217)) (node (lf 128107668906121) (lf 7527172397661583638574) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135037413930598572) (lf 1130517866685792292) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3211625) (lf 8560181054193896308774) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p35998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fa28fac59d22551afe026867500ee1d543d885cf1f921f2435f82d30b3a3fa48fa91fb0b1a3f8c38490bea3f70e441d6845f0d3a1c243108fe28b9f013433a807723f6173a33ac02723f9173e7f3859503120e443a887550ea620843d887e70fee1f243c983ad038206fc33a82430a92173c2e88fe32407165c30a51fba3f648067c991ff828647f62298f72a3f7165423e82d5027a03cc7b991f9804e46228fbc249037d47d61c8869f2326117c7f1858d075947ce1c881890b2a07041d682b708be1a7a8f5cfdd23d23f748f58fc923e20b548f7c14923dd47c67e8859503123f740268fe723ce1f1c3f3879303820adc15c81491f2647be8738f72a3db0b548f451eb9fba167489591e9828e3e4a8f3c3910b2211841d651e58a6e12da8edd1db096d478e0a48f72a3c3049c1d651df8fce1e4a8eec6d31fd1476e29b8fe888ef167c3848477232547662b185b688ef156430d400788ee11d42734005a2c61ff2000c0691f9201ac7e8859500c63ce40008005000e09240df87950f621f241d6845f08c204ec16a8fe6a3af009c7b980f323ab0b5409b51d3849606fa247c7091fd1123624684d5091d474603690eea39f10f424551cd8c6a15f42af51cb857246c28e4c029004a3c3a8e3c59108ce0eb28e2c7e70ea5470e02e8084a38315c436585c8a37f013c043800aa36306248d851bd8486185a8ddc78f237320443b151b788f60efa8dac011001a04da8d9c00d027146c62c48055038146be03383bca1af01b486b51ad87e646ae2b985c296e346ac621834916e146ae19f833906762dfa09fc4d109960dfc389413b827e005c09d460781e6045a301c6070a9a180a8d4c31f062e1c6c38a51a78b0e16da8d2c581036d468e22684e6a34315f433242c9859e0b2419a519f81e604e28cec44709cd466e3d88802a33315e4863419d830e00b4116819c8e5f03cc04580208d431b8436f872e8d3b1a742aa86a083bf169c0ef519786f243828cac2bf106a1e9e40d87a6a327167c384869aa3231a6c34c82e30911463e21f863ca31b045c22e518b832608640105189809a45ca8c3c0190abd46162ca83ab87220eaa8c1c39100b20eb2407c805101d46061428334a2ff0c741978236a2fb06442d1855ea2f718643a7517983fe168c02f81daa2ef01dc3c2c78510421d428bac6190ff945ce1c883ab22e301dc3e0881f0e9d45be1ea83c71aad45b610b82608c6f157c371863709cd45ae1fb85c2904b165c2e24745904a1d148b4c7eb0a49459e1b2838490330cf41c247478e8e20628b2c78322c7207c3e05161830e0672374c6db0dd1457e1308614a2bb1b6c1a286e8a2b7165c2e151598eb61e1a8abc615042e0cd2385c70b0896139a8aac6630df9454e370851d0d2e1c4a8a8c71105a609a28a7c15706da048c0bb514d8cbe193c2af514b869217b437651498fe21fcc3dd51478dbe140432b8700a28b0dec38a514388da45063ec877c8dff141437f513f8dbe1bf437f86350aee157a89ec18f006a15fc1578205036944ee005873d8e7a1cea89cc5d9081544be035912ea26f1b8433e871309aa18f289ac5270e0e44ce41787e8a26305443f6876790361d9a897c4850b4a0f02896c3810e2d44ae0c882d104020772894c5670339449e1bf871088af112c22b84e68a7f19ec29f85b6a24b0a3419a512389fe10aa890c59b077d447e23d83c0a23b006c09c511b903e1ff288cc0f302791c5e3708716a22f063c0218020a22b10f4273511387c2440a888c217046d443e6dc8db709cd443688487fea217160402183a4a21320843c2510788f60f941dd510587ce440e2cd83bca20311ec1f283bea1a303d419a409382ba024a3bcd0d10ef143fe2d090fd8b52098a87dc4f509de2f2287cc511176d43968728778a1ef182413350f5803604da879c5d30c2143c637081df0b46169c38b50ef8b520ef2876c5a703b943ae0c881dea1d303dc09b50e781e604da872c8310fd1438e089810d0041438610b8266a1bf434c29350dd8b520f0286dc1910b52077a3adc8110eb5436636f86fea1af16a40ee47d590621f5286ac7390fd5434e84487eaa1a320c441147db8fe61f6a3ecc7470fb1433e1a790b0a19b1e7c40d87728e231b8438850cb8c8a0d1437550c9a17a431e2e985fea18b167c30850c3842e098a860c5990b85173610b85f9034e08e22e5c5cb0a96173285fc5550ab2184285ec54b0a9a184285dc74b105542e604a85df2161201e2cf869a8e931d24403509d868e427285bc82f104542ae1a190aaa16b0b94194826aa167064c0ca8334a163085c11e50af880e139a856c6df06b617ec380508f8db6423a855c6db09ea19143754799a1260e123b8c7b50e73209c3b842158e721e6410a50a98346429e1a98236a14b1ed43cec8270f39428e1509098a14303f431f845ca13f01ac1de509d89ea179c376509b850a426610b83530669425e0aa84f502c5425607e814ca12742243da509185020afa847c4f50dd51ef63c18619903e1e2a30bc6170aa618623a6c74d0f7942360798020a11710f422e5089904e2092843c7b3210b20c43bc5083906e1dfe3f9877e905f20c4417508186a608e283fc82f10621eca83ec51115c51d2e3a58774a0f70554277833d02c514ae0ab851106ce05da294c52b097214a283cc4311a0941de2ee832f09cd) (ReplayFast.packedGroup 6 0x1e462c491f68ea7019c1e047439fba3b6400081f51fa20f3c3a186c30d9a3f9c7f2920d10021f9c3a991fc8e873f440008ed9079e48040fa87911f26114c7b980270e863f9c8ff920d24af11447f2520d8aca1a9c8d351ff809a00041e791fe8e871d0c906525583ba168c929c6251fc547b62d391eca4a3000431586251fc23fa47f1924f8ba61c24308524d8baa139a900c0010b5a08343c88f9300d2480491bc5a9223d480600085ad0f223e4c1068ed924023f42911c2d1027548060268001079e161c1c882d10276117c1d687c1103e1d3c8fed1fd009a00041e781f5004e01da8ffc1f52337200484fc7e70ea601da7efc06d21b91e468ff8ed8800f466c3aa4001800e00041e18fdf0b36427c7ef92370d963f943608fe70c66488c2c986d51fba1a940c4800700020f0c02a8465057219ec40988050f2207040f081451ee6480476c80610f5548067ef9201246d46de03591b6a46f3f7c2b99236a13f427c7c9523780020f0c7ef80070b36170a917c06b090a0efa911cfdf000e166c00083c30b9e3f228fdc4ff08b944d603083bc90230f0c1de45cf80da0ef223ac50f2269001e7ef8fd108ea011400386a50b9e3b6402e805f00b63e4c7e48f390312165436a86c10d963f747f38fe508c60ae4319867b102620143c8824903851d8e91785c68b9f001c7e880011fbe0f348fd8fdc800f001c76c92231fbd001e23a8045001a3f4400083c31fbe37fc6fe83cd1fba15cc22983a51ee613fc22485cf0b0616742cb8fc91fc606240f4824b028606fc7c9878f00c6204479c8763019e021c787841b000d11d67e8800107863f7c23a86d5246d492e101808488eb3f4400083c31fbe11d491bcfdd079a48dc76c475f903e1d7a23acfdf08ea488e10580010786172c7ef447580020f0c76c8fdf0ae6173c2cb8fe308a63dcc0a18f93244600442a98dff1bfa04e423a800f089e0e8c2058006a44737fc6fe83a509fe112400384190c423f822e7cfdf00020f0c8d54007800e173c273522183121afc0df82b7048604dc90fc01b01ad475e0a18f928f5700cc04242df90621eac18a400185be475c00052018daa48828ebc0611db201ac91146758b36475a000c2df008a3f7c7e8800100ba017c7c98fc90cea165435286d50d821b2c7ee8fe71fca118c8f386330572487a33ac05f1f92016c79c8249008a01747c985950312082c1c886751fba118c1d687c70fce1e4c0e182b91fce1664912467580be3f2402d8f3900ba3e4c0728f0f0cea47f23a1c38f1fd119d6078802b0e85000616f8fd124023f242ca8ed92496018c79c804503d247dc3c5881f0e9e01dc33a80011fb947de0c481e923ed492e76c8f93028e3f7433a92011fa23f2402281e900ee16541c887550ea61ec43f387c90f260eb409386bea49318d434c52019db201a47c9922100d24802923c56f243949162c683aaa487156430a5241828a3e4a91fc59b07de0ef291ec19121ad48ee8dd80cea4731a3424642df85be3b647ef83fb246f082c91ac03701091d0e2ca805903120e440438249237e1d0c3a0873b0f621f9c41087c90f261d841d681c30262032a919c0cf246346e43e2522f8a9a1852916c32904c148a606f8f38a44f0c6c130522587f648a28f5c03d23d5487e3e3922d0cf5486e1548302a43311f4908c2d50275483616a830085470aa41518334a36f166c1f591b6a417155c01051f387220ae48e386bf23bf477c3e351f18ade00f41f091eb88520e92213c4270836139a8ebc5732435173e29684b685bf3f7c2e7920b05be489c16f81e10ac244ae2ce85c485bf482c16f45438cfa157a2a0c04d23cd0b7e2a1853d23e615048f58fdd05be47cc2a0859b24210b7e7e4804b24190b6616c82df066915062a1853d1fa201342a0859d0b2e16647e48fe323e219d403b87530fce1e4c8e945419fa247cc8eb854123e248447e44541809a47cc33a80770a82487c7e445419fce01342a0867500ee1d543d887c9238e44ac7c9520f8a6e1cd28ebcfd123e6483c7ee92191f92013490f8077028e475c7c9521f8a8614f43a987e70f2606fc121921ea41f15848b551f3a2263f842b48fe51fa247cc2ce85991f9211448f851f3809a3f842b48fe508a23f748e487550f621f248f38fe70c6a47ca8e4c077028e052401191c91f263dcc0b382b10c0d47ce2a0853d0eaa1d4c3d887e70f921e4c1d691f308be118c9078fc88b9f3f7c91285ce8fef20843fb8548a45b1f9c40a522b83220772914c5730b914896912922783d23f22912c59d2256488e7c991ff2443051c7ee45cf9fbe444c2e7520da41a1d4c3f38793037e090c2cd921f8496485c7f1521d8ba6180290dc3e10b8548660c8820123db0b4c0ee45cf8b9e47b47e452178ba618528f6cfd1242a009c33a8f731fba47c48f6814721ce3e4a90ac5952311484e22f82b70279173e7ef859d0b9e1b5489591e91fb9173e7ef859d0b9e48462b782010b89483e34f82e31f25173e7ef91130b9d48362cd8dff1bfa01dc0a38149004647247c98f7307c215cc1d283bf087a116420d848109cd482e3688fe8a4131ce43bd5207843e0cd2902c1890b260ae40e051eb8b360fac1de45cf9fc23f7c7e885cf23d51afe0c485950381123e2478fe28b9f013433a80770eaa1ec43e483910b9e3f2435f8fe7238e47d47c951fb8d9e)) (q (ReplayFast.packedGroup 6 0x1fcc3f847b18fe61f423b5c7f30ed51d563d887548e831f9c3a047c78fce1f1a3aec7e70eb91f3e40487ce8f9720243e5479f90361e7a3cdc8270f351cfe413873e8f9b209c3e647af90621eba3d1c8310f450a0e40282828fc32014409475990421d6239bc81f0e6d15263fd85488fbf1fe42a444c98fca13223d7c7df09911eb63f184c88f371f8426443158f5e0c5239fc7ad06290a0e3cd828280171cfc00547378e6e002a3a0c7410015436e2ac85fea15b16841dc509b80a6491235fc0590d7d15061e68540a11f063c8d24fe98dc6463a0cec56b03393f9e02c91849fcb146c8d446ff8dbe1bfa7f1c6e122893f8603591069fbb01ac88040fb82b603ea31ec6e30c791c3e370870e8e271b8438947158dc21c520edc19103b507660c881d882e305640b841b7831e06da0dac18f036906c60c781b08367063c0d941d78322075a2eec6e50bb91bf636f86fc8df71b7c37d46f98dbe1be2148c195052106be0c781ae8e031b7c3804fd18696423a7e4c06921d93e4e2d2922e9ee701a48fa4f3986fe454a787c06d21b537f628290ac8843014c02c8f3483bb10841d2400180023f440ee80531bf937fe21e848687db0a4c30340018a7e0f8c29f83ed00ba00026fed2111e711dd639986570e6109060ff90d6838316240c491c9038108ee11d831b04810fb629f877500be37f47ee8dff07da07726ffc53f1bfa3f743ba805f1f26015c7e883ed8b520fb41de4dfd8a7e3e4c6fe804f245137f629f877503fe017c7c981dd028a3dcc1f187aa8f830f8c1de47759f2614fc7e4805503ba018400081dd07c614fa000c3bd23fe000239dc3e30109123e030838b8b420ef20eec1dd07161a94000848f1fba1aac3568fe71fca3fa416a86352325123e1c58001091e3f9c35392568b6b174c2fe448f83ba0e2c352800108fa0b5434e8625091d07761c586a500023f442c383910a7e3e4c39d8f7301e205147ee81dd0b6a11447f286a71fce3fa49328fc90312037c0728f391e1e00ac8df87410fce1e4c8d841dd9f261cec7b981451fba1dd40ee473b9fa2000439d83cb24011cee7c9873b1f921dd67e8800103d647cc9288fe68e770e2c352853f03fe49949068fe685c30b8409b470b8b0e484c88d91a6871700047e8873b1fba0f2c1c585871bfe37f40f586251fc61dd440f87fd0b6e47648eb8fe90ac23f847f286f1071e174c36385fd0e5a109420c870a8eeb1cec7ee838b000207ac3ba8f931fa20f2c0c48587072247ba3bac0011fa21cec7ee83cb071605143c591db1ee51cee229873b1ee51cf62bc91ea8e7714fc0008fd10e7a0e2c0f584511fca49040c485870722039406f8f0f1e7200ac0438249037e1e3490c88211fce1cec319800b02021dd239ec38b000207ac0c48fd10b0e0e4429f8f9301e2037c0728f391e1e092401581bf237e1cf43c6478b8312161c1c891a70ffa207c3c587c123c2070240ac37d21350e2e29f8fc900be0e2c1e1880d806e07fc0424775901a191a37bc775062a1fcc3d7438b8a7e3f240008fd10b0e1bdc7b9926524ce3f9c3e387e7102a45e47ee8461071614fc9328fe703fe017c0c880011fd21b1c7f286330cf6189415b92611fc50e2e29f81ff000237fc6fe838b1fd145e629f81ff000237fc6fe8fe90da60e2e1c5925304bb07fc02f819122f2168c12c825d24b90e2e1c5921a8def14fc7e4805f032200040ff81dd1fba479492a41dd9f923fa4369853f03fe017c0c880011bfe37f431586251fc23f8c8bc85a304b209740ee82c5066a0e2c37b920ea4cf14fc9328fe700023f442c38391075a471c22f92231f254906000856524ad46c600091b1056e4902932c05f03fe468a928c0010c4a3f8c2cf92508f2b1ec43ca52638e121a72909c18907221e2c3e081c124260eb2930c5a303b9497e203842aa4bb077492dc2c50669464e8c98000a48306240df8243049611dc7f1521181be14fa3a1c59f0e8547f601b83f9238547be3c587c103820eb48f6c2b723d3117c09d51e585a249028eec51d225947268ba85b6a1db064417190eca34706448f651198da6479276cc39123b9116622c91a2902f06240e047438e121a620efc06903220b8c0ef453f9db200040fa874307ae446422f91c91fa247bc8fe91e91f92051c7c9806b090a3f9c35581491ee614fc401c2b721cd14fe2c4818903821e543d88803102e14fa8f4d0d723d147be76c87432232117c8e48fd1000216b4106806d028e3e4c16891eea3c701040105193a326494a8e4c00107ae07d41c88587009a0eb43e387c10fce207c400874f23ae47247f251d78aca1ab48d3511980023b643a183d703ea478c90891fd028e3e4c03590d71f9216248eb87950f62200c0a48f7322320b547f386ab0b6e476e2b2845b1fc9435e0c890d6a3af00042c481f523ae476c1e05211a3c600042d68fdf0419478e0008ed90e86124c2d68fd10802478c106800103ea0f5c59d84611fce118c9088f92a4b313dc29d51e3a3c6051c7c9806905a244628eec46307591d0e7ee91dd0e85476e2d485a11f923f8c8e9c18923a5475e000806d00ce3f243c88f388e871d0c7ee8ed924023dcc8ed847b23ad476e7ee874307be476a8fec04b23fa06447e4520d80021a9c7f28fe905620e3c181520188a63f728ffc5a124a547f602580491f923e4c86bc2d121ad) (q (ReplayFast.packedGroup 6 0x41a4881902f078a32148b58b38974703945d151ff87f648025d1c0eb032e3cbc11d822723fe41345d18061006e021410592018c5e41a25d1c11920be40bc2468463078a2e8a8ffcf2f044e065c11d811920be0f8c1fd8083205e1234834846303e22c2a8fbc0eb209947ce02c859523a547960f881e320d246a67b990109feb18947fa51a5a09a15cc0ee51919fe641a28bcc463078a0eb28b5c203202145562ce85752456076c0da88150365441e2c081b4a20316040d950ed80c248fa86ec035035d3fd61c5906e9fe718bc8264fcd8b1207b40df4f9784220dac39f87a5057d1d0e38487429f23165402c824b220d3c4e12f85a321d53b6612f9100823f015c76c40d18c92157a005c11f01a20fec00541c38a4a1e6c3f540d180160fe40e1805301a2017c00583c31e823fac04180e51e26021c7a18ff30b46076c9158243019e46e43e283a923ce118c7fa82e31f2d3d0e029909b049a48ca7a0c62f0001070e00081c321d93cfe1468fe89e7b087c2af4f058aa617f20e1c0d100be4372068c0d1023f000408f862f0c5a189c79e8f3f1e863d043688f8e81a3002c1fd80011f9a4554029800b07863f9c3e487950b2a09240e187c523720344091915500a6002c1e18fe70f921e542ca82490f8a46e406780871f223c128aac00100160f8c1fd90eca2a7147c0c14fdba17a20927c8d09d03853e3e2cb8f378ade1712798c37f06693c2e0918c98959342fc351479789f61be23b0c5790bf9108602e919e83ef1ebc3b7411f8106002a087c6bd24c503be2e991cc8017002c02f923503fe002a066c10f01f5002e0668f9122423cdc0778f310016108415b8ac8819b3e442d6800b01de01c41058fdb0722014c8a98f8f16720394785808703ee1e5c3b59155019a1d848dc87c507560ea42a38463023e44ec0158150a2ab021c029812507521f148dc8273019d454e077800b1fb645548d48fe70f921e542ca80530246454a8aacfe70f8a46e40298249019e021c782c0e51e093f6e7c8912104163f6c36885ca990b014c8a24ac9a2aa2b240918c84a2ab049c0928aa49f2300047c891909f8f049c1d64f91801603bc00091d91f8e3e4459c91a51f9a013c8aa8fe723521f24091879522a709240e14fc7a3b2002c07780011f22013c0f080e51f8e3f348a9812323513f363178fcc9f8f3f547e38f0d0b12472252acb3b024a295279dc249037d002e0058f3b000245ac7ba800b0002082c8b5d16b1e7a01848bc86231e813dd636a85ca8017002c406c05f1019002e79d80ef00163dd436a84b703020c0c8f28300a1e3165412490f0a3cb0a14228857308a647d415a91d7862e0b928dfd1e5019d3fbe01b8fd98ae60e927bac20b0017476479d80ef000246fc0278fef031245548eb80e51fb2469404382490722033c8dc87c50f1e0ebc0e1812d001600ac2298f74a3af455400080ef237e013c0728fd92393021c7e951558b1216547ea4fef9f8e0f1c7e64fd99e260f1c7864fd3849241da79dc0011fa63f648aa8f3b22420f1479b4fd3806e017c418808504063f4a7ecc00101de47647e991c90ae6082c02780e523ae021c8fa8fd9078a3f2c7f785950492119c0679231075d3f662b991f5009e3f1c12491f31fb20ae487851f58b321b042e451f38b06164c2e486c11fb13e467c780511f223e5c0f59144a3df30440988be4a3d70a2c07d51e5a372002a8f0c3a50afa11728edc0f10056021c89d51d980c20eea890c0612241475e78683c51e2147267ca83c51f21471e20380929bf737e46fd84e6a37f3e5c1e38f90a16b0df485a51bb86520b9279ac7410f2503be01b80ee8843108479a91531fce16543e4879504e6070a8d8c56f0b8d46a60298fe70f8a46e412480d0a34b3f540f58fc681df0174077918584160212077c05d010a01741dd800101de07fc8c251938f660e1220dc08d083644e2077c1e100ba0eec00081ff01ca03ba8c2c1e1230903be8b580ef078e10847e6914b1e2546463178f3ca31f01441248589037d4616876862f1f9a42748a951798b420efa8b5cf3d078e3cda8aacf3b07a23cf28a9cfe722a3477c35f514b8492021c2ca907681df3cdc78680871f8e092402880ef019e03cc8dc813d0f1e0adc0de5107a20e3f9a7b8c579074903be79b8fc71ee23c340c4824900a200ac04380cf0ec246e43c781bd037e0adc2a2813d01de44ea052c0a5004145167f385950492441a3a1d0bf0e8544a684487e2a237165c8795077819e46ec0df4fd3a0ee3f4c1e38feaa20f1f243ca81bea203168c0ed50f1a476070a876c62f1fa9432e36787e4a13b0adc09d4f759eea0f1c7b8507787a20f147ea48318b520efa413c5a7232120861bf9150903f0fdc91a481b832243c2409c6e520ed20261e591d68f23011c3c84805809647da3fdc05923e51fe61c891c68fe7061c89447f18db6452a3f3c6df22a91f962b9916a82c705540b1417382ae05ca0bcc15702f11bbe36d86ee8343061c0d0419b830e066a0cfc187033d05960aa816482c305540b0417782ae05da0bac15702e9070e0c481c2837b06240de43ad87220eb20dfc189037d1c0e36e87028e0b1b7438247e38db642723dfc6db21951bae36d86ea87530e441d443af87220eba376c6db0dd91c1e36e87068f031efc3c047778f7e1dda3b6c7bf0ed91eb63f987ac8fa3) (ReplayFast.packedGroup 6 0x3be401c800701c2404402583ff001a019c031902f1f7a059c83483cf01ce06d42b0878b0d4a0c0c1c790749db316041f881dc82cf001c0318fbd001a15d407381b481c3019476c40079fba0104070800724a503867ee80e12022015477c81e503da3fe49229068800f001c7978fdd1ec241a4753904d24aa059a7b0c0551df20f5c0b3d06f000e3cbc7ee804100aa3be47b0804700ee051c0148fbd02ce3fe2837c0e12022015477c8f610e9e1864837879120d141be3a79163000e3cbc7ee80e12022015477c8ea7209a49547f3902f07c241ba003cfdd01c240447b080551df2447c83481ed0b12116c839856523f2417c1eb86ad24d6001c2db51f988a63f728a5c5552485447e02a8ef9004a3f7402080e12022114c82f911f205e16541e6918903ca452c7fc511f9fba0f84229905f00aa3be4837d10300d6051c7de4fdd9f12015477c921900aa3be40a1906f20d2015477c80e1202207b47ee858923f240bc01c85a11f7a01ac88f4fdd80aa3be401c83d5079e413481785a11fba4802837c0551df2009c07090111ec2011c01c859720de3fe40f2920f029240bc82f85950daa3cec3c991c500ee0f248d6904ca0df081c2ba80390b2e015477c802701c240447b0804703d2483c0a4902f20be165436a88050b92173e3c983c3213d038602a8ef90b9e41a47b98fbd01c2173c8348f7320dd49ce01f9244a0df3ef402a8ef908a641ba90dc1fd0369173e93980390b46441c02a8ef9243649cc01c85a30b9e441e03482d12455173e2e7927300aa3be47b080471f7a116c93c927b004600a48838ff8a4f7015477c8f61008e173c0fa80770ea2442493d8ff924ea3cbc7f9c0e91fe549ee2e780551df23d8402392731f7a116c93c803f220d49e6839856500aa3be40fa829324fa1d44884927b033e49e293dc05524f63be293ec0551df201dc93dc02924f3039c7fc45cf8072168c02a85cf1df149ce939902f00da3fd67fa862f07ba4132939c0551df249cc02a8ef9079e49de2c381f5231149ce0149272a4eb159c1f4527383f23fe2938c7b5070949be1e1926d8ae6171a2e7c3c3079e173c817526b804a011c03b50d783f2435a934c049004a466a933c3ff00aa01dc77c506f828e417a01cd06f00721894834526387ba07720b3c16701e649861568116a3a7116c82f880920e53a9e2b983f303b900e601c80551df2474c8178ea724bb0f2492e4ea7a0de474c81783ff1d4e3e448084ea7a0de474c817858d00aa3be401c83ff1d4e3a9403291551ff200a48c45155808645520eec03d03b94976071904ca353012402591a91f79495e2b683e8a4ab015477c83d324a7114c82f51d38072019c889515583fa45528d2c57323ed46462c791d2807341bc02a8ef91ec2011c12680390ebe033c0438f2f01d2189c8264039a4a2015477c804707fe41bc3a7875700ee00e4797808723223e249078143205e3ef42c68f731fa640428c8c0391e5e0f0c9288573008249141d28ff9081a089c05040398786015477c9191205e483c7c4803908a6417c1e991a4a4a3015477c80230052009c7fc8f89248b081c2ba9241855a06d291fc5710d8a170a91dc06b220548462cd9210a4631634917c0252311177620285dca32300f48c8522980ee45ec0df51ff8b1a46221ffc3ff23fe41a402a8ef903d207bc8088ff91ee600fc90dc0e11f7948660a4905ea4271b541fe85caa4230f9c8d7520f80aa3be40a181491f7a46dc82f520182863ef28a5c1e100aa3be47538ea50aea06d40738fbd229601a48aa40e780aa039c77c51ff80aa07d477c51f787c20e920edc5a903b50ffe02a8ef907fe07bc7fc519180aa3be41e183c923490ffe02a8ef907fe452e0f4901087ff078402a8ef903ea41a42ba8f73036a3ef4073c2ad01c3050c7c4405581ca039c0f081ff202246447de8055041641a42c482051ff23cbc01682270fe61e0c30c8f3b01c1039e8fb8f2f01ce47fc8a5803707fe02128a5c04500c2017c02d902f2022452c7b051ff81ce00dc1fc808500be40440f58f7520d1472639b875701410ffe1ff9200a3233cbc07391fd03c2081410581ff1ff241a4808856707d21e0c30c918f01c33d840708ff2a2d7117c29a84b6974701448e443e9805a089c8b0425d88be0eba0fdc57f0369039e07381fb07d209748c841fb81ce01840fd8ba31ff243b601a8084892b0d4c858425da1da039a0fdcba3040a3fe2073cba31ff2417c81780e720d20f2c072825d03c207ec8088c8522d509768ff8ba31ff200d424a81b506a6097224acba30b023fe212ed1ff2162417c81780e720d20f2c12e8ba31ff200d49069011092a45aa906c05f010912560f58249162d039e8ff825d205e2e8c7fc803520be3a9c75282090aea06d41a9920f2022165402c920d078a413488580e101ce10dc7b08f2f2162092404380cf182646e424a87c5075d48368b58ba31ff208242ba825d205e0394906520f841200d402f9154a41b3cbc0438f4320de165c2e351ff97463fe401a80eb209a18bc834820923cb15d40d9425d84ba40ba8b5c0df1ec1097604183c317463fe401a8ea71d4a16041fd81b5036641a41a9858701be3d8402983ab0f8e2004072916b1e5e07ac04390111e860974837516b97463fe482f8809227a41ca5d1c0df23ee2e8c7de91e51ec247fc02e905f0c5e)))) (q (q (ReplayFast.packedGroup 6 0x13483483cd219639f298bc6211c154c560ad81431bb20b4409b40c9a5e60c74197823d261e188406452c98a224b22988c0411b8936de0718d48936735dc0a18d7a81934ba470580c9115300dc6b440c9a62a061c6ca802302b207bc0ce88a915fa26cc52587870f121d6c06480411ba903266ca931101c636dc04380c901fe1d02988cd9509ca134c98853159b2a008c27284d303c206743c3875b006e01046b48dd526264c462158e65081e4c42989c15b02b205240a18e7d1bd214d409b82ed03054c4627284db09a613840ae8b6514d6028406380d7221d4c3e0ad815d222d4c3612581e915f94c2e0718266a613038c6da52e9a6124ba46c85309844e08ac7035301a60209341248e28a603139426d84d309c2369c125910ea5fb057406b52f3a5e6056c0ae92fd045208ac9808d7ca60f18b46c25305865e0c948af530382ba035c1219228a603063c01052fd863a0cbc11e92fca5ff0d9c1c248cf82b605744678020a5fb056c0ae88d300414bee97b83fb25f34be40f181ef1aa14be66fa81e91a9d4bde97b81f103d637d297bce0303c6388297ac61501c60982979c31d065e08f40ad815d1b2200840c78e07044e234a978c3bd25df0f8c1f0820ca5db020c10652eb8c563632974c2291af94b9e09281748fcf14041ab87e6a5cb0abc0d852e3813a0592970c4ed0f321bb296fc6e525bb176427352db8326064413052d989de47e296bc50f0dba0554277879a839b073410652d58ca219842af52d38a1e435c8998524a5a314342878cdaa1af0dbc86b52cfa1aa1492966d0d50a4d4b2e8728528817b02f40b844d789ba135c24552c982f24b1e8728524a58b140c392865725814b0e2ea840aa5830d7437e52bf8b5a083294ec50925394af62bf81b6a5770e0495cc68504d31474389426584d20c8c13252b78cce1c4a95ac74d09914ace28d871f25630e0438a4415812a1052957c5a703b14ab627687bea557111407d52a986a24362953c60b254b0dd428b8706a54716c435a52a189e21bb287bc0c521ed4a7e34387128f4b1cfc3d282ba85370a0414d50d78a1e435a377c5ed09e21bba94ec35d21b11fc627887f0a5371c9494cc6590df94a5e28d8716a4ab144c92a529586d21c12949c5e50dd94a463ed846c903b1f4440e526f89f60d6c28d871b06fe436438987150be249ba945c0b125154a3e10b838104cd4a363058706a517029c01052898cae49fa943c4d708554a1628b911ea5071174940c4dd085549fe1ad872509f61bf23d8c7b1082149f62d886b2a4f71e9c3be52798b460762937c59f227d499e4178706a4bb074406a8260a4ab19b43825253846e49462bd81b4a48b10f4244524380ca008277cc54f1df1488641587d10a41487e05c823c9593167c5645219892e14a2907c3750e0a48068418178a3f3041c0b151d3a1121efa2edc23d0122176c20548358e8e20d28d4c37904cd45ce33c8704a243049c15f511f86de435e3378704a13b16740ec47db8fb620da3d8c7b1105541d641487470d69413620584e6a05f08dc10d85fca02311747dec0411ee13be62ac85fc8ac3071413043ff85da0bbc2e543ef8aea06c2073c06b077503862ba8055806a06ca01cc3ef2241001e01c800701c2039c7de906f205e01542ca82012021015683a904d0072001c7de906f205e15841ff805522e63be2846c74f22c60eaa83ac039000e3ef4837902f00aa497477c505f80c642327dec3c30ac20ffc02a8ef91f7a01dc826d25101cd3ef607383e1205e1d3c30c907522c60fcc82683f720be0f0c2b080e107fe001c10090110b2a1afc8bc8fbca0eb15841ff80070072090c12f90111feb16540df4fbd875a3fd47de5069a2ee0fa27fcc2431feb0adc22f8ff28ac3039c02a91a91df1039e02a8ef901ce3fe42b08049009601347de901121ae40ba2b0d0690ac240bc00380671fe93e2607a82908ac3015477c9075004e3e2484e90690b0e015477c83cf20ea009c7c4911f075a1ff430c8560a13b4274834511fa0d21f1c400909d87fe114c8e9507580aa3be483483cf0b0e499c3a7861922c615841d6507380ca3c4a7f9c063243e0502797c0630271158622f80e71ff203842b08fbd03f20ffc808909d0d7d158607083ff024e1afc0fc901081cf41a4073902f0ac23cbc02a8ef907fe01341e78f97805245dc93a45619fe641a2073c00701ce036c797416784be035a073d0690072168400380671022015477c8029032e03841ff9275041a1e2478991c505a201dc0248fbc81c3059c02a8ef90072001c070901100960ffc0738ff9005201dc3a891090ac241bc88f8f2f24ea0f848344561a05e158401c800701c240442ca816700aa3be40738ff90052012c1ff80770ea21d3c884861922c209bc0df46c586820a047cb456181ce3fe42b39069007215842b6907320ea165c36285c4a23f036c003509f8a361c4a0b3c0070072015477c83c320de40bc1e7816720d141be033838a82cf00e42cb926e81cf00e402a8ef902ce039c1e1838b205e0f3c83485970aea171a073c0e71f123f7601f85812481039e0b380e7205e00e42d083c100aa3be40a4905f08f64802073c039000e0384808859502ce015477c804b07fe1e2c07382ad1f7a3e2491080551df2009c01c800701c2404402583ff1ec3427c3c9478b8b02010c0da416780aa) (ReplayFast.packedGroup 6 0x3ab4004910d07aa4872756c0090786027c197831d261e08dc88683d7079e3ab46c48d83083e3ef48ea4ead83ea0c7419586251c1639f4113841f1f7a37542288ead056a4c4c6ccc29715fd204e197832502ba035c87e91ae8013056c0ae911700111f963128e4a80133d0404f832f063a08dc31280091b2a1e1e2bc8786801318947a08d9903ea002401287e51e26161c0268f9700ee3804708874f22c644bc22f83f122311f960fa84e509b6134c27088130fca382c7cb804701c6443a409c8131c0143be877820c9e833d043178d849e83056c0ae91171e8148763128e649e8336640fa800924ee3c4c7a092750c4a204c3c491c50c5e48747325319a0de03b293bc02524ed3c4e0fa84e509b6134c2708dfb1f2e189402580470092392c70a8da91bba0b44789481383ea3e5c312804b008e39f470e88131b5d4876012926b00ee012c02493271bb6204c6d151d59aee050c9938d7aa21b18946b44e2d81c635626e1c0871e8536ee0f892749b33027c197815b063a057488b82370c4a35a42e985790c02107c0b3c62f1ab1002604f832f02b60c740ae80091a8e15e488b82371a9e07c493a8625221235a43ff85d302ce1ab46b68d710de217fa0b3c15d02b6445c6a781f10ace469c3178d5526323562004cd9903ea027c197815b063a05640ae9117046e00246be85670052059c3ff9109033e0a4c0a381491af635dc6cec0410c0d059e0ae815b222e35f42b38625234e18bc6ca8d8326323612004c57903ea36740b380089b3b05740ad91170af218943178e0b00021e1e20f921c82cf159c93a910d2655002601281f5044e49d47cb86250f0e1e24004804d00961d6c8e280a1081a18040b385d31c9536660fa815b02ba1ab435591171b3a370c6cc8e0d1f2e189402580471d5a38b46dd82d31e2536760fa8d9d1c1e3e5c312804b008e3ac471888131b79370e22d815b028e05248ea8dc2a6634cc42d1859f1c614cc675885a71c51059e0b385a10b4a3ac2897c04d0759059e0ae912f1c623ac46ce816724d636f2897d12f2662493c0a38de8a663051c6f7532f8ba645f2996c57926414cae2c286ab0b6d4ca62a98600a64f056c23d8138a64b06a411b53238af20fc4990c41f07494c7e29b90cb871e060a2b8c5712195482e0ad815d24154c7613180d6a60f154c30252f38ade0ff42e152eb87924622908c3f7063a134c20f91ad0ae2180c865c6cf0df936de32b845c8b930fdc36a85c887ff16742e4409fa5e6027c1ff4d9f81d639823f2c3e507150ffe0118043006e01049748e071aca374c0f7839f0fca052473c81431bce0ffc74587f30f0618640ad91b502720adc23d82d11c8e1afc71243ff8046050c6f38159236e391c0268077079239848da853507fe060a3f2c1ef0ea244248b0856d1d421144064c1491cf1027e9798037013e4bcc06487e5034201046cf862b1ac1367e26984e124221172364c0870141027e97987e5006e027c0d0c62d1ab1027e97980c90fca00dc364822b0046432c0c3804107e2352c0d083f1071635541c88d9f01c63524043809e9b3f014c6db48a983c207c49098d60834315ac0cb822b033a06840f092f903e20a5c2d18d61238235b204fc09f1a951b2601b8d468ae315c436485c28fcb22a497588a90fca360c88288a9260d1f9645480c925e618ac6c68597263e4c741e68d890fca1b3c6cf531d8046013403b875122124c3c6be856b26394c7e6c6831d065e08f40f081e903de36046be922b0aea06c417585c4a63b4ba48b08d7ca63701340ae80d704be36040f48e698b2a4c0a454c0c925e622a4734931b009a4c743158db125fa090c12f8e2103d216540df878d221206740218e02a63b01341c8822b0046021c31580430082380c6e7818703de067404fc7830f0e1cdc3ad80ff013d4c6e98c862b1c854c662d083dd07794b968bd926a9cd339a4454807101924bcc011815d01da18b472d8e3903ea41bc1e180d704be3864025858926053a161e183d520de390a734c4e509a610ac454822b25e60c74197823d1d0a39a41e48eb5873e2e7a742c40f1cd318ac72d48a9845603249798023063a0cbc11e84e502b2134c19588a9032e061c2b581ef07d21e0c9728e8508563ad41c8804d20d20f247348041056a373414b89c716ea025c07f87369d6b4b942cb807100464c641e180ed20de3ad298cc1ef0ad60fa43c491c50f0e1d6c115906924d60024050840f1b5638e41f0906e9d0b22a40f7856b07d21e248e280c925e6008c0ae91051d0a41a4935804d009636a40b38e149d0b4b942cb8eb5079a4c648d686d11d094c662cb93178daa1f9275aceb50fca1b3c7294eb589a6138475a52e583de15ac1f487870eb6165c11580230ae24b94050800920d20f0c36585c29c7f4c5c71c83d31c7d4c5e1e483cd1cad4b96020840f08a248446e681491cad48462cb86cb235922a6064815b02ba445c4544eb580821172454c5971152384436891ac915318b4000481382ba059a064d2f300260c74197823d09ca136c19284d30656138440980c904c622a40f08eb503de07d43108e0b1d1e15d42ce91a30abe4b9431e4eb5865e0c9406482670c42037c6b448a9a5e63ad431088a8a197010c01b8d4e9d6b0cbc19280c904c6099c9798023261e4c5c2b5862b0c4218b47478d951d6a39942ce92111c96)) (q (ReplayFast.packedGroup 6 0x35346a380451a9e22a42298d4a915300b40c380f10e6e1e0c6dd82011ac11f1606280ed03aa35746a38009001a0cbc18e832b2646114c228823d1aca352c6b6822b2202353c15a88a91b31097606280ec819f0e9c6a38087018a00240228d5100de09242ca90f1019e0adc8dc813b0f8a09720eac0c501da00247a08d5100d23534231849309b613841d384891a8e0cbc18e81d5048609346b48fd3047a35941158bb49fa7168c90b41d580123d046a880691a9a124c26d84e1074e12247e981d103aa118c6a3832f063a08f46b2822b1712048c53741d5865e031419282670f0e0cbc062832504ce174c00481d5038e0064006831d09a60cac27082370af645f40da841f0bfa4b5431e924f0df93f4e24984db09c20e9c0048069091235342318c109e83124c004800d09a613840dc8f4103c24be40f58d610aea49cc0da82af08b93d0600485951a8e021c0228fd29d6b056c0ac8027223249846bb4e698a721bf2707c5510041076e2bc803707ea4c82004c00903b606444084d81844e00024d9c4e509b6134c2708d83044e37ea475cdb104923882467c5d32405204e6fa92f7231e380a408c15b02ba00dc010439b8e321bf20edc1db00120c94197826102b6057401b920b0042156c30a930111d501260ad815d0091076e06f80088093063c01a802080130cbc192815d03b60e6c40981db009235644088d8500124754197831d261e08dc1008001044e38e446784db09c23dcc8d184911bbe39b42338b0a919f07bc00092731ee623366e681431bbd0e6e0ed80491ab2056c0ae839b03de445c000439b8736027c2e9800903b620448ea85970c2a01246ac8e39009a23341978325119e09847348e18919f027c2e9800903b620448ea85970c2a097c076439b83b620440248d590012475404f832f02b60c740ae83c31c7e3d041cd457183d24852024c571009223360ad815d222e4462024c571102201246c183c903b600248ea88cd0b1a365498d80ec919b46240f481ef1b0235f49398f73136501262b8802503b6012420680091022475404f832f02b60c740ae9117046e491c313842f1c16392c0f7804d222515c6024840d0012076c40891d5013e0cbc0ad831d02ba445c11b924721dd01260ad815d009215c488b8d4e8ae301246a388111aaa00240ed91d5065e0c7426d84e1032e089c11b857103c24be47b991a31a9a12446b78467176915c6024831d065e065c11b8d47044e204400481db23aa0c940ae857116120804409d31d01d915c618e832f032e08dc04f800903b620448ea856f0ba6165c92385ff072e0c7426991710b850e6e2b7839a8093027c00481db102247542b7832f02b60c740ae804907860f2471f9117046e189c725839b8ba6165c2ff85710b85028e3ac91090146041c0cd404983b6002440891d502b605740248d83073607bc409439b82b605741cd8813a22e35f21cdc04d013e15bc197831d032e00a411b80770e9e458c3138d950ba6491c2ff839b1fce3602024c04910260c741978197046e233475a88ce919b0c741978197046e056c0ae83a300420e5c466481383b6002440891d5013e1394197815b063a136c26984e102ba4c3c11b8dfb10264be40c8931526220082409c04d004a15bc91880771c161d3c2e9924722c617fc1cd88128093076c004881123aa056c0ae822700921d3c8b1911709ca136c26984e11bf6013440982011ee6468c6ec87f91c1d204e7f38df48737165c0ad831d09a60cac270815d032245f4010839b1026170a024c1db001220448ea921d009a012c0248e151ee6377290ec02504f201da6e4cddd028637226eace0b24e637528eacd8d1ac2396c721804d079200940ad815d222e380c0f79113a0d214f48c44811801220448898d6102ba056c0c880210082373c0a18de3246e4752908c1431bc5478e324863ca35b07f42e2517b9ab243be3138d689d5b15bc19584e10ba63e3c2af86cb0d8218f26dbc07722f64642409c6490c7a1aec37e4811a2260e9c0ed800902b605746c68d611cb6388401281e90096189c74791171c0603b474290690a7a4c0a0edc0091d5a36dc6c68e8f1ac200948d681db21de38840f4804b23221e4c8e280770786204c6d888110082482a877c15b02ba06448f14811902249aa0edd1ad001236dc6b08d8d1d5a3a3c197815b063a0c940ae92111026099c6d8824d03b6445c11b8e03044e43bc57e41db83c207a40ed8e20a423373c1f291d5829239d28d6c0091b6e3ab419783251c864c2c0048db71ac23ab474791ad0322363404f832f02b60c740ae9117083e008411b804123aa114473a83cd1b86035c6d851d59b9e380c11381ef030e01341c88025063a05641958e93056a15b414b83e916ea271c07f8783012e1cda8d6cead001236dc7478d611b1a0cbc0ad831d02ba388488b82371c060834113930c9b6f0cbc0ad831d02ba3d046db4fbd9b0238a470a8dc31b4d36de04f856f09a6138420f83f31f7a18043018553242236dc8d65159a2b202828b8c6d10d961bf22b8c31d09a615c288cc029004a35f2756c09f1d5a1e1a886c04d22e2150287ec5970c213d0688b82369e2719f43084ead863a0cbc98782368013027c197815b063a05747568009222e08dc3c340099d5a00241e18f131ab20f1c98c8d549e27002475683c307aa0f3c98c8e389d5b) (q (ReplayFast.packedGroup 6 0x20462bd823503651ef603d83ec87530364004410fa3de2a0a018c1e100620fb402f805d1bb607ac0f18de31bb249cc89e810e80630ea4006803100110fd60ad815d1c1d0fb6072800887530ea407581e107da0214408819125f50fb62bc811903c20cbc26d832509c2016c02f806104c24bec97b8d4723ea124400581e326023854718846718210ea607581e1065e136c192857b227a06d40d982ad046a002402d805f04c2043c1d485d30c2e047438984d309c241dc22e43a98012016c02f8325065e098426984e126022a0c03d8125182211742539301075238640f58e5a8753304c2198c00823b167c30a410f89a613841fd8f7508b903261e181ef00ed01260248e61019203a46c840c98092398408783f51aca0fc473c80c90292374a064c0c91c0e010c0ad815924c103260648dd300820124730810f07ea359401280c91ba60fcc74581f30ace0f7472383f11cf20f0c0ac811d1d4220243ff92692212379c1f6819e823b032422d8dd281930124730810f07ea35941f880c8821f043c08e87bd1b6a019c02d806307511ef63de8e25023a043c00680491cc20cbc18e8325065603144438de700ba01ac6b28e47079e0f347458e791d4e114c2288dd31d42367c703823f056a0a5c130824925d22d826cfcea7065e0c74103823d2201221e0248e6101d635940a181471ba6114c73c47bd823a043c036805f00d20ea67238d651bce0f347f98e78823b043c022800d00923984197831d0f7a367c6b28ea500ca01b40348db51c8e379c1c880e9047a3644012926b010e1d443a791631d52072c1d48887154a047489d4ea9960a440497443a9872201141d4913b0a8e46221d4c12b07513a960248e61261238946cf8d650f7a043c7528de700d6391c2ca80491cc203a46c892e510093a967128d9f1aca1ef40878045009239840748d910492009493580871d3b04a43a747bd809239843de81f51d16043c00680491cc23a9c0f0832f063a08f40f791e51c0d367e0248d9e8f7b03ac6b245458f7a4582087c0491cc2027e07480088093012404f80e51b2101266b285450092043c723412d82b605740c8806d0041043e3178e8b1d521b4433a40498092381c01481ef025a36d402380770e9e458c8a2918921360ea471285911d3a117c7528ea905a6043a83bc159263d3f1e8bb91608093056c0ae9117009245c46f34049a0ee3f1c0248e25023204b48778db4a2e341dc7238fc700923894031805d1b6a35940f48c84a1df0cbc19280c5049201bc130807b180141de0358de700ce36d40308d651f8e0124712832f064a41dc130824903d22c5c1ef81471cf141de103862f1d153f1e7e38d650a8b0f4c2a28e791bce3fce2298ff29f8f4c3c1e1809f1b2200ec0308e47078e3a2c10491e501723fba024cfc71aca017c0244fc79f8e056c0ae83c91c8e01b488b4fc7a61e017c03680691bce07e47e38d6524e63fce0a18dd29f8f359474581f51c8e3a2c2c38d65085a2ce48c48401004e114c6e9412d813e036c6c8409f812a468c6da907722e243bc6b281e91fe643bc6b291a31b6a10b404a8fc71d16027c012804b00ee1d3c8b186190ea2062427284d3012a10ac0ac806700c6391c6f383910b2a1afc1d68207026204b452b8997012e44ea7e3d0ef1aca009402580770e9e458c30c8ff3234636d40ad815d0b12205c88b806700c6391c7e38de69fe743bc6b28e071fe63a2c1ea81f322f238940258f96a2f3468c6da809500ca027a7f9d1a31b6a02547f991719c4a01940044ff39c0e41dc8778d6503ca3fca83bd0ef1aca02548b84ff3a1de35940258573004a468c6da842d09ca134c04a842b00ee1d3c30c91631fe641dc1d24ff387c20fdc7238e790b2a1afc8bc83ad037e0adc6f3845f04863fca8dcc1e500ed43be8d18db5012a43ba8d1d1a31c4a031421684e509a60254215832f063a0564192823d04c209244ef8c07013a2d9a8d1d1a31aca025402f809ea3470314216809522f701c40765171885a1394269842b07920f547238e8b0ae647dc83bc00d013d15161e483d507a6391c74591b71cf1095612a858f20ed04a60c4875f0c3206fc0de80cb0a8a04a439b511381aa0022878c51702f143be02d809e9e83019c97e4e8587923a1273ecde9028e39f2756c4f506961bb2716c1e91c6936668438384915313d437646cf83d207d471043e78eee20b437641a18a2e4a14841914e819f033c6a483e701c606846b243e78d9e00240678d4900ce35540328d510b2a018c6a68045065e0c942b788a91ad2098c125862707ce35646b885990d7617142e192f303c20f0c6ae919123be047a454c6cf0012033c4548d489adf493c89f4d6d8b321b042e24d478032165c75648a98b2e174c06a86148d9f033c6a48d610c5e38b21f3cd4d1aa2355426d8325065613846b782e50922119c15c8be6819f00240678d5500da0c94062832f04c201ac26d84e11152166c6a38d6501da0f9c3108d691ae2185430b83b90a9a1c2436785c29a8f033c6aa88a90b3600240368325018a0cbc1308d4707ce485c8bd4d47915215bc0678d550b36002403585c30b36136c27083b91ae21aec367c6cf091522a600480cf1aaa01b419280c5065e09846b0862b1aca18946b487c58b42485a0ead10b083e08f2067c7c5019e07546ae83911a8e021c0fc800900d2) (ReplayFast.packedGroup 6 0xe4406584e509b6134c27089b3115e01a48c4853d0a8e16346ca910f1bd241a4043913b01e237524d9c00900ca1d62457c3a71f7a4c047fa47598ae21d62409c0190ade174c2cb855f0b86184426d83250656138433e8713247e18f21f9c3f326591f163a8874f2212458c1d5853d0b1a4584705479181b600223acd1ff1c5114fe18e84d30c22108e6b789b281df003401e80088197012406580ef07861cf2077c0cb08460764024815b02b2057401e84290e7a030c11082351c0600a429f8e21032204b40108e43008a019403480771b62378c3a8874f2212458c8b0909b0ff215b47478e95266203ba29fc02900e2012c03b87510e9e442430c91610a7a15b440281bf1d2636c4121845101ba3d042004423819601c4024815902ba108c3178759004600a421480c3102608d429f47598c5e108c06580490f221d6445787c48eb3032c2118759115f00f409648138af2498a3c8c04903b20034022806d00ce38943c88e188f8b1f1470c804b10251f1619783250f8a037413048138b12204a3c8cdab1ec21e42409c1d900920cbc19287c5260609823acc62f0196076440993010eb2011c03b874f0c323f347074813818a1d6631284e509b6134c270910f01ba3992211c0cb00921d6421180230052009c457862f00e20764024815902ba10a46ba80c3046a14fc6e2932308b638046c88e0d102645d440444238c5e00f40ec804902b20574211804d00ee1d44884842901862c2411087f31ae92c260ec804d00ee1d3c30c8751221201242e9815909a613840ae80c3044208d43f98001102606442d18579264617f46c8914d08b9108e0ec804902b2057471c842301ba030c6d48221046a011c6fc80770f0a1fca3f2c7f322ca0eaa3acc0cb16121f940ec804902b2057402680770ea24424312803d0eb210a43f98221018535d6214815902ba04ac06180dd046a0002584c049004600a43128758915f13940ac84db09a613840ae811f1bf51d660ac815d023e382a095c15902ba369408fc429046a030a065c0090196019408f8e0f03b200240658065023e0124716812b0eb222bc0128ea0915f002402281d900ee1d3c30c8fcd0496002402281d90b1201dc3a78619102e0adc8b1832500c6136c7258de91cfa1fec1d68eb108be1b0c34e90770e291d6600480451b1a388474780251b6d04ae004800d1cf204ac7308e4282570f3c457411f8196038c02485d30012032c03180651c5a07640959113023e390c7108de30ff6047474a411f9c5a032c095800900c601140ec87590f2647143e38077004a009c6c18d7b1aee114c2c3811f1b111d660ec8e2d019604ac88980490ba600240318065023a1d6470a8ddd239639423acc0090196018c03281d90c5e38646ef87fb1cd904ae7428e5b079e38e2065ce2d019604ac3ac8e429367136c192832b09c218f437887128eb336a40ec8d83009222bc935874f0c32463c70a87510eb20094043857b00120064006832b09c21f942e985a322fa185430881c7036a06cc11080a1081a17f44d98e52915f0f546f38e3882570024022800d03b204ac1e78587245e22ba4d9d2d50e1218f2457c587079e07646ba908d1b691d7e6de859f0ebe36fa095c009008a00340ec80491b1a36c40128e6100ee1d3c30c812b1bc601a47108595100904ae6d88d8d0012032c7168071023204ac037475f8ba61c24309412b809200347308dc31d1e168c2e980450af6006409582210366073e0e38614825701242e98087004a076418e84d300ee1d443a7875922c602843fc840d1d2a35bc2fe40cb9c5a002402281d900920cbc192917f223239e403b87510e9e44248b189b30722073c121826103a2099c03481c70196380c6c68db11bc6061c8348227010e44ec29e8a4b02560eb2065c391001201140ec911900ee1d3c3af916322fe161c1d68b091b4a35f46ec8087019604ac09888af0e6d2c26004804503b201247cb862f0f0e36124d9ce4313661fcc6fc41cf80122c24038820d039e01140ec9119009238b473c80770e9e458c7458e9d1c8e3e5c750c6251b293a7690b80489d170024038820d039e01a402281d9223201247168e7900ee1d3c8b180191c0636346d88de320d2370c3fc856d1d1e3a54077c0ef1d2539e68bf8009001a39e41e78e619cc20f2472d4e799c860f5471c87870fc939861e783cd264639d2584c1d922fe2c22723cda52136382a584cb0904de2c62716c00900e2019c0768009001a0124712c3dd2659383e71086251c51381e1ee8d469bcf0f0c6a34dd380ce03b26e7cdab1bbe361470c8db5004a021c1248e9c9b6b01dc9358eb49ae3437c3764d47883e442a367ce19049236aa0ecc049006307840ec80311a8e15ec4088009001a06d415686cf00d207d49088dce9a8f07d40f78e028063076401881e1019e358440881f11a9d07660f08d71102200c406781d90b3a351c83b8e2c9a8f35c40f0856f1022002400681b5055e49cc27084d308b907666b881e110220024006856f036a00c40678db51a8e17141758e2d065e0c94032826703b1204601d88109ae300c40f092f90b3a374c6da8d709ba700c497c81e103de16747088db58ade1b442e24d9f8852030a6c8ce010322056c0ae8041004201a40a38dd8910f35944438d609acb359471081e51c0535960f681f31be9221e6a881e71a9d))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac26fcc3671b32108a6fad08702f137a62e982389bcf0d4c19482a5046d378e093814c9bbf0ca418d832f1b7d377665181251559376e2f38bac9bb313c427a8a269bab1a148ee4dd3850e00826e7c353213242cc144855e9b9b141c0b84dc990220ad26e2c63f05691a4634a86909b87098c6db82669b7f42cc79e83349b7b0d9c1b18aac9b5f0d946d74db780ca48aa6dad27b040536c60d1820c9b5f0d8c5f44dab85120cd26aacd55056936561a98d949b5301a440d4da79b32453a6d2c05f03ad368e10b83530006428c11b4d95847236461508334901f191c40787de9b1b04540b84d8b8c1e157a348c6910abd362610d85dc9b0b0d8c3cc4d838e9a0e126bec36702f135ee30685dc9aef04c428a81769aeb0d4c08a80c102e135be2f292a09ad3085c8404d55865208fa6a8c6810d16157a6a7c217047111d636e84749a9b0cfc9704d4b879a44326a4c373251904ae2b2812a823f15b408f4cf58a2a4b9a2e4c5730b912c6e28b920e962f0d0c8fc405180a23cea141c18d050508560c582148ff30d1c3fc47058a2e1c123acc36f0eb10ea61a583a8961301647fa46ef86921bba4d9c1eb231d0b062bd82c091d7010c88048cd8a124b02070c20901c122be1fd8fee906301b441848ab8086423a40fc375210a20bc28b870502ee199c08c848a902713ac21885268ff313cc97147e589e60e143b892e28f8b13bc1a184a30a4a435496c47bda2161cf411b475f822605c2382c3750e091d6628991728d9f146c1bf87128d5b3eac0a3903a8c9b143c29245618cba11722a3c35302b202d440a84d102e1150e091852a8a7f143427785248a7b362c6c484e689cb450c0bb442586460c5c11c44238a2a04940bb43f78a221b7429384750fd218248429197018a05e21f9c52522661c121f5c37d0ac10f9613182670116490a1d4c4f502c90cae2fd86fe85871a0c2a142c1807608d40db425588321094273420385860c3416041fd80963f320ecc05f0406207a0e7c4a50946127467a41898b421842095c5850d4e16da08fc297033d033e35685b68197195c37e4049883e17f2022c06301ad000e0248003008a033c0e780cb23e23552065c045000606246ac811f1a92032c6ae80cf03b201240ad84db09c205741d383c5190a35440c8803d004201a46a6848908c62b7c5a581cb038e04ac8f741cf808a000c0c48d590c5e35820c4c045065504ae121824d049235a47e98d50823f000c0958045808a016c1d44045864a0cbc06583ed00be098403c81d9008a36bc70e82491631011608f83ed00be01e402e806101d6136c27080cb09120c94197826107860764024873d008a38e43678ddf08c62c6a022c0450786076402483c507a236a46c18e151c86021c40982551c95047e06581d907da0cbc26d832509c2018403d805f00ba01e41308489162e29546ed82491b45032e08f80cb00c20fb20b3c0b90bf9047e001811f01960fac6b083e502cd032e0018189019e03a40c4800302ce032a0c4c3ed01d6032c0c4862f1c7106260ec80cb01d60c9402f832f00b6098426d84e500ba012426984e1031236ac6d38da3078e3e443fd875f221d06260ec81cf019603ac02f805d008a07f41c881d900920f1c70c8ddf0e7a06248c784531b0a1e348ed8dcc83fb01e459c40cb8196000c6b081d9065e0c941f6805f00b6098447580791631073e3de83c30196000c0ec80cf1aaa073c0fe8d508657000c07480ce83fb321406d8d48839f35846aa858703220f0c0ec804902b605640ae803d08520084061804508a6088411a8d4b1a9e00bc3f240cb87ee032a095c0db019d032e065811f00f23dd208fc00300921cf406740cb81960122077c15b02ba22ac01040cb8e7a0022001c04901de000c08f80cb02560fcc71f412b8092000c08f83c300e204ac39e8453001203b403188cd0792372208fc071023e002403380ed0257032c07783f30091047e00183c30e7a0122001c049019603bc1f98003039e38e408f8049019604ac0fe859d032215bc2e984290abe14f42fe41fd8256012406581fd040e20420fec1cf00063854025812b0092032c0ec8df9005201dc3a786192322392c2e9859701b64c120e7c12b019647c4024412b83b203bc00180090256011471c812d00d6019c6e7412b801201c40958dd30012000c06580491026047a095c009008a000c07780cb03b201241f08d83004a01dc3a78619023e165c0e7806500c638546ee8e53249e4814728411f8c4e392a001c0cb03fa00940138003223249cc6bb40038092032c07781fd0052000c2b781d9023e10a406d812b190a3d0c6fa8e0b032216742e986110bfa108c2af411f809203bc0ac815d023d07f629f832b01de032c0ec80490eb207f402681d900ee01240ac815d0f8a08846cf41fd83fa204229fc32b0092032c2b785d30a7e17f405c85fe8a7f032c2cb80490ba60cac2b7832f064a14f430a80db22fa098229ec5970ba6157429f44238ba60c7426984228657002402480cb01de14f40e7806300ca165c2e9804d03b201dc3a791630c32185430882431fea376c3fc8e310e1238d20e7c5970ba60cbc192915f001200642b785970ba6157c19584e1039e3e3c2a3863d0c9a192490d917f0bfd151e00c856f0b2e174c789855e839f165c2e981cf001114f602681d900ee1d3c30c87510012) (ReplayFast.packedGroup 6 0x4b1e19e833b067e275a872d0e502ed37d628892c702ed36461b38df4854f0a9c6c84f318dc20a14798534b8946128459e534986520c6c15a534789da13ac56d534586760cfc46d534389da13ac664534186aa05646e9d0b31ba60cd299fc7d10a4d402e126824920154cf629390e502f14cee6cc8178a6731f44294533789461aca99ac4990946336270ac82f210a085c1be8e14a2e348246bb424f86e2055c127464b8c9645c2903c501240d4cce1b4836715e94c6e092849d06e24c6a998c37108454cb60348488a64f14048a686fc9f1f0a040839321262a07947c7532185020d0c0838e4322fe0a6298ac37502464c52454c34b0e7242241d488a9012a4a7a98fc62b0d654c76092931b9fde108a85bcd49216e35ba98cc4f3162d4c5687b8e42849f42143d182df02e6093c15d5313887a207a988d0b70dd94c3627a91730fc544ee19a82c504c1377689d8ddca5fb0db497e50c78ade431a2bfc57f0cc90b6e2bd81b681ef0b6c07b530b8a3a1c52984c195003e006409c82e48cab17dc32a86fa9fa7147495840f781ee18e4148413186da04c241ac8350d650c4e1ac83128ebf048c7e940bb8a060d6405d875e9f1f0dbc28b81231f1e05da982c35101954bce2f392f2a6070ce414e511f832e0a62262c33f0dd909464178251098a447a122c245057518de2d28636a603390c33792fd8efa1e9c72352fb86da0dd465752f784220d0439f52f38c8a1ba2723c2811c8d4ba608c90b49eeb0dd47ba9254a5cf42246b74ddb98d606846194d159bb634542f48bc89bb717946ed432b86b60caa05fc1a5017d4b961ad86490df94b8e1ad8334a5c308dc2e9857b0bf94b06047840aa4631a1491852a1832e4a7e2ef823aa51b16b4038820c9bc712746f150cda19a2c5a37bc2810ded0afe1a18107057e2c5a943c1a70bf208ea05fc0bf046d4a1685c87b48c7718ec222829083f707ec37d51f186f20d3c8f8528386d2490a843c375210d49ee0e2837d1cc149de0e2927586fa430a889c3692225111e223863ca4d73bb47c081431f5d49a6371828f06694986842882f1c29477619c921c84a30a041285097a12e3f4407e91dca49f0d146b752439e262c5a065c501019548fe69592378c16304a3d0c1270f4148c625591cea45f20cc39c8b1684a31b743378250a43b0da41c2521b8f6620bc92a4f3587223cd290ac1250299483e282920ea42318d434d520f8bea195437c470386fe1c0a068c5050dfe1bf42f785f501a1482e2cd855ea40f195c37c5205838a42d279ac0591e6a2c228eec63f1e853f4e1b687a3210a0aec0b981b9018a09823b9cfd30ee546568ee91da8f430dbc33c91950eb11dae3b587a0a4030b5c13051ff85160cd28fcc217216208e401d91f78aea06d28f8c217217220cc3bd8e14a3df15d411d51e58c3e1bb28eec777105a42aa32dc65b0c96362a8edc4f5162d47562ce8db6a3471ed471c50b9869613d439c9089217138561ba8e14a31f1dbc58b40338066045a6bbc36d1aed462641187bea1730ea485c86ec8f3f1ce40b142bf8ee61e7c14c41318262145415f927b02ed45fe3cf877ca2f3433414e51779fa245d627a917390561d2c58b51718cb6157a0fdc23d047200ec0fd5165a4121fe27b0cf610f65362e3068d8aa2bf145c1ba8176a28b0d5c33185010e0143c61ba90f0a10f0e148438e4287630ec420040ab843a02ac8e351438936335a112c2250dd144ee093812315d1448630480c504c944662ac85530d3d445e2d3869ea22b01a413251139c421c1a887c1930322098a886c51d0e2d43de93d82baa1df4a941ba85172401392e7258e42a1bf1b9490350a38aa617fa847d08d00d209826d5c6e31b55423613382610cb3168c915439b86ae19641cd508389fe445283bc6590e322332834c67122413fd621e845d09521cf27f9c44509cd3fbe3be8fd38ece05327e6c95900413e5e32e85031f2d3ef641186ec9f570dfc94f4f97822a3d0a7c7c77d0ece052a7bac8370efe108a7b0c82f0e0909461b5882f0f46094416f4f438956422a7a0d0931fa13cf61b58373195d3cee08c814c9d1f165c7474f138ee20e12272c51509c93ad602d805f04c13a7636f83531b2a08e426982af0e010a861a982a11d39184e2d186128cc30d4c33085f70df53ac61a590969c3b0dd428b8e1d25493aa677b81f11db53a9e2e98d949cc30dd47304ea59dbe07ac77b4e0f869613d47074ea1828a3b3274ec23106693a5641787589d27017409b4e8f8b321c5a745c329046d35d62818d749d0b171441285990e2139f62cc869a9cf31dfc41b87049cdb14541ba875902623872152c2a5066939963d1876e9cc3085c13090c3018a182472590f09ca749e495787109ca3099c13085a300be48aa725d0832549373e1c08dce9c8f048c15f4d8d8a063632721c517229d38fe278840f0dd9075e9578f0f03ae01a42464e3986c60e126e2c0fd1b8938d627f92829c63086c11c4e2d86520ad2714c33f0dd51c0e34b871684a309443814e258c1e44b26e7c60f0c1a373a09fc7190d0e04fc37e4e219b0620e270ed08302ed38660ca8dd29c2b4a9487b90f09c1f1bb485d83a89c1b132c9434dcd8dca086c19a43138182373215ec0952245094618982510579382e0ad82872131380e27a834b02c642ec7e84e01821604440104dfb8c7e)) (q (ReplayFast.packedGroup 6 0xc7c26884df03ba117411e8c849003014402193c503fa0fc4991862b1c92039c9e141fd8c5e38f42d081898c4a399a045c04b00a2078404583c307aa0f5c1e7818910020bdc17981fd04861b8430b93cc900326cc8c88801100b1cbc45548019cce38f48378dac8e5f010c198831f27b9186e9e393d51ca9158e2b185651d4639ac7038e4e8c0b1b8c36f82af0d9a15fa0c4d19127a5022e025805103c2464404581890c5e399a0dec5810dca1b7c15781a31d46366c21486048313062402840dd855e15fa045c1e100a226cc0259191011620048e293b101ba06260fe82430dc2185a06ecdb901ba365a045c1e1009646449e285810086014410382050dca138c371833309b2134436f818f0c56022c2cf86371d3e3934991841f1cfe18144048db11d5e1ae42bf408b8c56012c8c893c5031216840454189a78a16ac7038e9e81174f140fe82430dc2185c2d54051840e08140f0818f1ac6388c04580510312374402193c50b0616842cf8e451d2e1fec6f2861b0f2620146d9872f0379186e02591c50f8e4ec42a08d8f1db239da0dec04b0dca1b840de8e970b2606fc40b82430c3616847228fe70eab1f243aa93b29fcf47b48c141bd8dca1b8c370859f100e186c15b8243037937460c48051040e08146b181e11c46012c74891910f2647149d88d8f0f8e16049318fe71c8906261038e5f0312189c7484c85855a22aa0c4c20700a2388c0f086e50dc232140c48dd08d430e3c3504dd1a78a081c7228595040a358c02581e1031e167c74b87fb1bca010c39793b31ff21d3a397c063004a009c6c7872f1ba1321671186e506620c9c37082611b66186c64285a11c89039e3728331064e1b842d0906f04c2186a028c3c3040e08146b18e2303c216049e2910b0b0610348f480e71c8a0f341e48e771cbe114c0ee8d471b1e35e4746822b00a2038c6d940e7840e134426f93db11560abc15680e708b947a610382051ac637949ef8e4527b622ac15691e8a7bf081c1028d63079a39dc22991e982863742045c2071c4608146b18331063e0bdc0458de523d2010c45593db1c8a0f341e48e771cbe4f7676c9323047947a617b820703c222ac9ed8e450ff647a474b408b85e20bdc10382051ac60784455808b23d31af474d408b9c464f6c72293c50086012c198831f1d2e16ac0458d8f047a00946a58e772646397c1e493b10e9e458c8f4918281174f6c72293c50b06010c0c780e900961b8472f83c9190a36cc031808b004203cc6e8802700ee1d3c30c91bd037d4f6e9e285a11d224f6c6c782350c423a329edd3c50b423a44198831f012a08f470386271cbd454637186e10d321a6c22f82b722a14f663368ebca2a345448c1520b8dca1b8c9054d79804a009c6bc4ff98c32458c35f81bf1ff20eb223dc06b08f60f7c1dd53d79c36385c7038e26a7ab1b943708188a7a7390473f85a127894f4673b83cf1abd4f3e5f58be70cda2fba073c47b01cd4f3636f86e10e5a4f1a9e5c1dd04794f260758e72a78f189475b53c58dca1b8c0c785810abd4f0e3128e9ea137426c3128db8a137458c30c89b31c56426c70b539f86a24e7a8b0c22922c13c461148f10a78315f484553bf886217946b853bd8b2e168c10645b78b1216da900c32924014eee1b484ed27314ee63058474a76f0d242f38d709b9f1b846e753b5869e42e294dc35709f64a6a3c7c1231fde453a3adc3532132373430a405180a21b243ad878ea76300949d851b9805246e29d9c04b276307a403b51838b2a460a9d7d0891d5938867109294a67f143c99f9294a75b144429391330e094eae28c9244a753135429d53a7817208ea9d2c5e916214e8e1a886faa743048c1b68df4a73f1ca437e508b89ee129c8454d5586a6068c6aa524d8af217f4372924ca4133ac49048176a73b2c5c90484228f430a043d0539b8a1e0cfc1b48d830a4d4e6619f93978c9a360e6c187f4a72b128c2945393870a4ce43dd53058e4e4c129c8c3810e214e3e2cd83b8a71b14a49c5d14924394e2689985288bbb17bc2ee53878bea197c380538586ea49529c1c33907094e0638e8f38892f143424b8524a5b30dcc1f941af835e06c4006854b245519561ad86549af7087c6bd4dd989da376208fc02f023d111e1a192d8851f0a3c223537f865e000c2ef831d0479443e01480008e17016438543f786ea0fda1f2d10f07c904a602781289ae313b46b8537d86aa380470c82b4a6eb0b3426b5269867a4dd2801c1f103c6400a933c15b24d12cae8a78b2aa017143c93385249ebb128c24c8bc09e8f402c7a3824b1eb94dee1a486eaa6f30d1c0b253778a1e144453053759e2605929b9c50f0a2214345775371a1761fc29b7c36708454b3e28892ce90330d9c40c536da1ca149a9b5c5a90abd33f625184a119f93f267e48486899f1374267845ca6d30d5c380533fa67e20da933d2670fd14d8e0c79362a6cf1424380536586d211d26c6c3551b19033622080cc828311040a046538512194a3f2c3470fc94d8e0c982389e4708a41138f22a6c30ddc1bc8f0ea6bf0d5c96a870087e7143c1f9535d874a004c2af535b9aee24b2143c0b30041033614380cca60f152c983535989da13bc2758a2a8ca7194c7f45357894612642508cf6a6ab0c5c38b53538e721fe29a8c37117e14d3e80a9037079e3ba29a6c33f0709) (q (ReplayFast.packedGroup 6 0x1bb274bc3311d2d3c5e1148f169db33fdc0f58fce9b97372c2234eb3a6224a92757c0b502e13a7e38e832a9d2f010c11c4e9186ea402a746c35725313a0e19f8d6e9d030ce471c4e7f86ba032a73dc4ed274138ce1ac8e329cdf0e0c0c147cf8f9e1fba733c499024a37d2727ce4f1cc7128c2924e4f867e360a726c3671b0539269a987ea9c8b474c3f54e41a1aa111a71ec4a3274138ce05a90b09c5f05443b387b7070938b69b781251fdd38ae05b8d8c9c4f424c97f46efa5fe424c3774e238a0e02dc0b84e1f867237e26f2c3691bc9386e1ae81709c2f0e048614e07867e37e26f5c0b51b19379619c921b24393786140867102611dc63b881629ba30cfc71c4dcba1aa14a26e3c5b1266d36e69c5864c9b670dcc8054db183fe48aa6d6c36907e5366e08c86670919365e89985209b1f146c92c4209841206d26c3c34325053606279939c9af313ec28d871b0a7535ae28c84869acf07c40f190089ac714642444d5f86f245b22b5c56b22c1356e1138f289aaf4ce44154d478a3a139a642c51106da4db21f4d15907d120461a981a31c5a42a2302c6051d61202e9b887f8900b062c0c6873e900313d43d88eac8f8f1ddc4168d6e8f5718fc7014799818a33d2353c0fd1d611a861a58d6e8c0b42ec756457f812a383a2b8c6cb0cc9138e6c08f1e85970b2c92d43f18ba6175c13343dd8a964ca21d3c05f0f550cce02680291f8d07f61a485e709da1bb2028c4fb273d010e028804301bb0abc3c5404380a2010c2c0853d09a2137c22e40438ae2010c1f88e72808718bc021405b86961e64756404987c64762021c04900a2160426884df00860fe489e86a6808710b4885804901ba01443c5858100860cc419384df227a14f48fd91fd010a016c02f82610c0a07f47118de51b66138c74841fd87ba172a06ec3e3074d01262c08051009214f40fe862f06664f142c180dd1c8a372c2cb859d004e39343508e1683fb01246ab81fd0afd1e4e0af8182809301443c5858109a2137c02482af0d4d012637286e30b0201248be93c50b3a15c474d86231d6d15fe3178d628ae314dc2bf4049a78a16042b880490c4e358c2cb8d6a8ae318b406e80510c5e189c3e38e9f1c561e4c4088801004a15c23e3d3c50b06037402886e10b2e3a3471188110f8e46f432348019f22365a3e3c58100a214f46bc479383d238aa397c53d23f51a9e29e845c8d43092c323c1e9009648a2073d1d101cd18de37285970dc2184230dc62d1d1918163728331064e1b8430886170b4609822c4c62b1cc515fe36986a08acb1b8c37085a705a61a6a2b1c6df0dc20e3c29c87308a8318ac755453d807e49020eace9b0d4e3aea0c4c60b19e503761e180dd2215043e37286df0bf9037629e818900a200fc2ba81b3021e03741e18331063e114c0ea85411aae38f41e98e408a7b06241e180510a7a172a2a0c5411ab60f146af454187920f3472c453d831201443c583dd89a2137c32e86d508b906260c4810f01ba358c72283cd07924f441f88e5e83130374087818907860144198831f11d6442c0eac0b903a906268b78d5b079e38f2087c0eb07ba03740288581278a0c9c198805b00be098402e86e10c2e043c71e86271c99043e193833104c21b8430b83c30312043c6f086271bd5043e193833104c21b8430b810f1c36189c715410f8dc2185c0878dad0c4e36e2087c6e10c2e1364193832d09be09242718e910b320b94248810e89c7092426c84df150604943138c111cbe47d42484189878e06221f8c0510e5e23aa1eec3c307e103761e180dd0a7a0e9e02883dc81bb0374199c1fd00a24f6c47540dd87aa0f5c2a080dd03ea0e9a06ec0510d4a23ac19986a701ba39ac3978e80866713640c784d10dca138c19985810c6e01444758e830e5e39ba1d3c3a700a21b94271833309b213440c785810f164f140de8637052616842b186251cce39fc75984511d5e18cc323880b0c32472c7f08dea8ac74f5c30e8e2a8a830e9c028878b055e158a29ed3c50b4235ac1e181fd1ac6188c6ad805111d61604198831f1c0e4f2a1f8c05121d90f7603090ec83fb063c2ba920a837b1b94371936a80a307e402840cf8dc61b842d3869881171b8c37086c3019d01460458051278a06f470b85a103f906f60458051037a18bc70d41bd8116078402882051aa606f470f83cf074e4f141ee80271b8e116c71788090ffa458c2a08e330b3e038c84d43dd8116078402882051aa606f470f93c51a9638cc2cf81fd8c4a38aa0dec62f1c360fc46a3862b1c4d022e102808b00a2160402440dd8dc61b7c06e40498dca1b7c317862b1ab601246b340cf8b4a11e434c408b80a2022c3c991c50c321ff406783cf03fa1f1c8c1845f009607849d8862b07ba20246cd81bd0afd0f7602884e309b2134426f83dd0b12159473d82c10a79162635293c5074e014410386e105d2068c0de869d0d4e16ac31780070f0e39ba2b2c8050c5e15922bfc2c11d45159673182c11b0d0f7602881e1234e15943178e81037a201473541fd8dc61b7c157857f0c0a116c36383dd1d11033e04586190ffa01440f08801019e07f21eec1491bad07f60fe93c4819f10b437186df019e0f742b140cf8dc61b7c06783dd855e15fc363861a819f16241ee8e071a8e393c72083c3019d0f7664283dd0c563922642c5810662) (ReplayFast.packedGroup 6 0x397a0cdc12b0c5e162206cc04303360364704419b8452089c6c9412b82561b9436f85790bfd062612580250c8d04ae0218331063e08dc39e8e9681b308ac6bf40cf83c607bc6a9402f805e0012045cd250c16304202bc189180100be36f86e10da20e3c3964005805e07840028e9b0086384c04585c90b3a015a045c08b1caa001474d802f03c215cc8fa8ebd074e375c0218e130dca1b8c26c84df1d12121c23080cf128a157c2ce8e3703ca35cc01b91c3028a37ca067ce89005e022c72a80431c26490402bc1e31c6d00be0028e9b0116395426c84df005e015c36086d50382121c74480d9079a35cc10580372385015e01780051d36022c72a8057019e3a241e68d73023f082c2e540cf811639540028e9b019e080471b8595023d033e0028e9b01163954017857309b21b8426f91f51d7a066c6f9849108ce2d5a02bc0051d36022c72a84d909be015c2cc85651cfa033c71b82d50b2a122408f85c880af00bc0028e9b0116395426c84df1d7a164402b812b090e124471b811f033747f46b983c9242639ca08fc08b1caa016401780051d36010c70986e1041635cc01483c90ae6114c73981dd1bae3684113811f0f0618640df91910486185c75b411f8086384c37186df023e066c75d82930ae103666f98ebd064e0cb41e692411ae638dc172820b05722c9202bc057005e001474d85cb000a3a6c0458e550086384c198831f065a082c6b983cd079215cc7448e7308a2114c0ee8ebb1bae0ad46d08237052e089c5bc4057800a3a6c0458e550086384c22f80571c6e033c75e84610cf23a2435f878d221211442298ebb023e375a067c6e30dc2166434c405788be3dcc06791bc805f001474d808b1caa1b84017845f0382015c71b8201019e2d049ec8b3c80af022c72a80051d3600bc0e086e50dc61b8402b8eb70b2e15cc2af80d9129d070636086d51d7a118474440d988be1b8c370869927b2252202bc08b1f223952017c0051d36022c72a80d9005e3adc2c680570f921e5409591f31c6d04ae26c84df1ee6124424486c30ac9015e8c183ad1c6e015c7b98df2805f001474d808b1caa1b943718597005e22cc886402f808600bc70940d9800a3a6c0458e550086384c59d802f8402082c71b8d73230600a43aa4005a78e022c72a802f1d120f2c2c380431c261b8c26c86e109be036471b85a30256209c16992650d721a8c6b98ebb08be07cc8978005101104ae372808b1caa00bc74480d91c6e168c0c883cb0b5a136426f8ebd090e11843558cf70c961b5a06cc3cb0086384c2b381e700b2036475e932b000a479a06cc0590086384c0f383cb0b0e159c2cf91510d4a16dc0e087fd056e458c403402f811639540958d7303b600bc36185651c6e03640458e5522a2167c9e3412b805e1b0c2b28e3701b2022c72a85870086384c01483cf22a2152c2cf8eb70c4639cc095916b225d04ae0218e130dca1b7c3e191090fe6088430e85ff1d5500be0458e55005e35cc1e780431c263af406c85670b5a04ac8d3845103a904ae1e780431c260134014919a805f3af406c8241005e07fc16891b5238500be0458e551c6e036420f805d0086384c2b385ad08a23aec0ea812b0e161ffc0799109005e375a20fc08b1caa076e1e38e7303b61502120cebd011639540218e1306620c7c26c8327065a137c6f9849108ce203471b82e50ff60ae41e38e7303b608e47558229171106f602f923481b3010c0f88e128117010c709808b01b23a6c0f3926281b3022c1d381e10b36470426884df0b921172045c08b1d12036474d859b236e114c2e48df31bae082c0a18d7281b303640738eb7037a1b9436f861d0ec23aaa0dec41f230d00be0218e13005e1b8c36f819f023e0a4c75d86cd234103663178e72811706f42cd8e9b01160f5c1e893c91ae5022e04581bd0b52166c401806b0086384c74d85671c6e3af499582410ffe1ff46b991090c320362401cebd1d361aac71b849309b20c9c19684df1be6122c1728465057232940a2925b0dad06f6249808b1d7a010c70984d909be3e4c74d856725064cac3fe8619037a37cc24591cb106238da0dec08b1d7a3e4c74d80431c26159c941932b0ffa18643ff910900d603646b980290fe6090471b8191037a15e47e342418086384c75e8e9b0ace4cac3fe86190b0a012c0a488171006375a06cc0431c26090471b89b31b76370406c8da0a5073e4c74d83d707a235cc73980610716076c75b91878c3a3aaa7c9c6e50dc615cc8c383bc8117169404591351ae5022e7c98df30116051c7445263a3a238da92dc45b1bad39f637186e11cf949060c886e50dc60f2c74d859d221b15cc2af48078b3e1b8c37088070d46117c1d683cb0d823a6a1d3c1e10086384c0f781e31ae60e9c71b428786f64432057c0a9050d029605780a4a45315ec99751b3802246ca910c3392719486e19e8e38a4171ecc97f51ed8e661f9a8f4c4ef0c9a45268a4916c9b374214417852b1b364a528e9c4ed238b0cfc6c1cd830a4946f66f984671d7945f61b4934ca2df146c387516d867a48728b0c37508461264965515989de42ea899c50f1a9143b62518dcaa1770dcc9dc509b86f2430a849c0b5046d412e0918c849b2f365c86b500981fa058a7fcc71d1fc51c461bd87109fcf13b491081fc9fc3412c31290429f8f08a47554f298e8a)))) (q (q (ReplayFast.packedGroup 6 0x3bc48b81a11301216610992c71bf24bfc3d987b50f6e421439c8767108221644288917118f3ac4431c0fd21152166091914f0a16259c0c8818f2116129c07e9245029a3ac497784a510b1210648d886d12fa453c84584b920111bde24e8e2c862b084c460801f0026045c0178183004e422c25e831510c512f66ce86f71c5a235218ad08b06ce12f40838315093a21041cb87e512a912f66fc8900862b06440c78e2d062a0544038820d097a1ce473544bda116155c2a887f912aa0e5c2e143158ece1edc97f4213805e24a2080c195031e045415a4027805e0bdc17887ab118e232c47a888312220a044988019003e0db42888123026e453c3bd877d0efe1d9c3d387d91c8e0aec333851102ae0d040f0818511a624b47338499097a12ec0a7814d062a4bdc23580270202084c79a48d38aae064400c818f09564bc424648c785ee230417887ab12d6007c00c81370aae06440c788c5110237e428892ff122e1ecc2558dc1123e4bc46cd48c585ee23043d5896b1c721ecc84285431121230619c833b118922ee2778df69173143c38348b181be0832456c447109121064bc84a512891bde46c849d11a905ae0b583348db3142470d45719ec245b21c6c511064f0d249df42d585aa230413d88e685ab09bc13a88ca84473e640f18f9c83ab00640ea402f870e00ba0a9c24d04963d22077c327064a10f428c825481b3112421340cf9136191443e402f81de05ec017838f0026063c00e8e13044e08a46d08d9f1d5500be01785510aba03bc36f80cf0cca156c46d8ebb01b217fc751862d05a9036601785510aba03bc36f80cf0cca236c370872b1d75033e07782f9071e033c06c88a6819f03bc1c7802f0f560be417780cf01b306440c78e3703c6384a067c6d90dbe1b840c788ad117a22fc45c88b1068a13b4140836f1a8a384c111822905be3ef2017c2f505e600bc2ab85510b8900be07786df0ab615442ff82f305ce0bd40c0817b005e0364422887511ae43ec46c8e3d118d00be04a86df0322063c0c0817b01ca054c01780cf1c0903be0c9819501de0d4419a80030bbe3694009801d00320024061838f0dfd03be46980ef071a064c00c819507da0cd21c6c38d01de2614072818f04563c5a108c22b04523c52077c389071e26142a881910026064c00c855d032a063c19a815900124be46a98181012a03bc0a9820d05e615c40c78e111d7208a446d415390e6210445e88bb117213d41d484a3259d03be0a981590026006417c82ef05ea21cc42088bd114e03bc45888ad068e1b6c1d4821106e21bda4c2c003071242ca4aecfcb03d63faa4a5c4f5121345cc75648f3930a241c322898690df17ec1ad9362909b0d9c1b488a28f571eac0be818110de213408388f510fa12cc739833d12024dbc84287b31cbe23d42b28e3911e521364268855107a12cc739833910c521be3d5818102fa2424426885510de20f2484c10711f51eae0be81810f56213442a883d09660ce44378e7310c737e4431486f867212cc38f853125fe37e443787b32626218a3d5c17d0302007c00981171c121eac4848939110613d475884f70ede42144a5871f1c0624f431f83751e864e74496494b896639cc72a892d0aca108c1ba893c92130d0c484889f0ff63ac445187390e3e15943da8e39110124261a1836712121c7c298853725fe37dc6fc87b309ea2624989897c92130d9c00c801f121212cc739897d027204949ce8f6b09e6126c4ae8397129539ce27b855b0aae15442ae85190a7610dc21c935c92130d9c3f947ab9c1223d443e890909ee3ac43b7908526de24043d58f429cd71ed497f4e5fa2da2432704c4b31c1139569ad89109c131c9427d8013003e382429d84d50cae4b148c64e098cae1c9427d855b0aa21be493f84370c0137fe32b8f429bef0d0c921498989de13d44c487251325375e416874d2705370628e92309b4b056436f835d2165236e46c88c50c8a236a6cec8c5020e21126ccc5110a2e34aa6c9c691224d361634987fc9aff1a5c28e8fe91b1644b26a9c15b02ba00843c892da99ef14449df4ca584ce4cbc1304b3d9b3205da4d9c5a108720ef22eec21f0bb9253e341860f2721252624c85249167162438948318d261a3c2af453f893214fa413c095215120361b48809a4aa41fc8b640bd86ba142408980bc900f085c8708261216248a411b48038bbe45123b8c33d0ee245b23ffc7392112425a3e7c7cf08211ff628e870e8ff70da43f9c33909ea490a3e4c3671fde05da3e0c73921123ac485086ea8f2b0d5c37e47618a3613ec38985890e291d5619c92fe8e170b446d24545805207940258545102d1b0e118823306691aae27b853b09aa191e6ce845c8c37166436085c28c0f146c30b45c983d246422dbc6631fea45122c6c35b25ca195486c85f10abd16262cf90d90ba644fa2b2c6870d9d158e03383ba8a83174c2d0855e8a4714646ff44d18a224394291408d8baa0234205441f877a154c20543a7a20a00348d2420980c21f0201ac03504110cb6276850f1e510b5629c8e6a84830cfc6c28e2883e720ac3a5844683cf20e40eec74d1c71076e0ed85e70bca2dd20edcc550bd22dfa0eac01f026d07060f780291a9506fe02591b8805f010c0f881eb1bed001601785630009066e87382e90c0d04ae0ff920c805f00bc095819b0c36) (q (ReplayFast.packedGroup 6 0x122c08c813705d20b342e2814b06ce09f4439414b85d21b8419e81910326063c1c287b50f6e1ce43b382c901fa0a8c758814b1aca22f2164c2e9067a064400981930032063c845863f0556214479888bd0e76221a09ec85f019e0cf442683850f6a1ce409e8993055321441678eb0827b217c067833d070a1ecc28c843d103e0b5444f401d803a033c09e81d58f560bac3d58519003213dc21e865d1e86439c245413d819e1544009801f0aba061442f80cf027a07541b2836706c2004c00c884d0dc20b248598d5310f1075619e838510a21ed431f8739118d04f600e80cf10be1544009801f0aba0aa40ea813d030907561b3889e827b146419e83850f6a1ce421e848b02320754174889f167a12e409e8163059f18fc43141d58a3210f40ea848a8553217c19e87ab05d6246c1b183850f56033c22f885f067a1ecc3da90850e721974420889e803b033c42f801d0f560bdc34286b912e60aa413e88be855319cc154908a803b25cc067885f0aa2004c00f855d030a0cf40ca818f003a1a5c1648859070a21443da863f0e721a9c15a401d8706155c2ae872d0d360b3c174801d05ab19cc164c2a904470aac845401d8aae15442e280130326006400e898f117e22342d888df1d363a641a98dd2830b199408b908a827b0cf41c288510f6e262c45e87470b621aba067c85f044604f40c284f5067a0b2441686eb019e0d9c6fc924312010b2619e874d0eee4bfc758810710f906160c9818f05920ea404a90a703090b263bb882d1d5a177c0c9818f210206160c283670591061619e83850f6a42240c28df9059104f609e851b0e3e12cc16a87150ab6155c0c8819309ee4bd429d42d587020c5c1c184b30e3e146c0c9818f24b203a411b82d4847f1c7c6c7422390be25f419e8df9113d06163f188d4827b06143d585570aba04f417586a2827b06143d582f7003e0064175813d10be06440c7823f06a619dc48d897d132622f433c8127044519de33b87aa8ce70da43394677832a063c42686731302247c45181270a2a482407e865d056908fe0c287ab05ee0bac42f833d047e213433b88df04ee22fa33bc3850f6620bc3ac8df9110119ce19e8195031e13d44288dc50ee108fe0c287ab05d6217c19e89171302421c44a418590be0cf40c2883d047e0da434c883b131625e428987fb22da016c42887b30ad220bc38392950ba219dc339880e8d3308fc1b48699101225f234cc23f06d215742ab8699067a06440ca818f09ea203442887710c7e191407e8901056a0c5c984423f9326263c27a8193031e223446f88450e7242241d48ead0f7e02542ef823f1219211619e8844911b0cf489488458f6a4bfc451483d90be20f44c0891f24361ecc8428d77114520f61b4916d0f6620bc41e925512cd20f64bc875912311bbe3d99085105e1bca24bc33f25fd08fe1a9823e84db434c24b42118e72111a013c191031e009c31f821102fa09b417b82f10d961b34106808301ca195c4b586ef10b223041c287b521122114462891a8ddf007c00c8137005e063c46589111106248c09184a11e0e089c7ca426d842205f44b586ef005e084401385510aba19941ae82fd1b4a0d841bf8929118218fc1c287bb0fa209b444d88a311ae143c07e883d1c462232136c02f04221bbc01385510aba199417e8da506fa24a444b826d11b1225e01782110dde009c2a8855d0cca0d7417e8da506c20dfc1be892911820e143d985110f761f44417863f107a225c71180fd11af0e143db87470322063c2518e2f251a1ad244bc9611a9223a241ec4eb1cc51bbe0178929004e0aac10882b11c460ba40be863f0026006400f801d107a4d14473889711ae261c3778fcc91cf21641c287b30f6a42148448845113e246c436c511229d21162768e28907b198c0134211805e084441e884511b121a698987b2908b09ec49a483d907a195c013483d804e20f42a8855d05d20bc4332483d805e009c31f8211107a4b1c42282f710d2262c473891890a33d041c24845805e009c2a8855d0cca1eac0c1483d926a232c42a893905ee0bc41a384f511ea244458b8107050245e2108c0270c7e00bc2a8855d0d4a084433282e9107a24a431f92c706ce0e143d987b5210a4224479884510a221b48a784b926f523ce31f8fd112e5239e7a08e38907b20f4441487589464b4a41ec89f107a22047a08dd0897b128c8f44213893a19c4358421184260844164c27b10e9084610982c905d20844352827b09790b2601386a5005e239a108c02f03060844013866305911bce878912125490b26109802f004e1a940c1871b109a14dc379851909f61b7c31f8191032600640c788c105fa0e1421e87b70e8e23cc10680e5001242cc16484e691e71a942d686750d5e199c29148ef9dea3ed40a18f8291cf198c17e426d84da23ba42cc36706c62202013c027112103be28c84a70a75009e01380ef12dd08462538e728203179c6a640ef804e00bc077810105fa05f442c82131182009c97f87b50f7642243e88973031e236c48388d711e645743f88211016e256246dc5110946234e276852485930b249ba4859919a36941bf8732820303bc1aa8100862b128c73d40ef842600bc2ad85510026064c00c801f032a063c00e8183062a0ba409b84f710b21b7c1ab93690fce0ad42ef871b01fa000c30086f71ba6) (ReplayFast.packedGroup 6 0x218428b86dd02ae0e541c984f30f5e1ecc8b6892a88d311a428b86dd02ae0e541c9892f02fa21948b684f3256911a628b83750dba11a4092893102fa13cc4354471887225d439184b108e213dc29d851b123213c44834919927211c439184b112ea13dc29d851b1306049428586db12620d9c48c4471927211c4092896888e3145c1ba89750db624c427a88610a2e457c3be87d9127225d436d8375126213c44a284710efe20dc92a817f072e24d44934945872e255a238c395072219e423849359c3e256c49a88f692731c8c077493182ae0e541c984c90f0205da3ebc51526de12743be87d912191c8e4ba87231236060449844698722127423487d692631c8c498893902fa21c419f84b10a6237e4432843d103e24f63d98496927324c40be8856926b0bac1cb891292631b6c0ab8395072613d41a587af0f361dbc3d988230ef63ac437580fd0c7e0e3c498812525fe422c4974931a2be05dc1b3893e8e471b6c0ab8395072624c427a834b0e46247c1b38515069621441c2805b0c7e1ed439c83971d6203f484585e512ad1f5e0ab83950726145424e879b0fae2432391c723125524c60be8860925b1a5c8e7492590e213d449249298bbe433a492c33f0db6248e0ab83950726247e3d7920a9237145c4bb4919830224fa48bc4f509e22172488c5e510011f6e28d871f0a7511a623487db270924361ca8391024a11aa483c39712c50d361a691809203169410445458572151247dcd6712b923d62518cd091e745143318dc88aa34214417855091e32c5c732909091db0e4c1ca879a88d312ec25c866d08d123a619c81071e260582473c34b1ae1237e2f7855e91b313ec38048d78a021a8a3c3c4fb1af2235c7b8800f11b21bf41ad87871fc9236628d86e12586115a46bc4fb0a361b8486c86f9062e3f9432f864f08ae427c2cf85d926b906561bd83510a0a065246ac21d0125232e3908710918f1c7c8b7464b8b321aec2e140138026192a439c01310e5201e009880690ab004c42a4195802606520eac01303a91a8e00986a28d4f004c35348c5802635fa460c0131b25150600985409063004c4184589802616222c6c0130b1900be009802e814b004c05240af802602ba45fc01320bd22f6009937c916b004c9af48b380264c9a456c0131c01034600980d0914f004c6c5465b8026196a348c0130d21228e009913e8587004c161489f8026354244dc01325a9225e00990e2912b004c9454891802649ba446c0132399163e009914c8abf004c2af4021802600820d9c6c3036506262c78188910f07bc76f402783d23b6a009c02704f2004a013c8b5004e08840094883864a136c38a43e9810e0fa2440c5e500b50b261c082c890fb10f4253848a90f3069c6a7464b8c9621ce28190e31e8520d691e8fc88e1f49e4957870e85bb19b492a849d106906a60d48e1885af0b7416b833490df013c04391be90c70a2c955485f8a960e9242cc64520ea1d2a397c35d26cd0b1616882c501f5081689e82050e5d21560ad928b26fd21362879112803b007422348498bca383a403c37d042e09840e886df06b6201c945815b23fd201e1ad86df06fa085c9bf9125100d211628e86850e320e043894841867a1ecc3da90850e7214ac0a28162907b0df4194828d19491b0e02186c28b6f14042db483b86424802407c04322a903be27b80ee8b93012c2e448098a0237fa291c4a70a45043e2b7810e8ddf14149c3456586461bba20ec71f0ac9023620e808c806b15d401a47fb863e3a5a3e3c5f31b111eae0218e128ec30df489d474b86824bca39dc36d26010a8602182a0854f010c153470786da391a377c3311bbd1abe2198b388d4f147441887128d4714740eac35106f6065638e88b31ff1064e38c80ca831f0dec39092b882cf1cd479c415389da2d3a017c71b0ec1007e1ad85fb243d004e0178193032a004c1a793630bbe000c00f8387032104f60a98f630492404a00fc34f02cd004e017801326c60d6c1ac801f1251004e09e802f0326063c2ef892903aa0c5c1b08237012a004c437867704ea23a4339884883ab177c0018193032a004c0c8c6df25c5004e0b3835311f609d40c781930cee004c42f88f111da3ab4415874b115904f609e802f0322064c0c781d5069e1a646af41d5831e064c33b885503aa24e435186a70eee249441680b9253e3ab20eac8830326065436f835b26c6177c001833506fa0e04488893d030606840ea89348d4f0d2c3e386a389ea064c0c783a9162e025485388f4827b00bc0c9818f0cee217c0c781930cee064419e889106ce156c97f87b30f6a1eec842873911521f44351813d09de1444295907b028a1492351c193032a063c36f835b10de4d8c11b85df012a000c33983350702258234dc38106691a6606d82368cef0d64849402f805e232c013827d114d156e37792fe8aa343c412692a482cf156c2a88193031e08dc0b3936287d300b41f4467389e649a2332c1e303e2403a2aec2812605155e3f5881285ab0ac417e42c98a361c52151c37d05c9075694d87aa830b0cf427981628297182c70e413d8026261a067c4ed1ccd007e0098e6e803b1ce43f5853e8027033c2538012803313e421b853a8027004c00e866703aa033a009c0cf0aa2004c00f855d030a04f442f80cf003a199c28c85570aa2006400f843d0a46))) (q (ReplayFast.packedGroup 6 0x64c9038317066e058c07e845d0af2135438987150ba60b0a188c30b0f6213bc1888e6712d10e6e42587b10a22070c18584ef0a4a1fac39c850110d2111c1cd486986161ec4277879b0622399a425c1c306161ec4277815f0552219c3cd83111bea060c42581251305219e25187b09097140438e884f08a23a1a0e1c30b0f6213bc0aa839507261b7428781c310ce128442548678f62143c185839507264b5c2ab486586a222ca430c5010b1e1be2146c28d23c5216e344867f0abd07de1858155072a0e4c0fb4857851a229a429c5010dfa1be418c85f50bde1a444608fe9114d213e1a8871d0df90276279809d06ce49a23ecc6e10e2a220c18b88a309ce175486c47cf8a26444a185c30b0f611ebe1ac8eae8edb086c10c904c8723375c262430b86162182187c7090b110c2e1c887af06161db44ba430b8f5e0e44185830f12e91ee61c984eb08621f3c409430f893212843dc930512d23e5c187839711110c3e442850f0dba23f418789528f730d748a393050fb21cf44b48f97072e1ee23eccd8d0fb10c3e275830f10251f663ec87b986ea055c28786dd072a0e4c49588fd12a64e0c27592b48f5f25c4251830a8e4712644bd45b782324912187c39507260c3a1c8c39111250c3e3f487f50f5e1d34187938288d71914120439189da1b6c1ca839302ae14443d787b3092e1c8a185c86106161ec41c8817b0dba13b43cd93bb11090e461c8896910c205ec4ba830b0f622184495846b0b6e1034219884a8b6f105c29487f50e9a477447e446b92a613ac235430b86161ec220bc1150b6e1b62185c85309d6254c427843d10c2214c27487b90616215c0bd835d0dbe12e40ac86ef10b6147427384051062224c495840706ba388c44b80fd016e10f43e481190916124422a806100ce1cbc20b80ec90bb17ec858485b914a21843dc830b109e214c42b817b127e0d7425c8367016e388c6c680fd121e0ce49c18e2f0f661eec03890850fa205e429480c5085a03b242bc4eb097226544af817b12760aa442b81671239215e1b1885727060e14485833b1aea237242bc7b3210a453c450485390c205ec49583090a22224a427c39112d1212e4a987d9872e250a3dcc8610eda1ee23ebc97f031e24ea3dcc97506170c2c3d8c2a912d90c2e18588928f370e541c981570a22070a3b6ce7f0e3225da394c7270e3224fa235c50f06110c2e288815707260e5436d84ed0f361fac4694309872a0e4c292846b0fd20c2c18487ae84db13b413687be87230e4409288928da7116c6fe446b872a0e4c6c1830f0622070a1c8c6d307220e54286846b0fb21fb429284ed09d6218439487dd0eda22840a680fd111e0d7471141d58a020752394c7b110c21c8e0bd892a8da70aa443382a911320aa43d887228d9b1b3436986fc8e4705ec49942a98552060449545c3880a157a0fbceb109ea07da234c1451d610f6674785c285531c8c1ec846905522504394817d086e222442d83670fae0cf41c289470f661ed428c843d059e207c3dc894c859f422439c8eb1059e3f423dccd7912a11ca639182a908d2129c4a387d711110aa644987b906ce1c8c352817d086e218419e84a50f6225a428c84a70e520e144bb87b51af21ce41548974908f146443e47b98f72124c1ec84a7108d1c8e39189708f0f198c6fe472387b205f439184b30f0e13dc3ed884b12c51e1e21b8786909710dc27c817d0e4611a44a888a51096126c4c180ef0e4a265448d8924909722941b38871067a1ec44c180ef0e4a26543ff9270908f1ec44ab480d8e4a03ba391c8931096211c0be84b3109e146421e80ef0e4a207c3d9827b12ea203413e8dd104ea1c8a427c7b112d1212e27b889302fa212c40688609097211c249884b0a3214ec3928974909711a44258942901b145c27a880c9097126c4b4484787b210dc4a9478787b21e1c447484387720eec2a5800d074920fe2798df6901b0cfc1c983950dba055c48f47d38b4a46ba3dcc17d0f0d104e31f872e87b305f41ec439b9306240c1cd897a87b30f6420687870826218424987b10a6e13cc1b38df7094e1f9c48147b18a2a24348a0936e882711a41ec886108260cf42068787094e37e44bf4413881a179440643d987b205f441f43d988d21ec420984f308d20e443dc88a1114a22241b48df710fe4a6c44e85af094a0f648b64413882611a43d8c42f1111104e209838104ea21ea209c7b909e60e4c450802f0f620d6c42187d30826027443b4843867a1d343bb87f91c7223223dcc39312211ec6448827b10ed1e1e3d8895310c211a419e89750f0e211c39287b910861b744a88991085e16bc29c83911c7619d472e47b98e4a0d9c23483910a2e25444c8842f0b5e0e1425283d98f721f2c1ec484786ce13cc3f388471236210a423c6dd1bee243a3c3c8470e3611a43c34847864a0c74017484389e60cf449147b1922e0cfc23483931086216c42e8d6f0bca10bc3d8484388d220342f28952901b250c4a98393085e2002234c469112511c6183906888d311c42588469087235e2234c46912ed1ca64b88861101a45b443489688e47211c425884324f6214a234c469072e254a234c4b108e21c8c21c84fb0a7614640c0817d08d23a34394886510ae387c42747298a2e0dd436e8157072a0e4c27987af12621dbc0928b1712051c8e238872902fa) (q (ReplayFast.packedGroup 6 0x25de5238bcf1016346a4bacb9d143a202c66549739eb209248034971867625aa4b7cbb91a5a202c519496d867e25ae251939292d30cec90e49678a1e4524293496384ea301a400c33b1c7113061a585e5277e130440049618a520d2c97387ea92bf42ec66a4803900618c24aec4a312b7143c6cb49598bca2f424abcbf30c1633520dbc1b7007e00ec36c44df89be24c24aac4a9239d254e2cd848692a340340f18ff0929b0d2c9df4947828607d47dd47bda0060002309c60b1b6517362e686128b27442c3de82388a8b164c2a2494583ea07a4807494383ea07bc7fb4919842e074c48c82ca928318ac827493f8942128c601493b8aee0ad21d7c595075d1fee3fd8d9484d3185c370837b04d20bfc10d8ea692730dec35345cd843637a2134c617023a09a205fc217017e085c2e681c7114e499c05644918a3a1c2424849378946346218acd2f1a620c546504555802206942aa46f58dea17c4826493580c643a2499c2a7046d24c63708d46925f29344368b149247248c60a492b8ade47ba34dd2170d35249e28e8702924b2b749d08c96924730649698be49237246c4f249218432024a34dc69b0c29247e02e8061248924765458a79255a2a2248dc9e70f7e27620efc1df0911218e11e88fd0bf904ce09988629037147440d8f0f2659246637185f30ff5245e91d84869227085c1a79253219d24462a58f0489c3138426f43f186f2085c1a790cf11fa0fc42fe490f9fc22436310862b2089242e0ad90d0920f40bc11d49039efe3ba40a18fa891fb08f42bd823691ef401c0f48eec8c771f642f944df89be18ec19a48ed89da13ac60748e1868a0d0c50d429d8502041c14e48dd8ece3cea464c4a319c922b628e85f10bee373c418912c8b4b16942cc8400914b10f4243806b239d228e1b483631565228628e87191f55227601b8f708c3b412430e904e90b7056c7f940ad90b602b4010469b843608f22a7c6e1042e1a6a148c54b0a9e153414891569133144499e48939b9e0f92447c5d9258122265488ac10f7e2afa344c1350266008233fc5090d1219fc2c645558522155491545f9850a0b922f9c5f90be6157a42dc88f00410ac615886d6854b010c15244d78126135c204885a8d6f311467292ad19cd19fe33f86b71111224620f84e68f8f4b7c3e3488fa316471a444c6390e5d18f6221863c888b006c222904c910f4e0c639488585160642441c733119906ee0dd82ba90ff221c7e7487d82b222b46f3821903210b0695e82c10e5d0a8e0e982a290f7182497440cb86b6032a43bc2e90d3921c60e890b48cab1954161486f85864e42435c1c5041921a614580208d071c6432a858d25ca229c34193908cfb19f4453486789de13ac51246398bee17c42af42d985b218e488b484b868605923fec54f21b51d062888ade8a931d042a447f78bca179c5d547e19712421c53747df86d20d8c65447d98dc644923ebc36906ce2bba33dc6330cf61f843d846f986ce1be204ec09d10dd1cde04e87368a9302742a447b9813a1fda3d8c09d0fbd1d0604e87408f5b0d9c1b28a848f37453c502478186ca37da3bac4a31a411d1686993948e7f0e5c25b84ce8e530d149df472389de28f237cc363155516262a18ca68993281458b8c30893f0b9c5ed439b89da391446d4395818a357a122c77b0efa1cfc3d38244805f0d6c0174393a5fa453a188c32b0eea37f2185c7450f7d0c2631093648553013c06381f78e72422404e834b09ea3ac40b28d6f01e200ac8e441c39c92204a04ec89306161ec42778511013a070c3cd85250db61fa43f590850e721c8c49d8b170621070e0e186db0611070e04e830b02aa0e4c1ca87b109de14443d6882b03860aa431f8fd112e9070e18581550f62144427788ed0fd60e4c1ca84c90eee070c04e80fd03ee41ec29f84a30fae2632154c30b0f6213bc2888393072a05542648781013a0aa419e8343069624ec188c90b05ce453c48e42a985520c2c0aa8393072a1ec427785110f5a20ac2ef8ead061302744ba42a986161ec4277851107260e540aa84c90eee059404a8493099e23b43f58527085a1eb4415809d22460aa4756897485530c2c3d884ef0a220e4c1ca815509921ddc0b288ed0fd6149c20782a9124e0c241b6891305ce111c47b430986161ec4277851107260e540aa84c90eee058c0a2893085530c2c0aa8393072a1ec42778511123d070e04e87b10a22070c18584ef02aa0e541c989950db60d2c0fb84c90f5a23b43cd80fd0eee20ac3f5849302ca3f443768527012a38fc31f85df085a38d44b1409d8f6214440e1830b09de027429287e90fd6421439c82a9162e453c487892106120b9c49f42a986220c2c28086a305510276188843d0a02124c1cd809d0a3a127c2bc86f90dfa193c2c487fd1b0a1f622c4c5890a82121a37cc51d062e0c7438a92df0d4d127e28e843d0a021b7c37c90d90cbe0c5c18e86a725ba1c5204ec39b0a021ec428881c306161ca44c8849f12a20e5c4b187b92552436449f835b013a23823dcc7b10bbe1ee2394c1c3260a032c49f835b04f623821cdc39b0e470e0c18582a982be0aa40c1439b83861ca443389370e3a2642188c39b10961ec4391839b09261ec428881c3061613bc0aa839507264c1418884c90f021ddc434893f26de260a434c6570a020c2c3d884ef0e32) (ReplayFast.packedGroup 6 0x147c491824d0b9a0c54249893f167a23cc0eb843d0a3a3f8c08c847909110c5618a810b06f6248c28e87130cce3f8c304824d0b9a1c3c29487eb2112147c47084eb02f619a42278b8d087625cc06f88f6889f147c1b88899018a113a334c5290fda1d1c3f78749125e2d8c35986310bca309a18ac5290fd2173408588e102f6256c18a85290fd6422439c87e9105e4214275895b13124e848788705254a457c5f588e517da276c027858b0cd2046c38145cd821613ac4918f39167a14a43f5908911c20b9c0bd891b0b6f13ac85d898a849b147c085892309d60934249893f167a10f428e837b1fc63ce440d88f30b6e11e6837844f887625ca126c10b049a14744918fe306f605ec38985290fd6422400288e105e6246c5d290411ce211cc23c826f203e17344b9888f089e139a2e6c1e103f208040ff800120923bb42b383cf066509364918bb10a521fac844810b11c213ac0bd895b05e60e2448d8371113203145d28973049a07e482885cd13290c562a8831492b714a43f5908909d6256c5dec9b10d422bea5d8c2ed021523ce25184a1159a3214644424b91e609341258f44925f1fa4842892e974b147c21d4b8d94be1a844cb4b6d81da01bc44a4b638b6616c4601413386e24e840998a03185e465464f49cb868a26724cac4eb06e24b2429487ef0e924e841378b63139626545c64b67953e372c4d749cb974a2dcc87689ca96cb17942f48a7496c717942f48b8e923713ac48d8dcb0d422f7a5b0c99b1b9629e259ec93f19fa2ce61b9847515fb128402b490d89d624320d6c8950c7208f411d821b231606b42af4a899362372c5504a1d941a1fe45c849a19b9630e24cac5af049a18c20efc1df090d264e53b87f91361256e85d890d9512266c4ad90ed14f60b9c53c48e18862042c98288e1121a042a4c5cae7146e4e846e58ca105ce3182486c98b094613ac0bd890d05ce264c85d8bd91b96277a4c9cc611b9628da4c8c9df0ff22d9a4c7c26f1779262e275898a931b199c6e3498b982a42ec6974923871e042a486c923217624324c4cbef27422a32486cae727423282479d00504923d5a470c8d70215210638e86391bf64e8a32acd1d1a362b7428889708af70cec19f8bb08aab00342aa435786ae23ca0d9c57b03650b062778840856718b4486429d86860a72152c2b3054900ee01d82c086ef1c6432a434d86ee0d32451c33911c11a061b388a2851b1a041464987842e0faa385c1ff0e151ffe1a587fe90a30cf4428498586ce2cf24c1c50f1b350c961928d5292ff02d436c44bd95b2269425e8adc92fb0d941b38a8892f30d941b48367151925c62768e4e92db128c1b391d292c70d9c2888d8292bf125c51a48ed867617aa471c33f067a28aa2f5c4a31b05042e08589630bd5226e19e911290fb13bc19e8d82821710c40854803820e48223adc7f9172d19ee251900a8cc30d5c44d86fc8bd7042c268c431198104ce26881231939042e22f810b026619843ad88ed100621f428883670a4e1fa43f587f5210a42243a6914f2706257c9b2933f0b1625b43528f9717be238c5eb84c51c52178e2f185eb0cf525b608581330cc21d6c476880310fa257c1b385110a4e1fd43a6938312da45f45ef496d8a22149c3fa874d06ce37ac8be8c2712e22db24b3c5e50989257e47685110a4e1fd43a68497185121f64768a8d27362a2a401c8ed100623b454689671335200e28885270fea1d3440c849713cd1d6e33081330eb6454c40184eb180d200e20b83670a22149c3fa874d27062f623adc6610266042c5408a8d09d60da428785270fea1d349c18a790eb6105c4cd475ba2da2a32381c3a91d5a026c04b85e30bd61522330cbf3026709d4099433795f225b457d4133826613ac66041338216257a088c1330149042e08888030a220d9c085866111da149c3f487f5210a1d342a19383066e125c5f682eb17bd0cde24b851f02ce2fb209ac4ed1a0d042e09a866102161c0c606410b826a1984088880306ce128c4b58529066e0cec19c833d0fd22d945eb89dd210a02d42a186d902162f8a09ac11110060d9c28884eb0a4e1fa484281770232370433088030a2213ac29387e9210a04442a187f50e9a04d43ad8367270609ec5b0827d05d22bf23adc27b16c504d6330811110060d9c28884eb0a4e1fd43a693830fd242142a187ed0e8e04d41b3851109d6149c3fa874d27062f64174827d163104d628e86e117d62f4c251896b04fa0cf458a89db0346056405a81350cee1b6419483230e2e21f43ad8079277922a6078809c9007198454147038e324ae418b81928cc309d4088448d8432086c2054111822225ec2468f391982334c28f87350e520bac61e448d82224d0c4bd897c882725e4454411182222fca0a8c7090cc220c209ac6670d261a3c358863908250446088826f172d0446660851d0a3e25fc38188a106b625ec27585270fd21fb484287671006142405a817101fa2ae41b8817702f223d408c815100e203141ad80b50d2e1474381869b01da1684246843a821705641bf86970a3a1c0c37082851e620444085875b2316168c09a85f8900725ec293880319a2284c8768c3c9303268458b8a9090071fbc3a4860905d2334440185b1165d25fe660897b09d625f629387e9210a31e48a78ab8891b12a4246497b8a222ae24bcc1a30601)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21540c8827f0516225411b8197103a1f1454b481d857e2a72334ca9f0f8a2bda0a8c1f309d60544432881d124626844ee84a311ae19a2491c98b1245207628884eb013e26544d089dd094619a4292881d0aad27762758a09139710c482549a1941638f45224995946a262e9c08a3690cb054428881f3013e0de44c5898d042e1fa4842914f132a280c41790850de6074c10f838f10c92656505892393ae0bb413c89c082a314440f9809f06f213ac4d081511396265449184a30f8a4e8429287eb0fda1ce43a387f9143a2dbc28e871d05e61c4c580866724f9248e28888d71245265628884eb132a128c9d089d983862e3a4e5c51109d6272c9c089d9094614943f5873912c30b9c4b049d983862f3a4e5c51109d627644ca84a30a4a1fac39c87f905ce2dfa4cac1c317990546288809f06f213ac1a782171396265436f8151094614943f687470aae0d34420ce0b1d3a177c2fb80031b4636ac44a80d51949155e1bc851d0e3a3fe4389860f0cce1a3c420415189d6155c58b8151024641e46424151996630d438e81508aaf14442ab4995813e272c27589dd094626524eed079209632c24ecc51113b1155e39c85569397085c1a7837909d60b9c4e59381100e035442a819104fe0a2c44a8237032e0afc63049cb8a22272c2518c7113b3390440949cb8a2213ac29287eb0e722c5c62f49a18a220de4275898d0fd21fac84292610e72453c10b8b170ff22ddc1738b86931b14444094479894628ca193cb170ff22992125ca8f21ae2a720f9c24b013e063c0f983271362143c9df82f508f10c9e288898d12de42148a782ef064e27224c6c511031e0de410b82f513161ca44fd498b8a2249844b7c7e9102507ce4bb818f0dce0bd44a6850f11e607cc5504961962e1fe45c0438d82460db4401434d8fd21fac8428739229e2c5c61c424b813e25bc1a684a3071a25844ec89990862092a4b0c4a3086225824bbc34b19ed0e361a789a10fd642e44d389a10fda1d1c1a787eb2172128c28e837909d64e841c682e705e60e3c4da898d0e250e364d087eb21124ab44f8434d869a25dc4d6838d13a925de405894d0a2229ca1a6c6e109d60d3c10b907d20f2149c3f487eb210a42e44d685e50e52453c00189f7069a28224b7c09f09d625bc251898b0fd21fac84489770fe21a844ec899892ef4224956834f2172272c4d8899d25a60b9c4cf496f92de25dc287894d064e27524ecc4a309d6236c9d087eb21121fc495689c905ce271a4e5c21706f2498433482e713f52686251898b886214a24b9d261231125be5198d2f23e22b8a497c43112b9054628e837b0e261a4c34786a309a63f8c0a8863904361fea491ccb312462f3a496c07d0419248e8b2914e91cf4c149ac470f89de13a49ac86a31459092e6ab81fc82172c5c5ba409f8e1e027c085824b09da206a125c70f013e042c12588e1831e3422125c10b013e1c3c569824b1037341c46b8d088497341425188db27421fac646908904951c3e04f8c07013e2b4c387809f0216182c70e812305de3232387c09f0216301c38784ef02f6288a387c3731a0a1226305867a88ef1f144d2444f97ae2c5c4ee43b3a60a341a134c17b1459092e17392ad189d027e218824b013e2a0a125c10b02f6042c125818f013e238427582690a4e0c562878ae684d313ac3f5908921762ef2125c10b02f6027c470824b09462bdc4d685e520fa239a125c09f11c214a43f59089134e1a84572413396ce11e46b7409f813e238408584eb0a22149c3f590890265075e275870f0a22453c35089da8267305c350817b13bd027e27585110a4e1fa4842810b013e063c8a782ef2176328204fc1d711c2042c09984eb0a22149c3f4908506e2226406281770232248c4968493013e093428e837b087a473c40d824b08ee25ca04fc4eb0a22149c3f4908506e205dc08c8923125a124c126851d087a473c244869307660c540bd809f04d2128c4b7431589d6144429387eb211205ec0748315089e0d3c34d838f1fc524b6249824d11cb147449645b789d626543f8898a8267238408585b7125e23940bd813309d6144429387eb211226543f8898b071e39c413441338216238449784eb0265239649785b709d6144429387eb211226543f8898b11ca03a49bf82698a3a0e3c17982691fc526569d08c9e93174e845c3492f8b6e0e3c79c45b782f616da48dc4a315c509362518d2e83af246c0eb898903ae042c470891b0a521fac8448a8b0d4205ec4cd41d78216075c48d818f049a24bc2508c04925f13ac28885270fd220bc57e92a4849b13ac28885270fd6422408588e103ae246c0c7824d18521a840bd89e8849b13ac08588e112360934387817b09d6144429387eb21121fa484286a1125d093608588e112360b9c0bd84eb0a22149c3f59089131609344f3498b8d421ca44ec4989894229fa497ce4313b5246e08581d7031e246c2758b39125d256e2508ad0927f2a5c22389a6925f1284679491b8216075c47085290fd6246c491817b2112063c5de491b9236042c0eb818f05ea05ec27589230cd24e844d0492389d642ea48dc10b05de075a479cafb249e2a82472c17b02651c3e9d08bec8e074e8465a4669a74228322e6c4a309422b3223cc34b1395113e3f8896f255a2dda18aca351a5a43b462f424d9b962f7a0ebc4eb0216) (ReplayFast.packedGroup 6 0xecc59c851f0e6a3ce449b865496fb027c021c1591246010c40a898c96cf04443d9493786d2143c49b896b1c9a2b625b1d343274231da59ec33d09de14441b382c11b052ce61d9809119812c8e58b8c3a95fb08444194a7f9982287613d8ba893b342240fe48e189de4e8232acccb15ba0d9c32a44bd897a2ada46dc3b322a51c3e3938e8c8767024438788e102f60244569870f11ce143c04f80911446236c1778c8d229e048c1d9877b1c3a0d2c84491e491b7143c29383f70fd62ea484487e30765206e46d87bfa1a607f2387c17b143a1efc83c84a301222b4c38793a1191a41e425180910e1e2b4c28885250fd6422440d8a23215629fa3dfca1d01222b4c048809f0a221c3c29387e90fd642148a78c8d0e72276417390890e1e2bf451689ef27021efc5154afda11243b462b938118aa1f8c9da8b7493b31c3c17389d8943b024450e8ad320f205ec0d08c8d0a1e288c3e28a7f85ce313a50ec09102f62b4c6828a1d03420b9c6464a1d944643b46274a0995b221d455349ed985a111c50049dd934a2c5c54a49d994522c5c629410b8216273249bc5270a5213b449b4477952a11dc56c49b593da1a84621495d92ba26d2443c88f110e102a4c9c5d50c01246e04180ec919345b44ea48ad8a1e0da42f545ed8e6a3f4c30689950305110e22191e288072d7c9db8b12849717945dd415186fa4602048c99309d6027c04881511192092c45684310a52246c6ea8845155218344ca83630bd9092e46481510122264c275809f0fd642241258403108a259c572499586b202d485883370bf9100e3fa874d0805228613d8a6488071a049c18f97152d092e3fa874d0fd642243e687e9105e23240a88091132613ac04f8431049622842018411082e3a0471c833b14c9104613d8a6688070d7428483810dc2056410b80b52162194426f85df0806104219bc359042e02d447e424b88621a0419b938304950cde20b83369247085c33b43378d0213ac19b8967124522865548dd115c9092e1258aa090f337044528445026d05460488993013e26540a88879115a3e5c450827b131a29b22f6cae514da17b47cb8391152d21e64ca843110264e5483e4151932a054443c499591921fac84484eb12ce02444c9809f132a23b413d8a6c932b21a4498c27b14e921a61be815906b2085c05a867721621adc43486c2919305440488ab8910f087c131411382260434330c0d301aa0082048c511102602442888993013e1fa43fa90850e9a453c330836704f64e0c13e8b870a221fa4842914f042e02d461790a91645198628887e9210a453c0a88c790123144404888128a8f23b44c6409181220d9c2888993013e1fa43fa90850e9a05e49c180c50d6e151c17882eb04f609f457f4547813e264c288809106ce1fa48428179018a1adc295811906fa05640a8851f0a8e1b7c1ae8661050a437c19a85770e661a5c49382590bf1198604f89930fd20244088851106ce42140bc80c50d6e14ac08c87f50e9a4e0c27588870d2e09ec1be827d15fe07148dd83ea8a8f14441b387e9210a05e406286b70fd64224275851f0e6a3ce408889948123264c2a381510a22024440945778a124a741ee86608123027c3f4811106ba142436f8159087a02420dbc51f0e6633944648b9d253a233431f85770d6a09e40db85ad0b5e2cdc65f81c525d9024666a892712621834447840b01221d82476c37d02b2085c403819110d302ec06980d510d1151e4c981510a8e14447cb88ec931b0d6410b80b5017619dc85888fd24a217f42e9927691db334c3948c3c8a8f264c0a8809f0a3e1cd479c898d0fd21fac8448547013e385466981fd172d221e1b393830a22221c4768b80932b26542f5897106762f424cacd430fe22f3a35bc37d02b20d6410b80b51c661f6447e8ca48a8f0df40ac8ce70d6e1fc45ce8217054b151c152867682230df42819085105e4984379831b043a074444b811102e1264e0a89152915b0c54409487992f6204a160c33d05824bfa0fdc3810a3a4ac430686a70e261a3c30786df042e0d6c328863910f207ea449ca5d132e43b4527465186b60e0410b8e0b1126134c001937f0bbe02c4840870107ca06ac32888a691270e0410b88ad092a420405881ab1125262e4d38ae5101629b20a8c17b02a1219631f92a2903b1fa43f590850e72453c58b87f916dd07ce58b87f916fd05460a8818f03e6027c40e8865260a2bea432c81d10ca25be287930512dd0c9e39c832692df204c17a87eb04222a7a40ec18f12de2074288930509d6204c3f582f50e722c5c63a496f92de4c1428888130fd24214177914f141525be982851106f225bc8429261229e085c17789d892df14444b74865a60a26ba40ed3051491155e58b87f916f905460f9809f02a2269c1bc84eb10ca155c4c5881d094610c49ca87eb0fda1ce43a389930ff20c9c28e871d0e260bcc333927d1495207683e881c93172bdc53a843113161fe22abc86506f20d3c10b8ae50dbe26542518431272a1fb43a3855710822a224cac8d715f1262e39c87eb27292196275850f10ca248c497881d09464b4c0e18a66925f1b7c287837909d60d3c10b8ae309464b4c3e28841151d248e2758ab1125e2bda432c50f09d619a440e84a30a4a1fac39c87f914d920760e18a728cd30de4275834f042e0b9c334880701aa)) (q (ReplayFast.packedGroup 6 0x9de16a81b70a1e010c13b879912d2143c5c488130fd242148a78a6e84ef06dc021879b0bc606dc0218277094609ec4134277850a0d5438186f306fa056486f83830a3e09dc2bbc57705d61cca413c2eb178109de275864d0fd6422417488270fe209dc5aa482786d2143c8e28bc28f37143c3cc916d04f62742379c27b16d10b562f181b709d6010c379879b09320a346d6864d0cf21fa441782d504fa44cc40ec353016a29ec52881a322210b563cd84eb093236b433c864d0fd61ce43f4882f051a207413e8873042e0b54528833d104e0592439d3cf05ee2c5240ec4eb10e51e6e6f5850f0f32143c40987e9210a45b43cd89a88de71bcc2f181b707060bac44147038a1e44cc38188368de7178c0db80430de6143c275881d09320a346d6867915620cfc9df46f38bc606dc2758043103a12641468dad0cda1bcc1758af690e71264309481d903a143c3cc481d9bd60da48b68385067e28f22f1c1b70086178c40e887309d60a3445084eb093236b433c828d10f22a3c21890bb11da29e243cc87911330cf44f8487986d213ac24c939690e7316440ec50f23ba1e663dd87038fa2204a2f1c1b709d6010c2f184990c9a1fd43a691dd051a2a7c27586f386d24e622f1c43106d2143c275933f0a4e4d942c587eb0fea42243a691dd11fe319c19f89711ba21bb42f186ea8ca309b45fd4521824a053a23ac40f1d850d3633c929084d7074c84d41b780860b5c1a6817b25a2336c24c84eb086214843f4908504d62b0c9d08cf51902031435b8b9d036e09e41788b36836f0b5c1a6817b00864b445618cdb09d6399c18293bf19ce0d7436f826b09324e8464084310a421fa48428cf5018a1adc3f6874702b2147c39981b70aee087c0a843f7893248521a6c043069a0fdc28784eb086211d424c828d0a422a8c24fce950fd111d655d904b18f50fde1a6804309d60fdc1468ab887ef10c428784eb15760dd49d688132176226423a86670fd22fd40628609210a38548af8b990232481413c8b30869b05ec16bc51f05ae060c0218a3709d64dcc1fb84990a4a1fac844849f0d4219441a68669871e1f9a1a6c7eb0e722c5c1a68aa08ca31c0c57d449f89d64dcc1fb84990a4a1fac39c8b172112127c350887312c2135e17784eb093214943f49085100e1e64334449f89d64dcc1fb84990a4a1fac39c8b17093e0b9c5f0449f89d610c424c809f05ce2a221fbd37309d62bbc51f88130fd21fac8428739229e2c5c65482e718d10b5e021851f0306143c27582d709320a3429287e90fd620bc39c90890eb20fdc16a87f9086242ec3508a6714f62ac44b7892e87ef13ac14689a709d6143c24c85250fd6422439c828d0ff21a841fb896f0cd229b21fbc4eb09320a3421890bb05de243216bc50f09d60b5c4d48431102642ec3f489e1210a20bc1fb914f0de6274450281c504f226ea16bc50f09d60b5c32884a30862204c85d81c30fd21fac8429089093e1a8443c83f7229e2e2224fca85103a211216bc50f09d6127c40987eb05ae1ce417384d685af1fa43f58e150e720bbc16b449f8a1e13ac218881321761fac39c8b17093d220e28f91ec90e70b9c63a484589d6272c422465189d61944373887313522aac969887992de2baa439c4eb0a4a1fa4417837527424b249528a05018a182421890bb03862f9c8cb8b888ca313ac29287eb211221149d08650908b329c4a68a04903b4c1460e465193521a8457646018d422ac226fc9a909af2c5c54c446999a61fc45cb441780f603b2193c7eb103a0c9a16bc4eb162e1fe47ae8bc116f24b4c1738b8885ab0a343ac899e851b0dd4733426b95862ff404f8cda82034c140c140a58fd61ce43f49085229e457c2348ca6813f0dc4733409186d20d8c64b404385aa236c04f80431baa183404886850a3a1b840ac8503095621e2048c6851baa147421e84ab1b82196c24388a507160e7416388c48087010c04f88db05aa2ce404880a502022ecc19d85ec8203024446d8b3905aa010c0808f970765040604888db1672027c02182d5082e02960528100822310cc29440a586ba1b7c1be8159087a12ac32b8809228e0a3408683dd0af218042b285d3022609ac0e882d710e6029426b410189be044468e81011765044656982eb02222d9c8ee45ed89be2b7464b84e18a22369a26fc36906ce2b72088cc55152a044449e4043813e236c16a8043108a375430689948087027c46d8b390122010c47684df0672024446d82d51f2e313a26fcba5070a1ecc84284df082f32348438ad28087085c05a8359047a177c0218ba51a9a105c19c8c5504fa42a45a34417992a2b6c8438d1c87670cec19c8b7485ab2ce446d83b30122027c28f89370bda0b54270833b0672105c5ba44e1974a0e143d9908515a614448a78c8c89bf325c2a18adc85ab0d7428486df02b2085c05a8337047a1b642f882d50a3a0e040fd865109be20c448584e1081644b400a8137092225541c542d5816a1b6416a88828cab2ebc19d8b868bdb024459c89370766027c28f8a090caa17b450e4ba586c60d9c5534b8795b2324c2888b7d86ce369a504c50f06d22df4276833f12e228246d38c9296fb346464a81a115b524de59c88db0122027c49b88ed143924de59c88db0766024428f87351e721954287836916fa15ec49b8b7fa0f225c468349378122) (q (ReplayFast.packedGroup 6 0x153c3068e1705b24e42218cc1f0f5a25c460e441584f6273a193c27d1621084e1b184711c7107ce099838322a5076e13a8c1083af13ac4b341c3871e3eba099c4eb0086070c0db81db026607cc83b93350426143429287ed0ece1fac3e687e90faa42140eb8327086213042f484c915462afc0938de30ce203f423686d9098e1052264c1b720ee13ac02193350a1a14943f490851aee31e2260ca6908d335dc5c143278266076c0f98115850a04546c682e906ad084e02181c3199907ce0e1915283b7070c0eb804303b633320e1c1b70266075c0e182d702f613ac24c850d0a4a1fac84482e70425070e09981d7036e0b5c021817b0e82204c3f587392112070c0f987f90fe228f20f9c9d112ee2f0a0e1c9a90ff229ba099c1b703ae04cc0bd81c303e60ff4268832687fb0d740c9432795720c9c17e84eb0a1a126429287e9210a33d406287ed0ece1fbc3a48b970bd209e41fe443b8db203f41fb43fd824a126459781c507ee053c13280fd00e2182436c863100764afa193cab909d609de04f8bf283e7070c0eb813302f6076e275850d093214943f5908908d1070e021813302f63332099c51f0306075c0db804302664c140e184eb0932143429281db0fd61ce413b81c30a1a13ac24c852506a21c740ed81f3064e1fa484282ed07fa2664218827911250ff667a80c509be20821f8c1ef1fe10c9e3f58739132107ce275809f134d076e27584990a1a14943f687470fd61ce419387f9162e4c1428082ed0aae213c4328afe8267010c0e1850d09d604cc7338305093214943f587392112076c9df8a3483b707cc58b81db1d59070e3a08bb5038628ba13bc93f04e34e8450142138b6e262a0ebc2131bd6075a0ddc36b0375075e13b821322a605ec13880430276075c33482f305ea13ac24c850d0a4a1fb43b387eb2112147c1f88127274205340a78b8d08620e3c7d78fb5128e0ff421d43f189d6126428685250fd6422439c87e9210a13047338cf5060a03141f8809502ca4a4c4d041d7836e0b5c021813b09d609c424c850d0a4a1fb43b387eb211206dc1bd81d70982049c1c782f3029e394c5c681e91f3d1306300899e84e306dc021827105af1c743f3427185ae26a42608aec842709dc021821304e23334275850d093214943f687670fd6422405a8c79024e4e845488799212a1b62138c4eb199a143424c85250fd61ce413893a11301032e38c80ca84e330ac22389fc842709dc109817b04e213ac28684990a4a1fac39c87e9210a085c1a781b7008604ec264871d0ca210c43ba81271bde3ebc2a780e901c6433c11b8d5f0aaa07e4928465199ea031494784df8c1a183c45944c989d6143424c85250fd61ce43f490850266399c9d08cf5060a03141f8809502ca4efc505427180861d040bd84eb10261fa43f590850e7213248a784de842705ec13b84eb008606dc13884990a1a14943f687470ece1fac39c87e90f460d3c1bd851f0e521c7409d865108622d843ba812706d63ed40a78faf00e24c1409d8775024e37bc17f86f3042619c4834863f040609fc25b83fd0df606e4361820c8eeb267c58b8a8e8e53010c13881d7026713ac24c850d0a4a1fac844813283af13ac24c850d0a4a1fac84487e9210a027c0eb46518932027c9d083f713b6041c5e9427182f609c426bc74110250b5e288884484ef09dc6f582d722a5130621884c085af0b9c13bc2d70a8e0b5c0218277199a13ac24c850d0a4a1fac39c87e9210a135c0628cf51301135e8448739100e1dd213bc2d7008609dc0db84eb0932143429287e9210a085c1a786e10ca21b9c403871d018a03543c880df01c60bb467a82cb086223dc26b89968ca313ac24c850d0a4a1fac84487e9210a085c1a7837f026633d4062826107e2074444a88550516153a099c43102650b5e0db804305ae05ec66683590ca213ac3cd81930e511e6e548809f17a91ca6275850d093214943f590890f32027c3948bfa8f33493c5604651816a13ac28684990a4a1fb43b386510db203f41fb8ab88ca3143424c85250fd64224444809f17aa19445fc42d780860b5a3bac9b5088e493c50d42d784ee13ac28684990a4a1fac39c82d7127d1bce4d68b1715390b5e275850d093214943f6876707ee027c5ec810713bd09de138874109d614943ba82ef199909c63f5873909d628bc58b8c58836f0b5c13b81b709d6010c13886f30f32143424c85250fd21fd4842874d26de29dc4008ab28f332f1419d87df19520e143d990850a862bba381c4991b051bce6f5868109d6349428684991cce360c19c8aa084e3010c0db827705ae09c42758d250a1a126429287e9210a4dbc2f1c27b14ed09c62758d250a1a126429287e9210a4dbc2f182e910d22a341388a608bc73494275850d093214943f4908526de1fac84485e311da23ca2f1cd2509d6143424c85250fd242149b787f50e9a2a842bbc97927050b563f28bc484ef06dc13b82d50aee09ec27584991b5a19e41468a668aef06dc13b84eb093219343fa874d12d2178c14281b705aa09dc379835502b213ac24c864d0fea1d3414683690706147c381879914c60df486f85768f330e1419f8a748e0713ac30946f389d6126432687f50e9a36b433c86f312d213ac32687f50e9a45b44e446f384f60bac27584990c9a1fd43a68dad0cda2322141c2830f61) (ReplayFast.packedGroup 6 0x2a5473d8c54827f12642868e1f06724d1c6c1413396c62ada08acd0f191e2b546288345024614444c284d6821700ec065804326b2042c24c84c70fd61ce44ee93a113d9042e6878c8f144a2b540998c50814b13b4262403b8076029408a810b007602940ac80910dc2032c021813f15aa2adc56d9347098e1fac84481fd04ea29ac40a8a80827f00ec17585110216032c021813f093233041b3936f16fe4b2a09fcd0f198625b4686403b81962b4c04880a504260d7401d8657027d00ee02180cb014a084c0858d01024a1264286828d007623b416c8528851b010c06580a50426042c680812509321434146877d210a1d9c3f48529052e0b6626883b313090a5e05a843a851b4dbc9a884228077010c06580a50426042c68087e9210a4dbc61d81250fda1d1c3b3849903e60fdc0a780fd00e21b6405a80e900762e542688001052e066435a8b2d0b5a21aa109c0a50196010c0bd8d0105b2010c06580a51a0205ec26387e90fd64214844826903fa084c55b8a6b04ea26345404213898e1fac84487e9210a0294065936f0426151c14642d989da4d1c9a18e1f18a9042e0bd80a58a3e02941738182814b032c51180cb008613bc05282d9098e1fa43f590850e722c5c08542d999862cf456a40a589de0294048837f0dc2032c021871d06a2340426387e90fd6421439c89dd013e33d422780c503aa140426d884f2552193c32f8807107a0f746df428d83fa2e52052c0a522a509a656d936f1991084e9b7809f17e107ce663936f15b1042e61d936f13b9029617393590086032c68084c70fd6422439c89dd1cce027c182844f014a2c5c0b28c55012a07f437689290215029606582d905de28a2048c0a50196010c688850d093207cc6658213012221f45168add0bda387c19d8c571bd62eca109c0a50196010c68881f31996084c56e8e1f167a315c08a8a2c8427332c24c850d1a3a234c3f4908526de2b720f9c0430196029468881f3192e049c24c8213192e010c6888add124a12ec27293051a35084e02180cb014a34440f984991a3a13b449241f38086032c0528d1104d213bc29f87eb0e722c5c1738c56814b029406580431a0204d40658c8c826b1264287836f0cf20d3425d83f2814b029409a81f30426032c66081150196313c0658e1f15a5084e02181350196330c0f980a504ea3024476827b175507ce0ed8213026a032c17581f309de26945088e1f13dd07ce0f9828d156e361c54a4213826a029406580430a3e1ccc3f3821309de28445148de513dd084e26384df21aa11c20edc0cb0086340209ac0a50196010c09a81db0196126428782130976127c1a68aa6893f4c142754213851a131c24f8aa683b72b5464781a1260a343209ac17b019604d40ed84ef11ce084a0edc28d098e1fac39c82e713b904d6065850f0086219c51281db05de3432052c0cb026a032c05284bd09320a342638adb0fd642240bd8ab706d21314310900a897b032c28780431a1e2b541ba84bd19860cfc13a827b1b4e302413e8bab191e49ec5a144bd82f602969ac80cb014a0a3426387e90fd620bc39c875913ba2a9c17382eb097902969ac850f0196010c5128d0f15aa0d2c59e8cc30a86155458b8eb118a2051417380a51c3a189c29345558a1e1dbc39c8777105e1fac41692a523ca149a2a1c34b1d220cb430587f723e23022272c36d0ce21392275ce6d1eea324a1a6c759024e0d3226fc4df0932131c6d687f50cda1d348ee8c5289bf314468683391159135e0bd8cc28617128c18544719646284216cca2b04da27ba109ca291eea26920f9ca2d051a26920edc4a325a61f1464782e718a1075e083877283771d6c50941b7850206ea099c5110719032e02181b7026607cc10980cb09d6076c26387e90fd64214844936f07fa075c49841db89d6135c3f5908912ce0ff413d8bc2819707cc1098133036e010c16c80cb03b50b663dd87d109ae143440941db816a0d640ac84eb03b6143424c85250fd21fac842908926de09d416c854f132a248c858860d251e177c23880d501a613140d48a9f1d022ac216cc9671515076e05a835909d61d0440987e90fd6421484481db09be2654858860d0bbe131416c84718dc20dfc34386b701aa11c226fc967183d076e12181da898f14344a444c184f609f452542d98b122bb2109c13309d6010c0db81f305b2131c28684990a4a1fa4109827b0981132613d8a628427010c0db813303e60b6426384eb0a1a126429287e9210a4dbc3fa874d0fd61e743d1835d02b22b8c13a84c9042629ec13e82170a9e19dc13f80b5103a065c36c8a8f01fa0ce414c44c9826607cc47684eb0a1a126429287e9210a4dbc13a8a82898f131c13d8bb4898f1d041ae8159016a204c36c87e90fea42143a681db11da153c37c8de727062a642a18c3085b304cc02182d909d6131c28684990a4a1fa43f5908521124dbc3f88ae4898f0cec27587411a4217ac218c36715bd0b6616c813300863d7427584310a1a14943f484c1a10a4dbc536443197862f04537874112d90b6616c813309d6126428685250fd242149b787eb211207cc1c181b70086147c39a8275086221a44ca860d22324e42238d12d0996085c1ac80b51246034c0b8803f12160082218cdeb12390b660f98133036e010c3a0835902b20e0c370851f0e6a09d42188217132a)))) (q (q (ReplayFast.packedGroup 6 0x93a0dac46d140d05360e4803f02f6235c6ee8a3118b6041c0da84f3029a01dc578849d15d107260e48c5a860b13cc91792a68393340c570803f02f6072451884f3060a07246954305962e1dbc417923f254907b60068116839300fc0bd93811462316c08381b5029a2b820dacd1318162b5c98d8d0a829b13cc69384c31a3d00fe6678183029a0c140b080b50db2085c33b803f066e06d4476835b2162072462d8161016a085c33b81970db203f419c828105321e748d141c986ee36f410b8c33155a32bc19c855b070a387c0e487b3194618e4930867f03d90c160b0814d11da0bf20a6c14d199d064e27386f50bb5053662d814d03260c120a6c14d0326058405a86d901fa0ce46d793830f6a1e7464d855d0c7e233438c8ae104ea30948438be8829b064c0a683059b5e0c120a6cae102c2064c05a86d901fa36bc9c187b30f6a1edc3d1879d0ece326c091855d0e0e349c354814c8327064c570430584ea134c60541938326333c28b923704ea444c19c8bdc83270c140b0835b032634aa182cae1199e349c18284c51a05134e4f1883f17b9131662d8367107e28c2182c161016a1b6407e86f71a3e14240ac84c50a3a3ce449386970c12340c21e92df0c2a168424884870232124c2548455029a1cbc3b485df0e920c1467644c584ea309225ec4f3097911b64d5873b1481113e721917f0ab905865db8ae1098a058417a846d089e135c693418d9c861dfc41b81a1254e30820b0c46d098a063498284d31bb605ec1a084d7195629047219321020e1dec39c816089af068464d44d3995e31bc0bd8a4309a64c1469f44d3820e36641c9d14f07261e3c3bd86a909a511be5f48bdd0e763082227c18d1a55110e0928e1c82c3089c0b0418d831a0b5c262418d976e0634221846d18b61414667817b06a21a8c427863f08de26ac5568107053a1dac227446f8a0a213c31f86a302f611bc51844d38f3a0a72268cde11a3d11be237877b0f3a0a7464d44c58886333a0c6c443031a2e6c5d68a7116f605ec4e990f909e62c5c3b79085229e2e2c9c082ef177e2f1c261c125097b127403b418d888612f462d846d199e1c741bd8ae11a0613cc0c68c9b0a3a0db409192b711e111b62218ccf05da11b225ec443146205ec667447388e6214c2f785f50c9e229c46044bb886a246a24fc21f218911de24d849d19f111ce6bd885310c2197c30788c088e3145468f430f8a0a0c3c2ee869081a30e0438c920f08e2034418c8473114e17742af44738e32192489b44718aa6183c437446f9a3e35dc64d446d84f22d32227caad15d2378c0c98af082a32a1c0a88a9a888709ec5db443ba45a0b921f9c32105130ca41448ca487cb0664593409b82ae0cf41b486dd22da1ed44028517067a13cc1b4916d24d226143b887b3013603c4842809d02f10dde38c837683570d6c10b823921620e043708e0b03560f94307860d1b9e134c45a437787021a0c26592b10e2618341bb43b3842e0e041ad880701b603543c890b111fa1f6431c88a703a6385a0c6cbb71a3e063464d436f898605da1a6c27d04ea2c720c6d1710ff1062e0c5818d05bd0c1621785af0c610b663058eb2823b1c54389914b0b3e047434f847325bd0a7e27b845c852f4a1424b428d86961f02134c6910d9d04fe09f83b883e7429414f41ed8642110a0eec6910e2d076e14282b4827f158c09f41d7842e0df4442413f8b4247441324133801a035a08ac907065224ea085c71f2575040634288c681970464423407783ae2c5a01dc091020201dc08580cf0076032c02181150932143483b828d026604fc6c680b50caa19c40ed84bb09ca11b453587dd067607720edc3632742360c19d8a6a827f126455b8213198d04ce63b8aa71bf238b419d80fd12fe2e1208acc8f19860d8c56a85111b4e0cec6c680b51755042e8a980cf820201dc16b809080ef040401d80cb008601dc0858355022a143424c8133174a033c8e98adb2742369c71684e90af603f475740cf992a033c55341159a1e323c6618ad50df20cfc270410b83b64d6403b803b0196131c3f487f5210a1d3424c8133051a09a42958dd1154d01de03b82f5020101de01d80cb008601dc085813f024e126408a84bb09da4d1c2728d18827f325427681148217343c6478d0d09da042a03bc17b019600ec9ac80770086340408ac4c70fd2421424c850d04d207cc099833f174a17aa03bd3590086032c01d8115098e1fb43a387670fd6422439c87e90faa1e8c24c850d051a04fc9d0888b15b6269456c834b1d621bac7568671020a1904321820308de4cdc0a7859500b20f3c0f680770ea217843dc413fa6b2131c3f590890e7232545538a0119263ab404f83a90bbe2f8c04a90cf10362e1208acc8f1a1a042e25193a115a90406085803b0122032c021813b02020d74284817b027e1c6408a8499051a1b347da413f819600ec021811509320a3409f8c2d152a314c109c4e509764e8209fc13f174a387c9c18aa715b21ecc14087a320d104fe55b8c771bc2331a08acc8f15aa314466181230a220ce44c241018076010c065851f02020454286849908ee084c09f878f14021f146494213985a23844f7413f820e28046f08a28822b289456a8c511a1a14443e2410b821600ec02180cb022a1264109817b02662e9409f428d824e04945534213985a) (q (ReplayFast.packedGroup 6 0x11b62dd85bf0abd10a659f89b70fc62c12211c42302c60d1c5878b0110ea2c4a211c9c312ba26fa16bc21706a64c9209ac03701d9047626b84db023a0bd409a424783fa299a09ac2e7026a027c27784ed0076091c3f3871d05ae0dc4211877f106e027c2779133141a084c523424782f6282c1098a44826b0b9c123849908be147c09d869d026a10a4395846d09da184c55981270ce23f12214c03b0f0e0b5c2144135955e04d457c4429893210a409a861309de267a214c26f14ed0b5e6c684292289091e16b82e709da131c3f787cb0fd6422439c803b0932117c28f846f1aea11e44d684c31d5a3ac41d48fd1085a177c07e80950c7e35541cb8a5d048e2b3223cc4ed098e1fb43a387eb21121fa43d1849904e611e41798a5088f30dac33890690d660c1c31586ec88df13b426387eb211211bc0fe8a7288df13b426387ed0e8e1fac84484991c5611bc53389990ce24c7c756446f89da1efc26342d785ae2b92236c27305e6297a1edcdeb030509361aa8e22848f01d42d983da823b136c26b811d049a11b456f803b05ea091c1438d2312ca031a236c7870075093626d811d04990a1e1cb9356849b09bc5da424782f628ba08ec4d7023a136c0bd8287048e14240218511094209348a7839705ce320a1d9c55502c50936250877b092613b421e84ff051a12f2123c04302f609341d98787048d0ece0bd824d0a861e1c021424d808611b412682478942091a126c493008613441d98479049a20cc21e866309de1ce48fd80fd02c60d1c23745439a62150c51a446d88da13bc295c26f139d11b6309898e8767010c2688397254e33f2143c04302f6147423680b926fe0ecc143850989da0b9c9d08915018e280a143c493087a13fc3e382868767010c28e8195087a13fc3e38287092628d42778508850f10f428e83a110620ecc143446d808614ac2ab89cf11a211b406345578a56010c0c785570b6f128c2c4c4a10af70e5c677455789da14443df85248a57010c28e81950a5613bc51a452b808614740ca818f1a5a128c284d3a105ce327a280c60b15cd047626b84db023a063c02184d10a1205ec280852b2176151e1cb84e88a57010c4d8852b072e256a295c4ff0ffe0c548b445098a02010c28484a1072e2b3a280cf970a01047626b84db0a56010c0bd8501023a0e5c2e6861315cd047629585470aae010c0bd85010a3a10f427f8ae5072e173427485290fd60a3427485290fd61ce417383a9012a0dec536937f071e04722abc17b134d151e295804315ca2b8c0fe8397094620ac27493388a5709bc295454389de184a295c0430a0a1a8c0bd83970f0e13a44cc915914ed14263098afa83bf3c3c0ef450189da13bc4d744eb89da1c8a16cc99903fa26ba0fbc5e706920b62063c4ef06e214446fa92c90a4a013c06387eb21121f8c0fb44e988662b1a272c27504de29a2270c6270c5a3aca097c36d0a2213b42928df525921fac097873903ee021c1d444df8a22474a26dcbd909b60bd426b44db89ae305454184db05ce128c0bd84df09de4e845f244df93b606844f444db9506128c26d84ed27420b9c5f244db85ae305a109c1250946084a26bc03b1c56454a269c27b13891346282870e898b273c7f38a34898713fc39c90891d620ea47e88ead01fa025431f85df0e7e10aa25ec397143d12262198477872e32da237c37309122ee2236c4a1072e2e821d9c6150b42121a1bbc59f0d350dbe2638a2e82231284088434d89da13bc4fc43418676273a182c27b16ed0af607e8312848f0e5c67842458a1a0d8c19f84ed0e0505ce0ab8123048a05cc12482470f490a6e28e84ab1baa1a1430788a50025089614083410f6a08943ce829a84a3159413142258db61ecc3da82df21120892127c5df057907ee89183a10b85075e18c91d683ab018c88e8044831b3bac9a783cb1dc1058602083a482670d640c1407f801e04ca03dc07f00f6008201fc161007e06341c7832a839f11dc0e78d32831b058401f80b91bfa060c0a8c45b0db104c68a18cba807f00fc0b0835b0dbe04c40a8821706f221020a8c03f0fce04c40a8803f05e61c9c38e818d03aa2a1a0c6c1d7031a30941398b5c83af2fa41398b2683ab09cc52d41c98646086c3534151807e0b9c098414d869a2fdc1398b328263060c01f8deb02c100fe01f9305007e05840a6835b02a207246198c6b15360684637871d03f6318c338813104fe075426d854e839307240a8803f029a0de40b0821702f6075c695824f050209446898af109e61d7c8c742518e762b82127cc91155a13cc930918e83af281c2368a42839305440a68161007e05ec38e81fb1bba075c570824f1a2632ac0e48d32849f134464884bd1945075e5208a071356378451c4151807e05341bc8161042e090c1ad86df100e0ecc06a885503ae1f640d681d3049e05447308c6e849f058401f817b029a0ecc1bc8217100e035442a819104fe0d6c0eb8895046e065c12887d9035a074c73089ab049e2b5a128ca431a2e093e27982be829b00fc982814c839313cc0dac36d273905360e4814d036a30cc637818d153506d60e4803f02f6093c0da830504a2349a182c46f150d0946182834304a21cec3b7931915ad0c1664883051559093e0e4814d007e05ec6128a431a2e32bc79e84f30502290c1a18af5162e048c3b7908506de) (ReplayFast.packedGroup 6 0x21b4617419598e230dc71e8a9e825f02e410b834f046e054c33840d182f6034433c803b003a3a7c1cd40d1803a027c01d80b9042e0d3c11e85df1d3e13bc1a1844707ce09b2067c37b018e183c135401d8076027c0bd8055019e1c740ca80d10a3a0074097899d13ee27cc109847313d504be04f803b019e1c7406881950a3a007402a84ef025e319454c84a3274211cc618412f89de027c01d80cf06a21c7406886ff003a141442785ef00aa126429f87ed0e8e04bc54e93a108e630d200ec0cf0076065428e850b013e03440bd801d145e00ec04f80d1032a142c28e801d013e00ec068871d02f611cc4d38a330426280a097c63f0e3a1ac433393910c1e163a00ec01d036d033e02a817b019e063c16c834d06de0b0c263812f0fd627644e342c380aa3162097c09f0076033c16c817b00aa0dbc1a5834d0e42253c24c84c70fd642240fe86ed0dd6230c53285df0c7e04bc6bd83a116de0b0c79f855e86df117c16cc0cf031e05ec1cd84ed098a0dbc067817b0fd21fac842908903fa0b6443682ef1391131600e84470eee20b40fe8bb484db007413640cf80aa033c54b8b7718be206c02a8c5c88bf015462f40cf807605ec067839b086619e48ca857a873705ec1cd826d14690e6e00e8a34819f05ec1cd84ed0caa41f42938e41019d0e6e1cd845f02f609b44eb89af148a4e543f4908510da282c13c82ed13710e6e0bd85ed098a13ac29387eb0e72111c1cd8a3c898b17b40bd8499003a1312067c655276e2752063c217069e433c9bf863a813f031c06784db007605ec08e81950a3a316454b809f09de27c2067c0c702f6033c38e832b0cd214ac4ef4669818e4c1406380cf003a0654285851d036f1f1469040c7823a05ec0db84db13e205ec1a680c7031e19a462c80cf013e14fc3f590891d5a07f42ef867714c919c617c878a8cd32a7c04f8c66818f317c62e84a3152e23e406341b782f606dc3388669031e28ba334c6710cd205ec33c439b94760e6c4d4467994660e6c4d346718ce219a42238777105a3ab42ef81b7023a033c3f1818f176a19de17c878b274d19c633480cf088e1ce43f591950b1313b483e85890a4919a60db866904db09b40c78d2284db2b9428887c51a5906de33884ed098e05ec00e867109da09b424c81b713364e8417789da836f1fa43d1801d013e0be41778997133e049c0db426d8ce205ec1364671803a19a60bd8a348cab1d14956426d89da007413686548a43126429046658e72212a32fc0b90bf60d6c8584655935a027c4f246518ca22b047ba8ce28ca3387c6f28af68c9310cc678464395163a0c54046399fa6183435344e18a220d9c99d43f38b964122184c33f09da144427083091ae106ae370838105ae382c0d586610bbe17dc1f980032131170e06a85c285af02c416b44718a2211c2319c4db17b90476149811c84bf0d642818170817f097c05f46318dbe1bd2222c15b0889184e791800086370c6c93045018a022a0a300c60104563c42300cd5b1fd916fe28885bf0a490d961b28a8a8bbb179c68e44e189da1382237c26703a6159204cc51109de1494309809881e310cc65b40998fd242148af87eb0e7213bc1a3846f26f20264078908502ae027636e8375031602722c5c4e50991153e1bf82e4837706ec66044d3a59a058a234cfad207e118c80e4429882e282a211c27509a5105e51e87591491100e2198a1e87b7177c001825487670d8c558431592b22eca153c469173102768af809d21e10a9622482548513018c88a42838a220c520dec18306fa085c0ac82a482a71b841c08e0b06a602e40a9937f0a9d054e1a98217017202a416b823d11fa0a2401040558a3e0a4c08e805500760f6c1a9821706f202e49bf8932827f162c8448fd10c66422436d834b1d5a3f4440282df0ad217441414055807638ac28f8055030502ce276834b0765015617a803b0c02147c715818305e60e5c2e5805526960e8c47584d7241a176a02ac293023a180428f8e2b03060bcc1cb85cb05ce015409d84b71f6a41740598ef501d618bc82040b383ea29541e7813f204d0156149811d0c02147c715818305e60e5c2e582e706f21f9c02a80df01d623ac728821f037a176c0a980b280ab0a4c08e86010a3e38ac0c1837900aa4c2c3068153874224e202ac293023a0e5c300851f1c56060c17985cb06f21f9c02a80d501c61e4415380b38b961abc82486250c564144864904e80ab0a4c08e83970c02147c715818305e6172c17383790fce02cc294840302a61fac91e8ef520ba0e844759089204e01541e784288167172c21680ed0166108c35741538b9614a43f487eb0e72105c00681530847440426b4153852604749bb8a5902a6177220bc5cb05260474846815311d6135a0a9c7e702a6108c07e845111d64d22201c5290fd220bc13284d10c124ddc52c92a5080507c621a841680ab254402a912b20b901560f881f51fe2015477a461581aa1e42054c21d01a6101c05480928513035414446019c56147c86545ed8a1a1d022f5c5e71c1d177684292611655176e3328ed8826b02cc09a45c380f2071c03745bf8f3e1faa2ddd0411f5e118c80f4557a1fe1d4a2a1c3c9204114262669280854f135c2688257054d135e4a18ea889a3251475243f187e23bd2261c21f04cd11e67d48467202911be1a384ef02c5))) (q (ReplayFast.packedGroup 6 0xd9c99d80c5130a04645be8e1f0026024402b80cf01a23284255839706fa1a3491c91d10875033e0098091016e144405e833906ce4bfc3dd87d10706147c399839719fa474c29481510c9102f60bd8013012202f42508476817b033c05e83450a1e004c0488057065a177c05b839701e2065c9db8b96832f0d6485840bd817a334c0098091016e1b6407e83971572065c2508cb6832f033c287878f18f106562508397197102f60ca80130122015c0cb8cd3016e02a41ae80bd0dde1b6432b9147112e17bc44f8f3f0abe33342558689076e48e20cbc0130122147c399813f19a505460a888cc832b033c3d08195032e2a8a0cac499019e004c0488195016e065c56086d901fa0bc45298397156a10cc03a91310a51065e0098091091245820cac0cf0026024428f87330ca204fe466835d08b6388a08ec3391b71007651a801d146504461cb8a0e821b004c28f831080af004c01d8057021a136c546850f0222266c27784470e721fac29283971311044602b8013021a2a3428784db02f629f419c911300261402086c057023a2a5c088810d06e6015c0098501117220cc10889a6822305ec08e8057022209d45484111821a143c02b8013022205ec55c411186721404889410d80ae027e0098ae680af00ec04f84db021a13b41a28057020e16fc25083971801043604f84db0a22015c59e87c517e630549828c1680af015c04f89de80af027c08684db0a2200ec0098397027e0ce42bb87bb22261f44009811100ad04fe0bd8bf2821b027c0098c18813f14440ab811d00760dc408684ed013e06541a58197072e311c25085bf201614949d092d9259203fc3f487eb04a604fa0cbc195021a14442768b3d06960dc401d8447020e1f1439c92090b7e1fac09184a10b120e5c64182ef196d0656086809f09da00ec0cb81952175065e276803b02f60e5c18480f12175027e08684ed023a00ec009809f0696065c08385bf09420e5c679409f8026027c51b419780263182086c10d032e144408e81f11a922bf462f41f1967a13bc1b881f1187a4c14305867b18b907c622385510edd065e08680131a62144408e8013167a3354982801318c21f14697410d83e2065c0868a35023a004c30b9133145e27c4305883710721f443a6857714264c1451984a3272a100c254838f20c507c60cb8013146d065e04f827502f600ec1cb860b01e232dc95284a127110436092814a813f05ec08e8013013e318401d80130aee1eec3e88397022233ca068c0131a49033e0bd809f8026335200ec4ed0a1e0c2a009c0550026027c00e8a97167a27c204fc013013e00ec05f8305003b00740098c3c813f027c009827509b5027e009801d023a30f2009c09f019e065c01d80d1002617b4086839719d6128421891d2821b03440cb80cf09da387c0868245098e1fac8448247036f0bc426040bf8702141c05b83590f5e02ec49182172162044c9288261017e4a3a0cbc03b019e03441fe8013042505a60b48334821b13b428683390076126426383130182474c3f580fd061a1e74844829925421bb2067c0d10076033c009c6850a3a0564370843d210612ac2438405080e229400988970b424d5471140cf819e00740868ccd09da131c3f487eb0fda4214844876703fa00ec068801d14d20a9c1788b030a4201d41cb8b92821b033c00e8ccd003a00ec05b834506b213b426387eb21121bb42ef90b104ee2ae2067c0d107fa033a068c0d1007606dc08681970cbe09ec5dc4197836e065c0868a33182a13bc3c0419781a2043401d835d016e388c0db819703e207ce13d8a7283e304340db833903e241f45be8985023207cc2498d2111ca32720f9c1b706724bfc3dd87d1021a034401d907d06ce4cec1ae8e2301fa38bc294807104b907c66fc8ae2832f0ce407e85fb1bfa217431f897d04764e0c0cb81f2836f04340db4195872e100a086c51f003a060c068835d0076388c14382d904d60ce408680fd0dde02f405b830f0152044c010819503e213a20cac35d094600ec4b5852906c610443f688dd03290c3e00e858a85b31b4c01d426b84d60a1a12ec03b085a02dc12e4287850e007455c428781a200ec1ae801d12f6388c07e84a30f1e0a1c086835d0dde02f40ac801d0dc2333428e843d2106101420388310042229422a872f119a31e449386891e7e15042484287807600741fb87670fda122490c426b867200ec06880b706ba388c07e84a306ce13844b58e2f018a10b48bd4195861e074485a88570a9d03460ca80d1013e007428f826b050e0b641b3836302ce2aba16cc03b016e0d142768507070a0e443dd85df0fa241f48e98527092610b421584dd05b20e5c2e642d98a3a261408c848b0d261a3c0fd428789da00ec00e851f157e059c63f93a109420e5c65e426b832a03440db85ed04d600ec14388d284d71fd43a6849715c506560ca80d184d62bdc00e826b19c60ce428f85111c3e2df40688d3684d709ac06783390076007428f816706a20b644b5435186ce0eca1a6c03b05b30e5c32442c386ce0d92136c7af02261ada135c0cf04272b9470f8d22836f0074668419589461914956882910561d1c3e886b50c5e14a2068c1671961033e00e8cd2813f454c00ec09f007605ec00e834f0172054c74f80cf025e03441a68195036e42e44ce89f71c7a27aa0dbc77b152e) (q (ReplayFast.packedGroup 6 0x4c6ee44df80264cca26dc01325f5134e0098d14898f004c6de44c5802636ba260c01316d512f60098a86896b004c61144a9802634f2251c0131a0512860098be88933004c5034491802630ca245c013190d12260098c7c88ef004c6564473802632ba235c013177d117e0098cd688ab004c69a444780262b2a219c013135510c60098ad68823004c54d440780262af2201c01315e10ff60098cde87ef004c66243e7802632ea1f2c01319b90ede00989048767004c5bd439b8026318a1c1c01318810dce0098c6a86df004c6364365802631ba1b1c01317150d760098bc8869b004c538433b80262e6a196c013178d0c7e00988b68637004c5a8431180262c7a187c01316390c2e0098b0c8613004c52d430780262c9a182c01316650b660098b5a8583004c50b42a78026290a14cc013144d0a5600989f4850f004c520428380262d7213bc013137909c60098b4484db004c5ac426b802634a212ec0131461094e0098c9a848f004c5a642458026302a11fc01313c508ce0098c1a842b004c609421380262fda108c013184107f60098c5a83e3004c69341b780262bca0d3c01319c1065e0098af4832b004c68b41518026350208ec013184904460098bca821b004c67d4109802633b2082c01319f1040e0098c4a81970dd428b82cf10661dec38281770cce032a078c51706ce048c843914f060e43da040c98701c6042404181c524ee040c0848081019e0bc41ac834f063e4dfc10b8987111e0df407881a7040e060c082872d021a03bc2ab410d89621002082c105030502060d2808101e104260818109021a24ac1d2410d820649dc0678987038a043411988b0821b040c885823a820b18344538691020a1b3a084d2770206069411d81c50b6a15bc49640f181e208ea082c5330a624674330410381b6261a078c5b50ade0832067c21725c242c205ec6931c4902ee2b785b4816713ec392853a81571b8c372855e814b12d421c823e81431c7c05080a480ab13ec02a40a58702427a050c67d256502262ba91ac80b713d419f86db103249a4428805b0f661ed42f085e50e723ac4084829505be0224050875704ea085204fc013176d02760098ae0813339e48af4091802618cc6108c0b17d2308c278846a80af004c66740558e4a163201dc0130075010e2f385e5172900ee1f28b8a803b34ac009c0550026007454b4013802602440218057013247c4021850f069613bc0aa803b003a015c12180b30aaa041407f83a9013a1fa4411852503fa12840554099803a317c048801d0132128c9828c5c8133004c04f8043003a02645bb409f8076007402b865f18bd004e009801d18c1024600e8a970086007459e8c3c8087007404f89f0803b010c05284ef0076007400984a1088e041c39c87eb072e0a0c29384e90166004c6794043814a010c27784470e721fac048850f069a149a048c0131a61010e0219305007616dc00e40438122010c1b488bb014b007401d809f094212f2021c03b0122143c00e809f008613bc1a188f509320294404839701fa03c426940a5832a00ea021c499142a010c25081108123007402b80130076197c04880a5088e128439c80bb0f6a3a0413d8b90814b027c00980a4812300ec02b865f0122128405d82c1036e004c1cb8cfc8177004c1cb8cbe8123027c0098091014b12841cb8a20803b02f428780a5021a007404f80bb0206033c0cb811d020714440ab8057048613bc1a185bf0a4a042408187e90fd6027433240cf817600740679305013e05440d08a3282a3027c501411d813e09c205dc0bb09de0d0c08385be803b02f428780a500390276842809c81a302e4867401d81a20bbc05e8151013e0072068c151017a027c068811d032f13b451a41518076033c02b865f05da027c4dc813f84f2273a086c09f134d034604f8a12819f027c8a940bd81760d0c2778013020e16fc57340bb8026027c51b40a589de3904292409f8026024402a809f014a12841cb8c4681570e5c5b940a5814a02ac04f80550609029605e80d10026024405b80570152027c28380550f5e248c13680bb032e044c44b92510bbe071c052826509da182454f8e4b186d02f6068809f00aa004c63a84ed019e034405580130122141c02b826d0d0202f2068c09f00aa2a5c068805700aa027c055810d0676421c617850f0026024405480b70db2225c08980fd06ba1bbc0bd851f027e074439991470bde227c426887b0f91043600980910cbe2dda068c0570026024432f80ab013e015413d8b80819f05ec02a809f16e202ac009896315410296055809f00aa19343f59089014a2a7c9d08c36817b02ac04f805500262a8426f8c74815701540bd8c3d013f02ac05e80130122033c04f850f23ba1eec3e883970a8e149c29484ed09422b3a04fc0ab013d033e05580bd0706004c048810d072e151c06791dd0f761f4429484a1158d033e00985e2815702f419c92ff0f66004c0488057019e02ac1cb80d10956260c8e8855a81a3004c0488397017a0ce497f87b3105e144406792950cce444c304805706ce4cec062898502322df402a80d1193a320c2518433244102ae05e83390a222df470f8c990026024405e833925fe1ecc4178511019e4a5433391130c120d9c02b933b018a02ac4c2811906fa21c444b831b1c4503461c192050605033e05e83390a22) (ReplayFast.packedGroup 6 0x1a41c7838925621c4c12c860d01ee20c419a91b507e905ae91182d105fa1474370806921d204dc0ad80f903be0e040858dd5030641cc12c816b01d9073e1c09296838f15f44468457080a0e92048c6e705261a940e381f7039e08cc0b381f7042613142509195047e191435283450dce0a4c71c824101221ed425f879d044a157415e84c0838f071c0bd84bd023a145c1a2821309d2444a0fbc17b038f465411f41ab8e12194c45341a989ea07dc154415386a61b8416b838102a6085c0d58e0b0cc2438413084090c1a06a44ca81c70532060414e8a1304fa26e214ec299030206ac0a9829d1a0e2b4c14b8cc0853b0a640c082d70dc20e047058661042e09840d5815306a610240d481c7053a334c13e8b4e853b0b5c37083811c1619840d5815306a643842bf80ce852f0d4c14b429985ae1b841c08e0b0cc206ac0a9835321c2033c04a829909462124135429985ae1b841c08e0b0cc206ac0a990e10c1a265412e41a990aa06a214ac14513090a1e19f8349067509de13b8383067a0a5213bc33906860b0201dc03b0921083e866829c82af0db40ab82df041e1d7a133c381114e09420d8c4ff07ed06360c685770a8616247714127824a049c55440c78302031a068c261093e0992063c17b018e09dc13382e703620a9c1b281070c0a177c2f280d1032906c614388330362199c382809c850f09dc1a7821706f217bc42a87d904ce06c4173908905a60a541a2924f053203442ef85f30dd21a2c322828685a70d3c85c826684ef0bbc17682e704ee099c173832d03f9031e01f838f03620b4c063817b0d2a0bb417382d3007e17b41f790dd09ae176a13bc03f027e17b2133c03f04ce0bb416c4267807e06c41698619018f06c41bc834f042e357c86180db0b3e433c47e80c70b6906c60c0803f03620bb417781b704ee0d7410b85ef10aa0d3c16c8379071e18740a88e610c76099c8cb427784f20b620e9c4fb007d06c61b9827705ce0bb417786e70e5613d40e9815f0bda147c0d881d104b213b430f88ab09a1187e01b8397010913b637381fd09a6252a26bc2ed05de4892268c2ef02be1b9c17685ed0e56135c895856f09a213b430ad19503f913467fe86211ff506c60d8826501be0fbe26883ef004f21fc0f1802683633f6c85e81b10bb5147e173815f0dce0bb427a81d30bda0bbc395837d0a3e098c7ed86288a3f0b9c0af86e705da13d40e985ed05de1cac1c48267235242f431d861f036213b470842678712185406f82cb1ae607bc3d541d385ce0bbc373872b05da0df410b834f0bde215428f863b04ce098c06d81d3059623f4055463b86fa3f6c85e862903a602ac165462984c2037c268451f86220c24141897304d90dce1c78372865b041c8ca851f06590dce13b815f0dce0bb417782e70c3a17b430f8373261a0cb230fd19504f20eca13bc18105de0e3c0bd828705ce0a54176827706fa09e44e78433042e0d3c2f788550c3a0a9c73089731232376230ec217069e0df42f788550fb21b843888761114e036c47e461984f20d72307c35d139e0d341d9811121f20dd4401460b869a387408845f58bea4e945a345f58bce179458345ef86fa49722f6c2d9061609dc986831088770df421d45e18bc205240a28ec08bc33c040a38ebe8bbb0e94020908a8a83150430e861f0c4641aa082c105021a19bc24545cd8bea237a08ac3530476045411b457f8bca15fa2a8c3e502fa28620bcc34b0aa205e204dc275013516fe4d2936f14490aa630592a71c3a43bc154883282f3145c36e81788b6f3eec77b81431f0d16362ec842a8b1315dc1e38eee8af714dc8244577831a150c1e883c51dc9150e1ea83d30a8506360c6934f07ae0f3480b41db86a6076a15ac2b5050a0c020eec37f03b9155e23084631f7115568d991c28aa3145c85b42dd95762afc16e8ac28a9f15f446c45479a12182c6034541a0e241b43149050865f0cbc3b644098432029c049840910c514fe27b851b02021a143ed88a51366148a299c33d1bf114ae33683691c4114a627d87948a4f19748454305860a09f413c833a8a4b00fc135452187fa09d425a451f8bce1812286c50d098209d419d451180ae143e13a82148a1b09bc13d82128a0b027c13d805689df09cc137830a893b127442c43278b5e16c459d417982aa17940bc41e783ce0d8c94d8bc314ea0d8c94d8e6d171e0ba41934363807e0d720f3c1e7139e0d8c0be834c86c7079c4e7827d06c605f4174830a86c705f42358e6d06c5079e0f3850509de29b2282c2e904fa2c2a0f3c33f0fc2079c53384ef824a4dbc70e877b0c424eba0f3c33f03ce1d62276c32d03320dca275c54b2145011e023804d1ea10c5618a85e90bb9100e4e685e714550cce5b28a6b0bce2b6a18cc03f02f603440db84330bbe13d418c82f51212104218cc217069e02e411b937f01a200fc1bc82a102f610cc20881b7232a100a182c30504f60c2a0dfc03f0e6906a61a983351ba606a405881be83171794302417986961a843028e0f104600ac842818b02ee22a40bc42b38566243c313862f20cd07960db84330d4210c20dfc3191d1502fe0a980be833f0f3401481e5037e15b46a583330ea21d3c8848619033e2c2436286be839f18cc1098e1f0979004e00981ce8263004c09844e9802648fa0a6c013029900fe009803e89c3))))) (q (q (q (ReplayFast.packedGroup 6 0x29c046873d01b614c43188459088210fc44a855f076a04242ce846d16da0c0c18082c706ad01ae0e9835b0dfa14dc01f401f88a215f400f80b90162116c1d2844b0cc6193c0bf816d06060bf4082810900da07e40b7889500d603720b7d1eb05160b340b7406d86b608340e6806d058a06b20bfc181007d05be0828109041a01ac117930f032104161ad820708da17c471840dd817202c401f8d7902da060406d830305fa201c8f58617112a072c5b691a525de08d4159401f807e05b41ad80ed030205bc11b801f047a164c06e81a303f2116c2f886f10786081c17e858f01de04242d0806724ee035c00d8139020a23bc0a481451dad04160828175031205fc313906283133b147b381891ed905fe0a38ecc82eb3dfc7b481471d9105be01f818101da074c0b682170432086c03f80d700ce04240b786f10476081c06e416f86b643641958f710cc6193c236830282db4a2401f416b9f52189c7d94155885e00ba09fcf710a9e0e92097cfdf0ea6098201dc311071a0c1a018c16b03e207f40c781e106f605ec370803f02da031c4a784e1027605549158db7002e003408b803b069e085c09790e100621e2c11c403180620a442da403b83c206bc0ba8471027e00ec0cc838d139d04fe7b28107027d05560c7816d018e13840f0817b007e05540b7817584f20d320b7c1e108e205bc12e41559abe04bc06d815482df13d48ed838d10061dbc1869085057e05d41ca803a82db063c0bd82ef04e612f4250823f08e20e320b5c2f503e105961b2810706da048c6cc920882ab085c1bc834f219e031c06789111b8504d60f7830a825b04b478682291e3904b6113822b1fad01d603a802e82131004084411b815204d40104109831a00ba061c2551ee102f63bc8176813313fc27a834b0e72422414681651d5a1374127402f813200bc65b409983020422009c13b096e004c7da405b887a4932017c275180200bc11080bc805f030c084802f174e2b440be821706ce287c02d8cff0cbe33a404c8c4d0ce60254854827d16810266084817d06ce030c02d8cff0cbe33a441f8a1e80b704240be8a1f06ce030c02d87f31899016e084817d052e287a017c10902fa0e04084805b005e2e8202dc05b0f6a2b1c40c8a1e80b7287c678815507021b8405e8153042e026408d836700b5046e3708381017a054c10b8099067a0424167811a8243055402d4099a1123a0c3ce8739158a026454940c3818609ec0908ac7025a026c5cf412d958e030c19e812d210e320a096c12d158e030c19e813786d238548c9412d81862b1c13a812101362ffa090c27b01860cf45d08ac7210e09d46418c010cbe385449e8cf08187030c084411b9bf23122015c33f06d20e143d9882f254a145c8428d7d130a1ed484487391d623ab47e883a90ad2190401585710242046c043866b0ba21522086c4cd275104162f08f0281f304940918b2481ef04ec8d9805d05e20212061c17d143d0306289852a817b09ec5d04099867e476c4d1815906260d6406080fd066a08dc13f911e80d3026407c8069073a02aa034c2d11ee603dc04c8401021a488c23f848100d203e491581f921d602f48da90e921ce04dc00d817d0302041417e80c301da096c12b82231ba5030e21380c302d635a2082c181003607e417b812d01da109c061816b084a041427b885a82d7023422b908a825b203412d80db04ae0cd41af823b04aa15e42fe84f70baa216a081c62f20d502f61688f7301ee0264200810d244611fc24080f9017a0e64213825505a20434242848100d248ac8758f7321d2439c09b81030a0e216c0b8840507120d542af82fd0c7a12ec36390730a81040e08184ba821b46d409641058816176426140bda4463dcc07b80990802120407c82d100d243ac05e810d21d204dc01f817b02d603b40b6885b08360234082416ba0e6096c12b833502de216c22285d5020904367b980f70132100407c82d100d243ac08680ed126a040e12b8102821b3dcc07b8099080203e4168806921d600f4168806921d204dc00d80c3042e040a082c7310a81040e0c1838926c20cd204cc0f71ee605ac04c40f1a7820e9204cd1d102060b4403480bd244606e408c80f10cce120c082810d154a0264645410d84061ea43d3877f0f6e04348af8cf2821b13dc29d838f24362ad2081c2d100d203e491581f9017a488c0dc8119236a04dc078801b0cce120c082810d1346288408189fe821b05fc27e853b0d7a0bf490888bc820b111c086848b0207145c6da914e81f303dc05e92231ee60b4403481b9076216a42d3818d01e3046409b80f9090e142c28c8447021a122c26d914f0efa1e9c10182bb020a0a0408182f501e20f9a07bd2231ee60b4403481ff0e16196488380f7106a132c26c85191d2646d487391c303be07dc2b0830083ef00fc1bc8e0b072e4c1c1c7854083bf00fc2a9854b05fe0e5c22e86c70bfa150207bc43d244502f691182d100d214740ef80bd1b6203da0efc51d00d2077c07c813683570e740d5416ba3a2063207bc0f705a201a4911838102d61b848da90e7026e006c0ad80f903ee095c6e993410556422c0c141f78dc20e04705815b003614740fb8183049a4d04076821f02da11120fbc51d0dc203b40be8427018505ae28e82d106f60bcc6d480bd220d03de911816b0a3a0b441bd8da90dc2) (ReplayFast.packedGroup 6 0xb9c1398090826b07842ba8825218623aa08ec273023901de1c3838f02f6097403b833505e60b9c184822f1d0a15bc2ba82711c1e3bec7fd8095125604d219ac17b05db00fc0f84077807e12a416c803f036e0bb4179847700ee0dba198c03f061e0be41798090865f0e0431c41ed869a0bc417b82f90766094c19d8e1f03d90cb601f84eb0ffa099a185d11b24ed09c601f82d90bca179c13893a706150b7e184830705060b7c188432b8c8a41d48ae41138a06438408987ae84a7015c292833f04a50c9e0068fd8862f3bec827819920610c4e07281fa861b09d402b418f8ae643020c3c187061a396c0c78d58861b072c0c48d60830f061c6ae42ff83223c6a0bcc37502f10b7e28b838c85bb15cc1ec415782ae1dba0b4c28102d1094e00e805704a6421c04e41a19c66060a08ec4a1042204740d084bc85a70c3c2508633023a3e3c25e4091896a024431942d186720d141fe42cd89f2497a163c59724d9012e0f4804b0b9e1722064c029019104d6113813480b301641d742c58bce027a0f3c1e717890b060b082b588b20a6e2a5829b002a0ef2116c2b50605061e72b818d1ce903fe8a286632021025e0c3822d139e025c07f8736843b055403e857b04390afe27884f514210af6779903b031a066482b867520490ac61588ef085773e8c7d481991da50ac60cc9022855b1c9490342aba0a23bf48368199271e40ca153c35f12150a7681c9043034a406214dc54d0742102a14cc9cf0bd2100a021c04319a50a5e1ef845301e20efa14ac33d06810a4e7939055081e40da148cee908ea3bc209fc33d027d09fe05a82e904fd0a366c88818850b0d34703846a84ff06cc0a64123813a048c1294277836e048c23b41f183e209ac30a825c84db15647c48dcc8483042429c824104da06b40d7905c820718b4081426d9dce407c8168535031e409a130c317244d0966140834502d1093e234847908ca11847d0424d849a093c7aa81911e9d093e0c481a51e9509367a98f4d03263d6a120cef51dee06947734141a116050414f40918122084211fc01b122108f628c9082847304346b14235846244aa0d9c28506a64dfc10b82d7092a0df40d98236846307fc1008108845f09b414181a1060d089614385e7067611ac6fc834c84470d2c1a489ce843b055403e9036843715cc8ad4219864e00bc5a9420f80fa00bc52e4203806e03c20fec4f723c104b63098601032204b20fcc353047907de33088d483c73ffc0f18fd483db029c23541df87860eb20edc3c3075500be2d9802e839b1294017407380e600ba0e5c3d3005d06c624d802e835f0f3c01741ad879a00ba0d2c3cb005d06661e4802e83270f1c0174191878a00ba0c7c3d7005d06361ea802e83130f44017407d8b5e00ba03dc07d00f504be87f812e82ff0cc41974167814e059a0bac01b132902262ce808882e714a401f416f83a64da20b6d29b007d05a61b5817282b3023c443413f8a2e13d414a8770824315cc0b04017802e07b2080c26f04f62fd2053c0a70201042e2088169036d0406080851d031e1a140858dd50a4a04fc09083830582041c255865b239e10f430286470bca06c2090c15905e2048413e830882430404292813f03fa0d9c12e827b024105660c78101027e09dc292810b0702015c0fe84c7070a05a40ac87f309310566140815882d31fcc21941598f661b6c0ab413f821604fc6ea860d0a3a1a1425591cf114a43d414d413f821604fc25581591baa18341c0851d0d0a1b8432d91cf087a0a6c281883b043a05a422e413f8216375430680d30535042e10a8275031e015a080cf97031e04040c14105a39e10f448b41018d0a1c7c257852705620294080859702160bdc3b140b189ca162c53e40a7895e14fa03bc10706da048c03b84b9072501de10780770d5223c2046c725007d01f62ab8fb108ce416a03dcfa520421194815405188fe120412a403380fa01e4010401f8d96047a00dc03f0036074c1ad8e69007e006c297844b007e006c21c843703a60d6c36f832f0b25006e028801f003617ec6fe913d274d006e01f801f0066006c046853101ca4dfc1ad86df014d00ce01f808d0a62007c06f80e500f5006e00f80e5011a00fc298801b01be05f4019807b806e01ea00dd37f03a60d6c36f801b0882064a046c03f003e0d6c195808d00fa020c09f408d807e06040b6807f8fce0c0a03dc03f06b604fc03f84dd0882248403d407f83a60d6c36f845d065e1bc411e406d920605d40a281491da101ae00d801701ad0146228806a803f05b40e9803f06b6007c02886fd00da03b429880c5011a0c0c05881a5222201fa058c01f00d637f40e9835b0e021bf401f806d0a6205b407680c5011a02c422e844121163cbc21f805106061c6c2fb817d074a1984082861702fe05bc04585011bf2387c44c417f8c2e255c0b7c0dd0d5a18bc7db8f85028a415a06ecef31d96051476a40b18bbe000c01f817d0082045c226801b0c6102360e9835b0e02177c0018dfd0dbe0234053c2ad046e123422c408d807e014440883012116074c1ad87010bbe000c01f86fd0e36014436f881505d2076c30b823105420b2c1b080a712ae2cbc04681f503d63b72053c27d04ea2c62046c957165e0b74877827317f901b600f806b03a60d6c38085df000617dc2f886fd007e01446fe816d0dbe)) (q (ReplayFast.packedGroup 6 0xc648ba81e48063007401d80c706f200c40098035007e015c1b7815108ee398414081b92629015e00e803b018e0de40188013006a47c41b2815708e500ee10a8525013a00740bd825d0062004c01a822100ae00740bd825d0062476c3b7882f0075015e1db82a906c9007602b85110062137c1298013006a00fc00e8869021500760188525067e00741298137006900c60448077014e00c41778013007e06dc669836f1c3e1152044c035006201dc17781830112101c434850e811300d4018807705de060c05a8359014e00fc04482d101220dc413a845f2662140c3bd8171211203f46b783f7263a0e5c0d84091806a00c403b82ef030602d41ac837f007e085408980bf019d022603b80a700620bbc00983831c0e0e6a03bc07702f600c401f8167006a02d41ac815f0026140c4348171012203f413a8551080e4c6c22f4031802600c417e801300620cd203bc01305d900c60098031007e029c270813b00ee0be4390817b1f76097431781c301d63b5c0fa830905b20c1c18d831109ea06d203bc01305f600d403b8217014e0e04097813b0b8621540c18381006a004c1ac80b5017e05d4136825e80ef143c01f85210db6004c203821309120e0c1688168802700d46f5818305ce05ec04480770296027c12e801300ee00fc3bd877f211220dc35081e5048a4a9c0ca409f80ee02240a5817b0246097404f8013006a00fc05480031c1e181404a80fd022a0e1c1c782a11f7d02a600985e5050610c204fc08900ee0bcc0bd825d023204d40d482f505ce0472044c38f013e0224173813b0a3a0dec03b803506a600c498587130b3e11f4242810901ca1a6a04fc08905ce04ec28e807706f600d41a980e9071e4c2c1bb871281130bcc17a837b00ee00c4173838f1ca6048c7dd8f9f0c5e022412481c301c63cca009c09f05e6027c00982e904a5004e01a80b9013e42a494382e905ee00d401881bf0392138409d80131f7610d43178fae813f01dc1238273042901de01a8353007e01dc05480d3081101de03b82f3006a054c01f807705ea1cac063812306f2085c018809f01aa3ad48478ed71f7607d41178308813f00d403b8379018e0b5c10b835310aa386484687fb0d861a6203bc03502a606f412940358a0a00d405b803f013e09e40f882f3048d00d62828077006a00c401f80c7017a1c8405384e102763efc7dd862523323f0205ec09d016e048c12e8077007e366426d81770ef64224756826a806b00d410a40b782f61412044c2110b620cc201ac26f013d00c60188201006900ee953801c806300ec04482ef011200ec0bd82f5016e0224352803b007e17b4368827902460d74018860e816f00d42ce922b001a475484e8089007600fc1a782f5232e244c8fc80b90175022601a859d0ae6171201dc03b029a0224175825302a60c12044c14d007600d42ce80891e6e35a4182403b860a053401d80350b3a46c40d0403b85f600d40e88855042e0c0c2ce85bd015604cc1654035817a02dc08880350306094c0cb814c806b044407080b70076039449580df017a05ec6af825d05ea0e3c6b680350476233c465813d05a5044607082ef016e00ec06f80bd03061adc0a640e1807602f407040b78076082c05b803b01c30fec2e540b7816e02f6105803a816f0c14352803b01c200fc27786d1016e177c310827104f20d742608031018e048c30540b7860a1b4436080b7007e02f417780a71196138409d90c71f7d02f6277825d048e09e4088834d09820de4063812304ed02de0bd830480ef0b14292403b807602dc18280b70076053401d818300ee0df40cb81a12236430a05bc0b705e201da05bc03b016e143405b8077007600fc05e8167060a04c41ae8285067504c601d803f00ee02f40b385ad05d209ec669838307ca127422f40bd80ee0df405b803b0b5a00fc098857302ca02f427590c70ffa094205ec5250bce06fc1748efb04f614942f3840707060f940d3832b0e960dd428b814701790596292828702220cec2ad834c826300ec18280b78076060c03b80b5125602dc1be81970342430c1858824816f00ec0c1807704fe00ec01f830d012101de01d8077016e060c17e8deb0a1902de01d8253014e01dc270813b029a170405b86d10daa3ed205bc131036209d411940778076094c03b825d032e059405b856f065902de12980a70276138401f822509a602dc3688f09060a08ac0f642258da23efa0cbc03f034202fc70b83370b6905960df825302ca15cc1974165837e094c270813b060a15cc103832d1f363efc112822906c501de3c9803b807e01dc1c38259018e048c16f803b02a2029c390813b1f3e3b5c17c81e905b100ee03b838704b2031c0bd825d02460b7c0cb803b02ca11ca0abc34b0db60a040ab91da82cb0bd40b2403b818e1a94053872100620bd423882f90075065e352803f036e065c390803105f20c2216fc17b04ba027413bc03f1cc2457c3bd908904d61f8c04f425980ee0bbc12c4135807e04d40db425980ee00fc13b80a70e42138409d8df105ea3e7c76b81e905f20c441878309060e096416c427780ee05ec1c782768507457c00e41a986120c7c0d4830e84ef052c12e82f509d2185c8098efd03d20be416f41a983520a0a0a5c03f036e09dc09ac151029612d203bc03f071e0e1c03b81e1004e15d47428135023a) (q (ReplayFast.packedGroup 6 0x167412b825b015607ec2f985cd054d01ae2208015021203ec8f583210652098c2ce82312455018e09b857300c604ec8cf813903aa110422e806b0b3a07142e3406b817e49d436581b1039a34e45e08a3b15d633641a3855a806304dc06d80150212008c012801100ca166401880630276467c09c81d506fa0b8c220826308ba087c4464031806201ac33380db002a04240118025002201942b980c503620734325817d0d8234e458d8aea806300c400a8023004a00441d181090ae6015c08b864b003204d48fa86c110ed014604580a8808b01140e581ad203d011677381911dd900c606d80150212008c012801100ca01b40e5862701b900460848573074a048400891b3033a072c0c88ec7028a3b3a012c015021215cc06d815f026e05dc0e4843d0b32018c055800909ce023c022802500220e8c8da82e105c60562012c15f026e10f4273808f00c61a240e388bf0281008e00a8051021200c401180251de9008e3688022806300540288109004a3ba406d803100cb165c0858573002a46ac07f8183085610143084051804a0054774906f0063189c7794025804a00c40c680650ac6036c033906f00120054101910320ae39dc310805120a9019601285630fa60602018c0db004a019c004906f002a396481d8621207215e4018806d02c210640dc85628063005481c8e5901b6019c004856301de01440184025802a04242b980e703320094800859d0402171a012c0db002a039c0cc809109c6000408480651e3e009402685730b2a186c81f80d700c603a47bf8177236604ec7ec82b7081a205c051878c81d305dc8cf40d7857601b42a2845b0ada40f2048c0150212039c0cc80db2216042c06b903908560244310840501aa480c81d40d7802a039c0cc910b1cae396420c81b901ae095422c84410339035e00a81132081024600a910b021615cc81c842b0026188420280d72076024487e40659cae07bc0f480012002019440740e7802a405407382b1021215cc07580e901ff00542cb85d32236157c09a812f02d2006477c40eb843603a6313902481cf0054316901481c7017c9254015826200541d3801501d6044408e803501d204c409980e301ce04847ec800f001a002407f80d30206043c96191ab08ae0bc40a0803e81ff418c310906081cf00540758111023a00d409b80e9026204cc07340e3802a03ac088811d006a04dc07481310266038c073c63702423f64007800d22720024273843d236600fa071c0eb023a04cc07180e70c423bf40d6903281cf3bec0d6903081c703a40998015026203ac01a8fd9001a002400781210362038c088813701a6040c08792c323560804273845705e21b040cb8265087a050404580dd035a05247bd4015843a015c0758111006a04dc07481310266474411090ad01ce0e2c21e8015001a06f489c801709ce442c07f800326fe4be410685f48443044408e8137026204cc11082250006034c1de83b9002a016c21e92c30dbe139a112c22904420892114c22120d508963129070844318ac310906c843b04cc01a80eb0039085e14485c2842b46ac2ce859704ca04f4608421380e249ac0c685b6842303bc1dd41f190be07c204bc261222100c604b80310422025c3688030812f047401d809704050676797806c812f034c89a4031913a00c2039cf1903263c9a011c11d0076015c109810922163f640908211004600f4300823b17520a440398075042a3c7c0008f7f2072067404b8782842b0ac40cc840f1e31084e08e803b0413039410488af221600dc7b8860104762ea414981931e32103c8114209823a00ec45782088423034c8d54209a06e00dc7b8862b0539080e10183272205080e4218005087a057c09b818709ce0a6c1d28161001a080a050d06520a6064481a4091826a02840484203826e06f40c3800f11210576085815d215d016e0af805a831f057c8d5818f12a507f60e489010301016e09b805a83eb07d40fe903b034a406a0fec189032640920fad057205206448224013859a004a0f8c2970025006600c801283db087400941e58f2e004a0e8c2ad0025073e101801283934eac00941c38472004a0dfcd63002506f60fe8012837308f400941418282004a0dbc527002506d614f8012835309a4009410d821a004a078c0f10025069e2ee80128343203400940a5814a004a059c0b30025028605080128197032c009405580aa004a0cbc8c700250656167801283071f6c0094181908e004a0bec2c9002503be077801282f7107400941778a46004a0bac607002505c6355801282d335e40094167a116004a0b2c6cf0025057e28c801282af129c00941518966004a0a6c4b10025052e2568012826f13dc00941358a36004a099c439002504c621b8012825f1c7c00941238a76004a08ec5390025044e2988012822314bc009410b89f2004a081c0d32361038628b8d2481a708fc1ee40cf8206250482440c78a5a004a05fc1cf002502f600985a309f24cbc2c6855e816f168410440b58026146407786bb020902a68319051032240ca04fcefd0c4e3bb204ec181002502461c082dc811335ac009407785ee0bcc396405782fa004a01fc8ef007e3a8476b403f8292051c7b7403b8a6e004a01ac535002500c60098537003b004c084842d0481004e00e817b04ba00ec00e8013006a00fc01881b70822) (ReplayFast.packedGroup 6 0x448ec8087005a089c36487570eba1e2401881911ffe078c7d28249025100c600a87bd24ae411a012c015034a062480f40238012005406f8011001600748ec824d01ca23ec0378023044e0fa2011c5670ada416200fc009002200748ec801f01ee008c0048037002a03940098e0d003e007408986d70cba195c31f80110af21354102812b0bbe04d402b809d0bb60094178803119a630fc8bb8a1480631be401883850f6a42243748c67194e34ec51e8aed020e113a012cb5716622d544dd836910a1007e0048015006e037c00880e5002638342bc84d5040a002c0958113026a142c02b809d003a007c2aa8301004a075c01983230c1208dc01c85db1a4a00645984039803a06c46b381b1001200448ec801d002a028401c858520b9007e0048079006e04ac00a80130022037c04e8045027601ac01e811b02ea007a022c1e1001200dc095801501ca004c706857909aa081408981350a16037c02b809d006605d487980970876160c08c8045002200e4666404580220a5401c898515bd00ce0048037006500e600e8015001200448ec824d03623cac5d1900c804349242cf802080330a5488940138012004c01b8019006704ac010c00901be0274132801f036200847a38bf2803f0044132801e80630cfc19e8a3c8043002406f826500ae06c47a389df0a662a0a00cc0150166042c0c180090022476400e801303ea0064002803701be039402b809d0062177c2bc84190006139c220843f004202b42f9805f0d7a16aa010c5ff0bae024c010805f04ca0192018c01d002a0aca009c019002a002400891d9006e037c072810b006202141f680330a12004c96f802100c600e40c190bd217e185c30880bd0b3e098417890b1027600f406688ab008900e600a800901ca00448ec8067047604b401c406f80e63c7a01cc011001201b402b89cf052a1d0c304809d00e200540ff806b051601bc01c8bb480df05a438682e50232053c3b2876701321edc97f8a7480db06c40e68bc080d704ec06682fc80cf005400480e50a12019a031c01500120394019850900c6019e2c082048067002401883ed006e021400280e501be005420c8255088200cc05681f7233205a430b40638022027400480e523b2005411d812d172d01460d881cd19b101160968bb480731f3c6fc8a768063002402f86090032037c0858011002a00c40c1861700722b241be80d08073002402f805d01be10ec01c803d801200448ec801d004500e60088adf001201e402b809d0022038401c8f0b013a004470e827d19b500e659880f913760cf44c240318012017c02e807901be027400887430062185c21d8300806300443a1800900be017403c809d0e1a009618185f90601008e00a807b0c5e093a00ec009003a165c45780150216086c0c190f3217e0c4a00ec009003a047a00fc01f1e8e0734690401f8022304200ec009115e00440858039006e038c00a8183004609940318009006e038c008801d0842007c0118265002a06c4541812502d5008e06f8008803f002406f824300120054457810b0306004401c803701c63d1c36881b100a1007600488af003a135400f91fa803b002445780190da2047a008c00902be0074457891f087a0fb400281b9002204142678405004500760af8009003a073c00c8005006e02740858015123e10f40b383a1010a0fb4273815d0d8e07f412a84050d120bf48a28025011202dc1594025906201da00ec15f00ae002401b843d123e02140cd81bf001200dc0af843d123e001400883a507da0ad2008c15f123e00dc0ae81fd0d12439a004c011004a4e3c00a800901da00f403383a1006204dc00e81830e7a06c40228597058e42fc30b856507d62b2409d824f0c5a0ac2022c031002a00240d88011004a4e3c02280ed007a019c1d0873d003a074405c809500ae027403582650b3a171c0e2813b024e0aea035c0b108464dbc3bd8739075209d460b4045802a0024076803d00ce02e4022406784063f640844045802a0024076873d003a074404a8057013a334c5cb85eb142500c6008809d199a004400a800901da04dc00e81830fae015c01e80251fb202e404a827b139e079c4748b78804b005400480ed00221cf4012401d8022005400480ed0e7a0074012c109215a0aca00ec011002a4e3c00e804520823bd40cc9026803b00449c78015001203b401e8fd90ae6044c10d8005003a02bc012821707fe0992012c011004a00c410d80150012044c076803d1fb202e42b98057013a46ac15e855303ba0196045850112ae0a546fc4031802a0024076803d1fb202e404e81b1039a04045e04025802a0024076803d1fb2044c002801d015e00449c7813b00de16748d5401d82b611042134011802a0024076815f087a004405a818e8023001400e8187084e080a004c01501b6004483780670012080c881856302be001484184190565008e2cc888c8023036c00a8109004600940088065026e00c40d881cd1a42060c031c6d100a100c6018809d00ae036c011801502120094008806500c60e8c33080d500d603d403682a3019a06c40e68d210b720bea036c015013a015c06d81090ae6008c012801107461984032803100c6033406a806b01ea116c7f4806d08820c9405581fb0be6095416d8113011e051c04f408f9f363e9c7cf8ed71be237b40cf8fc280db)))) (q (q (ReplayFast.packedGroup 6 0x1e004847b000d00160048151018e19d410d8005089246ac00581570b5a005403580010556188418b400b87b6034a003c03b00150006009800907f6008400a801301ca0024041801120824124792801f000e00cc027901f0b76161c0ef87c3221236ec0008fdd0089007e009800907c600540089049203e161c00980e51e4a0084034900703d62e8a008c021002a004c0728009010600d43178f2d010e0044816805300d2007c80781db049248ca010c0df004600847af402380260fec0044021802a037c3178f58803f160c2ca9107201d004e1fc800b003e004c006401f80160174002815101be00dc22883ed003215cc0ec81390276027422480c721820a3c0b2821b042a030c031813d03ca2fcc60a801f1831004e02e8020801f004c007803e802704242b990410c4e418c01c862d20c1003e08485730012051c0a48007001e3e0480f80491ee649cc02688f70025003e0a38007029204242b98009021a3dcc0118f7d1ef2013431381e90096003c7bb82070f160abc0da402382123dcc02b809d01e6010493980ef08b6045c013813b02e60ba4011404b9f1a00e47c5404980123e048278f7324e600e4803910f0096414201fc1090ae63bb404f862d1df600e601c81d3021616d201cc123026a446a01ac033038618bc019800b000e41748168463010602745a5827d199900ce1f1800a80430054108400b80160044004803700aa01e48c2806c80230064024400d80da0022005c009006a004400685ad001603bc1dc400d802216b4004800d0b5a002c2d08eed0c463bf2008c009000e004477b80390b3a166c2cc8edf1dce00cc23382b90042078402c403980223bdc98b800880230024008845324d500460088199000e00242298151028600e47be4011801200362298212800f001c00a8fae800f10b4030800d029a3ed403888af0ae60f8401f862708b649cc7e0808f000e08d2006c061001a3eec0c6819303123b5c7d380111f6900360308def1be622bc0068ed703323e9a030c39700e601d47d381991dae082c030407580e60e5c21680ef271d01ce1cb8fbb031a064c76b8fa7091e188c7e040718c5e3eea037c179188901b60028449004200d4063803b001600dc03c83ed0186033a02cc6bf23be0162035c03b0011019e0ca87b480cb05fc0fc406384ca0df4237406187f601560108008808701440ab833925fe1ecc028815f262600241b38055002a346c516804311d237dc00d809509722ea414680c501da020c13c8b4880ab014400a81a1014e015c451805506ce017c51687f31a39017e97f87b30a2e421c889854714fe385464640559422332c0658cc880a3330470f8d00808f05340b44045828a3e02021d1951a3900e62cd91aa805700e44b28d25199a348c56f802b145d00e601c8cd51eea2ae201cc01f1a62381c573401f9eea030419f8ae4803300540774007800e007c92381d0800f007c00c8333003e491c36086d1000d00764cb8a5f14ae202c5254007800e054400e85c120c20fec1f088eb1df640c40e08ffa8033054400e80a5013a007c304803900ae006418a80450531006602185170031010e6988295007a389c37640398c12010c6698057044625d415f8eb2805328f44d784431491007e0a8801d07f61b440a88051026e007c365845c803f054400e8597014a185c02a80bb00be16f42e0845b003e14f46b4401f82a2005400e839f0b8200e406d805702e21e2c3608029002a011c00f8efa808f051c023906107e2003c7f84029802a3f147cd8fa71dae16447d781ef00524baa02fc15107c20072028c151002a1b4408640458a2e226a01ec4f509e228b201cc23b092a47da019d03520a6066477f40318cc603f40b3402f82a202ca016c43f0c6a06d2012c15f0296048a005c02d001600940cc8ef6805b412480f81af1dd900960c9800a804305440a685cb0076054404e802106060c041d08449004a031c00a814d026e0014016937f0f8e06cc15281a90c2e0aca016c14d02a2008401d809d000a114c22880c7002a23ac116831d054a033a012c09d0042031c0a8814d0172114422988eb045a001418e80d880472d3c5978a591c0e2d2a010c03b013a05440ab814d092600840118025005e01f459a4025829a054400a802100760fca011c057013a008c2e58057002a41240f6827d0432083c29989be80470c0c3f3827d004900860a681570042008c13e805702aa00964718b431bf2295a011c151029a172c04e80150926008c59a81ed1659008e04e8151029a172c01d815700ea05540178cc3156e049477b85551f7500860a8803b013a01fa00fc62d1dd9004e000800f805215ac3c280c8801b210c0af82c101e2003c00683bd083e152c22b81a68023018401b81f0801740b40c68ee6801300540048037003a002c1d2889d026e00440918135217a0892008c009002a002c00891d904120044004800b0362015c00a8137113a442c8ec809d01ca04b411d89cf173229bc036818303a22f1409f8bc2801710340048011006e0054072801309aa04d47068579040a04ac00f800b004a008401140258016007c3338013026a015c04e8011036207340288aeb147615c469c400b803e002400a803701be004407280131c1a15e426a8205001604ac089801d23b2093420680f70d72008c012802d05fe3c82016c01d0012) (q (ReplayFast.packedGroup 5 0x20fc04a801f0012317a00fc005029600540b4800326fe092a004c005029600540b4800d00b62eec21e813702be00340324007803e005c04e80150012000419e801725fe1ecc00680050296057c04e80570046010c98986df000a052c0af800d18ae10f48a28663036a177c2bc8003000e1162011c01b00020cf497f87b50e720d9c04d87e5107e06140188b80803f005c0008367067a00540d080a704fa007c17b80250046026c41f8c74804b005c00a81a1014e09f400f82f700020d9c19e800d013a1fcc440805f18ad008e000800d013a017c68e401f8002003400f8b5f01362d1a00fc001003b0cf403392fe802f005c00e801e80432c841758b28803f007c00b8001067a0274396801b1bf209ec000800d178a026c5d4401f802e00041b3833d1bf2007c00d802101360b52010c001001a027402887e718a1007e000833d001a37e400f809b1a010076000833d1bf2008400e801e8043000419e800d1bf2027404d908700a2323c1758c50803f00041b3800d1a22220469d401d80020d9c006801b02da007416a8d10803b00041b3800d04f62ecc6c08b80802f00041b3833d001a37e400b88811a01005e000833d001a37e400b800f06ce343c3f2883f1786319c174815316aa09cc60f4017801e000419e8005002a04dc0a681831bf2348c000833d25fe1ed40068df906ce027413d87f311022eac2098c50801f001400a804680131cb40774001801200140a6800d00ae005400e801f03a206840b6802f011a195c06984d5000206d400b83c1001d007e0068ad3003a008c00f802122da1ed439c8369067a030400d827b107e0614537803114c9008e002814d002a00740b4801b0bc6007a010c01d003607cc00f401d826e0054002809d003a00843968025013a015c0158ae280432b9400f800d15a61a840c5882d020e1d3413e8dd100422a3c1788a4e80430bdc1758a50803b007c0108931000a053400680210666005409b81350246007c02b860501fa041c13e8275003a132401181ab152d008e0028083001a05343018015017e0acc2d2802d0ae608041334021800a053400a81370306007c006802115b22b6c8ca8a9502a609d45404021803e0cf400684f3004203f40c5816300461ce43bb8a9f0f6a20b40a991670c85008600f802100462a7c0a982751515008e006883f06a20b0c13e808114bd008600f800d0bca1a847078605105a0254083874d04fa374413a8021149e2a3c0408a788043003408a81530346293200fc09d1571004e04e8a128023015c4d7875504ea27e40a989e6801b0e5c002400b80ae28ba004c057134d001e00d899302dd001600380050019) (ReplayFast.packedGroup 4 0x1824010927713cd001e001800a800b001c00b8004800f027400380050dce1cb400c40058006015c002827b139e006c0044005800e1ecc0078011000a052c0af80030002027402b80150e5a2924086881e8023006c02b80030829003e00087b3210a4dbc0018057147a006c20a40078006000402b8007001e007451e8df926de0a5484287b30021007600380178006003402b80170f661ed484290891d0616fa003c00300ae0054002814b02d2001c13d89cf0022005e24b80008013000402b895e800f0054002814b02d2000c00680570f6a422451a8e831445000e0048003000e0004006809d19823354279837502f23dd49ce8cd319a205b461e40098006001c000800d013a001400a800f19a60d2c6608137029a060c6688d6f101646544118b97187a42140a9933117e5000e0018007001a02746604003801204d4003800d013a001400a8ccd0296029c0b48cd119a646542f2880b187a000c7078b97026e10f402d809500c900260038017022600ec004801d00020034003809d00ae006c66a843d103e1dbc0dd401d800e0004006809d19a61cb400e8ccb031603f408381b700dd00760658000802f001c00a80ef001302746664007802e000400e8005002e052c00a800702d20034683800106ce001400b814b002a001c0b487e50ce6))) (q (ReplayFast.packedGroup 2 0x421c1b384f10bca0e444f882eb1405002602b8015000a001c0d080031469001e002800300ae005c13d89cf0036001c19c89f905ee09f44e0400780ae000c000800704f6273c00d8515002e0014004817b16fa282a004c001000e4dbc3bf883700ae000c13d89cf0036005c0028029082e10a470f827d04ea) (q (ReplayFast.packedGroup 1 0x3402b8367000a001c0538009001628b401e827d0bca0e444e182f713f5002e004833f000a001c0538001001a027402f800100120cfc02b80050006) (ReplayFast.packedGroup 0 0x2b80010006004a000c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35998 : (runProg 6 (evenMask 217) (s35998,get4 s35998 0) p35998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h56 h64 h72 h76 h79 h80 h88 h92 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,Z7605,(R u1 Z3 1)⟩,⟨(R u92 Z1024 92),Z5129,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1869,(R (R Z5543 u39 39) u103 103),Z1869,Z1869⟩,⟨(R Z2783 u120 120),Z6374,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z183,(R Z4206 u79 79),Z183,Z183⟩,⟨(R u29 Z1255 29),(R Z5226 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2233,Z5662,Z2233,Z2233⟩,⟨Z3029,Z6644,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z462 12),Z4446,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5315,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z5790 u39 39) u103 103),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3209,Z6901,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4690,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1594 93),Z5442,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6050,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3467,(R Z7271 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3868,Z7776,(R (R u65 Z34 65) u97 97)⟩,⟨Z1095,Z5156,Z1095,Z1095⟩,⟨(R u98 Z1963 98),Z5578,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6426,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4247 u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u92 Z1335 92),(R Z5246 u79 79),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u12 Z2260 12),(R (R Z5686 u39 39) u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3050,Z6678,Z3050,Z3050⟩⟩,⟨⟨(R u12 Z517 12),Z4511,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1489 93),Z5350,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2456 u64 64),(R (R Z5825 u39 39) u103 103),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3297,Z7010,Z3297,Z3297⟩⟩,⟨⟨Z908,(R Z5062 u79 79),Z908,Z908⟩,⟨(R u106 (R u98 Z1755 98) 106),(R (R Z5465 u39 39) u103 103),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u113 Z2613 113),(R Z6100 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3569,Z7362,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4126,(R Z7802 u64 64),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1147 u88 88),Z5184,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5603,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2947,Z6576,Z2947,Z2947⟩⟩,⟨⟨Z293,Z4314,Z293,Z293⟩,⟨(R Z1384 u28 28),(R Z5266 u79 79),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2303 45),(R (R Z5717 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u92 Z3087 92),Z6715,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z564 u79 79),Z4555,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1505 29),Z5381,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2493 49),Z5868,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3325,Z7091,Z3325,Z3325⟩⟩,⟨⟨Z960,Z5086,Z960,Z960⟩,⟨(R (R Z1817 u97 97) u103 103),Z5496,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2674,(R Z6168 u64 64),Z2674,Z2674⟩,⟨Z3642,(R Z7394 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4159 u39 39) u103 103),(R Z7826 u64 64),(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),(R Z5207 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2197,(R (R Z5631 u39 39) u103 103),Z2197,Z2197⟩,⟨Z2990,Z6610,Z2990,Z2990⟩⟩,⟨⟨(R u72 Z386 72),Z4367,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1405,(R (R (R Z5287 u39 39) u79 79) u103 103),Z1405,Z1405⟩,⟨(R u109 Z2324 109),Z5746,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6848,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),Z4618,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1553,Z5418,Z1553,Z1553⟩,⟨Z2522,Z6006,Z2522,Z2522⟩,⟨Z3384,Z7165,Z3384,Z3384⟩⟩,⟨⟨Z989,Z5109,Z989,Z989⟩,⟨(R u98 Z1847 98),Z5520,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u56 Z2736 56),Z6264,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3735,Z7541,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3830,Z7612,(R u1 Z8 1)⟩,⟨Z1031,Z5135,Z1031,Z1031⟩,⟨(R u109 Z1917 109),Z5553,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,Z6384,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z200 1),(R Z4215 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1287 93),(R Z5232 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2237,Z5669,Z2237,Z2237⟩,⟨Z3033,(R Z6652 u64 64),Z3033,Z3033⟩⟩,⟨⟨Z476,Z4462,Z476,Z476⟩,⟨(R u29 Z1471 29),(R (R Z5319 u39 39) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2365 109),(R (R Z5795 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3242,(R Z6931 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4706,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5448,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u49 Z2579 49),Z6074,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,Z7285,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,Z7783,(R u1 Z38 1)⟩,⟨(R u24 Z1108 24),Z5162,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u98 Z1969 98),Z5586,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u56 Z2852 56),Z6434,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4255,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u92 Z1345 92),(R (R (R Z5250 u39 39) u79 79) u103 103),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u106 Z2270 106),Z5697,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3055,(R Z6686 u64 64),Z3055,Z3055⟩⟩,⟨⟨Z524,(R (R Z4522 u39 39) u103 103),Z524,Z524⟩,⟨(R u93 Z1493 93),Z5361,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5830 u39 39) u103 103),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3306,Z7017,Z3306,Z3306⟩⟩,⟨⟨Z926,(R Z5067 u79 79),Z926,Z926⟩,⟨(R Z1787 u39 39),(R (R Z5473 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2617 113),Z6134,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3578,Z7370,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4134,(R Z7807 u64 64),(R u1 Z90 1)⟩,⟨(R u24 Z1154 24),Z5192,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5611,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z2973,Z6584,Z2973,Z2973⟩⟩,⟨⟨Z317,Z4323,Z317,Z317⟩,⟨(R u92 Z1390 92),(R Z5271 u79 79),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2312 45),Z5723,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3092,Z6756,Z3092,Z3092⟩⟩,⟨⟨(R u12 Z580 12),Z4578,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1509 29),Z5389,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z5958,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R Z7106 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z969,Z5090,Z969,Z969⟩,⟨Z1825,Z5501,Z1825,Z1825⟩,⟨Z2678,Z6198,Z2678,Z2678⟩,⟨Z3651,Z7493,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4178,Z7835,(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),(R Z5211 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2210,Z5642,Z2210,Z2210⟩,⟨Z3000,Z6618,Z3000,Z3000⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4386,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u92 Z1441 92),(R Z5298 u79 79),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2329,Z5760,Z2329,Z2329⟩,⟨(R Z3180 u64 64),Z6856,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4627 u39 39) u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1557 29),Z5425,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),Z6014,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3436,Z7180,Z3436,Z3436⟩⟩,⟨⟨(R u24 Z995 24),Z5114,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1851,Z5527,Z1851,Z1851⟩,⟨(R u56 Z2750 56),Z6278,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3758,(R Z7545 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7625,(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z5139,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1945 u34 34),(R (R Z5560 u39 39) u103 103),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6398 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4222 u39 39) u79 79) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,(R Z5236 u79 79),Z1304,Z1304⟩,⟨Z2241,Z5675,Z2241,Z2241⟩,⟨Z3038,Z6660,Z3038,Z3038⟩⟩,⟨⟨Z502,Z4470,Z502,Z502⟩,⟨(R u29 Z1476 29),Z5325,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),Z5806,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3259,Z6952,Z3259,Z3259⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4727,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5453,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z6082,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3503,Z7311,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R Z7790 u64 64),(R u65 Z62 65)⟩,⟨Z1128,(R (R Z5167 u39 39) u103 103),Z1128,Z1128⟩,⟨(R u56 Z2044 56),Z5592,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6442,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),Z4266,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u92 Z1349 92),(R Z5256 u79 79),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u106 Z2279 106),Z5705,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6694,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z531,Z4534,Z531,Z531⟩,⟨(R u93 Z1497 93),Z5367,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2471 80),(R (R Z5837 u39 39) u103 103),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3314 u120 120),Z7054,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z931,(R Z5072 u79 79),Z931,Z931⟩,⟨Z1799,Z5479,Z1799,Z1799⟩,⟨(R u56 Z2646 56),Z6146,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3613,Z7377,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4142,(R Z7814 u64 64),(R u1 Z100 1)⟩,⟨Z1161,(R Z5196 u79 79),Z1161,Z1161⟩,⟨(R u106 (R u98 Z2176 98) 106),Z5619,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨Z2979,Z6594,Z2979,Z2979⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4337 u39 39) u103 103),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u92 Z1394 92),(R Z5276 u79 79),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2316 109),(R (R Z5729 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u92 Z3096 92),Z6771,(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4587,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1530 93),Z5403,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2510 113),Z5978,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R Z7144 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z979,Z5096,Z979,Z979⟩,⟨Z1835,Z5508,Z1835,Z1835⟩,⟨(R u49 Z2682 49),Z6212,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3677,Z7531,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,Z4187,(R Z7845 u64 64),Z141⟩,⟨(R u24 Z1206 24),(R Z5217 u79 79),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2215,Z5650,Z2215,Z2215⟩,⟨Z3009,(R Z6626 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z408 1),Z4414,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1448 92),(R Z5304 u79 79),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2337 45),(R (R Z5766 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3195,Z6864,Z3195,Z3195⟩⟩,⟨⟨Z722,(R (R Z4639 u39 39) u103 103),Z722,Z722⟩,⟨(R u29 Z1567 29),Z5432,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),(R Z6026 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,Z7206,Z3452,Z3452⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z5119 u39 39) u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u98 Z1855 98),Z5533,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2769,(R Z6291 u64 64),Z2769,Z2769⟩,⟨Z3762,(R Z7551 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,Z7771,(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z5145,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1956 98),(R (R Z5565 u39 39) u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6418,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z264,(R Z4235 u79 79),Z264,Z264⟩,⟨(R Z1328 u28 28),(R Z5241 u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u12 Z2249 12),(R (R Z5681 u39 39) u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3046,(R Z6670 u64 64),Z3046,Z3046⟩⟩,⟨⟨Z512,Z4502,Z512,Z512⟩,⟨(R u93 Z1485 93),(R (R Z5332 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z5814,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3291,Z7002,Z3291,Z3291⟩⟩,⟨⟨Z894,(R Z5058 u79 79),Z894,Z894⟩,⟨(R u98 Z1750 98),Z5458,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2603 113),Z6090,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3517,Z7318,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7798,(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z5178,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2074 72),Z5597,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2934 113),Z6570,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4294,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1380,(R (R (R Z5260 u39 39) u79 79) u103 103),Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z5711,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u92 Z3082 92),(R Z6706 u64 64),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4546,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1501 29),(R (R Z5374 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2481 80),Z5861,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3318,Z7087,Z3318,Z3318⟩⟩,⟨⟨Z936,(R (R Z5080 u39 39) u103 103),Z936,Z936⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5485 u39 39) u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2663,Z6156,Z2663,Z2663⟩,⟨Z3617,Z7386,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4150,Z7820,(R u1 Z104 1)⟩,⟨Z1187,(R (R (R Z5200 u39 39) u79 79) u103 103),Z1187,Z1187⟩,⟨(R u106 (R u98 Z2180 98) 106),(R (R Z5626 u39 39) u103 103),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z2985,Z6604,Z2985,Z2985⟩⟩,⟨⟨(R u72 Z380 72),Z4358,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1401,(R Z5282 u79 79),Z1401,Z1401⟩,⟨(R u109 Z2320 109),Z5740,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3105,Z6798,Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4602,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),Z5409,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z5998,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3373,(R Z7151 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z984,Z5102,Z984,Z984⟩,⟨(R Z1839 u34 34),(R (R Z5513 u39 39) u103 103),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2719 113),Z6238,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3719,Z7537,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4198 u79 79),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5222 u79 79),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2223,(R (R Z5655 u39 39) u103 103),Z2223,Z2223⟩,⟨Z3018,Z6634,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4437 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 Z1457 92),(R Z5311 u79 79),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2357 109),Z5780,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3205,Z6876,Z3205,Z3205⟩⟩,⟨⟨(R Z748 u16 16),Z4682,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),Z5437,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6036,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3460,(R Z7226 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u92 Z1017 92),Z5125,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u98 Z1859 98),Z5539,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2779,Z6366,Z2779,Z2779⟩,⟨Z3771,Z7559,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,Z7606,(R u1 Z4 1)⟩,⟨Z1025,(R (R Z5130 u39 39) u103 103),Z1025,Z1025⟩,⟨Z1871,Z5548,Z1871,Z1871⟩,⟨(R Z2784 u120 120),Z6378,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4210 u79 79),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1278,(R (R (R Z5227 u39 39) u79 79) u103 103),Z1278,Z1278⟩,⟨Z2234,(R (R Z5664 u39 39) u103 103),Z2234,Z2234⟩,⟨Z3030,Z6648,Z3030,Z3030⟩⟩,⟨⟨Z465,Z4447,Z465,Z465⟩,⟨(R u92 (R Z1465 u76 76) 92),Z5316,(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z5791 u39 39) u103 103),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R Z3233 u64 64),Z6910,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4691,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨Z2575,Z6066,Z2575,Z2575⟩,⟨Z3488,(R Z7277 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z7777,Z35⟩,⟨(R u24 Z1096 24),(R (R Z5157 u39 39) u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1966,Z5579,Z1966,Z1966⟩,⟨(R u56 Z2846 56),Z6428,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4250 u79 79),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u92 Z1336 92),(R Z5247 u79 79),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u12 Z2261 12),Z5693,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3051,Z6680,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z518 12),Z4514,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1490 93),(R (R Z5355 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2457 u16 16),(R (R Z5826 u39 39) u103 103),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3300,Z7011,Z3300,Z3300⟩⟩,⟨⟨Z920,(R Z5063 u79 79),Z920,Z920⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5467,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u113 Z2614 113),Z6106,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,Z7363,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4127,Z7803,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1148,Z5186,Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z5606,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2957,Z6578,Z2957,Z2957⟩⟩,⟨⟨Z298,Z4317,Z298,Z298⟩,⟨(R Z1385 u28 28),(R Z5267 u79 79),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2304 45),Z5719,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u92 Z3088 92),Z6724,(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4559 u39 39) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1506 29),Z5384,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2494 49),Z5872,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3327,(R Z7094 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z962,Z5087,Z962,Z962⟩,⟨Z1818,Z5497,Z1818,Z1818⟩,⟨(R Z2675 u120 120),Z6170,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3644,(R Z7396 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4166,(R Z7829 u64 64),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),(R Z5208 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2198,Z5638,Z2198,Z2198⟩,⟨(R u106 Z2991 106),Z6612,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4369,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1406,(R (R (R Z5289 u39 39) u79 79) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z5750,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6849,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),Z4619,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z5419,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),Z6008,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3385,(R Z7169 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u24 Z990 24),Z5110,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u98 Z1848 98),Z5523,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2742,Z6270,Z2742,Z2742⟩,⟨Z3739,Z7542,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3842,Z7614,(R u1 Z18 1)⟩,⟨(R u92 Z1035 92),Z5136,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5554,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u56 Z2796 56),Z6386,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4217 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R Z5233 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2238,Z5671,Z2238,Z2238⟩,⟨Z3034,Z6654,Z3034,Z3034⟩⟩,⟨⟨Z491,Z4463,Z491,Z491⟩,⟨(R u29 Z1472 29),Z5321,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,Z5802,Z2382,Z2382⟩,⟨Z3245,Z6946,Z3245,Z3245⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4722,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1645 92),Z5449,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2586 49),Z6076,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3498,(R Z7286 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,Z7785,(R u1 Z40 1)⟩,⟨(R u24 Z1111 24),Z5163,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1974,Z5587,Z1974,Z1974⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6436,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z282,Z4258,Z282,Z282⟩,⟨(R u92 Z1346 92),(R Z5252 u79 79),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u106 Z2271 106),Z5699,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3060,(R Z6688 u64 64),Z3060,Z3060⟩⟩,⟨⟨Z525,(R (R Z4523 u39 39) u103 103),Z525,Z525⟩,⟨(R u93 Z1494 93),Z5362,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5831 u39 39) u103 103),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3311 u120 120),(R Z7021 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z927,(R Z5068 u79 79),Z927,Z927⟩,⟨(R Z1788 u39 39),Z5475,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2626,Z6138,Z2626,Z2626⟩,⟨Z3589,Z7373,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4135,Z7808,(R u1 Z91 1)⟩,⟨(R u24 Z1155 24),(R Z5193 u79 79),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5612,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u106 Z2975 106),Z6586,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R Z321 u8 8),Z4326,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u92 Z1391 92),(R Z5272 u79 79),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2313 109),Z5724,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u92 Z3093 92),Z6760,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4582,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1510 29),(R (R Z5391 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),Z5962,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,Z7137,Z3337,Z3337⟩⟩,⟨⟨Z970,Z5092,Z970,Z970⟩,⟨Z1826,Z5502,Z1826,Z1826⟩,⟨(R Z2679 u120 120),Z6200,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3656,Z7494,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4179,(R Z7836 u64 64),(R u65 Z129 65)⟩,⟨Z1200,(R Z5213 u79 79),Z1200,Z1200⟩,⟨Z2211,Z5644,Z2211,Z2211⟩,⟨Z3004,Z6620,Z3004,Z3004⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4390 u39 39) u103 103),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u92 Z1443 92),(R Z5300 u79 79),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 Z2331 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3181 u64 64),Z6857,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4630 u39 39) u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1564 29),Z5426,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z6016,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3437,Z7181,Z3437,Z3437⟩⟩,⟨⟨(R u24 Z996 24),Z5115,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1852,Z5529,Z1852,Z1852⟩,⟨Z2751,Z6280,Z2751,Z2751⟩,⟨Z3759,Z7546,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3855,(R Z7629 u64 64),(R u65 Z22 65)⟩,⟨(R u29 Z1050 29),(R (R Z5140 u39 39) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1946 u34 34),(R (R Z5561 u39 39) u103 103),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2835 u120 120),(R Z6400 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z244,(R (R (R Z4223 u39 39) u79 79) u103 103),Z244,Z244⟩,⟨Z1307,(R Z5237 u79 79),Z1307,Z1307⟩,⟨Z2242,Z5677,Z2242,Z2242⟩,⟨Z3042,Z6662,Z3042,Z3042⟩⟩,⟨⟨(R u106 Z503 106),Z4479,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1477 29),Z5326,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),Z5808,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3260,Z6953,Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4730,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5454,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),Z6084,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3505,Z7312,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R Z7793 u64 64),(R u65 Z63 65)⟩,⟨Z1139,(R (R Z5169 u39 39) u103 103),Z1139,Z1139⟩,⟨(R u56 Z2047 56),Z5593,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u49 Z2895 49),Z6444,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z286 72),Z4274,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1350,(R Z5257 u79 79),Z1350,Z1350⟩,⟨(R u106 Z2280 106),Z5706,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6696,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z554,Z4535,Z554,Z554⟩,⟨(R u93 Z1498 93),Z5368,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2477 80),Z5854,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3315 u120 120),(R Z7067 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z932,Z5073,Z932,Z932⟩,⟨Z1800,Z5480,Z1800,Z1800⟩,⟨(R u56 Z2647 56),Z6148,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3614,Z7379,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4143,(R Z7817 u64 64),(R u1 Z101 1)⟩,⟨Z1164,(R Z5197 u79 79),Z1164,Z1164⟩,⟨(R u106 (R u98 Z2177 98) 106),Z5622,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨(R u106 Z2982 106),(R Z6598 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4338 u39 39) u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u92 Z1395 92),(R (R (R Z5277 u39 39) u79 79) u103 103),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2317 109),(R (R Z5730 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u92 Z3097 92),Z6772,(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨Z618,(R (R Z4591 u39 39) u103 103),Z618,Z618⟩,⟨(R u93 Z1531 93),Z5405,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z5980,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,Z7145,Z3357,Z3357⟩⟩,⟨⟨Z980,Z5097,Z980,Z980⟩,⟨Z1836,Z5509,Z1836,Z1836⟩,⟨(R u113 Z2708 113),Z6214,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3679,Z7532,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4190 u79 79),Z7846,(R u12 Z150 12)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5219 u79 79),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2218,Z5651,Z2218,Z2218⟩,⟨Z3011,(R Z6628 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z434 65),Z4422,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1450 92),(R Z5305 u79 79),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2338 45),(R (R Z5767 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3197,Z6865,Z3197,Z3197⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4642 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1568 29),Z5433,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6028 u64 64),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3454,Z7207,Z3454,Z3454⟩⟩,⟨⟨Z1005,Z5121,Z1005,Z1005⟩,⟨(R u98 Z1856 98),(R (R Z5534 u39 39) u103 103),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2770,(R Z6292 u64 64),Z2770,Z2770⟩,⟨Z3763,Z7553,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,Z7772,(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z5146,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1957 98),Z5572,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2839 u103 103),Z6420,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z265,(R Z4242 u79 79),Z265,Z265⟩,⟨(R Z1329 u28 28),(R Z5242 u79 79),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u12 Z2251 12),(R (R Z5682 u39 39) u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3047,(R Z6672 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u12 Z513 12),Z4506,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1486 93),Z5334,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),Z5815,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3293,Z7003,Z3293,Z3293⟩⟩,⟨⟨Z904,(R Z5059 u79 79),Z904,Z904⟩,⟨(R u98 Z1751 98),Z5459,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2604 113),Z6092,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3559,(R Z7319 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3963,Z7799,(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z5180,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5599,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2939 113),Z6571,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z290,Z4302,Z290,Z290⟩,⟨(R Z1381 u28 28),(R Z5262 u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2298 45),Z5712,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3083,(R Z6708 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4547,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),Z5376,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2482,Z5862,Z2482,Z2482⟩,⟨Z3319,Z7088,Z3319,Z3319⟩⟩,⟨⟨Z941,Z5082,Z941,Z941⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5486 u39 39) u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2664,Z6158,Z2664,Z2664⟩,⟨Z3618,(R Z7387 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4151,Z7821,(R u65 Z115 65)⟩,⟨Z1191,(R Z5203 u79 79),Z1191,Z1191⟩,⟨(R u106 (R u98 Z2182 98) 106),(R (R Z5627 u39 39) u103 103),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u106 Z2986 106),Z6606,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4362,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1402,(R Z5283 u79 79),Z1402,Z1402⟩,⟨(R u109 Z2321 109),Z5742,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6805 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4611,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z5410,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),Z6000,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,Z7152,Z3375,Z3375⟩⟩,⟨⟨Z985,Z5103,Z985,Z985⟩,⟨(R Z1844 u34 34),Z5515,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2726 113),Z6242,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3722,(R Z7538 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4199 u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5223 u79 79),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2224,Z5657,Z2224,Z2224⟩,⟨Z3023,Z6636,Z3023,Z3023⟩⟩,⟨⟨Z455,(R (R Z4438 u39 39) u103 103),Z455,Z455⟩,⟨(R u92 (R Z1460 u76 76) 92),(R Z5312 u79 79),(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u109 Z2358 109),Z5782,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3206,(R Z6877 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4683,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1583 93),Z5438,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),Z6038,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,Z7261,Z3462,Z3462⟩⟩,⟨⟨Z1018,Z5126,Z1018,Z1018⟩,⟨(R u98 Z1860 98),Z5540,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2780,Z6368,Z2780,Z2780⟩,⟨Z3773,(R Z7560 u64 64),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,Z7608,(R u1 Z6 1)⟩,⟨(R u92 Z1029 92),Z5132,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u109 Z1905 109),Z5550,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,Z6380,Z2785,Z2785⟩⟩,⟨⟨(R Z191 u76 76),(R Z4211 u79 79),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1281 93),(R Z5229 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,Z5666,Z2235,Z2235⟩,⟨Z3031,(R Z6650 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u12 Z470 12),Z4449,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1468 29),Z5317,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),(R (R Z5793 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3234 u64 64),Z6918,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z830,Z4698,Z830,Z830⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5445,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2577 49),Z6070,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3489,Z7279,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,Z7778,(R u1 Z36 1)⟩,⟨Z1102,Z5159,Z1102,Z1102⟩,⟨(R u98 Z1967 98),Z5580,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6430,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4251 u79 79),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1341,(R Z5248 u79 79),Z1341,Z1341⟩,⟨(R u12 Z2262 12),Z5695,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3052,Z6682,Z3052,Z3052⟩⟩,⟨⟨(R u12 Z519 12),Z4518,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1491 93),Z5357,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5827 u39 39) u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3302,(R Z7015 u64 64),Z3302,Z3302⟩⟩,⟨⟨Z921,(R Z5064 u79 79),Z921,Z921⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5470,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2615 113),Z6114,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3574,Z7364,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z4130,Z7804,Z88⟩,⟨(R u24 Z1149 24),Z5190,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2122 109),Z5607,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2959,Z6580,Z2959,Z2959⟩⟩,⟨⟨Z300,Z4318,Z300,Z300⟩,⟨(R u92 Z1388 92),(R Z5268 u79 79),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2305 45),Z5720,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3089,Z6748,Z3089,Z3089⟩⟩,⟨⟨(R u12 Z569 12),Z4566,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1507 29),Z5385,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),(R Z5950 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3331,Z7099,Z3331,Z3331⟩⟩,⟨⟨Z967,Z5088,Z967,Z967⟩,⟨Z1823,Z5498,Z1823,Z1823⟩,⟨(R Z2676 u120 120),Z6178,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3645,(R Z7397 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,(R Z7832 u64 64),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),(R Z5209 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2199,Z5640,Z2199,Z2199⟩,⟨Z2994,Z6614,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4373,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1412,(R (R (R Z5290 u39 39) u79 79) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2326 109),Z5751,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6850,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4625 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z5422,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),Z6010,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3433,Z7174,Z3433,Z3433⟩⟩,⟨⟨Z992,Z5112,Z992,Z992⟩,⟨Z1849,(R (R Z5524 u39 39) u103 103),Z1849,Z1849⟩,⟨(R u56 Z2748 56),Z6272,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3741,Z7543,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3843,(R Z7617 u64 64),(R u65 Z19 65)⟩,⟨(R Z1038 u88 88),Z5137,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1924,Z5556,Z1924,Z1924⟩,⟨Z2828,Z6390,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z227 65),(R Z4218 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R Z5234 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2239,(R (R Z5672 u39 39) u103 103),Z2239,Z2239⟩,⟨Z3035,Z6656,Z3035,Z3035⟩⟩,⟨⟨(R u106 Z492 106),Z4466,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1473 29),Z5322,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z5804,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3246,Z6950,Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4723,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1648 80),Z5451,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2587 49),Z6078,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3500,(R Z7289 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R Z7786 u64 64),(R u1 Z41 1)⟩,⟨Z1114,Z5164,Z1114,Z1114⟩,⟨Z2030,Z5589,Z2030,Z2030⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6438,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z283,Z4262,Z283,Z283⟩,⟨(R u92 Z1347 92),(R Z5253 u79 79),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2273,Z5700,Z2273,Z2273⟩,⟨Z3066,Z6690,Z3066,Z3066⟩⟩,⟨⟨Z528,Z4530,Z528,Z528⟩,⟨(R u93 Z1495 93),Z5364,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2468 80),(R (R Z5835 u39 39) u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3312 u120 120),(R Z7026 u64 64),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z928,(R Z5070 u79 79),Z928,Z928⟩,⟨Z1789,Z5476,Z1789,Z1789⟩,⟨Z2628,Z6140,Z2628,Z2628⟩,⟨Z3591,Z7375,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4138,Z7810,(R u1 Z92 1)⟩,⟨(R u24 Z1158 24),(R Z5194 u79 79),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5616,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z2976,Z6588,Z2976,Z2976⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4330,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u92 Z1392 92),(R Z5274 u79 79),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2314 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u92 Z3094 92),(R Z6763 u64 64),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4583,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1527 93),(R (R Z5392 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),Z5966,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,Z7138,Z3339,Z3339⟩⟩,⟨⟨Z971,Z5093,Z971,Z971⟩,⟨Z1827,Z5506,Z1827,Z1827⟩,⟨(R Z2680 u120 120),Z6202,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3672,Z7495,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4182,(R Z7839 u64 64),(R u65 Z130 65)⟩,⟨(R u24 Z1203 24),(R (R (R Z5214 u39 39) u79 79) u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2212,Z5645,Z2212,Z2212⟩,⟨Z3005,Z6622,Z3005,Z3005⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4402,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u92 Z1444 92),(R Z5301 u79 79),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2332 45),(R (R Z5763 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3182 u64 64),(R Z6862 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4631 u39 39) u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1565 29),Z5429,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),Z6018,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3439,Z7184,Z3439,Z3439⟩⟩,⟨⟨Z999,Z5116,Z999,Z999⟩,⟨Z1853,Z5530,Z1853,Z1853⟩,⟨Z2754,(R Z6289 u64 64),Z2754,Z2754⟩,⟨Z3760,Z7547,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3856,Z7769,(R u65 Z24 65)⟩,⟨Z1065,Z5142,Z1065,Z1065⟩,⟨Z1948,(R (R Z5563 u39 39) u103 103),Z1948,Z1948⟩,⟨(R (R Z2836 u103 103) u120 120),Z6414,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z247,(R Z4230 u79 79),Z247,Z247⟩,⟨Z1317,(R Z5238 u79 79),Z1317,Z1317⟩,⟨Z2247,Z5678,Z2247,Z2247⟩,⟨Z3043,Z6666,Z3043,Z3043⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4481 u39 39) u103 103),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1483 29),Z5328,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z5809,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3261,Z6956,Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4731,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5455,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z6086,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3506,Z7313,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R Z7796 u64 64),(R u65 Z64 65)⟩,⟨Z1140,(R (R Z5170 u39 39) u103 103),Z1140,Z1140⟩,⟨(R u72 Z2069 72),Z5595,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u113 Z2921 113),(R Z6446 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4282 u39 39) u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1358,(R Z5258 u79 79),Z1358,Z1358⟩,⟨Z2285,Z5707,Z2285,Z2285⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6698 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z558,Z4542,Z558,Z558⟩,⟨(R u93 Z1499 93),Z5370,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2479 80),Z5855,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3316 u120 120),Z7082,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z933,Z5076,Z933,Z933⟩,⟨Z1801,(R (R Z5482 u39 39) u103 103),Z1801,Z1801⟩,⟨Z2648,Z6150,Z2648,Z2648⟩,⟨Z3615,(R Z7382 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,Z7818,(R u1 Z102 1)⟩,⟨Z1167,(R Z5198 u79 79),Z1167,Z1167⟩,⟨(R u106 Z2178 106),Z5623,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2983,(R Z6600 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u72 Z332 72),Z4346,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u92 Z1396 92),(R Z5279 u79 79),(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u109 Z2318 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u92 Z3098 92),Z6775,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4598,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z5406,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z5994,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,Z7146,Z3359,Z3359⟩⟩,⟨⟨Z981,Z5099,Z981,Z981⟩,⟨Z1837,Z5510,Z1837,Z1837⟩,⟨(R u113 Z2713 113),Z6218,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3716,Z7533,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4194 u79 79),(R Z7848 u64 64),(R u12 Z161 12)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5220 u79 79),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2219,Z5652,Z2219,Z2219⟩,⟨Z3015,Z6630,Z3015,Z3015⟩⟩,⟨⟨(R u65 Z440 65),Z4426,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1452 92),(R Z5306 u79 79),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u45 Z2339 45),Z5774,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3198,(R Z6868 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4643 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1569 29),Z5434,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2552 113),Z6030,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3456,Z7209,Z3456,Z3456⟩⟩,⟨⟨(R u24 Z1008 24),Z5122,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u98 Z1857 98),Z5536,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2777,Z6350,Z2777,Z2777⟩,⟨Z3764,Z7555,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,Z7774,(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z5147,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,Z5574,Z1960,Z1960⟩,⟨(R u56 Z2841 56),Z6422,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z267,(R Z4243 u79 79),Z267,Z267⟩,⟨(R Z1330 u28 28),(R Z5244 u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u12 Z2252 12),(R (R Z5684 u39 39) u103 103),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3048,Z6674,Z3048,Z3048⟩⟩,⟨⟨(R u12 Z515 12),Z4507,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1487 93),Z5335,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z5816,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3294,Z7004,Z3294,Z3294⟩⟩,⟨⟨Z906,(R Z5060 u79 79),Z906,Z906⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5463,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u113 Z2605 113),Z6094,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3564,Z7330,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4122 u79 79),Z7800,(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1145 u88 88),Z5181,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5600 u39 39) u103 103),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2942,Z6572,Z2942,Z2942⟩⟩,⟨⟨Z291,Z4306,Z291,Z291⟩,⟨(R Z1382 u28 28),(R Z5263 u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2300 45),Z5714,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u92 Z3085 92),(R Z6712 u64 64),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R Z562 u76 76),Z4550,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),Z5379,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),Z5866,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3320,Z7089,Z3320,Z3320⟩⟩,⟨⟨Z957,Z5083,Z957,Z957⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5487 u39 39) u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2668,Z6162,Z2668,Z2668⟩,⟨Z3619,Z7390,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4155,(R Z7822 u64 64),(R u65 Z116 65)⟩,⟨Z1192,(R Z5205 u79 79),Z1192,Z1192⟩,⟨(R u106 Z2185 106),(R (R Z5629 u39 39) u103 103),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2988 106),Z6607,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z383 72),Z4363,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1403,(R Z5284 u79 79),Z1403,Z1403⟩,⟨(R u109 Z2322 109),Z5744,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6814,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4614,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),Z5411,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2519 113),Z6002,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3378,Z7154,Z3378,Z3378⟩⟩,⟨⟨Z986,Z5106,Z986,Z986⟩,⟨(R u98 Z1845 98),Z5516,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2731,Z6258,Z2731,Z2731⟩,⟨Z3724,Z7539,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4202 u79 79),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5224 u79 79),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2225,Z5658,Z2225,Z2225⟩,⟨Z3026,Z6638,Z3026,Z3026⟩⟩,⟨⟨Z459,(R (R Z4439 u39 39) u103 103),Z459,Z459⟩,⟨(R u92 (R Z1462 u76 76) 92),Z5313,(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨(R u109 Z2359 109),Z5787,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3207,(R Z6880 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4686,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1590 93),Z5440,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6046,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3463,(R Z7264 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z1019,Z5127,Z1019,Z1019⟩,⟨Z1861,Z5541,Z1861,Z1861⟩,⟨(R Z2781 u120 120),Z6370,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3793,(R Z7563 u64 64),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R Z7611 u64 64),(R u1 Z7 1)⟩,⟨(R u92 Z1030 92),Z5133,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 Z1906 109),(R (R Z5551 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u120 120),Z6382,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4213 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R Z5230 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2236,Z5667,Z2236,Z2236⟩,⟨Z3032,(R Z6651 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u12 Z471 12),Z4450,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1469 29),Z5318,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2364 109),(R (R Z5794 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3235 u64 64),Z6925,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4702,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 (R u80 Z1638 80) 92),(R (R Z5446 u39 39) u103 103),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u49 Z2578 49),Z6072,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3491,(R Z7282 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R Z7781 u64 64),(R u1 Z37 1)⟩,⟨(R u24 Z1107 24),Z5160,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u98 Z1968 98),Z5584,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6432,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4254,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u92 Z1344 92),(R Z5249 u79 79),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u106 Z2269 106),Z5696,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3054,Z6684,Z3054,Z3054⟩⟩,⟨⟨(R u12 Z522 12),Z4519,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1492 93),Z5358,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5829 u39 39) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3303,Z7016,Z3303,Z3303⟩⟩,⟨⟨Z922,(R (R (R Z5065 u39 39) u79 79) u103 103),Z922,Z922⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6118,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3575,(R Z7369 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4131,Z7805,(R u1 Z89 1)⟩,⟨(R u24 Z1151 24),Z5191,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2128 109),(R (R Z5609 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2970 u42 42),Z6582,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z314,Z4322,Z314,Z314⟩,⟨(R u92 Z1389 92),(R (R (R Z5269 u39 39) u79 79) u103 103),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2306 45),Z5722,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u92 Z3091 92),Z6755,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R u12 Z574 12),Z4567,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1508 29),Z5388,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2498 49),Z5954,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3333,Z7100,Z3333,Z3333⟩⟩,⟨⟨Z968,Z5089,Z968,Z968⟩,⟨Z1824,Z5500,Z1824,Z1824⟩,⟨(R Z2677 u120 120),Z6184,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3649,Z7492,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4171,Z7833,(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),(R Z5210 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2209,Z5641,Z2209,Z2209⟩,⟨Z2999,Z6616,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z392 72),Z4378,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u92 Z1440 92),(R (R (R Z5291 u39 39) u79 79) u103 103),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2328 109),Z5752,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,(R Z6855 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4626 u39 39) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1556 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z6012,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,Z7175,Z3434,Z3434⟩⟩,⟨⟨Z993,Z5113,Z993,Z993⟩,⟨Z1850,Z5526,Z1850,Z1850⟩,⟨(R u56 Z2749 56),Z6274,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3756,Z7544,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R Z7622 u64 64),(R u65 Z20 65)⟩,⟨Z1042,Z5138,Z1042,Z1042⟩,⟨Z1940,Z5557,Z1940,Z1940⟩,⟨Z2831,Z6394,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z233 65),(R Z4219 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),(R Z5235 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2240,Z5674,Z2240,Z2240⟩,⟨Z3037,Z6658,Z3037,Z3037⟩⟩,⟨⟨(R u106 Z495 106),Z4467,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1475 29),Z5324,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),Z5805,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3258,Z6951,Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4726,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5452,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u49 Z2588 49),Z6080,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3501,Z7307,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,Z7789,(R u1 Z43 1)⟩,⟨Z1127,(R (R Z5166 u39 39) u103 103),Z1127,Z1127⟩,⟨(R u56 Z2042 56),(R (R Z5590 u39 39) u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6440,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u72 Z284 72),Z4265,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u92 Z1348 92),(R Z5255 u79 79),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2274,Z5701,Z2274,Z2274⟩,⟨(R (R Z3074 u28 28) u64 64),Z6692,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z529,Z4531,Z529,Z529⟩,⟨(R u93 Z1496 93),(R (R Z5365 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2470 80),(R (R Z5836 u39 39) u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3313,Z7029,Z3313,Z3313⟩⟩,⟨⟨Z930,(R Z5071 u79 79),Z930,Z930⟩,⟨(R Z1791 u39 39),Z5478,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 Z2645 56),Z6142,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3595,(R Z7376 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4139,(R Z7811 u64 64),(R u1 Z99 1)⟩,⟨Z1160,(R Z5195 u79 79),Z1160,Z1160⟩,⟨(R u106 (R u98 Z2173 98) 106),(R (R Z5617 u39 39) u103 103),(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,⟨(R u106 Z2978 106),Z6592,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4334,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u92 Z1393 92),(R Z5275 u79 79),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2315 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3095,Z6770,Z3095,Z3095⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4586,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1528 93),(R (R Z5395 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),Z5974,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,Z7139,Z3351,Z3351⟩⟩,⟨⟨Z972,(R (R Z5094 u39 39) u103 103),Z972,Z972⟩,⟨Z1828,Z5507,Z1828,Z1828⟩,⟨Z2681,Z6210,Z2681,Z2681⟩,⟨Z3675,(R Z7500 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z139,Z4186,Z7844,Z139⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5216 u79 79),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2214,Z5646,Z2214,Z2214⟩,⟨Z3006,Z6624,Z3006,Z3006⟩⟩,⟨⟨Z406,Z4410,Z406,Z406⟩,⟨(R u92 Z1446 92),(R Z5302 u79 79),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2333 45),(R (R Z5765 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,Z6863,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4638 u39 39) u103 103),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1566 29),Z5431,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),Z6022,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,(R Z7187 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u24 Z1001 24),Z5118,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1854,Z5531,Z1854,Z1854⟩,⟨Z2768,(R Z6290 u64 64),Z2768,Z2768⟩,⟨Z3761,Z7550,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3857,Z7770,(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z5143,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1953,(R (R Z5564 u39 39) u103 103),Z1953,Z1953⟩,⟨(R (R Z2837 u103 103) u120 120),Z6416,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z256,(R Z4234 u79 79),Z256,Z256⟩,⟨Z1327,(R (R (R Z5239 u39 39) u79 79) u103 103),Z1327,Z1327⟩,⟨Z2248,Z5679,Z2248,Z2248⟩,⟨Z3044,Z6668,Z3044,Z3044⟩⟩,⟨⟨(R Z506 u76 76),Z4490,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1484 93),Z5330,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),Z5810,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3263,(R Z6958 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z883,(R Z5057 u79 79),Z883,Z883⟩,⟨(R u106 (R u98 Z1749 98) 106),(R (R Z5456 u39 39) u103 103),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u113 Z2602 113),Z6088,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3514,Z7314,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3885,Z7797,(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1142 u88 88),(R (R Z5171 u39 39) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2071 72),Z5596,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2933 113),(R Z6448 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4293,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1360,(R Z5259 u79 79),Z1360,Z1360⟩,⟨(R Z2293 u76 76),(R (R Z5709 u39 39) u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3079,(R Z6700 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4543,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1500,Z5372,Z1500,Z1500⟩,⟨(R u80 Z2480 80),Z5860,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3317,Z7086,Z3317,Z3317⟩⟩,⟨⟨Z934,Z5078,Z934,Z934⟩,⟨Z1811,(R (R Z5483 u39 39) u103 103),Z1811,Z1811⟩,⟨Z2652,Z6154,Z2652,Z2652⟩,⟨Z3616,Z7384,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4147,Z7819,(R u1 Z103 1)⟩,⟨Z1186,(R Z5199 u79 79),Z1186,Z1186⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5624,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u106 Z2984 106),Z6602,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4350,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1400,(R Z5280 u79 79),Z1400,Z1400⟩,⟨(R u109 Z2319 109),Z5738,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3099,(R Z6778 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4599,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),Z5407,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z5996,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3372,Z7148,Z3372,Z3372⟩⟩,⟨⟨Z983,Z5100,Z983,Z983⟩,⟨Z1838,Z5512,Z1838,Z1838⟩,⟨(R u113 Z2714 113),(R Z6232 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3718,Z7534,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4195 u79 79),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 Z1212 24),(R Z5221 u79 79),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2222,Z5654,Z2222,Z2222⟩,⟨Z3016,Z6632,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z446 65),Z4435,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1454 92),(R Z5310 u79 79),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5776,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3199,(R Z6873 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4647 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),Z6034,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,(R Z7214 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R Z1013 u28 28),Z5124,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u98 Z1858 98),Z5537,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2778,Z6352,Z2778,Z2778⟩,⟨Z3767,(R Z7556 u64 64),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R Z7775 u64 64),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1962 98),Z5575,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u56 Z2843 56),Z6424,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4246 u79 79),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1333 u28 28),(R Z5245 u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2259,(R (R Z5685 u39 39) u103 103),Z2259,Z2259⟩,⟨Z3049,Z6676,Z3049,Z3049⟩⟩,⟨⟨(R u12 Z516 12),Z4510,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1488 93),Z5347,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,(R (R Z5823 u39 39) u103 103),Z2435,Z2435⟩,⟨Z3296,Z7009,Z3296,Z3296⟩⟩,⟨⟨Z907,(R Z5061 u79 79),Z907,Z907⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5464,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u113 Z2612 113),(R Z6098 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3566,(R Z7331 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4123 u79 79),Z7801,(R u65 Z69 65)⟩,⟨Z1146,Z5182,Z1146,Z1146⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5602,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2946,Z6574,Z2946,Z2946⟩⟩,⟨⟨Z292,Z4310,Z292,Z292⟩,⟨(R Z1383 u28 28),(R Z5265 u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2301 45),Z5716,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3086,Z6714,Z3086,Z3086⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4551,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),Z5380,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2492 49),Z5867,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3321,Z7090,Z3321,Z3321⟩⟩,⟨⟨Z959,Z5085,Z959,Z959⟩,⟨(R Z1815 u97 97),Z5494,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2670,(R Z6166 u64 64),Z2670,Z2670⟩,⟨Z3620,(R Z7391 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4158 u39 39) u103 103),Z7825,(R u65 Z117 65)⟩,⟨Z1193,(R Z5206 u79 79),Z1193,Z1193⟩,⟨Z2189,(R (R Z5630 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u106 Z2989 106),Z6608,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4366,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1404,(R (R (R Z5286 u39 39) u79 79) u103 103),Z1404,Z1404⟩,⟨(R u109 Z2323 109),Z5745,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6817 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z671,Z4615,Z671,Z671⟩,⟨Z1552,Z5417,Z1552,Z1552⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6004,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3382,(R Z7162 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z988,(R (R Z5107 u39 39) u103 103),Z988,Z988⟩,⟨(R u98 Z1846 98),Z5519,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2734,Z6262,Z2734,Z2734⟩,⟨Z3733,Z7540,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4203 u79 79),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1254,(R Z5225 u79 79),Z1254,Z1254⟩,⟨Z2230,Z5660,Z2230,Z2230⟩,⟨Z3028,Z6640,Z3028,Z3028⟩⟩,⟨⟨(R u12 Z460 12),Z4445,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u92 (R Z1463 u76 76) 92),Z5314,(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5788,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3208,(R Z6883 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u80 Z819 80),Z4687,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1592 93),Z5441,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),Z6048,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,Z7265,Z3465,Z3465⟩⟩,⟨⟨(R u92 Z1023 92),Z5128,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1864,Z5542,Z1864,Z1864⟩,⟨(R Z2782 u120 120),Z6372,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3794,Z7599,Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35998 ok35998)
