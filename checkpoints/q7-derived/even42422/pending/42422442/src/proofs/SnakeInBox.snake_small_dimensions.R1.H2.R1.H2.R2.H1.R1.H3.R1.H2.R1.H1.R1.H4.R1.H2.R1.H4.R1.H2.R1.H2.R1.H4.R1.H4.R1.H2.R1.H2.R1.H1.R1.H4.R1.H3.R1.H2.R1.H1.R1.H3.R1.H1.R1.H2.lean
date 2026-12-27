import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s29856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 8265060165114212745244) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 1130504671069667342) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 7969930266636251168782) (lf 16040911015) (lf 16040911015))) (node (node (lf 1122313) (lf 864777994168983582) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8264916056523206393896) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 16846094424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852679253) (lf 12348883000) (lf 7852679253) (lf 7852679253))) (node (node (lf 1225005487863463944) (lf 954870336271843392) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16308936883) (lf 98967723868206) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 936856485035114564) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249067201) (lf 17180721200) (lf 17249067201) (lf 17249067201))) (node (node (lf 13745439023113) (lf 8264952076524132401176) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056383) (lf 8265096213702441074752) (lf 2056383) (lf 2056383)) (node (lf 193520556769360) (lf 118756383326216) (lf 193520556769360) (lf 193520556769360)) (lf 3178809))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 6420241643651337650206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6912794631) (lf 1130485979774369812) (lf 6912794631) (lf 6912794631)) (node (lf 16040943819) (lf 135249863294996) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 954870334661230632) (lf 13624254603) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 123156577386536) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1712209) (lf 882795697320525860) (lf 1712209) (lf 1712209)) (node (lf 1684411689229664342) (lf 17181573200) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 29139004497941) (lf 6198808653873847435288) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 8265006131814288850990) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332377) (lf 1071965573368102982) (lf 53332287332377) (lf 53332287332377)) (lf 3293449)) (node (node (lf 101715094446217) (lf 7896161310237346398232) (lf 101715094446217) (lf 101715094446217)) (node (lf 499757) (lf 138005084799003) (lf 499757) (lf 499757)) (node (lf 876647) (lf 140746615554056) (lf 876647) (lf 876647)) (lf 3293509))) (node (node (node (lf 4630814725) (lf 756694357796782104) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 9371729702649489375262) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118761216065732) (lf 16845553686) (lf 118761216065732) (lf 118761216065732)) (node (lf 130307497500845) (lf 972859988790083606) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112710479093893) (lf 11677319203) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941189349415) (lf 95669054717996) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134419) (lf 1130537658029604902) (lf 14430134419) (lf 14430134419)) (node (lf 17248985273) (lf 747687705076613156) (lf 17248985273) (lf 17248985273))) (node (node (lf 99516071190661) (lf 7526983234382605828120) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 7527136372163099492404) (lf 1515577) (lf 1515577)) (node (lf 1777817) (lf 1130538760896692312) (lf 1777817) (lf 1777817)) (lf 3473693)) (node (node (lf 1302683) (lf 8264898035527627112476) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 1130533257969762312) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 129751768203276) (lf 1990819) (lf 1990819)) (lf 3391829))) (node (node (node (lf 1543626759) (lf 878300893853155356) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999397) (lf 7896071241543333707806) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710733) (lf 11141341222) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960209) (lf 17181229094) (lf 16040960209) (lf 16040960209))) (node (node (lf 783713206178758790) (lf 1008905283517022260) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176664260750) (lf 116559775957036) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 138004682096688) (lf 134704738771093) (lf 134704738771093)) (node (lf 208914994790460) (lf 972868785957175334) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 47830836371475) (lf 7527046284777389129752) (lf 47830836371475) (lf 47830836371475)) (node (lf 864792845361676440) (lf 139650862661696) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9224371956932425629850) (lf 78074452492296) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326247)) (node (node (lf 1288046537603203086) (lf 9371729701549977747484) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 141300197728441) (lf 1130522263121756172) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 9529851918) (lf 16443547845) (lf 16443547845)) (lf 3514795)))) (node (node (node (node (lf 548871) (lf 3195253) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 9371900838335818137628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512599404548) (lf 1130512367651176462) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108016365720617126) (lf 82473304375316) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9740061028098481635332) (lf 1008913529518686238) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11611234443) (lf 7527055300772736909352) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 16846258284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724904574675183108148) (lf 118760409858116) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1225023082331209736) (lf 1008913531800387648) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 31339638579221) (lf 7896017207143898185774) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164759) (lf 138001863475268) (lf 135804116164759) (lf 135804116164759)) (node (lf 3187075) (lf 140749837238328) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346057) (lf 116558433779736) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056363) (lf 9371954901322555981888) (lf 2056363) (lf 2056363)) (node (lf 123710025179345) (lf 17180983304) (lf 123710025179345) (lf 123710025179345)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 10846892702916925472774) (lf 7527046288075924013086) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023044231) (lf 137998641790996) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742797) (lf 140747420860436) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155085) (lf 1144006672784883747) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 7896071247040891846696) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6510223437) (lf 137999849750566) (lf 6510223437) (lf 6510223437)) (node (lf 17114783959) (lf 134154915053656) (lf 17114783959) (lf 17114783959))) (node (node (lf 46732801187861) (lf 7084252369413516525592) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 8265060175009817395246) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384981) (lf 1130522267685158992) (lf 14564384981) (lf 14564384981)) (lf 3457297)) (node (node (lf 828746454143238280) (lf 6198817663272125448220) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 1130484879457419272) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 972852293282758664) (lf 1925349) (lf 1925349)) (lf 3260743))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 7822230222052832739358) (lf 22542605918217) (lf 22542605918217)) (node (lf 118761216065672) (lf 1130504671606538262) (lf 118761216065672) (lf 118761216065672)) (node (lf 69826438324271) (lf 108862657576996) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918820095354028164) (lf 918829986595848227) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 61026184060943) (lf 7895990184446622285868) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933972369477) (lf 107762541953072) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753999134904) (lf 90166933192740) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 117108525670533) (lf 6346436649659320827928) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953443865) (lf 7822338320538517733428) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810635) (lf 138004682096744) (lf 1810635) (lf 1810635)) (lf 3408159)) (node (node (lf 10478020865789331144716) (lf 7527046286976412385308) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325167) (lf 140754333794312) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 738667307924226060) (lf 7852597349) (lf 7852597349)) (lf 3211609))) (node (node (node (lf 4765048839) (lf 878307490923020316) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128457) (lf 8265060166213724373022) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551661581) (lf 16845832248) (lf 59928551661581) (lf 59928551661581)) (node (lf 17181819116) (lf 13959299120) (lf 17181819116) (lf 17181819116))) (node (node (lf 95668115988614) (lf 12886237248) (lf 95668115988614) (lf 95668115988614)) (node (lf 3288719405) (lf 7527136367765052981292) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834406036) (lf 1130511270958104632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884563640382) (lf 882806686598234160) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 87421443301511) (lf 6641611576436974796824) (lf 87421443301511) (lf 87421443301511)) (node (lf 516139) (lf 139651667968076) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 639585920856735752) (lf 14832804045) (lf 14832804045)) (lf 3440941)) (node (node (lf 105014031999119) (lf 105563585773596) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441922748) (lf 1130537656284774412) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 9530310670) (lf 1892455) (lf 1892455)) (lf 3228003)))) (node (node (node (node (lf 1138821) (lf 3162487) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 6346436652957855711262) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758931077) (lf 1130522263255973902) (lf 13758931077) (lf 13758931077)) (node (lf 1621353597059760168) (lf 9932505108) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 92919001325701) (lf 878300894658461736) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633859947400709554314) (lf 98967321215016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436399631) (lf 16509747227) (lf 5436399631) (lf 5436399631)) (node (lf 16443547829) (lf 114362497499206) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013707411) (lf 1008918479804039244) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 112161863598126) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 1130538759554515012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3318163) (lf 8781623064364780814404) (lf 3318163) (lf 3318163))) (node (node (lf 48932092846101) (lf 7527136356769936703512) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575925) (lf 9371954912317672259668) (lf 4362575925) (lf 4362575925)) (node (lf 141302345474265) (lf 1153011673687425032) (lf 141302345474265) (lf 141302345474265)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 96218610196615) (lf 9371720695450234617886) (lf 96218610196615) (lf 96218610196615)) (node (lf 13356277897) (lf 1130517865612050452) (lf 13356277897) (lf 13356277897)) (node (lf 7315497005) (lf 101165136543766) (lf 7315497005) (lf 7315497005))) (node (node (lf 3020136461) (lf 11544059948) (lf 3020136461) (lf 3020136461)) (node (lf 130303739076749) (lf 8265060171711282511912) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843409) (lf 1130512369261789222) (lf 1843409) (lf 1843409)) (node (lf 1144050111280365782) (lf 2097256) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 99516071190675) (lf 8264843990133075312664) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460773) (lf 8265105211006091182126) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564384921) (lf 1130534362313244752) (lf 14564384921) (lf 14564384921)) (lf 3277077)) (node (node (lf 972878684850667656) (lf 86871887822876) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864795044384964764) (lf 1130494775062216712) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925351) (lf 81373255860236) (lf 1925351) (lf 1925351)) (lf 3391821))) (node (node (node (lf 11074183301) (lf 918841536568459288) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 105563719991326) (lf 57727649128487) (lf 57727649128487)) (node (lf 876619) (lf 1130522263792844822) (lf 876619) (lf 876619)) (node (lf 16040943791) (lf 135250937036836) (lf 16040943791) (lf 16040943791))) (node (node (lf 918828892453707908) (lf 12080021539) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 91277957943850287122137102) (lf 7084360466799689891884) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327403610181) (lf 114359611818032) (lf 64327403610181) (lf 64327403610181)) (node (lf 2089211) (lf 972867686445547556) (lf 2089211) (lf 2089211))) (node (node (lf 7822122132367603810436) (lf 7527028270378879615000) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288703129) (lf 9371900851529957670964) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 1130534364192292972) (lf 1827019) (lf 1827019)) (lf 3522847)) (node (node (lf 103914386137229) (lf 9371720694350722990108) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356228145) (lf 10403020812) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315693637) (lf 1153030365653811212) (lf 7315693637) (lf 7315693637)) (lf 3440987))) (node (node (node (lf 13355786375) (lf 1008895937198424092) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 9371900839435329765406) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 13288128539) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 15972810800) (lf 7986913395) (lf 7986913395))) (node (node (lf 5435940877) (lf 15033172003) (lf 5435940877) (lf 5435940877)) (node (lf 35737416605737) (lf 9371810775139363586092) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 138001058168888) (lf 1761367) (lf 1761367)) (node (lf 9445881521099734106302) (lf 101162049536048) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 118208171532423) (lf 7822203197156533583896) (lf 118208171532423) (lf 118208171532423)) (node (lf 11584834534455200006170) (lf 123159664394326) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321431) (lf 82472499068936) (lf 15101321431) (lf 15101321431)) (lf 3359023)) (node (node (lf 999903581552459918) (lf 123155772080156) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 698140415144149006) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1153011674090078222) (lf 7047274535) (lf 7047274535)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3309943) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 7527028273677414498334) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 1071941932995690510) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315742795) (lf 118757188632596) (lf 7315742795) (lf 7315742795))) (node (node (lf 756688309476966532) (lf 918826693899681832) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055082509) (lf 9371756729744811786280) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449665551) (lf 2097307) (lf 7449665551) (lf 7449665551)) (node (lf 2023543) (lf 118761215164496) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1008923977362178134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 139649654702126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 108858631045147) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 140751984722008) (lf 3482023) (lf 3482023))) (node (node (lf 84122774184073) (lf 9371810764144247308312) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 2056219) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942040) (lf 828737101985349640) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 783718705347707014) (lf 7527055295275178770462) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564335813) (lf 1130534358286712852) (lf 14564335813) (lf 14564335813)) (node (lf 130307900154029) (lf 10067181590) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95118293049483) (lf 1008900885470511148) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763674252) (lf 9371900844932887904296) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150867) (lf 91269867831334) (lf 14430150867) (lf 14430150867)) (node (lf 17249001689) (lf 17181868148) (lf 17249001689) (lf 17249001689))) (node (node (lf 117110136283283) (lf 6420178589958019465240) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 112162266251316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368537) (lf 138003205652568) (lf 14564368537) (lf 14564368537)) (lf 3424537)) (node (node (lf 253979) (lf 7895918118056491204636) (lf 253979) (lf 253979)) (node (lf 8523358271) (lf 1130512367248523272) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 101164465455116) (lf 1990891) (lf 1990891)) (lf 3359055))) (node (node (node (lf 1006706695) (lf 1144021517937393688) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061861) (lf 123155906297886) (lf 31339370061861) (lf 31339370061861)) (node (lf 1053954476615417994) (lf 1130534358420930582) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773485231) (lf 118758396592166) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 385039) (lf 878307492533633076) (lf 385039) (lf 385039)) (node (lf 131403384938639) (lf 8264952087519248678956) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308436063486623812) (lf 10402725936) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 25502318700) (lf 140748628820006) (lf 25502318700) (lf 25502318700))) (node (node (lf 7822230220957885309060) (lf 9371702677753190219800) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 112163071557696) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 1130538762373087342) (lf 2056403) (lf 2056403)) (lf 3326245)) (node (node (lf 990895282651873428) (lf 7527055294175667142684) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441187619047702576) (lf 1130511268005314572) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 82472901722126) (lf 6778560549) (lf 6778560549)) (lf 3408225))) (node (node (node (lf 11208417415) (lf 878300893987373086) (lf 11208417415) (lf 11208417415)) (node (lf 92919873962120) (lf 6420241649148895789096) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306155323533) (lf 13959913552) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880243) (lf 107764488110136) (lf 16577880243) (lf 16577880243))) (node (node (lf 3288440841) (lf 17047249022) (lf 3288440841) (lf 3288440841)) (node (lf 11215908654132681343016) (lf 9371900847131911159852) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 65426915254295) (lf 1130538758749208632) (lf 65426915254295) (lf 65426915254295)) (node (lf 2105599) (lf 972891874627551280) (lf 2105599) (lf 2105599))) (node (node (lf 963853893275631750) (lf 7084360455804573614104) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548443) (lf 7896125303430559924288) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 9127198728) (lf 14967038111) (lf 14967038111)) (lf 3195187)) (node (node (lf 352291) (lf 7896071240443822080028) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 747682759824424974) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 828740400520232974) (lf 7986798631) (lf 7986798631)) (lf 3178861))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 9371864809538799108124) (lf 1466531) (lf 1466531)) (node (lf 46734412128261) (lf 882790748645785614) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577781959) (lf 1153035863346249742) (lf 16577781959) (lf 16577781959))) (node (node (lf 1677795335) (lf 878307491057238046) (lf 1677795335) (lf 1677795335)) (node (lf 3154485291) (lf 6641611585233067819048) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 1269864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679221) (lf 135252279214136) (lf 7852679221) (lf 7852679221))) (node (node (lf 1225023080049508360) (lf 963875884313002048) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16308920467) (lf 7084360467899201519662) (lf 16308920467) (lf 16308920467)) (node (lf 12618104419557713788950) (lf 1130517868833275972) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2105569) (lf 140753461166128) (lf 2105569) (lf 2105569))) (node (node (lf 31337759301653) (lf 9371756720948718764056) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 9371900858127027437632) (lf 1466539) (lf 1466539)) (node (lf 23623114840) (lf 9127657480) (lf 23623114840) (lf 23623114840)) (lf 3211577))) (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 6641602572536254922782) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504384708614) (lf 738675560972320788) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 17181081620) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 963862690173468712) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 139649252048936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223437) (lf 891802896575283236) (lf 6510223437) (lf 6510223437)) (node (lf 17114783987) (lf 14496366680) (lf 17114783987) (lf 17114783987))) (node (node (lf 46731190542357) (lf 6346382606463792283672) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 9371810776238875213870) (lf 134702322573477) (lf 134702322573477)) (node (lf 1549287205854937112) (lf 1130534361642156102) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3326217)) (node (node (lf 119307280490633) (lf 8265096191712208519192) (lf 119307280490633) (lf 119307280490633)) (node (lf 499741) (lf 138005219033115) (lf 499741) (lf 499741)) (node (lf 942183) (lf 1153022668803866632) (lf 942183) (lf 942183)) (lf 3342661))) (node (node (node (lf 9463472261) (lf 774708756306296856) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 98966650126366) (lf 1384489) (lf 1384489)) (node (lf 972891882010476680) (lf 738675561106538518) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1067481769849749676) (lf 91270471270436) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552835717) (lf 11678277678) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026184060971) (lf 7084333445201925619756) (lf 61026184060971) (lf 61026184060971)) (node (lf 16309182611) (lf 1130538757541249062) (lf 16309182611) (lf 16309182611)) (node (lf 16443449529) (lf 8781397866791225835556) (lf 16443449529) (lf 16443449529))) (node (node (lf 117108257235077) (lf 7822131139562495524888) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953542185) (lf 7896071253637961613364) (lf 35737953542185) (lf 35737953542185)) (node (lf 190221015138330) (lf 140754334449752) (lf 190221015138330) (lf 190221015138330)) (lf 3490077)) (node (node (lf 1269907) (lf 6420241642551826022428) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 1130534357481406472) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 130851279847436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424597))) (node (node (node (lf 2617368583) (lf 10940022812) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 8265006123018195828766) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 16845684774) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248936145) (lf 12348489776) (lf 17248936145) (lf 17248936145))) (node (node (lf 86871016292486) (lf 1008913530995081268) (lf 86871016292486) (lf 86871016292486)) (node (lf 1071961176664227982) (lf 117659287601196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 138005084799024) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089087) (lf 1153040263003439142) (lf 2089087) (lf 2089087))) (node (node (lf 10256777027746147745798) (lf 7822194189957278826520) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516157) (lf 116561923440716) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 6124958618387998687240) (lf 15101305045) (lf 15101305045)) (lf 3457321)) (node (node (lf 1288063580369010710) (lf 98966515908636) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 106115624304824) (lf 137998105378828) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 101164599672846) (lf 16443547813) (lf 16443547813)) (lf 3539297)))) (node (node (node (node (lf 286739) (lf 3228021) (lf 286739) (lf 286739)) (node (lf 88255274414891845003001860) (lf 8265105201110486532124) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940565910645915652) (lf 936833944174329870) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 197919140266084) (lf 675621311187435540) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 92919001325703) (lf 774711505823563816) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772000427) (lf 7895990182247599030312) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 15973179502) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662549) (lf 134153572876356) (lf 16443662549) (lf 16443662549))) (node (node (lf 1543675923) (lf 1144021520621748288) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 8264952088618760306734) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 1130533261996294212) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260675) (lf 7969885260326791331908) (lf 3260675) (lf 3260675))) (node (node (lf 48932092846103) (lf 117657945423896) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056347) (lf 8265096220299510841420) (lf 2056347) (lf 2056347)) (node (lf 141302345490649) (lf 6125057697579801018376) (lf 141302345490649) (lf 141302345490649)) (lf 3522875))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794660253730) (lf 7822194193255813709854) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1035945575395639430) (lf 1130504671472320532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742765) (lf 1153055654958497812) (lf 7315742765) (lf 7315742765))) (node (node (lf 1946263563) (lf 1144006675268616232) (lf 1946263563) (lf 1946263563)) (node (lf 95119232770189) (lf 8265006128515753967656) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206733) (lf 1130504672680280102) (lf 15101206733) (lf 15101206733)) (node (lf 16577781975) (lf 135254426697816) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 7526974227183351070744) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025317) (lf 9371864819434403758126) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441764505) (lf 114359612014672) (lf 119311441764505) (lf 119311441764505)) (lf 3490065)) (node (node (lf 972861642219094152) (lf 6346391615862070296604) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 1130485978969063432) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 140746616012808) (lf 1990885) (lf 1990885)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 864780748853870616) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 7896017198347805163550) (lf 57727112241189) (lf 57727112241189)) (node (lf 118761216049288) (lf 1130511268676403222) (lf 118761216049288) (lf 118761216049288)) (node (lf 8523735143) (lf 114360215797796) (lf 8523735143) (lf 8523735143))) (node (node (lf 918828891447050372) (lf 918829992434565166) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026049777679) (lf 8264925065921484406828) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158341) (lf 138001863180336) (lf 64327135158341) (lf 64327135158341)) (node (lf 135256306548920) (lf 140748494602276) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 117110136348821) (lf 6420223625954293252120) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271937314840) (lf 8265060178308352278580) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056413) (lf 138005084799080) (lf 2056413) (lf 2056413)) (lf 3440927)) (node (node (lf 1279038238836817932) (lf 7822194192156302082076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17114325151) (lf 1130481581190922252) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 7969732107153134878732) (lf 7047258181) (lf 7047258181)) (lf 3277145))) (node (node (node (lf 9597689991) (lf 918841536836894748) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 9371864810638310735902) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124497688531386436) (lf 13153894427) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15973843152) (lf 14496235568) (lf 15973843152) (lf 15973843152))) (node (node (lf 783713206178758790) (lf 13087801408) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622121) (lf 7822284272944942678060) (lf 35737416622121) (lf 35737416622121)) (node (lf 9002984002601856041108) (lf 1130512370469748792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 210015244697662) (lf 891813885987192880) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 118208171548823) (lf 95667712540696) (lf 118208171548823) (lf 118208171548823)) (node (lf 516123) (lf 117661971955796) (lf 516123) (lf 516123)) (node (lf 14832803997) (lf 1152999579059339272) (lf 14832803997) (lf 14832803997)) (lf 3457325)) (node (node (lf 855771350710796430) (lf 112160655638556) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922744) (lf 140754333827084) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449944167) (lf 130851414065166) (lf 7449944167) (lf 7449944167)) (lf 3260771)))) (node (node (node (node (lf 1204357) (lf 3211639) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 6420223629252828135454) (lf 99517145063557) (lf 99517145063557)) (node (lf 15369674949) (lf 85221681463310) (lf 15369674949) (lf 15369674949)) (node (lf 197919140266024) (lf 101165002326036) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 10268778629) (lf 11275624488) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 7527082322370501181480) (lf 1417261) (lf 1417261)) (node (lf 7449747471) (lf 16510050422) (lf 7449747471) (lf 7449747471)) (node (lf 16443416757) (lf 118760544075846) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161191059) (lf 1144026468625399884) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 116559910174766) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076770979996205891734) (lf 140754334285892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3350935) (lf 1153040265016705092) (lf 3350935) (lf 3350935))) (node (node (lf 48932092846089) (lf 7822284261949826400280) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575917) (lf 137997836312584) (lf 4362575917) (lf 4362575917)) (node (lf 141302345474257) (lf 7969741112153366380552) (lf 141302345474257) (lf 141302345474257)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 127005338443943) (lf 6641611579735509680158) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564335815) (lf 1130522263658627092) (lf 14564335815) (lf 14564335815)) (node (lf 13429720636300764741676) (lf 108861718052886) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5167620109) (lf 13087637548) (lf 5167620109) (lf 5167620109)) (node (lf 846771849111306380) (lf 9371864816135868874792) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 936839992360697894) (lf 1728595) (lf 1728595)) (node (lf 17249001717) (lf 135255768875116) (lf 17249001717) (lf 17249001717))) (node (node (lf 117108257235091) (lf 9371648634557661675544) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 9371909855430677545006) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384921) (lf 1130537660848177232) (lf 14564384921) (lf 14564384921)) (lf 3277079)) (node (node (lf 972878684850651272) (lf 7084261378811794538524) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 137997836484616) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 82472767504396) (lf 1990887) (lf 1990887)) (lf 3457357))) (node (node (node (lf 13221666949) (lf 1008895936929988632) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 112160789856286) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 82470351626262) (lf 15772262603) (lf 15772262603)) (node (lf 17114718439) (lf 17181212708) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 12080930868) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 7527082324569524437036) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 138002668585008) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056435) (lf 140748495061028) (lf 2056435) (lf 2056435))) (node (node (lf 7822230220957885309074) (lf 7822176175558769311768) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 8265105214304626065460) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 1130537662727225452) (lf 2056415) (lf 2056415)) (lf 3178789)) (node (node (lf 121506572181645) (lf 6641611578635998052380) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779568176) (lf 1130494775330652172) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 7969930265536739541004) (lf 7315693605) (lf 7315693605)) (lf 3473755))) (node (node (node (lf 10134610055) (lf 1008913529384468508) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335497) (lf 8265105202209998159902) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510062301381) (lf 13288824902) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577896691) (lf 16375513136) (lf 16577896691) (lf 16577896691))) (node (node (lf 3288457225) (lf 15033172035) (lf 3288457225) (lf 3288457225)) (node (lf 3288703017) (lf 8265060173910305767468) (lf 3288703017) (lf 3288703017)) (node (lf 48934106587207) (lf 1130533261190987832) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445881521099733975230) (lf 1071957873766367280) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 711652314142883974) (lf 7895990173451506008088) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564861) (lf 139652339056726) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 675614714117668872) (lf 17114603743) (lf 17114603743)) (lf 3457327)) (node (node (lf 8191210140077751713934) (lf 139648446742556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 1130485979371716622) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 747675606690611214) (lf 7986864231) (lf 7986864231)) (lf 3260777)))) (node (node (node (node (lf 1204359) (lf 3342711) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 7895963155152276619294) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 1130534357884059662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742763) (lf 9932963860) (lf 7315742763) (lf 7315742763))) (node (node (lf 1006739467) (lf 918841537642201128) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 105564391079976) (lf 59926672416805) (lf 59926672416805)) (node (lf 1504246260973486094) (lf 2097403) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 69826975260759) (lf 13959495760) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1220629) (lf 1144037461594194016) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 7527136368864564609070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 108862053875782) (lf 53332287348821) (lf 53332287348821)) (lf 3514795)) (node (node (lf 101715094462613) (lf 7822338305145354944536) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074909) (lf 137999849668635) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564909264) (lf 972852292208689160) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583082487970) (lf 7822203200455068467230) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14027366537) (lf 1130537656821645332) (lf 14027366537) (lf 14027366537)) (node (lf 15906676941) (lf 134150485868566) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093899) (lf 1008913530458210348) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707709974640019669132) (lf 8265105207707556298792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309199059) (lf 137999850209318) (lf 16309199059) (lf 16309199059)) (node (lf 17249001657) (lf 747687701318516772) (lf 17249001657) (lf 17249001657))) (node (node (lf 86321931657349) (lf 6641539518842936737816) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 117659824472116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368537) (lf 1130533263338471512) (lf 14564368537) (lf 14564368537)) (lf 3375389)) (node (node (lf 221203) (lf 9371657643955939688476) (lf 221203) (lf 221203)) (node (lf 4228243487) (lf 1130517864806744072) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 114358605185036) (lf 1925315) (lf 1925315)) (lf 3408207))) (node (node (node (lf 1543577607) (lf 756694358065217564) (lf 1543577607) (lf 1543577607)) (node (lf 26940786647049) (lf 139648580960286) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 1130537656955863062) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 11140923430) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3154370575) (lf 918833285130780707) (lf 3154370575) (lf 3154370575)) (node (lf 855780147877691534) (lf 9371756731943835041836) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544182333624451366932) (lf 16845176880) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 208914994790460) (lf 828753597881057318) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1237015) (lf 6641602569237720039448) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 116561118134336) (lf 12953526441) (lf 12953526441)) (node (lf 1728667) (lf 140754334629998) (lf 1728667) (lf 1728667)) (lf 3162407)) (node (node (lf 990895282651873420) (lf 7822203199355556839452) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047669808) (lf 1130512367516958732) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 1153003977508569102) (lf 16443613413) (lf 16443613413)) (lf 3440993))) (node (node (node (lf 13355901063) (lf 10603487262) (lf 13355901063) (lf 13355901063)) (node (lf 828755251310133384) (lf 6641602578033813061672) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121509793800333) (lf 16846028880) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 108863999754296) (lf 16309182643) (lf 16309182643))) (node (node (lf 5435924489) (lf 918839888039215168) (lf 5435924489) (lf 5435924489)) (node (lf 1466419) (lf 8265105209906579554348) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 140754334187576) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249067233) (lf 114356189265968) (lf 17249067233) (lf 17249067233))) (node (node (lf 963857191877664902) (lf 7527082313574408159256) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 2056381) (lf 8265060184905422045248) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 101164197019656) (lf 17114587295) (lf 17114587295)) (lf 3277107)) (node (node (lf 417827) (lf 8265006121918684200988) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 1130494775464869902) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 972855590743572494) (lf 6912794663) (lf 6912794663)) (lf 3195245))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 7896161312436369653788) (lf 1351717) (lf 1351717)) (node (lf 11953940565911115702338) (lf 1130511268139532302) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577781927) (lf 1153040261392826382) (lf 16577781927) (lf 16577781927))) (node (node (lf 2751537159) (lf 918841536971112478) (lf 2751537159) (lf 2751537159)) (node (lf 90068884478223274941366282) (lf 95668786282536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 2056296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564565) (lf 17181376568) (lf 7852564565) (lf 7852564565))) (node (node (lf 1225023082331226124) (lf 963877535526600768) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1089970077883973778) (lf 7527082325669036064814) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 119311441649815) (lf 972885282054144068) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105537) (lf 140753863868464) (lf 2105537) (lf 2105537))) (node (node (lf 48929945346069) (lf 105563317338136) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056371) (lf 8265105220901695832128) (lf 2056371) (lf 2056371)) (node (lf 23623114832) (lf 134149546344456) (lf 23623114832) (lf 23623114832)) (lf 3277113))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 94568603549726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 1130494775867523092) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 828743699055116308) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 1008898681950502947) (lf 13624270987) (lf 13624270987)) (node (lf 90673421184014633310388236) (lf 7527136365566029725736) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 663629) (lf 90170356203556) (lf 663629) (lf 663629)) (node (lf 16577880279) (lf 129756868477016) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801155093) (lf 6420169582758764707864) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 7822338317239982850094) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549291054346960920) (lf 1130537660177088582) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3375377)) (node (node (lf 119309428007061) (lf 9371900836136794882072) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559221) (lf 1130480481410842632) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 7969930263337716285448) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162439))) (node (node (node (lf 10000343173) (lf 783709901133471768) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 7084360459103108497438) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362498449544) (lf 1130494776001740822) (lf 114362498449544) (lf 114362498449544)) (node (lf 1957999) (lf 11006246948) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 13087653934) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189316623) (lf 7527055302971760164908) (lf 26941189316623) (lf 26941189316623)) (node (lf 8929188018558074372242) (lf 140754334040102) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248755897) (lf 1153012775078117412) (lf 17248755897) (lf 17248755897))) (node (node (lf 117110136316053) (lf 7895918115857467949080) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542169) (lf 8265006135112823734324) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 138004547862632) (lf 1827037) (lf 1827037)) (lf 3522845)) (node (node (lf 1269899) (lf 94568469331996) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 1130537656016338952) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 135249326424076) (lf 1876069) (lf 1876069)) (lf 3539285))) (node (node (node (lf 2617434119) (lf 13087506460) (lf 2617434119) (lf 2617434119)) (node (lf 31339370061833) (lf 9371810767442782191646) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388872717) (lf 1269808) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248919761) (lf 13153894448) (lf 17248919761) (lf 17248919761))) (node (node (lf 95667109314694) (lf 1144021519816441908) (lf 95667109314694) (lf 95667109314694)) (node (lf 26941189365801) (lf 123156845821996) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002018649834406084) (lf 138005219033136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975227967) (lf 140748629278758) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 87421443301523) (lf 7895981166252251250712) (lf 87421443301523) (lf 87421443301523)) (node (lf 499755) (lf 117661435084876) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 639585917098639368) (lf 15101305037) (lf 15101305037)) (lf 3326251)) (node (node (lf 1288063580369010702) (lf 7084360458003596869660) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1153027620231151800) (lf 1130533258238197772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 114358739402766) (lf 15369543845) (lf 15369543845)) (lf 3162467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 9371909845535072895004) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295867589) (lf 1130517865209397262) (lf 14295867589) (lf 14295867589)) (node (lf 1621353597059760168) (lf 675621314945531924) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10268778631) (lf 783718705078321192) (lf 10268778631) (lf 10268778631)) (node (lf 11745452171) (lf 8264925063722461151272) (lf 11745452171) (lf 11745452171)) (node (lf 5436432455) (lf 16846274670) (lf 5436432455) (lf 5436432455)) (node (lf 16443662517) (lf 135253084520516) (lf 16443662517) (lf 16443662517))) (node (node (lf 3422724115) (lf 954875284275494988) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 9371756733043346669614) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 1130534361507938372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3285391) (lf 1153035866970128452) (lf 3285391) (lf 3285391))) (node (node (lf 31337759285257) (lf 123155503644696) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 9371900864724097204300) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490641) (lf 7969732104954111623176) (lf 141302345490641) (lf 141302345490641)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 7895981169550786134046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027382981) (lf 882790749048438804) (lf 14027382981) (lf 14027382981)) (node (lf 7315693645) (lf 90170020102166) (lf 7315693645) (lf 7315693645))) (node (node (lf 42333143932939) (lf 810742501865848876) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739125925) (lf 9371810772940340330536) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712333) (lf 1130511269750145062) (lf 1712333) (lf 1712333)) (node (lf 140204310421719) (lf 17181638744) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 83418980840614172431630340) (lf 7822122132363240767512) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 7896161322331974303790) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272279) (lf 138002668781648) (lf 15101272279) (lf 15101272279)) (lf 3522833)) (node (node (lf 972878684850667668) (lf 6420178592157042720796) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058205) (lf 10402988040) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 78074720927756) (lf 1876163) (lf 1876163)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 878307490654584856) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061863) (lf 8264952079822667284510) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663051) (lf 1130512368188047382) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 118758262374436) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828892453707914) (lf 1008913530592428078) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 91276186993368266130636814) (lf 9371729710346070769708) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 46734814781461) (lf 108862053597232) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753998905528) (lf 828752498369429540) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 117110136283269) (lf 92369177608216) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405154423310975000) (lf 9371864822732938641460) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1810587) (lf 138005219033192) (lf 1810587) (lf 1810587)) (lf 3473695)) (node (node (lf 1279055281468424212) (lf 7895981168451274506268) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1144019871287591070) (lf 1130484879725854732) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7047258149) (lf 972854491231944716) (lf 7047258149) (lf 7047258149)) (lf 3359067))) (node (node (node (lf 10134560903) (lf 954870333855924252) (lf 10134560903) (lf 10134560903)) (node (lf 89462576903014139050622984) (lf 7896161313535881281566) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12248998395249496195084) (lf 13154607172) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17181819088) (lf 852016) (lf 17181819088) (lf 17181819088))) (node (node (lf 1006739465) (lf 14228676692) (lf 1006739465) (lf 1006739465)) (node (lf 3288719401) (lf 7896071249239915102252) (lf 3288719401) (lf 3288719401)) (node (lf 9003002017000365523092) (lf 1130517868027969592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210015244632126) (lf 936849882931986480) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 118207768879239) (lf 7084333434206809341976) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 123159530176596) (lf 417835) (lf 417835)) (node (lf 14832738461) (lf 81372987424776) (lf 14832738461) (lf 14832738461)) (lf 3506477)) (node (node (lf 999886538786652302) (lf 116558702215196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441906360) (lf 698139315632504846) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986815079) (lf 135249460641806) (lf 7986815079) (lf 7986815079)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 92369580261406) (lf 125906229469349) (lf 125906229469349)) (node (lf 14295801989) (lf 137998239596558) (lf 14295801989) (lf 14295801989)) (node (lf 197919140249640) (lf 107762072190996) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 11342520453) (lf 13087604776) (lf 11342520453) (lf 11342520453)) (node (lf 59926672416811) (lf 7822230227550390878248) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449698375) (lf 16846340214) (lf 7449698375) (lf 7449698375)) (node (lf 134705544077493) (lf 135253218738246) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12013723795) (lf 1008922877850550356) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 117659421818926) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 936857584546742342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3416479) (lf 1153035867104346182) (lf 3416479) (lf 3416479))) (node (node (lf 10330573028832560988180) (lf 7896071238244798824472) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575901) (lf 137998641618964) (lf 4362575901) (lf 4362575901)) (node (lf 141302345441489) (lf 747672311913824264) (lf 141302345441489) (lf 141302345441489)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 127004935774343) (lf 95668115193886) (lf 127004935774343) (lf 127004935774343)) (node (lf 14027382921) (lf 137998642249748) (lf 14027382921) (lf 14027382921)) (node (lf 15906726093) (lf 114359276273686) (lf 15906726093) (lf 15906726093))) (node (node (lf 5167751181) (lf 864785690750451747) (lf 5167751181) (lf 5167751181)) (node (lf 1062952877763674276) (lf 7896161319033439420456) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 1130517866820010022) (lf 5839167571) (lf 5839167571)) (node (lf 16577896665) (lf 135255903092846) (lf 16577896665) (lf 16577896665))) (node (node (lf 99516339626131) (lf 6198817661073102192664) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 9371954891426951331886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272277) (lf 1130538760359821392) (lf 15101272277) (lf 15101272277)) (lf 3326231)) (node (node (lf 1269787) (lf 7526983236581629083676) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 1130504670667014152) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 90169349013516) (lf 1892547) (lf 1892547)) (lf 3490125))) (node (node (node (lf 13221798021) (lf 1008913529116033048) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 116558836432926) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 137998776467478) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 11140464678) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154370575) (lf 13087703092) (lf 3154370575) (lf 3154370575)) (node (lf 131403384971407) (lf 7822230229749414133804) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610133) (lf 118757658394672) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056427) (lf 828753594659766310) (lf 2056427) (lf 2056427))) (node (node (lf 7822230218758660702340) (lf 7895963151853741735960) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973658265) (lf 9371909858729212428340) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826971) (lf 140754334613612) (lf 1826971) (lf 1826971)) (lf 3195173)) (node (node (lf 846763051944411276) (lf 95667980976156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806208975238779568176) (lf 137998104920076) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 1153040261258608652) (lf 7852564549) (lf 7852564549)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 1144021518205829148) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 9371909846634584522782) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323589) (lf 16845946950) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662515) (lf 16509747248) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435940873) (lf 15033983072) (lf 5435940873) (lf 5435940873)) (node (lf 4362477613) (lf 9371864818334892130348) (lf 4362477613) (lf 4362477613)) (node (lf 65426915254343) (lf 1130534360702631992) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445881521099197104318) (lf 140749836845104) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7895918115861830975622) (lf 9371729699350954491928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 139653010145376) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 90169080578056) (lf 15101321375) (lf 15101321375)) (lf 3522863)) (node (node (lf 303139) (lf 7527136358968959959068) (lf 303139) (lf 303139)) (node (lf 614467) (lf 10403037198) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 747675610448707598) (lf 7449927719) (lf 7449927719)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 8264898036627138740254) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 1130538755930636302) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 129752305074196) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 954855485616750627) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416781) (lf 112161460944936) (lf 59926672416781) (lf 59926672416781)) (node (lf 1504262754050588686) (lf 747687708499165220) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 69826975162455) (lf 129756331606096) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 29139004465171) (lf 1144037463741677664) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740197) (lf 7822284274044454305838) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603545) (lf 138001997692998) (lf 48934106603545) (lf 48934106603545)) (lf 3547567)) (node (node (lf 119307280507029) (lf 7896125281440327368728) (lf 119307280507029) (lf 119307280507029)) (node (lf 499765) (lf 138001057775643) (lf 499765) (lf 499765)) (node (lf 1153045214430691536) (lf 74773770403848) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 107215269134371) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 7895990176750040891422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564237449) (lf 140754333892628) (lf 14564237449) (lf 14564237449)) (node (lf 15906676909) (lf 135249997512726) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835723) (lf 810743593928343587) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062952877763625100) (lf 9371909852132142661672) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 1130533259983028262) (lf 14295916691) (lf 14295916691)) (node (lf 16577667257) (lf 6789149506826970382372) (lf 16577667257) (lf 16577667257))) (node (node (lf 99516339658901) (lf 86871619387416) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 123157382692916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843417) (lf 1130534362850115672) (lf 1843417) (lf 1843417)) (lf 3391773)) (node (node (lf 221195) (lf 92369446043676) (lf 221195) (lf 221195)) (node (lf 8523341871) (lf 1130522262853320712) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 118756651761676) (lf 1925283) (lf 1925283)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 774708756574732316) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128485) (lf 7527136360068471586846) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710789) (lf 1130538756467507222) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144045712696983726) (lf 130853024677926) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938911371) (lf 954862082686615587) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260774) (lf 105564659515436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308436063486623764) (lf 138004547862576) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 25502318652) (lf 1153022670817132582) (lf 25502318652) (lf 25502318652))) (node (node (lf 17044108140563) (lf 94568200896536) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526425) (lf 117660629778496) (lf 12953526425) (lf 12953526425)) (node (lf 2056395) (lf 76974940848136) (lf 2056395) (lf 2056395)) (lf 3211559)) (node (node (lf 8117414155484147122316) (lf 7895990175650529263644) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187618913452080) (lf 1130517865075179532) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676933) (lf 90169483231246) (lf 15906676933) (lf 15906676933)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (node (lf 101166412513416) (lf 94569274638376) (lf 101166412513416) (lf 101166412513416)) (node (lf 130305886822541) (lf 14496235547) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 114361557975096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5436219405) (lf 918841539252813888) (lf 5436219405) (lf 5436219405)) (node (lf 11289920812058490978322) (lf 9371909854331165917228) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 47834326425623) (lf 891820488761327684) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249067201) (lf 140751447654448) (lf 17249067201) (lf 17249067201))) (node (node (lf 963857191810515078) (lf 7822230218754297856024) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 9371864829330008408128) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 107761266884616) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 1351843) (lf 9371810766343270563868) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 85221681004558) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 78072305287182) (lf 16577847527) (lf 16577847527)) (lf 3244397))))) (node (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 8265096193911231774748) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953868503918561476612) (lf 891797947900542990) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15503777959) (lf 1153052356020912142) (lf 15503777959) (lf 15503777959))) (node (node (lf 2751668233) (lf 954870333990141982) (lf 2751668233) (lf 2751668233)) (node (lf 11745468587) (lf 7084333443002902364200) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 15838961772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852433461) (lf 114362363281476) (lf 7852433461) (lf 7852433461))) (node (node (lf 1225023082331226120) (lf 1008911880586788928) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1482805) (lf 7822230230848925761582) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1130522266879852612) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162371) (lf 936849884542795832) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301641) (lf 112160387203096) (lf 31337759301641) (lf 31337759301641)) (node (lf 1400987) (lf 9371909865326282195008) (lf 1400987) (lf 1400987)) (node (lf 193520556769360) (lf 135249057988616) (lf 193520556769360) (lf 193520556769360)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 7084324430306089467934) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 85222083657748) (lf 14430036103) (lf 14430036103)) (node (lf 1941613) (lf 972858889278455828) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 1008898686447255592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 7822284270745919422504) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 794705) (lf 91269867372582) (lf 794705) (lf 794705)) (node (lf 17114783975) (lf 130856380121176) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004465157) (lf 85772107743256) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447573) (lf 7896125293534955274286) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384981) (lf 140754334302278) (lf 14564384981) (lf 14564384981)) (lf 3408145)) (node (node (lf 119309428007049) (lf 9371909843336049639448) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559213) (lf 1130481580922486792) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 1153035862943596552) (lf 1892581) (lf 1892581)) (lf 3211591))) (node (node (node (lf 11074084997) (lf 810731499300347928) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 7527082316872943042590) (lf 31338833174565) (lf 31338833174565)) (node (lf 118760544960648) (lf 137998776008726) (lf 118760544960648) (lf 118760544960648)) (node (lf 8523735147) (lf 101166076067876) (lf 8523735147) (lf 8523735147))) (node (node (lf 774704907278172292) (lf 878307492130979886) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060967) (lf 7822203208151649861676) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 138001057775664) (lf 1744981) (lf 1744981)) (node (lf 140753999134936) (lf 828752495148138532) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 99516339626117) (lf 9371657641756916432920) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638497305) (lf 9371810779537410097204) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810643) (lf 130852286480488) (lf 1810643) (lf 1810643)) (lf 3359007)) (node (node (lf 1286173) (lf 7084324429206577840156) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 1130538755527983112) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 17181016076) (lf 7315726437) (lf 7315726437)) (lf 3424599))) (node (node (node (lf 4764917767) (lf 864780749122306076) (lf 4764917767) (lf 4764917767)) (node (lf 57728186064937) (lf 7896125284738862252062) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162573) (lf 2056240) (lf 59928820162573) (lf 59928820162573)) (node (lf 140753462198480) (lf 13288128560) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 95668115988618) (lf 12885426211) (lf 95668115988618) (lf 95668115988618)) (node (lf 35737416622125) (lf 139649520484396) (lf 35737416622125) (lf 35737416622125)) (node (lf 8117540287063797563540) (lf 17181925424) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 210015244697710) (lf 1153052357631524902) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 118207768879251) (lf 9371720692151699734552) (lf 118207768879251) (lf 118207768879251)) (node (lf 516147) (lf 123158993305676) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 7969633025762309292040) (lf 15101304989) (lf 15101304989)) (lf 3391789)) (node (node (lf 10551816850382935736334) (lf 8264952078723155656732) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1153027620231151800) (lf 1130534357749841932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008066820014244) (lf 118756785979406) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 9371954881531346681884) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369609413) (lf 972862741193359374) (lf 15369609413) (lf 15369609413)) (node (lf 1621353597059760168) (lf 90169885884436) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 11342520455) (lf 810740302842593320) (lf 11342520455) (lf 11342520455)) (node (lf 15772016811) (lf 9371729708147047514152) (lf 15772016811) (lf 15772016811)) (node (lf 7449747527) (lf 16846323828) (lf 7449747527) (lf 7449747527)) (node (lf 16443547861) (lf 17181474884) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 1008918477656555596) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 105564793733166) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 1130537660042870852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293443) (lf 972885278631592004) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 139648178307096) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 9371954907919625748556) (lf 1548349) (lf 1548349)) (node (lf 123709890961617) (lf 738665112659066888) (lf 123709890961617) (lf 123709890961617)) (lf 3375425))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 10847144904496058220550) (lf 8264916051025648255006) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564253893) (lf 1130511268542185492) (lf 14564253893) (lf 14564253893)) (node (lf 7315693613) (lf 10066722838) (lf 7315693613) (lf 7315693613))) (node (node (lf 1946263557) (lf 11543085091) (lf 1946263557) (lf 1946263557)) (node (lf 103915460010125) (lf 7822338313941447966760) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206733) (lf 891803996086911014) (lf 15101206733) (lf 15101206733)) (node (lf 140204310323415) (lf 16509747304) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 86321931657363) (lf 7895909108658213191704) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915996881045) (lf 9371900848231422787630) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777879) (lf 1071971070926241872) (lf 1777879) (lf 1777879)) (lf 3195157)) (node (node (lf 7969822186296669536392) (lf 6641539521041959993372) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12684992669) (lf 16845438984) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 7969633027961332547596) (lf 1876131) (lf 1876131)) (lf 3375437))) (node (node (node (lf 13221601413) (lf 918823944382414872) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 9371756724247253647390) (lf 26940786663433) (lf 26940786663433)) (node (lf 630859) (lf 1130517865746268182) (lf 630859) (lf 630859)) (node (lf 17114718443) (lf 11006705700) (lf 17114718443) (lf 17114718443))) (node (node (lf 7527046286980775231620) (lf 1144009973803499566) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91277957943850287122169870) (lf 98967589650476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158293) (lf 138001997414448) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753864687800) (lf 1153022670682914852) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 6641530511650192507012) (lf 7084306412609045069848) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288703145) (lf 8265096207105371308084) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 17181925480) (lf 1827027) (lf 1827027)) (lf 3490079)) (node (node (lf 1279055281468424204) (lf 8264916049926136627228) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1581121) (lf 9395462156) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 7969876222341210996748) (lf 7852630117) (lf 7852630117)) (lf 3391835))) (node (node (node (lf 11208302727) (lf 963877533110681628) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 8265096195010743402526) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124497688531386380) (lf 16845930564) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17181802704) (lf 15838576688) (lf 17181802704) (lf 17181802704))) (node (node (lf 3288457229) (lf 14362894422) (lf 3288457229) (lf 3288457229)) (node (lf 4362477615) (lf 8265006130714777223212) (lf 4362477615) (lf 4362477615)) (node (lf 9003002018649834291348) (lf 1130522266074546232) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445881521099734106334) (lf 972878680487821360) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118208171532435) (lf 7527055291976643887128) (lf 118208171532435) (lf 118208171532435)) (node (lf 352283) (lf 139652204838996) (lf 352283) (lf 352283)) (node (lf 1008927826794610844) (lf 666607514862911496) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3522861)) (node (node (lf 999903581552459926) (lf 117658213859356) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1597507) (lf 1130484879860072462) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 17181032462) (lf 7047274567) (lf 7047274567)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3277175) (lf 1597573) (lf 1597573)) (node (lf 125905424130181) (lf 7084306415907579953182) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377247941) (lf 1130533258372415502) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449976939) (lf 114359142055956) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342651529) (lf 864783491727163427) (lf 11342651529) (lf 11342651529)) (node (lf 59926403964941) (lf 8264952085320225423400) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449698319) (lf 2097179) (lf 7449698319) (lf 7449698319)) (node (lf 1103514964915290292) (lf 17181491270) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161207443) (lf 1144030866671910996) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 123156980039726) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 1130517868967493702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 140751447851088) (lf 3449251) (lf 3449251))) (node (node (lf 10330573028832560988168) (lf 8265006119719660945432) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532541) (lf 137998775836694) (lf 532541) (lf 532541)) (node (lf 1013431976714764496) (lf 1153012773199069192) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 127005338427527) (lf 7084333437505344225310) (lf 127005338427527) (lf 127005338427527)) (node (lf 14564253833) (lf 1130533258775068692) (lf 14564253833) (lf 14564253833)) (node (lf 15906726061) (lf 118757322850326) (lf 15906726061) (lf 15906726061))) (node (node (lf 42334217805837) (lf 963864884028997667) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 8265096200508301541416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7718215763) (lf 1130522264866586662) (lf 7718215763) (lf 7718215763)) (node (lf 16577896633) (lf 135256305746036) (lf 16577896633) (lf 16577896633))) (node (node (lf 117108525670547) (lf 6346391613663047041048) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 105565196386356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777877) (lf 140754334384208) (lf 1777877) (lf 1777877)) (lf 3375385)) (node (node (lf 237595) (lf 7822131141761518780444) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 1130511267736879112) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 9395634188) (lf 1892515) (lf 1892515)) (lf 3539277))) (node (node (node (lf 1105927) (lf 1143997876691820568) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 117658348077086) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772246155) (lf 1130533258909286422) (lf 15772246155) (lf 15772246155)) (node (lf 17114718383) (lf 114360350015526) (lf 17114718383) (lf 17114718383))) (node (node (lf 253967) (lf 864790095440904244) (lf 253967) (lf 253967)) (node (lf 105015105872015) (lf 7896017206044386557996) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 138003205521456) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852630077) (lf 91266444820518) (lf 7852630077) (lf 7852630077))) (node (node (lf 7822230220957683957892) (lf 8264898033328603856920) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622761) (lf 9371954894725486215220) (lf 12416622761) (lf 12416622761)) (node (lf 1728715) (lf 1130537662861443182) (lf 1728715) (lf 1728715)) (lf 3309861)) (node (node (lf 990878240020267148) (lf 7084333436405832597532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047702584) (lf 1130504670935449612) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 1153002877996924942) (lf 7852564517) (lf 7852564517)) (lf 3375457))) (node (node (node (lf 13355835527) (lf 756694358199435294) (lf 13355835527) (lf 13355835527)) (node (lf 101166412513444) (lf 9371954882630858309662) (lf 101166412513444) (lf 101166412513444)) (node (lf 114912724033677) (lf 13959299099) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 2097200) (lf 16577880275) (lf 16577880275))) (node (node (lf 5436219407) (lf 17046986878) (lf 5436219407) (lf 5436219407)) (node (lf 4362477609) (lf 8265096202707324796972) (lf 4362477609) (lf 4362477609)) (node (lf 48934106488855) (lf 1130537659237564472) (lf 48934106488855) (lf 48934106488855)) (node (lf 9408965512754617893054) (lf 140750776483888) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 963857191877664914) (lf 98966247473176) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548459) (lf 7822338327135587500096) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 91268592222216) (lf 17114587351) (lf 17114587351)) (lf 3244337)) (node (node (lf 319523) (lf 7822284264148849655836) (lf 319523) (lf 319523)) (node (lf 680003) (lf 738675560569667598) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1153012773601722382) (lf 7986798663) (lf 7986798663)) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855906) (lf 9371702681051725103134) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5839052807) (lf 140754333843470) (lf 5839052807) (lf 5839052807)) (node (lf 15906726059) (lf 134150351650836) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 954855490918711336) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 117659019165736) (lf 59926403915789) (lf 59926403915789)) (node (lf 1504262754050555918) (lf 90170355744804) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 13798732086116386390102) (lf 135253889826896) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 46731190509587) (lf 5829873772398985314328) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740181) (lf 7896071250339426730030) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348761) (lf 1130533262130511942) (lf 53332287348761) (lf 53332287348761)) (lf 3211529)) (node (node (lf 101715094462601) (lf 9371864807339775852568) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 138001863180315) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 1107960283043069960) (lf 843877) (lf 843877)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 711652306357305368) (lf 4630683653) (lf 4630683653)) (node (lf 1035920284480454790) (lf 8264925058224903012382) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335753) (lf 10403102742) (lf 14564335753) (lf 14564335753)) (node (lf 15906480301) (lf 17181098006) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293049477) (lf 878300895061114926) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 9371954888128416448552) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 1130534359494672422) (lf 16309215443) (lf 16309215443)) (node (lf 17248985305) (lf 7969741127546529169444) (lf 17248985305) (lf 17248985305))) (node (node (lf 117108525703317) (lf 7084261376612771282968) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 139650057355316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272217) (lf 1130537661385048152) (lf 15101272217) (lf 15101272217)) (lf 3440925)) (node (node (lf 1286299) (lf 7822176177757792567324) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 137997836943368) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 9396092940) (lf 1990851) (lf 1990851)) (lf 3539279))) (node (node (node (lf 4764803079) (lf 783715955829489692) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 7822284265248361283614) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 11007123492) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936173) (lf 135251071254566) (lf 17248936173) (lf 17248936173))) (node (node (lf 96217938911367) (lf 1008905279020367907) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071952929991475342) (lf 112161729380396) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307415701) (lf 130852286480432) (lf 119311307415701) (lf 119311307415701)) (node (lf 25502253116) (lf 1153035864956862502) (lf 25502253116) (lf 25502253116))) (node (node (lf 47830836387863) (lf 7084324427007554584600) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 123158187999296) (lf 12416524441) (lf 12416524441)) (node (lf 1663131) (lf 7969624018563054534664) (lf 1663131) (lf 1663131)) (lf 3309863)) (node (node (lf 1302559) (lf 8264925057125391384604) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 972862741059141644) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 91268994875406) (lf 15906676901) (lf 15906676901)) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 13087522846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101166412497032) (lf 7084324435803647606824) (lf 101166412497032) (lf 101166412497032)) (node (lf 130306960629901) (lf 14496784472) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007157) (lf 118759604551736) (lf 2007157) (lf 2007157))) (node (node (lf 5436219401) (lf 954868685058244672) (lf 5436219401) (lf 5436219401)) (node (lf 12148170899) (lf 9371954890327439704108) (lf 12148170899) (lf 12148170899)) (node (lf 65426781003799) (lf 1130512371275055172) (lf 65426781003799) (lf 65426781003799)) (node (lf 17249067233) (lf 140751984590896) (lf 17249067233) (lf 17249067233))) (node (node (lf 1253401) (lf 7896017195049270280216) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 7896161332227578953792) (lf 1564843) (lf 1564843)) (node (lf 193520556769360) (lf 114358336749576) (lf 193520556769360) (lf 193520556769360)) (lf 3424565)) (node (node (lf 1368227) (lf 7896125283639350624284) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 137998239137806) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 140747018207246) (lf 16040911047) (lf 16040911047)) (lf 3260781))))))
set_option maxRecDepth 524288 in
private def p29856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ca821c5f100ca08ba399c8050e6541063548176867f084c0a6833b867e0dd419d503f83720efc3758f3703c53e4603e8f90a07b05ac2bc8510a07704fc2b584e88d3f169434f87e71042204a0bdc17b1c26063c73f417b831a064c70c417782f6006c0bb5039a07240ec727825f1d0140ee131826b1c8d40e66c18d7b04c235d281bc1fd009a087281ac3b71f4940ce1a38343130940c6087814ea05f12c429e9020a05b008405d8f46a05702d47e88631054e40a6415876b900e1daa3b7c7990edd409e2f78610a04b17941125023813e031a120c3c704814086381859a9e8b3d14167420983ea00e414f8208a03f043c0aa501d86b6406e38283eaa033052c19c5017813e039280ac09f01c1404e04f80caa0233da41c686790609403e0ff8605048140361e08fa6a0170394144809f057516761ad83ea8b3716742a2859a8f170dc43cc878aa0130fe42f0841b0ad6138c1ee41db837e076a803c35b07c5401604f80c8a00707140df80c8a0031e9c404c82110113ffe04f80e29ffb0804144802a9ff70f041f14ff987e601a4211480d900a20327fbc1ff0c02170a40ac8210e3d1dde40a87769feb183c7f9c22d1fe31f943f64fef803600840714fed850e0b6a3e1c81d0f853fae2e186d30cee1582412c3b507a91c5641287151fd31f642c1440987e210227f3c81f0f493f967f28fe71cb609147274fe784ba09447214fe59c8a39b41258e549fc707d41044fe187e2172c20447818b9618423adc34d0eb6207c3c04fdf850e028c0704151821e05427eec44f08d903462bd83cb0de90336066801101a13f6e25481049f4b3e942c14fd98ad210342414fd783720eec06d81e49fab12b43374fd3878a1b4435186fd0de51f2e1da87ca9fa30e8431886de9f9f0e5c7e6c5851f4b0f647cbc7df0fc21e520f7c1c103dd07c61e286f4839b15342a281f082b306dc2c184d50399054e0a9801302b10fb60fe80470bc60cac13a822287d70fb41b983ea810b01ec0424f818da21a8c379854f0cf93df62c287398dda10ae41887d6880f207439c4009801200047c0408587f6142c301842a81070f2437b400580be03e40028e6680af17341044007929619344ac400581f2016c717800501f2017402c80571bc2395473882d91f39001607c80fb1cd20fec07c80850106017402f80571caa07fc3038433085639b473584f1085a17ac73280071f2e101c0028e4508d213447088e6f1ce601442ef833304463df47d24fcb8bd6184a203c0090002101a7e4c6930d951f2e1cb83d88e1b207c3f645238e1a1f2c2914fc7821e05e237bc6d10ded1e1640287849efb181c1fd80f9010a016402b8de105b210ac7388e6d0866142c73a8f7d08d2001c7378e4504de19943664fc587f207f402a802a9f8712e42b04fc186460cc41c64fbf9f7a1842407c28705651c46388880e9833306c60c85609f7b1d543f7412b8faa1e82002c4d3000a0004095475590421d523e4c11107191d66087872f80a20ccc0aa40078bd6172c00380011f2e184405a87f704121c4e3898758814f071405344078b9618447bc840a8257148c20387c9104202cc397812a9f03148c7c0840a9f7720143e54fb98bfe181c16e4fab9eee2ff23a8c20f00551c763a885850e3a1f8a3a3cfab0e8d3ede32282e0906f1c643a647bd906e1ef27bec5ed1ef93ed636882410c02181437b4fb38c0a08fa7d8c1ff04813ebe08781729f5b0ebc0ec4fab90661f5a7d4c149026e00aa0a1c133028600aa7d3c28705c13e967338f9d1ca907662b581d89f4715a42734fa187f610aa7cfc3fb0c0e10aa7c4c1bf1f113e760ff860704813e6e1d483e89f1f18fc7c74f99897213b27cbc5eb1ef93e562a08f1c9f0f06fc7c347b990661ee2398c8050e611ff640a87fc9f2720843ce4f918c0e08fa7c7c4ad09093e3639e87d88e331c643de4767904e1d9a7c5cf3d0fb11c5e38b87c69f1315b47c3c3a903b53e163d087d50ead3e0e1d38f66880f002400084070a463e063ce88210f913ca62b68f289eff1dfc40e873e8de31b443784f7d801200042e584091ef718447bcc79d10421fba7bbc1c1038a038a7bac77f103a20a27b9c28705b93dc63a1882c9edf02a43138f669edb20c44114f33874e0f8a1a8c3511e653dae06081da9ed30804101838c9ecf0a1c15c4f659e9a0f5a7b1c7190e5204127b0c7910e7b209c39e472b8f2a041438dc71b0e553d7e1068f5d87560aca7adc0df03e11df6413877c9eb30ff41ff85609eaf12d42814f55863a3d427a9c11b0cfe13a27a8c28707560e327a7c1b703993d3679e87909e970eb47a4c13d07b93d1e0ed81d7075a05523f2c81f0eb503a606a8de081cf039c00c80e88f2f1c743cb47758e3a1dd2384c7090fca16927a2cf450dd920de40388369e8b20dc3b9c8070ee51dc641987709e87043c0154f41838207c279fc4b909d13cf641388249e771e3c79cc8330e8d3cde41c874f8fc21d3a418c83310613cd605482b89e670e941f14f3187560ad2797c5a50fda207c3f24f2d87b23cae41888330f1d3ca60df80c5075e076a793c3b5072a06dc17383d901621e540e787438e361d0a792c1b70162073c791c1050e7a209c39341d9837e04fc0ec43dd837e07621edc3dd06c60f6a790c1b7072a073278fc1b9076e078a78ec09703653c6e31283870ac1) (ReplayFast.packedGroup 6 0x1764204511588a61892879c4d321e5444e303823c9ef73dec204511180d6027c86a510f80720a647f1510d80ca4242885c7c30a8544262f18222a20f151428851058b4e0882881c3ab1ecd44060b38118a1ff134c20550fd808217347bd840aa1f71a4c27550f984ba43ca87bcf6d0dd943d62f890dca1e717647f18f85081543c67df8056a1df179411150ed86fe0ae2875c5e5044143a684584f70a47148c3d450e780da067c04c50e5808e0872871c5cd1f7d43862708154a1bf04f41d6856d07b9437602085cd0c1e1fbc7c9875508123f8c22d82932095436e2e68610a1470104205820b098e428a792c5f11e49122e2f882570459121624285490915436686a90d7804205e286ac5fb00d21f94830822ca1a718fc33550d185b218047d8481f85b2207a867cf471d8143363f78f93094a3f8285bc5cb216d422e033908aa197099c4aa50c98b061d943ec50c7851e170a862c4e30835430e1e183e8a18313940aa50bf88c63f8285ec5c720bd42ee39e8f20a173171c30550b78f423b0285ac7ef0c1542ce1e083e6a13717fc7d04f259e4a3b2282dc3cb20b315ec7a050518fea184a815c13902313fce2e486109d8300ec76045d58baa102a7f8cf7908093f762e587a49d9b0ea41ee4ec7878607aa724d0590c2538b67168e489d7b0bfc08c482190423b3475e82511d8d3f1e2b681d68c2b139c2ab84828c2718542cf86129f6b1fb43054e2d9c9a13dc7164f6b8af607ca7adc455014d3d1e7bc87809e4b3fc43c04f1b8f02172c01f87ef1f26102a764c063058a17c41164ec188ca3f8275dc6cf0ce61b32419c5c90c29209e2a784e890432084764824d1d81208612a82671d75207e300823c903b172c81347318e62003240bc1bf1e8d201e1cf8f248f4b17c43d248058b8e416a3f5c5f11fe51fa62f8909a8eb701743ad47e1874240aa3efc1ff1f691f5636a8f1a8fa701e47e341f587e6414202bc1f500ad1f462518fdc83cb06e40f247cf8ada3daa105c1f50415073e0db81ce839306dc0e441cb836e072a202c3f10809079e0dc81e683c706e40f141e183720782114c1f70451108e1f98422845b07dc116422b83ee08aa3ccc3c71eb51d163cc87448e5b1e6439647b58fc21f7a3c6c7e10f690a163c682848e471e34391470f8faa1c3a3d5c7d50f551ece40387b28ec7201c3b14729900e1ca23bfc81d0efd1d96413876486e3209c1b847b1904e1ec23bcc8330ef11c2e402870a8f9b201440b42fd90420bf2383c81f0e0d16963f585a48f131fa42d245438fa2150a3bdc7d30a851de63e685428ecb1f3c2a143718f120dc217ec77905f91c2e3bd82fc850b1d94142400d8e160032383c70700191c3e387800ca10306fc840506780d2419a120c1ff048140960fe90248413174c1044f3387823cca0f8c6d103e104660e181188cfb1b4c33e429184020a42377c6d10ddd1bce36886f28deb1b4437a423d83fe08f211dc1ff047511661fe845883ab06fc0ea41d7837e075a0eec1bf03b908960fe8224844707f4111421f83fa087a110c1fd044108e60ff823888370fe420d46258daa1892182c203060913161ff84c4843b07f410e41ed838207b20f9c1c103e507ae0e081eaa1630e8c36e50af80f23eca068c6d101a13e7603e8f9ca15b059401550ab8ce61ac2117c5f103ee183411742bd8b961e8485342b7856e0ddc15e50a980e23e82853c03f0fed3fd60a78021018d1e961288ff48e1b17bc3d2870d204d4296139806f047f07fc300823ea1470c1c0aa50a180de09cc7d9505b84ce183a3d2c3f30f4a108c27881789fe709440fb8fcb058e3fca7fac1f7058e3fd23d0d05b0f41427e0bc802101c942762e4860a810715dc04147c7807e1e047bc87f68a07150c3e38502a137095430685f8a133026400880e4a12f07fc302823aa05b15b48164fb383fe3eca84ac7d90f83209c3e047f787e2172c3fb50939ec20f4a845c3f3211541262f890489f3f01f47cf440b87e2102a848c1f7045d423e03c900ea11b00c40c78088a11713dc211505783ee415a3e3c7c7103a1f42050c0a10ac142262e590878bd6183a40dc5c9204d1f9e7bc90268e6b15a4274400b8be6185c3508813103620843c687e70e6a169400581628ff720843fd50858baa135c344475b84a61d6c2fc5083853a1744234907c8f0f20cc3c383709f230f1438083e889df07fc7c844eb89d6151c277507f80d241fa840c56b03ad20663d588190d410c9e193831f071941fe832847b0bf141f630b8632a0f716d42db802aa0c30afc072447ba0c21eaa238c47b08e215823cec8210f3a145283cc6a30b8541de02f9064a0eb20843f385a490331f5440c507383fe08fa388c7110f41204640f8810a0e30fc401a840aa0df066c7e3506d8e7a1d22835c28f0719205640a879ca0d300d428a45f983ee17e4117506783ee17ec117506587e617dc27a8422a0c71fb43074761879615ec0f7460d8c1a1d82830c7d50ebd417e3d5905ba0b6182a82ec5fd0d6216e432e505b8faa1fd282ccfe70fd9415e163822c8a2b0fc42ea84d10815144e289854f0a2941562959053897214423fbc4d3081518363c687f70c1941462fb85010845413e813805f209b1fd404487218faa1c82825c0432025410e0fb9042a09307dc12a822f1fe2184a823c65d0df21bca822c013001e)) (q (ReplayFast.packedGroup 6 0x6fc0e28c6117fa321c0df81c502560324063845b08fa0a4c1588cc91fc2327c3d181b58e26015a095c5ef01522ff40da81bf009e01349078cc9193e337c066829300ae1d4c3ab8fe70256108c204844f094a447266fc04f199217bc5fe8c8708f23344866878099472f446438ca3199a337c02f8d15005a33f268accdf2422481267ec5ef01522ff464381b5037e013c0268cc9193e123c6688479019a0a4c02b87530eae3f9c0958cfc9947321c2af85550a9a156c07980ff1946345460c8d2f2422003c7bb4d158bde2ff464381bf1a2a329480180cd005a013c0268293194217348784d158bde017c0548bfd036a00d484487ef0fda3e4c7f38cfd8846125488e4ca397fa321c0df8d211a2a11e49089235019a00b40268cfd0526328c8448fbd00ad3406652900299730ac47254ca588f211f46804c61805a00d40198cc9193e11f415880ce982719846434bfd990e090c6308cb9194a3274912807d048631846528c9d244a32e403a8bfd04d2304c68d84990922351c3308d2a97fb318465c8243194a32749128075199a2ff424c849119be33663308cd0994b329466c8263193d3296134825b194931866308bac993b013464e5085901a1a22388c711210941ee0cc8098993b177c158822098c3090c64e923718c2024c83d9072a42311e480145978a7a165a64ecc9d001e010c9124c9da47232741218098993b01bc64e8cd92422329a91cc2430bbe08841589225246f01bc6305235809e11dc8015233870e0de40df81c50192033402682b4a463070c0e281ff00fa00aa917c537089148b62e382570c1d48ae1d186dea4533cec1eb511380fa444a630cc6118c932e69148ca704d232e2914c24f04ae3362398c24d150904b6398812ca44f1e1c3eb4bf58d5214325e8d22518ca2f4407780f917ea01ac5d6522598ca2f440778f7717e9488e232803b05321764910cfe31f0a1022871d0e3221d487e2f790cea43b09448674c6198c2094464151c780a2471a90dc4f12429486602c8433181d443e12e910ea42f3ef4906521580be108a909c61d1fed48461258c9ea41f172c2e68cc900aa327a906c5ed0c21482e10c82b2a0f7070c0e2907aa40b33342478cd08413481410452099eee2fb2903c469081148163ab87212275480e0e281c101d70b640754c43838607040bf818102e6310a841c05d20ad2006841880102561022900c3b707ad3276900825d04a23272900cca5048a32e28ffc43104f147f612e90f0a3f701a43d251f982be0782291c4f50a46419210fc32b043d47de11882331f4147d605b81cea3e70d7c0d7805104fd47c631a863b0b8547be2ee85db09c947b67b286dea3d71aac212865523d308cc30451e78daa18842b050fb829a43ea208c4ad0822112a8f2c16f02e200aa8e3c333238d478e1fc83fd09013d1614180d91e8947862bc816b03d9477e2bc816b03dd3d1617483bd0c9a3d128eed1cd1f1a160a8edc4a723b347347c685848e5b1cb43f151d7884a11028eac0c103b9474e2ab85510a2147460f282a98e8e160a152c2a906ca0a928e7c52b237547361cf80b1039d472e25a851d09b945268a491a0a39304f419d51c78bc608928e2c6a90d99470e1e482e38d5215dc37942df85c60dfc16f51c1827e42028d3c3ad234d46fe8b18fd08dff1bfc8dec6570de946ee09f84e6a37305b40d846f587921bd28dbc5671e953cae79586eaa36b1c0c2cc51b385060ba43f0431b8d0e0c6a8d8c12f098204628d7c0750471466e8cd8828a35b0efc37651ab8ae616628d4c0a90541469e09e81d4a2e3046c8b851a587820d427dbc0d31f6d468e1a983e69eeb177c10f47719eea0c62167c771059d468631886e0a33f178c365519d889e11ba8cdc7c309b9466631e86370b85465e1dc86eaa32b0d0c41251518e0a45428c9c39d0d0e1b728c8c20d0669463e2a88486a31b0f548c5cf4d0dbd46260a284e8a2b70e748ad86dca30f180411d51858cae0f2416e807505c1460e25e81188f8b1d143e2518186ba0f8a8bfc2b30bbe088a8bec3a322f7189c36f5179827a0ce28bbc20d066d45d61d3914ea2e712e428751718cfe0ce28b7c70522cd45b6227849ca2d701d40155169811609fa8b3c35d07d5459638283e8a2c720b43da857e83cf036c0f34837906e12728b0c3bf0dd63cdc0f2515f8c9a1bb28aec1211e9d456e7ba831aa2b31bb43de849ca2af0e0c15a515586fe0ad28a9c14b07b945461a983ea8a5b15c42968598a29f0f041f447bfa29e11b23bac7750f7d453e3d98740a29b1e34416514b8bc6087a8a4c82b0f6611ba8a3c051043908f610f821d0b4e003c11e4fdb816a035417481e51fb64516394874ca287011c11050e1821e067402590e0a2831f948334f4380e63d0a89fc5fb045944f60888304a1a301d4868513b800a022240ac5f121b51fde018908d102a1fda2eac4d70ba944e601a904ea26f1fd4307481f80ea207a89ac5f10c2144ce2f88780a2630ea41f1512f8fca4242896c04d0441428e2ec90a2a25715e47a051298f0a0d32893c07920e5449602885e30666088a887c5cd221d448e2f280550835188e3c883d68523188c1485121806a0222828c72120a13efe2e685eb1f7e443a88fc10f0652055288ec5cb0816102425a877b88de1ecc3bd511b8bae443a82bc5f520ad44661948222a22f) (ReplayFast.packedGroup 6 0x2eb4920523ba49a48ea928c6f90cd903ee07d8db6a49b4944313835706b21be40688f55249a495e1e48fa69eab1b4407383c9050e3d548c28ffea4ab1b442bd83cb1e8248f47b480250146170c929c3010719494632b865f06ae493e1ac924da4621a52925c3f907f6110234ad09f2489179e06a81e48827104c34a85e6a493281c6018b8aa48f0e347b4828b0b8549160739244a41f0eac90752459bc2490e06c80d7147d49061d5857b07963d0491e80a3013e0ae291fc289247b07bc7a0807301c92eb61d586d10792195c1438f73230a0ad418e8bad1ea2155437b523b86ae1be48ae923124731be473b52379e760f4a91ac04f0835427e2bd83cb185a07bc7a086a900e6427a918c2f705de2a32916cd79244a3952854c44b21521102912c06f04713d5614383ab00b23d541595221881a120290cc40d242314e4275520f856a483618e838ca41315ec1e586f6a40b052c0ee52038cb6170a8fac2ef0f9533462b58cd0a39f02d48cec4a523390a9e31882a6a3771be48ae511d8a6e44728d0c79707ad4626858811b0cfe13aa8bcc539237545de1d780c5057145c606b81e4a2d71e3c1e9515d8cae19a23f0c3971fa21f8441783690f2e0f6268ac3ad1a29455e2ab8480a2a70514275513f842a09fa89dc7990055447620684eaa22f0d241ed50ff8d0241d287ccd6906fa328a153c0b5054d1e362d386b08edb1e343b650f3a0f219a2878c3ad07b943ae04b8bf0a18b0eac10d90a3850e0ad283cc6510caa170a7edc3bb1fb511ee2fd847aa05b17c49164209872e47b201cc0390411409602090f8a00700448164ca58ad63292120c07d04813efe2f590b89f7b17249064fab8972473a7c2c4a323393dde1d691789ed70e6c8ae4ec9805e44ea6fac255226535a61d591769acb09747df4d63807e43fa385c1fb0e150bf60fd82fc850b07e41424d47873e47d2613c53b184d34be1d181ce9a57010488b4d2180d244fa10fc5e3043d175601f85d49a370e848d04d158ad6454a0fac2511d91019e03381f48f9f06fc3e7479983821e62389c3a903b108962ef82248bc317843894d0180aa43aa67ec0552049337e1e191de99b30f2432d82331ee5335684991f499a30f740ed809f1f5133360a481dc99930efc3754cb987461cf479e8f4f22e242c2659c123195f0e8c7a74ca787260bd41e94ca582961a4c2744ca39942170c36983011ea1328611986551ee5327e09e835506760cd433a82ff0b86195460941f18e0207c2643c65719071be40684bdf97c22f7c2b04c7386e60ad2096c1e5228a041a04dc09b006e04b2630c15f03c5317e28f85869887160c215c42b0dd530b62bd83cb0de5309e2a2854f18471a4c8c44c1987060dd410682b498270b74170809f22d5303e1d59157066d302e1d58357041a455c8bb4c0780ea403a601c0b3039d2ff61e486570de12fe6353907897ef0f2c2bd80d10de6194c83c4bf1841a09fa5f6c3cb1ed5089602682b104492eb61378fb28fef00d42e5904f0bde172c81380350fde1fb47c98fe70816147490a42418c0e3e842bc824103dd1d5e01985cd209d122e02e848a8ea7172c3d090688e3f3e4c3aa90a28e27014c862454d80da043c0cc817888f7422c23d910c88f311e42a6826904ae37ca2a6cdfd049e37d223ccd631aca09446b441c58c1a08b2075c5d90082488202cc059175a321c5e8804301d506d63f78755025701042ec8fe281d706fc0e280c7019f18fc064405999062f440408c87037e071407583fb036a01640168035006600c49188ca50256033c2168cb880b306d45e880590a9a11e45e880eb036a01642a683fb0e3e48c402787128e3f2f4407581b500b215340e181c50e263f142168e4b1a5e334465985cd0abd1c4e7bb8cc901e6300a2a6cc87194a003c8014059836a03ac5e88c8700b2003c03b92110ead01660da805908f315346098f7708f1153666c8c8680b301642e581b501d62f445fe854d194e334402e87130096309c3fb843319a91c4e9088c868a9b3ddc0798bf90a9a157e02e87a480b306d407583fb17a201f4918804b18ca03cc904805907f648c4026807d0b962ff4079854d0e3e17ac3f787f51e361d5439084d30e2602247bb855e80b30fec918804d009601f4901875300b21d5e668847981e6302a02ccbfd190e06fc23c8433019a0a4c3ab805901e61fdc66a475797ee43cc6074753984e03cc5f6471fa11215322afc0592432302a2a6c55f0aaa15342ad8f7718311c4e6218125041506d60da800f01fe03d47d541b5836a2f443898c87037e071407f80c70ea63e143ab4713a0062f420dacbd1190e03fc389412b994230b42ef8c9d05620894194827c81d72f440408c87194604ac075802d006a00cc01881b509421c7c23e8c6c8e3f06fc0e280cf0562328461185dd0836137c22441b59a02321a075cbfd190e06fc0e280eb01fe032490880c70e3e0a4c15887a3036a392a38fc45b1fc23292075cc8717fa003c025871f18c2116c0758f931fc203fc652471f809a012c0078bfd052603ac3aa805718bd03ae07581c303821c7c3d3808901e605fc63985ef084613c47bb817517da06045f840eb838a070402f805d00b232bc0758c0698c306fc066412b825633323abc45b08fa3f84664475397fa321c14982b100ae327a389c1bf038a3182095c05f190e))) (q (q (ReplayFast.packedGroup 6 0x3ede8d68fb703c9497e14383ab072e2a8410682b52277189c31f86df105a1d0c958409d85f6497c1dc82bf013a0e5c1dc83d90f223cf44f8813d0f1e20c4961913b25260df41c281bf07563d447b4830124e6191483c91ad111149ce1d5924522f649ca89dc1bf07560f1c8d38f4918ce02e405f854511ea4ad47b4913aa55f3dc469752759e7a1cf469786df0152189c881518f8a8a463a92bd25716e9497e92f8b74813b0e5c04e83d8a4bf495c17d47e18daa0a2c1c646e98756086c348833685f70bec930925d072e0f643c8873d0dd22b2c3f091cd1652437c4ef4f77875a437c8d38f490a8a1b7433f8f7723920df495b51698c8a19aa38dc39725660f62083c71b020d0bee92e925f24ea28fc17d813d22e20e5c3a48f391e7a1e3c36d923107b10bee92e839713be45a404e81e507b21d24918873d05f6046c7a75275a4be497493a80d514b149d617787cb0f1e3ce40f28a58a15b05a48565169a4ba0e5c4ef809d07b248c4077820d05f645a4697827f0e8a068c41792750d95497e92f92af162e469c05f80b9015204f41cb82ef0f961e443c98f3d0e521b74080867f01023ddc0d4820305fe05a447a802aa55f49741cb86e913be02741ec9231041a45a413f82fb0236068c7a786cb0e8a20bc93a42fb841a0eac36d8335105a30643a1863f255d02761d582930f220bec39e8f3d1a5e300c85886df013a173c14252c582363d3c4f846db8756083436d46e985de1f2c3c88f3d0f1e20c492e8397060e08ec2a092750d961a6432686e8a48b031492252b38f221cf495950598796034c82c52c384361a4419d52c18cfe35a28d4c205235207727b1cf630e994ace9598ae4a30705948c146db866a0cec60c867f0c4e1b6a8b4c20d257e45a480752bf841a09da95ec67f100714ac25c903a850b186c14288030c650bee3c8878f036e32e417d8786a5733cf436f52b79e82013480952b583860bfc7a852a3874609ec7a752878d221b2a92ac0df250d47567e8914da29a41026fec14723a937ce0738de08deb08ec5af427b9ee242c211dc31f167a2dd437a92a324aa490c95a926125721be42a086cf0d9a1a9c11d80971e3a06c48e3908f04f508ee073823b1be64adc6fe52bb8f1e3ce492d52b981ce378a95ad24321d64ad437c85410d9a1a9c11d80e71bbe37a495bc25515414ad607392431bc54ace8e689f0a56327c46018b66a55f277c6018b28a54b12b486952a18432401293cc0d1079615ec95092a4a4ab0f2c1cb86f90a823e0406886cf0c9e194c33f869124aa0eac1d69279255e47343a2882f1a361b843138fd516cd4abe37c80d10c9e21cc4388bf6a4ab1be406886530d22193c0e09254a5471bd45ba92a324864ab607392ab8df237ba951cb750dea4a8a954c6710e214a9e7a0809f24794a96329864f07560f2c2bd81c11e8248f492a809f05754a8e37c909e85770eac31e821b05754a867a0929f814648f294ec135028e00aa92dca5924b6079294dc54503b94a667b083d8a52f3cec1ec528b881a121280cc3ad2031473e79d81e48deb2dd418f86f51679410631891ce984f135c78d46f58df22ff435386570dea321c04183c90cda19a4256925715ca0bd48208541184e1b3c3488643051e499416e809723ee111c891827ea0834a2c82086b5087e10cc21c8e631ce639b46bc8e2f1cce39942e4826b006a061c82752578df22ff43538657190e0f24143925724ca46147ff8f5ea52b115491e47df8fbe01d482c5293872e49d47bb89f0a5231f2c3c78f391fad4a3e20790a8a51b0e0c1bb8387218d4a2e8208e631cd638bc0c5898ca5130e0c1bb8336a50f03740155285826200aa941c98d16e2057c52c5281860219f2388c7110ba949fe018818d04d6413a93ec337067249ee0288220a4f322e445d85c29f030c043468f80a4ef150436552758cfe1b72041c6a9010549ce14383ab1ee60b8488182b503fe027c03a9233041a08648398f510b6a49c617f802aa4df1a44364526d87563d447b483010b8549467508def09223a5a18fc31f16bd455e2b4840d22ae1392927c3a1239a3dc436f4bad90561ecc8ce431f96ea2cf45d6831f249d49162b681dc8d2b1e4439e91cc863f0c7c930924524a20c7c930865f0d294916332866101a2491218fc31f24d712b4934c65724a1492611880df05bd187e09a802a863f195c928865707921b4433286f501a22ff42a78545063e0d5c1cb926707920d0435b86a70d7a1554932861f0c8617748f78e731cd60f4c732879109a21cf4924526785ee0bd4540471b8e361e52932c2dd24b20b826eecddf1bba092c6f4524d87ba49340ed5263827a0cf2863cf69218e0e3292dc0d714b115561db8a58863f15542a283ad07ba076c18f804b071a0a34065524f96ea2cf492d8357249d498617782f51595493e37c924ea4bf036458b525d876a2c5a34ac3590d29496e8dd8b74a4b301d4839524d8096032a920c1db07ba012c809523b9ec20f6a7aac2f50fc12eb691d8bad0df218fc5bd84a5089e189c92080d114c63d5492b8b211fae1d243d8846f089e298c06b84a51fae1d3438c849d1bc20bb4555820d1bba35946f452418c7e2dec252844f0c8a195c59080d92482298c41b8fd6a483194c32b862700b218f431b83ab24a92eb691d8bad1642036492080e71bc20bb41ab8aaaa483) (ReplayFast.packedGroup 6 0x2b945ba935307422d7c17a931b0d2a27c2978c09d26a608ec9a69354813b4d4c04e52c5a5e2037c03681eaa5771afc89d46f5a58a1bd41a0823b15ca2d7c2aa92bb194d4b161a986f5a58a1bd49ab52c5863e4d5c1e492c4a6af4d4c11d8ae516ea2d7c1d083b905ea4aec98d53559cc6495e92b8b5ea6a70c7c1d28ffa86a302741a8831f078202729a8c54f03e5365e12a8d96a69f0a3405d8f5aa69b499c9a1d34315dd4d2e32280d305bd4d2629384b9268f10347d15345a3aa2dea9a1c2f31555346e5bd914d1a354d060e686eca67f08040ff82dca25b0eb4902814b22594cf619a932704414cee11982dea6731504224506b8daa41aa99bc4b90a4e15a420684e4a62312843355261847e01e416d52538da6494a89dc04b009a0cea11fc2e1047e0b6a18fd31122761b8c9308307063d3f0e2b48fc2a66b360c6bb824b1ae94cce2bd933187964a9a997c00f01c944ee988913a8523028c1484043a5d2010c00c80c6a65b26340438aa0813b02745af531186a649826fec56d075a37f289dc23b24c22c5c89d8f4516e944ee98882a306822bfc577839722760f4a995c6df0c4e3f52994c4c10ac14c7e1c983d88c3f34541d681bf0ada437c3e790030c3d498698f86f924c1187e30f90f0a63f2dd458b8f45263d243e487891100554c8e349856b264544b6993912d06694c7e58b823b15fe0ef4930870505464c7c5775327866a178c19c532584762b9298fd13b0f95498611d83eb1cee0a8e930931f16410a0619b838d040a0a04151532382963cfa93ec3370bbe49f2990c0a91f110a9605a863105494516256866682034514080531f85de0ba4577531d9062332298dc3b907b14c6603981729e7f14a479f531780d6026298acf4d07b11bd618386e30de94c4e1e18f40a0530e8468d9029054d4c461de8b74a61f1d0c41c427b84f6473276bc2611dad4bd63a292f4a58b0e94962530d8ab2152c273530b894a4c227b0cf6107ad4c2606c8104a2f74ba4021917aa60f0e54982c1231e9d48c6035806f05b545569188aab05da2c8218ed15507c90ab61d5831d0559106e20d9123009e0aca981c3ab04323d5a921c3ab0432490a1f3c3c307cd072e05981caa603154405c80a6a5ff0e8c601423b847645445af52fd897e1a9434692809b2336ac12e8d90a5f7449c92c81eaa5f314cc28952f79b2e36841288daaa4eb0e8c93a52bf81524afa97ac82f0dc10ab6156838c819f033c15952f383de01cc7a041478756051c05f81d4a5e30264974804503a94bbe2a781eea5db39546f082cb1ce14bae80b81eaa5d3010c04c52e7a02a2ed41338bbea02b2ecc663826b19b53f7e7ef901505714b7e03590169bb703540af8ddaa5ab41140368098a58b1bf41f3432186420e3284cc06b21314afe3a18d2ea4f301b40bc524380860aca607c21b181d0f8e1e183e2a45b01bc8394dcd9b9a366c0768dfaa2f70064064500f84fe09dc037900ea1f3011419d423b879e08ea862c3c925a93d461e38f508c4718f4862423b84760a1c31181bf075645ec10682b50c7a18dc1ab92bf03fe08cc47a90f8a2f745ec17b8aa0a2f7027492b809d04760e5c14383ab07b61e4479e898d1542021c7318e771af245ec19486c5043238449738e6aa2f745ec15a4f57817e0aca36dc51d1ead0b4632682d08477188c1cb823b041a0d5c95f827f00de1b6c417879723ea2c5a36dc1ff0db63ec40a381350b6a00ac7fe92dea40b15ac902513b8f1e20c48af446788ce1b7a7dac7091f6908ee11d925d24620e5c04e925707a61e3c418915f162d1c6e84b8f9d047201e428942d181b20b42311d243050e48b41d5809d072e08ec1dc913b056a083438d92570c4544ee1cb913aa48748b41778b16a45b48b492183b9072e49e43c8927513e148b673b92c5013a0d5c3628e6b131a2a84043922d1af2089c7f2832904323844973d0e7030a38ba962c09d24860ee493c87911e7a1cf41cb92e7258a1b6a973ce6324af26341a48aa0a487495c92147df8af60f2c3ef52e585fe043c19a527987b20e544f8524396ea1be492186f924f14b8e1cb86dca487039c9218deea5c31a6466452dd8a664b7296fc0b91ebd4b760b581aca5b71a4c0a2833aa1f3466434690f8a5b3083415b52d78a821b3a96ac65b0cb249b2969c691042a0cea968c63f056d2fde068864f17ed4b3e06b8f62a59b4a6460152b7a0da300a7bbc395180502761ac809c8e370e5c17b926724ea270217dc06b00e606aa0e6d1a11075027604e92b705f6027438d823b1eee07341dc839725760f620e6c1cd24b70244109827e9e9313bc28941cd875a0f1c86f91a71e92404c0e64f7787720e5c93383d90f1e1e4479c8f3d1eee496a965c16d084e144a11dc30704754b263c792c79e7245c2961c67f239122e61db91708e3722e404e871b256f0bd457252398a8e155c244471b87721c6a45cc8b916e9273e39e82f5256122e617d809d072e195c91c82f5139e22e43a2882f0dbe189c37c866891730bd445c88bb0cae0f241cb8c0315e61be47c08bfd0cd21a9c8f852b18f220f62949c20324e1497e14383c90cae2ff493286051ee5327e32b80d0813b0bec04e82f724be04f414383ab154208347af91c9056a0cd405f85db0c6e080c1be88f5193d49ce1d583c7234e3d2405c80bf0a8a152c3cc92b50055)) (q (ReplayFast.packedGroup 6 0x2742700c019001e031a6e6c6070b85357639d873d1e721f640f280f70b0903b60768d5d1ac203e46d64daf9c023be26b3c3bf1ef9357e6e68d5f1ace03e46d745dd88fa17726d4cda91dc2358407f8de49b4b369470080ff1acd38066d28e00a86b0e547e64d5f81de03cc6af5433a7fa20e2a18c2e915e150be17782f5159950b605a9148a8573e5c1ed542988d236ea9ffc1fd27fd4a861d582b525420ae2a13c25719514b9e1dc8f7ca02b4b9c80a513ba2764012051c0a3071948161d69204a05712f481554259af239b412b8e54a5cf4b9c132826919e1508e94e83dca8430e540e753ff84020ad29f8d3f105ee4ffa98dc3972635507e2ef8642a83b44ec809541b8c4e0162880c4c122015066a0c89c705de270aa0cc2f505d2275aa0bc60723e150564fe80b316f9504e504852112655046a0889930a3e2dfaa08c5210a362652a07c3b9262903eea0180faa81b1b0419e540b875a4a4c19c833703fa4a72a04c56d0901501e1cb9200a80b423c28652f1816626aa0f0c71d03c14a16313866a94cf28b43188a66a0570bfc81545bd8b5e16f432152478bbe450a880c2ff220148d668084eca41b09445434ee19b5203cc07b8d7e9da30eac9234ebf80964a12734c73d1a8d17762ee92349abb03cc0778d5c9acb3a9c6de8ea31aca39aa6d4cde125e239a26c9c2a903c50c96192920c9b1b36a46c6824b04c6364a6c6cd8d04ae3afa6d4ced11b52092477053f9a7ee4fe2a01d4031b7603e46bf540381fa03fc6ae40fb9cd203ec6bc540182d614c428753ff85ea284253fc2e9163d29e653c8a7ea4e33da4938838c9cbb0b241628e5ca7fb1ed42c253fb9e9a0f6a6d2c0f301ee36929fcca2705d228da53fd3f905da0ba453f53f995860bcc5435315872e4c549714a17942e0bbc17b8a12942f28dc1768a16a7ef0bd41778a20a7eb0edc9f9c5850e8e07929f8ca1705e6289a50cc4a914314fbe1dd91d0a7db46cc51353eb89522de29f4c3b723a1389e9f38d9b031a389a720ce411b3606047134a7985ea0bbc17b8a78a7cf3bbc6cc818f1c49041e08383daa1af006486b51498c620e848a453e592be3f444c853558d164d529f1c3b9076e29da808c1c1202207ca9d3c3a30e7a3cf469786df01524e9a81bd037228e07529f0c13f03b93eae2b58faaa79f15ac0ed434f869e0c12808d3cf07190a461489010a6b34d6455052d386ae4b4a7abc20f1ead4f7e05f813b03a94f761e582e302f14cbe9d493cc81db36dc6bc80ed1bc10046008932ea7b7067c0f753d98022003c07153d78446006c2d58304a7ab4d5c93c53d3808e02629e8cfef06094f3e08a93cd8cf20c129dac0d927694f2e1038aaaa793176c34b4f058d0e3c120ebc56d0276075a9e3c16d00d606c2922c3af24894dc61d383c126e13b6612b8ed8999b15ac1d780bf1999179e1de85e6a73b04849ce53c58af2414a165c2cb1db14f0e08d8205062d075e06081d6a3cf0e441c98ad88fab479c3ea53c1872e1b7a9dfc6a5097e14329dec67f0d8d4eee35286ab23313fae3018feaa52b154494a53b9824a472a861c3a9218545de31f9176a76f02040cb53b58c9a4e3a9d9c39d0dc14ec61a2923b1ed54ade95b9170a6d34da47a753af84220ada9d6c21104ed4eae1af827c81c3008c00e80e0a753008400d80e4a7131aa49c453a78c4e0ada7bfc04b029d0f961e286fd07c90c6e1cd93651efe0c6a33dc67b09820c129a0c11b062d19f61dc93408987130c33e53a59b7239f407e8e62a1571b3485586ce907720ec3764e039c063bf40798da6a7471b4c181838ca743008400980c89f6f3ce44188fb6a2b71a1c092915aa59b0e54966539f9e9e42c408d937ca73b0494503539ba6ca3dc48c9483b874620ea9ccc3451ec23daa9cbc20f012209fa9cacf7125fd20ee41a883b27274dac8d0539183fa07fc13b5181878646029c7c44f094a12729c6c0e503e54e2e1d39006a71314a4829538787864e161d383e8a6e74dcc3c7538387722dd2395c72b07b54e0606b91f887cb0d6c1f2537f8dfa1bca9bec67f1e7d4dee32286270cd14de638083ea9feb012c7fa536b87464daa9bbc4bd09760c12148c2d505214dd61df9170a6e73ce418f5371850e4d8441a87491f6d4dbe34c86cca51712b4945536da68e155c7ec536b8e7a3cf47a7831321610c6e094831aa6d30c5485853678d1e1b3a9b2c39b02523d3a9b0c3a30e7a3cf49b04fb7877e3eda9b1c045029d4d866978f6f0dbd4d7e34c9196a1df0154877535d8e7e1dfc18b535b80d603929accb3d06862d7a9abc013003602629aac68f0b854bd61d192f51a5d4d4e15c82b5269b0134884532d80460054064532587fe0fe4272531d8aa23d02978c0f51af1480e98e878e8cb3196490152b382a24cf237ac2e105ba01d47ff4351877e078a18fc3bf03c9027618f86f5190e027211dc419029a3e8a04ec31f0dea4acc1d68351013a0d5c962823b25e24d349968d78a5674bc45af8b7504764bc404e8357269a4c941d092b326354bc61a9809ca58b0f1c96246958ad212242ab84ec813b1bd418f8c870dea0c7c11d809d25e22b9434a935301be4d529a9d353075a0c7c37a83c7038247549ab82f518ce3da447a861f16cd4d5e48489070c3e2dea9aac3ad078e3d040f585450af20f742a6813504fa08c40bc46958476) (ReplayFast.packedGroup 6 0x10e46274543a1ae05e4072810f17dd1386387822d2902181436a86d30bca0fe47fb826f048633d467c86130fda3f9c83b848f19de10e4676422d8e1e09bc1218543045a331c6748cf70db6084c106881d006a1fbc7c98fe108b603e40798bd720263002116c5430bde090c27080350fee1eb45d0822d031a1d623d6c5cb006a090c36d8333209e1fdc01a85ef031a2e543acc81d0fde1fb47c98fe718aa3f8490a84b509ba113c88546db8bc61b4c34b84c7103a3de462a44e18a86343c36d817f032606340c38d07185e312c27087588db7150c6878ccb0bde017c12187ad0db648523d6c7ad0f561c8c3fa80891d9220140188bd91a1630bc3d7c33304491b6e27885431a1e1c3c02f82430db6312c38b8d1120ee341c3d78bd90c261fd43908089006230bc19990e08f5f414476447178da61b4430286b08db713dc0338d070d6a34422a1cc6f04861c3c13787e70bde017c1f980350fee31547f084cb10361fb43fa8fe70e42485489090cd18d21c3c1378c6708df061c07c80f31732113c2e4867f0a861de43b287170f5e1f5c3dd86db08de16049c786990ce2185c36487090e06027434388de8fcf17243f34cc380a2447a387cc63010a1c3c5d74c598c521012387c70f0fca521262ac5cb20e131361588642984b1b5436894888ebf172c369832b0bc61a5c263840b1ef244d2387cc85048617c402e909080e73f9c60d8be7087210b404f8d3d1a464354845807318b117d665d805d19b6352482b875f0f5617d421c842d1a723474845870f18a92e6e36a838907021b4416d8c150cba12442ff8d1c8e1f336c1c4838105ba352424c8c1500e603e480b8be283ef06ec0de8b9b03ee1c3a408c10f033a05e22fcd1290fe514168a087ec884734e47c99068845b172c89c422b995633d4a45905684531aac2864085845a08a40428d1c845308b412194850fca09c465d8cdb1fce1b440348d211ff2415c15f85f909e241746a4408584e208b466d8243290a1f9465d822918aa02146a485f5058e08aa042c085198508a636a86d100ca443482b85e9045251f46a4422da90a1f941218c670c261fbc7c9822d184a17c40fa842320861b4c2a986d10ab22fcc628806b0a0a31744088c4d0a1e01a435890570bfa3162408c6d50aba0e2c2a9854b03fa0fec3018feb2902177c2f18c4b18ae316ca3f8435189d141662885530ab21a6483f851104563134163909b18b1108e8219067086e3132116c24304e2184c3f78f93045a17a42f8850528f108b6a428c670da61b444088c250bf208b4301850b0d6108b67f382430fca415c11682bf0da61b4421186b10bfa3232211c6d50da213c421194828bf3090ca4287e50bf23252612c27118c5141613883fb008e1b54369854b0ab207f4a4085c3195a178c10a8cc10baa30942a68199021e1414860481190220214a475483a906348aa47c271291920461388811291b31d40348c62a91733ac0348caaa33f32d40348d16998709d421b83fb0daa1b4c0fe85ff233e170a408c38104e2521463387e50daa0e24368881105b6330ca4581f5058e522460d548b8daa1b445fd82c9291232fa661c24304562fec21a80f7196920461388243290a1f94408822b18c520461388c670daa1b4415f881119860b1c6ac94898bfe1972408c27118c6521463382c7057e01b4408809707f61b5436986d103fa039486b84f1084a1a842e1865d0ce2178c6ab54878332407aa42c2430fda184c64254838bfa1972a40c6d50da607f41fc85e50b8551fe2e784d108c61012a3ec2bf0cb920ce4198cab226633a2419c3fb0daa1b4c0fe88330b8617a42ff87811f963432a3dcd512112342a419c5df0bc651ec2f88833198151ee4028ff31aa551e62f785f1196151de3f281f5197e12646585475996e335c0fa8c10a8e7172c2e48d0ea8e3094403481c49fc70a6c7f1406380c6094416281c4a8df417c845546d8e0a0d4c859546b87520752a34c4f50bee1a820e2c5f10389519e99a826304ae390aa32c3b71f99431636890c4a8c70e9c9b0546181ae129c9fa545f8f221e54a2ec73d1e7a1ed40acc1592161516e0918caf1f1a51529bfc3c526fd516601a85d108154d36195934ca09b00d413585ef209a1e02a2bca791ced3fe62fd8ff8900311a401d8800a5334a6479054558a36160a795c3b91e564c6aa19d433232d514e2b184e4a8a3046c275544f8aae152427251cb8ad2139218ec3a7063942568e590950b0151361ae870525ad4dce9b983daa8970e5c1dc85850fae1f643f188311e7a1e5c8cb86dd07ae1a6433f83410d9551261e486f0a88f036c41b519ba3261a1c8cd544587363d3aa21c3bd1885460e40986a0a2f31e5c1ed515f86be4b5a801c56b22f11d5e13187569e4b094479244c3837e400a1f3c3a907cd04ce0999182870f0ef48af43038606130a1bcc38700b2189c1bc82b88e1b01a438650fd8be243f286cc07321b1304e99f8c1299ab0e7c66a51f3812247caa20c3ad253a4a4c19e543f970614844cc5437872a50da9d1c1c327451ce639c8582a87b0ee41da8b18a82f0fec0ff9416a8770e8436e5439873e073a987d30f1e41423e84786caa5730e5c95c52db86b24b6aa1bcf61039d440609891009ee33dc47e84f35876e318265cc73d1a5e02a41d582b9070632e277cccb91a5e0e0c79a4ee1a5fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1fb47f3908a8b8b3214a39818d0a3215642a584e50bde002420e803106f60e1444e8447008e17140d0833904462a542ef86830d6b1f1c61d46838bde0fcc40d86830fde1fb43e387091f26316461b45c58da22ae42f78519083a154c2ac850f156a13d427b84f318b62e5c7f987ef0d9e3e4c202844f0eca20d48cb8705154d140e19c8313152900260c68519083a002422341f786564c3434b41a5978209a466e40098062002489283ed190a06940fb8c2b04ce30a20d2c00907da069464241f7831a32142f782bc8013002464241a180da00c40cc93d28013063428c85590a96139402380310bde51cc0048d0f03ee422c62d90e7001206820fbc7a71f26358c61d81950343068467b419580620652004d4730bde0634a37800903ee100e2018cab04ce32a2201c25504a2331a0fbc1f7188a094462341f7808e00c487341bd995a09446654009831a51cc2f7806f037a002484587a90f9a07dc2688d110ce251a20fbc0470062100c8744009831a51cc0de806f008e00c40fb90e718ba312c2688009080705fc04c400989ea002429141f7831a1464a3986cb037b17bc0c68031214242bc0de908b1892099c62341bd8bde417a0d2cb9919d106760c590e8831b320421f819d202a06940ce81bd0cfe1b2464285c9031a100c0fb8cfa8807069421f8bc883ef17bc30887ed1fce1fbc7c987f51a26017c39083f300b6140c01a8b97045a07da0d2c43f037a32142e4819d031a1ae45d18d1119f206945e3881d0fde1fb43fa8f931fce1c8428141a5834a33e20dec18d037a100c64745038bde00d4838805b242a102425a844f0a05100e0c686b5192906f66a08d3f0d66350a0d2c26718cd06861338ce2833b063464a86bd083a34e42f78d071a72172c018854b0ab2111c1f684e51a7e06540de8c32832b011c19481a126ae05520c6c41d031a065469c87e7088d06560c685f707e600c4361843f080606545df8bc50b96182c3f787ed1f263f9c2ea806717522eac3d681a51986131c0ce4195831a100c2fb8031032a1eb40d285c5190a182c3f787ed1f263f9c8388067098e330c6204195831a100c25881950d8a353a20fc013001e05e20cac03500be1b0c1a085f7094200c42e5860b0fde1fb43fa8f931fce1c84838840900ce485422784fb083e448436b85d5172a1de439b81948daf2e8461d8779024a1f5c2c0846f813a2a5a20fc269083e1754671441f84d230a2201c6c51a2506f63d085d4833b172c01885a70bbe449c0ce8bc51aa633048388f79205906762e586710c161fbc7c98c55081610140ce8bc08377417c033418d9902321446f818d087e40520c6c5cb0bee12841f980310da21e043f787ed1f263f9c0c68b9d087e2ed401a92151fc213ec22787790fae16040dd869b19f61994331859519e633d4452861720e906ee2588abe831b17dc3c087ed09420fcc01886d1031a22a425684b10a5e14dc5598abf157a2ae4201844f09f6107c2c087d70ef206ec0de8706831b326c2fb85cb0fd22e7c21f84a107e600c43328595031a1e043f785cb00621b445c98bc10dae1afc5e2418d8dca17dc3c087ed1fce1fbc7c985cb07e6017c01a904d242a31547f0818d09f61a6c32390750e0a229444b909508de3f3a5cfcb9f0cc632325cfc0311ab6331421f881f19ce2f240798c1e91bf33a446f8d129733099c66548df9a12341c5cf85f709420fcc01886d10cca198c2ca8d0b199634342e3880504ce1fbc36b86bf1a1d1b5e30b867120ea07e40fd88a9114a1b9436b47e980d21fa23f3c0471a0e172c2fb854b0ab20fb42728d3f0c161fbc3f68f931fce17540338c3318a20ca4a4347ad80a2446236bc6d7244e15fa3cecd57224a30e2240c0310aba152c2418c9d09011cc62478c1a8e2f32ec3988cf08e1f00c41c4837b043a088c2ef82b88a0f167c65444e18ffe19c4842421789de32b2042d12f0fd900c63d6850700621384042870f048607f42cf85df0bc6084410b871680b7016c0c391208e2f321401a855d0a961c5c07c80f30f3a12045ee901318191e762198c8f006a184c3f78f931fc241a422d8be12026304238bcce319a610cc3098cd70f3a1fba2a1cf790ba9141e637803180621c3c0fe871689c30214018870f03fa13842f1859f01fe333a270c0850e1e090c0fe84e10a861eb4303859f2902171411a860f0fde3e4c3ac85068f5b00c463a4759806a42fa2a1c0310e1e07f42a187178bca167c63a4543810a150c2ef86db81fe33722a1c54309c20214018870f04861b540fe859f1a4a33fc7f98035219e1fbc5ed8f931fc2116c6268d1e8b3f1b5436983fb1b99150e018870f0daa1b4c0fe8d1d1a8a0fec303859e89c3021401886d50da607f42f4948109c2150c68e8d4507f6167e2ef85c28a8702142f4948109c217b407f80310daa15741c585530a9607f46678ce519ba0fec2ef8fea89c3090c270850781fe332a270c59f006a118c2048f930fde184c11ac0ff19b502160428bae806302140188bae845b141c38b419d8c52000c83a4031990a090c30984e10e1e08b4a408605046a08cc36a86d30bca0fe47fb824318ce17bc3f68fe7242a13c43fa8721033a00c483b8c94833b123c646403180be1d6401886db01e6150c6408439033a30c236dc6db00ce350421c8d348eb302240bf818d030e03cc2a186db98a2) (ReplayFast.packedGroup 6 0xf720d2cf930fde42e2042c6270c8a4c44004c00918f602140d281f71a39069604280091a3a02140d28031034e13bc66d8d4907120e0465d82dd058e1c5a0d3cc7b010a085c66d81a51a9234240d381bd1a9632ec02e90570eba10cc211421799b6093c0de8cba834b021463d86631a9d021610b8c7b010a069222ec06d20f506960048c75086a2f0c3318bc8810b085c63d80850012348c3318d26810b085c63d81a50b8e00c422e84ef197e17c412b805d010a40b210fc257043d117636a86d10bfe197415f81bd08ba09a4a13445d98c6087e02e81c4842f085c63341a780621b4c2f19125034d085e63d8543086a31ec2a185eb034a171c018821f176e09a430787ed0fca085c163848a843f31ec2a185eb034a171c018880108ba087c5d2934d178a1e84018846f0a2a00043d284ef176111be2198bbc843f171c40085eb0c4e00c413490890fde3e4c10f934d191e1d4c2198c80843f00c41c4837b0572087c5f485d5179a0ca48a3445d88ba405484487f10eee1fbc7c98c7b0a8617ac0d285c70062152c3688559080a516478d846f175244942d1843309c9168e55c8631086612c417c944b156d117680a90890fde3e4c63d8543006211742198bbd214e13445d49125178911be15f82c722262ec222ec03118f6069484487ef1f2600d47f080f308ba0024258849b0f761c6479e87dd232616142374543801231d20d2c009034a347c3328d26834b00c40d28d45193a2f8c66d80f903ef10d45df41a587f61b5436981fd034a17fc2e185df0cc635520ddcf470a2906960fe81bb03ee167c2ef8435034907de633825118c506ee0dd81f680b7016c62b41f783fa342c6868ccb0bbe167c65687eb00ba10d45db41bb87f600c436a855d0716154c2a581fd037607dca3d9089193a177c5f3859f1fd600ec65f88331ab21d7c7de8d5683ef172c8438ce083770fec01886d50aba0e2c2a9854b03fa06ec66e8c9d0bbe2f542cf8feb007632a433284330d8e1d7c36641bb8fde3e4c01881bb1aa232745f3803b086634f485385150f3906ee3f687e5037606f601884ee837706ec3328cbd086a0b1c2458bc08377318c163848b086a2f220d3c6c303ed065636a941e831b172c2ea87111f26168c85a4009801206340ca81a71a5a150c69981bd03751b5e1338cd2837b00c464e85df19a609a41338251177633b465a804721421eb43878d35037a30c20ddc0090cd6069c004818d032a34b42e585ef0062334c134826704a22eec6768cb52142180469a91270376313a2a1ccd304d2099c5dd83ed19d9069e2a180310dae069c64e8be309221cdc5e541a78a860634004841d00621e6c66d8491182a207c65d824f049a2efc0d38cf08f37150c0c68737092217bc0188c170dca2ffc300826904ce2e9c60090a1224e30745f990bd00cd1cde0c68009083a00c440f8737195209a41338bb1034e32aa39bc18d00121074018825704a209545d98cc7034f01ac0d393d28daf065439b86d719b51cde39b81950a86063400480310cde124420e86d7182a207c65d8441049a1b146784737832a150c32f86d71a9d1b9660a8bff04a22fea2a1c1950062123c2a18d51193a2f9c6a486d78bde42da2a1c627001219aa0dec307255106560ca8d08834f069c22041958012340c0c68031091e12446868c05103e06f20c6cc6f031a065401f811b00121204018854b0ab2150c2f184ed0dae17bc3728c271a651b9685f8f7910391b5e6968d4b08c6135c5574543831a17443138195007e00242a185ef0c1e3c6c3f784d309ae3e4c33790bf1a521afc6994543831a17443138195007e0024240841d00621b541c486d306f634b4231889b081211143cd879f008e1ff4110829320fa35247fb82b91736444465d418d832a00240c68d2d0bde3c6c26984d71a5234cc35f8d36834334ec64e8bde831b0684004818c8343002424085430342351435ac031193a2f8a0d0c4650341150e0ca86b5243e20742a185c48d6b1afc6a7921f1aaa00c464e8bea8d0714dc27245c58062354c64e8be8888718a47974195832a002463d41a38076481a0cac1950886002420e8441088a068c23284630062014404c806b0b8a327464445c589222f2a221c009090206860188a9c832b0024240841d006230c42e281a1032a2abc3418c33088613441f68c3a8d071b1461e41a1801230c42a58559098e13b498686c3186a068461545c58062118c2328503986e32745e641a18bde06848678bcc8343172c0188c9d186e30a42318ff1100906560048481186206840ca8c330062140c35f8c35243e2f3464e866e8a07002420e803106f60e1419c8223008e11120d0c03106f6152c1c285590bbe178c9938c37187613b42318aaf0d0e2a4a0cac0090a32063620e8440801300c4369818d0a32002464285ef032a178c892930d0d2e0c1c1958c6f0fee1e043e387ed0fe630ac5d48fe70f0a011c2f7908b184201b404c817f0699065664285ef0012063428c841d28e6065468786110fda3f9c8458c4b0a06135461781a1088d140e68785190ab2152c272803106f60e142238047034230bc873850319d106560c685190ab2152c2728c850bde002420e80310b8a111c02381950d06206c3f687c71fce422c8738c208d0717bc35a45c5990a00240c687f70bde171426884d3178a30ec0d0878118b6)) (q (ReplayFast.packedGroup 6 0x656003803100e600248778d010c8a1a4c869912280e7001c02d808519da0024a4085e91a6601cc36b8ff280e7016c0038009290200c4877830700fa34a469985c900e634c43f788090d1219c469a86030c0a345c65a91fb19a5021603e805b000e34a4018800921de0c1ca4085e51a02152c2ac832b0f5a34cc2748c312246135469685c921a601ce2ff86010bfa345c8cf81f71a69001e018800921de001c3498072800f00c4004807d000e17943d6854b0ab213a403940078012001c039c4ad2245001e03e8009290200c48778307098e10ec2168007176a33c46778cf719d6172402f81f719f217f43028cf519561fac66340078012520404286050bfa10ec80a80070bea2efa003c00908764054a4080850c0a17f4216803121de0dec1c28339028a065430987ed0fca001c6588d232106333a003c38907020b746338009290217a43f6805f0fca01f40189477000e32fc07c8072800f1b4482b8cb70326001a0cacbb917662f0c5d880690fd50216004803121de3f2403ec07d00b631ea03ec4390011016e0048085087a01f40049481032a06f43028403032a01f402d8031001243bc0de86930d9e15642a58c23290218142fe86030942340430987ed0fca319c11590d30e0a1c0c92b84a3153906f60ca805b037a002210bc3a31eca48aa0cac05b010a00242f280310a9615641f6819480b700c40048d010bca0fe436a86d32246016c0d3cff72549016e00491230062340495280092246021421e805b006234040d3863f1a75069e00485e5010a10f4a4085fd2246016c0188d01034e087c11691250f5a1b2a0d3c009010a10c421e94810bfa448c03e805b0bd200c4680821707da069c36682350e06129c55b421f80120214218912300fa016c0188d0109aa087c1f681a7046a18fc68f8cbd20fe3aca0d3cccf198e32a40d38ce4846b09441338caa845b18fc61b4217842e087e31f8d52842f1724305863f0fda347c65e8eb31fce01a483241f78ce24194800868880fb021402d800900621794680854b0ab210f46a2807d07da1eb4274863f224501f6042800919b610f469c82351a3a52042f283f90daa1b4c67881f719763fdc03e41f7849a41fc2478d4d0bfa3522042c08501fe319a042c05b00622f045d98c9d01fa2e9202dc4a1001252043138085042e016c5dc80092902021410b8bbf0b8e2ecc2f481f717620944282860e83ef021410b80090bca0fe436a86d31fee07da10bc03100123404313838906f60ae4a408235042e180410f822d181234746678cb10b8e018a116c21700620024680862707120dec15c821f290217f430085e909222fec60e8c150dca01a42e3860f0fda1f947f3843d20ca51d210bc03100123404313838906f60ae41168217043f00c400490ef00aa0fe41c2855903fa087a116c235045a348a11ac431001108b63138031001234041c4837b05720024218803121de01541fc83850ab207f42498c09043f01ac04f8fff01323f148568ebf0231085e248873083ef123c5e141bd80623f2487741a784aa41fa042c627010a1284004948100b6020425084488343064c3ad41958f5a13a2042c00929020214300842f0c4e14dc8918fd50d8a31a4a468c6320923212042c4a1250901f62478d4880b717fc33540098012128404280810a86016c303807d1f4214bc225405b80b6150c0428009046a171c0ca8ccb195a017410f87a5057e309468641958012016c04282350eb23e4c3f7902d18c5016e02d80850db6002202dc05b0a860fec04280090942120401886d303fa32742ef81952332167c2ff81a108ca2f8c5f38bd517a6172c2af41a183fa150c2ef859f010a34240d38ccb195a01743f5405b8a860024250848100620e241c081fd00b6342c0d385df0c8a167c66581a105ba32b41638a8880b7021402d8d450d6a03e466d405b810a00d404085430012128422585cb1fc21e8c7c987230fde068402d908703ed016e2e581a100b644d465e405b8342150c04281fd0b3e178c6a98fbd1d661af4116805b19e506860d08543010a07f466d8cdd04ae177c28341a18a860fec04280090942120436981fd04d2093c6a28cbb032a181c8cc40858a86002401881fd010a06f40d08bc1176e32742ef81f7174a167c5d985eb243a2ec20d0c1a1034e32240fbc3fb001200c436a86d303fa32742ef859f0b8617a42ff8be719c2487465f41a787f61b5436981fd1a1634342ef85ff0b85068600480310342342c64e8bd901fa332a0d0c5eb001200c42e584370c161fbc7c98ec10342429c0d385c5224a140a0d0c0310aba154c2a585590341069e2f580090b96182c3f78f931d8201c402383fb0942120401881fd0a2a00040d38c9d0bbe167c5ea8fdd17a5069e1bd854b17ca069c2498c16837b021400480311a8a32745f180fd19b502160428c8518de00c4277800908c6171c31383fb0942120401886d50da6152c2ac81fd0cd617fc2e185e3037a32a46608437196e1394a3f84d1034a1e7c55785a10ffa19bc382863305e22dda0dec5f1037a094467181a5086e335a0d2c1a528fd06f62f885ff0b8e1b54368860f0fde3e4c85f800128fa0712042c085001200c45df8bc3176e171c0de90b90fde3e4c85f800109de2ec45d98251038a0afc61241bd977e17c42f68bb1178e01f47d941a7813e401404c802b025e) (ReplayFast.packedGroup 6 0x160c33f851b22a621b2234c4a1088101f61ac83ff194a1324237867f002e47242d684db044204f4922807d08d21f8a03ec3f90b06161403e84a91219132618385890a4511be971882f08d31e5c230c443072e08d42c483f907fe23d443288ef09b6400c44a88ed0a360bdc8fa931b206a231447c8c8710fd110e1cb823508de23e426d83b9112a110c17b83d888870ffc1fc8865200623b43c7879108863cf48c988d488bf12a42c2444390623ce41fd846f06b2219447c813d232e4b7434c887f0a26056c78f43ef87ae0ee447c41d38b12242423088690ada23f4254856b120215141fc844f07de117c0e984430b0238647448c7d099a1f5a221c58912120fec00f83f907fe0094290851b00fa213448294010a1a220c07186b301ae37ba1f7c58912121184434856b120215141fd83ff07de148428d884d120a5004237850f0a1a220c485815b0d3240fa1f7c46110d215ac2b688fd0b1224242278901107a16043ec87b10f823cf422183ef08d21b621f7c3fb07de0fe4787846b09b23c2c2f7862d0c5212dc7da44438b12242423088690b021f643d887d70ada23f4227856b120220f41fd83ef07f21a1434084c91e1e11ac78585ef0886182a264c4cb18fa1de222fc3f9179e0fec22f8081088d117e23088690ada23f42278589121212a42b5890108be040c39287270e521de43d887dd08da13242c0445f8a8a034c06c80d7118e117c44144618b12118448445898e0612c42cd45438d2e1b3a29ac3c32255141e1e08fec89ef174c7f144f5853604aa279c3c723bd134e2a283dc89570e9c7c844938aee1582237c5770925119e299903c88bf0f1c7a04423891e3ad2201cf711a8d0e2e0fc81fb06e109361d2946c846b11842378235122a4e6c2914235871608d42018c7918f61624750423588ce11bc11a838b038e005c01280c90846117c12684f288bf3a642c98eac8847005c0e3802508ce032411a838b09ea134c12687490956117c6408c7f1eb2108c2ba891326ea221222fc235036e11a422f922b104620b43a18caf099b13343bc44f5802e071c0128467019211bc1c584f3921a02cc2588dba89570ff41ff8bdf1ba616346ea446f895614d423744ab89e611842918307095624741c581c707f600a400f801707f200942a285690a6e243c28392ff016620d43938745088e20bc04090b1020619fc1c380d709d62334444814f03320f1c0f744f38a6e13ca255c53708c213cc2a284ab09262462279c3f907fe13da255c4f308c212aa279c3f907fe3e8c24084f48957071c0db83fb0052007c00b8025121e032437c92ff0166113c39d8dd51ba213cc3bc449387f60ffc5fa446187161614249846107f21f6439e8f3d1a5e48ac0548627095a1212249c23509261f6439e8f3d1a5e11a4915449387161612230c38b0b0a08d41fc87d909a612ac4864235871608d41d18029003e005c1fc80250926118425587d90b0a243c2278c0301661efa230c49308c20e2c11a83a3122a24342c287d90e7a300a27ac5692649136e1fd83f9012e111a249c4ad0a8511862a184ad098e136c1c58235038e06dc1fc856f092616143eb87d90e7a3cf46578d2f216248ac26784d50ef2118427a8d071a0a3d6226dc543071606dc1fe83f90a8a124c2c287d70fb21cf479e8caf1a5e42c491580a90c4e122426d84cf09aa1de423084f507f60fe47898f0b092a198c78844db87fa0fe41c58545092616143ec8f3d2456189c39e8d2f0152122425580b31219124e1c5823507460fe41ff84db0a464e6c48a8493264912ae29b8506846b12ac11a83f90b1a164c6378c6d1eb1150e1c584ab87f23a1a233c4ab0a850e2e1d185030716119c26dc5190a5e14f42a085371232215448a84b509b516262c8858b1eb1136e98281230e7e1f0c26d44678a0614642c484671fd1162628185191fd212841fc873d1a5e02a479e922b0c4e121428184f50b29158e1d283e889eb32cc2a088508717140c27a84a10ac616241c5858f0fb23cf491583f90e7a34bc0548627090a165629b890c8b1f14642c145898a06128429a854312190e2e48a89110ad20e2a2b1c5030a324e6c26987d90ac6160c29145638a7a140a2afc3b907ad150e2b2838a8a470274471446787461cf479e84671a5d141e39e8f3d231232ba281c4a1249513de24984e489eb119423182bc89a71cf479e8caf09ae42c2237c3f907fe158c237849389ce120633f811b254511be1fc83ff28a5108e36885731eb1100e2ca8c990b2a16242c78c9b1eb10e2e1fe83f923c6120c313838581520af6957922a849b134426992a2846b0fe4747422d895a492a115c5ed0579087e0928121137d07de0cf9278837b3934735825b1b01069e1d4914e834715d42cc41a19cd636040798de6832b17440d14085810a38cc27c8e94810b13dc27a8e3c80fb01f470a84d11c3d01f626a84d31d1501ce2488dec80b7097401882611dd900c678382591df50026020840a800f07f436986d5006200241fc8d010bca43bca40830700b601f40038d29010a33b403984c72246334c69681a707f21b542ae838b0aa6152c65a819508623fac5dd81a11a69065665a82671a2e467c83f87eb1a6a17f46984073800e016c696800700b60214676807d1a520024a40803100e644946188191032a34c42ff86010bfa345c8cf85231a69))) (q (q (ReplayFast.packedGroup 6 0x2fda404c01719a1201600b8c129003005c65147f7802e2fe23f5c01724251fa600b91988fcf005c83c47c5802e43ca3dfc01723c9050e00b81428f77005c8f847a9802e3ea2306c0171ff9170e00b85c28057005c015425f8be2017412f90910be2173412f860c8f4f15dc35486ee8e3f043c0cc80450e3d17b62f687c68ba3035c510420b8ba2010414d91fc801301047c9875500121a1c10547a3876e0e540e7873d1aba4ac22ccc3450b311d668fa8f3b0bcd1d4600b82b9056a027c3a8471787060ddc19a41819c6235ec0c08e128e1f1c3c38b8ab70a3e2ad238bc5210a3a2aea387c95312ae146c4aa45d5a8222e045c2851d132d125e57c852112cd093ea1284971b06093c72d449784d209446bb4469827a46421fdc5451e950fe61c38f371fad08d624b90c882e70bd498f407d894e3f32014c2fd0f0d005e03e8029046a1c5c28c801707f605cc1fc887487f71c5c28c84690baa1c3a1fcc3fb07f21e8c220470f8e2e05cc3ac80170a321c3c3d1c4a1289511a633f801725c620b43da84690e2d005e38b8519046a005c42688690a3e148448289012646175446c867f073a1b743d0c82d0f3b1ed43734717802e23ac38b879d11661e7e17a85d28f3b174c17b8583112a21243f187970fb23cf41dc839725c61b7c1eb867f0c4e0d1460588d48ba70ee42e9479b8b0e1f5c3afc831070d1d762c18f9707fd11a628c84688eb3216429089168ea742ec3ec45bb878e3e9a2dac391068a0f5a2d6c64d0e710ffe1ca855e869f123c74f401f81a6007a165cdff05963c0a012c3c11ee5007e72e92ec802f45bc382859d0e0a0fac00f8017013216d438280251f6216b41a9822303a62252012d1750b760d3c2d68643004a0ffa392c3bf18c1074e0e98e52869f12b4392425990420d3c12c825d048a3b6a1a7c34f048e3b5a39bc7050d990f9e38283e68e630f143784725804a1c1433647238e2a1b7a373c4a70b091b6e2e888008b7f1c148614589889e0ef432680d922b10ffe3828668824b12d4092919a87fb096c122825d1b290fbe00382b2869f3b541258ef0864f14fc2c44025804a00a681788f4804b0ffc382916702e616ec2da865d0dce0f0c25383ef07fa16ec2d68029004a197c9c28642804b009400b80c907f21b6c11a886a80531b9c1e181c107fa00a400b80250752430c898865f069e032c926946b0a8a152c2b58f4102aa0b54193434f878607042d68029002e16fc2ff8287056a0e34907834f04451b9e25387170c8a3df41df887e8d6b1c140d343ff894e0ffc38b452386ba44c2230d2371e690fbe0b988f907de12841ffc64525ce23aa1f7c3ef074a198c0b985bb0b6a453c32e43ef80fa12840b9864507fe148c25081730c8a0e5c973846111ca0d141f787910f2a3cf43da92e32326161c33f89170a321752291d2e710b10ffe42483ff0a32198c25081730c8a16ec2da8523121619748a783a908c1148e7be858506c61f5c3ec88311e7a1b9c36e869927790ffe11a83ff10c2148c46c43ff8cc612840b986450052005c35a83ff029e148c485839d0afe1f5c3ec88311e7a1b9c36e86990cfe14dc36345238cc605cc29143ff90ca12841fc83ff0ad613b433f839d22c61b7235ac663094205cc32285ad0052005c2df869702aa1c8c436890121861ad2391c1250d0e38aa38bc17311f1148e2dd85b5034e19721fec4a708b605cc2dd85b507f60ff41fc85230ada12b4a0484830cbe3c3478a8efd1e2e17bc2e587171c9632741218f7b006a369c138865d1dbe0afca3840eb853603aa38bc5cb008209747bd470f8a32492a372c3b507b11b6e74394291d391b5e09181ca8d870e7c14e81ce8d6b245c6b388868bff001c1c4837b056917d67b181e48bc70df411f45d58ad64c922e9c3971f49166679a8f3b240105d61ca946482e701f42cc85d310fe1664012801f01c605cc01481750baa057c42445d581ae37622e9c8ef02e71be40b945938a3e164c79a45c58a3e057c6c945a38792136a2d0cf9707ad167e2a284ec80b70f2c171403180b600c22ccc6f90052007c012857b190e0f2c9ee938c8b2b16047c68f6a8b271d1c2c0459186ba4de22c7c3a91f2116361d28701078a468a28bc6930a76454a26ed3650f8a13720b9c2e307960fec014801f07fe15dc35481730a2d162e3438e1e80fb150403e44db8cae0b821f1c3a506a60f8a237c3cb23bd110e1e5923c863b30646b4422d894646fa0e9cd890492398203ec07d0b1208b448481d307f60fe41ff823510d2400c4809193105a1ed4221422d88de16b400b81d3060e136c111835d0b120fec2df83f9289a1c14220822d0cfe1a5c25089110e26113c43980b325ea4524313831d1175140e9c787b90e7511be0e9839d0a0616143ec8f3d0dba19fca264461846a21d20e9c23500fa45bc0e988d91e9621a203ec07d08de136c448858911c611841cb83fb07f2110425082f723ea512ca3288bf11ca321c43c446f88de148e11a886489b31f64265cf3d232511be230846f07f20ffc26d9003099622848c98f8b08d1132e1a184c985ee0f6a237c58911e9118603e858907f20ffc3c88f3d08c211bc471900323262452237c7950f6a11a6281858488c31e543da82350b120fec1fc8873088711a42c2407d888608d42c483f900fa21cc43784610f221e5479e87b525c6) (ReplayFast.packedGroup 6 0x23ec01182b301524cb45d6820303fa1b7c36c839d0cfe498c46b4023871e0ebc36f939510cd007645881ff004a246c43e85fe802b033c45880150402009c0fe8023003a071c48b884b274e1f6417c8745105e48ac85886270cfe0adc79880c911ae053c9cd88ff0ad240bc79f8907117e240a17cc20103fa34bc7b580a91eba235a00ec8b103fe080400e81fd05f2009448d83a70a0e17fc1598fff122e197c86142f9819e0afc45881ff040200740fe80231096219c1d793ff0566031447d837b05f21ddc3f883fd07a2197c16f82dd078e038a1fec1ff0402007443b86611ffe0f1c16e43d183fe07f42528f171dbe2054725437b83fe005400e8243010e02641fe81ff03fa228c6c540cf916208040fe83d106f6033c43183af27fe0acc31380a9018a4f0441587b30bae467442745d78c4e0d041a49391233a2262067c37b002a08040fe8023038e175c1d580cf1e61175e1a088d306860d14487437b8bae071c00a820103fa008c1bd837312290dee2eb81c703fe080416e88a7038e40bc1ca820103fa0a7c31f82b71e6202a41bd891d039d229e0fe932d056e197c3308dc701fa3a822ebc5b70b5e07fc10085c10406218c0df83af27fe175c16e884910fb197c64d45d790c60ebc9ff8627078e21f41cb85d687a30f44458481987920e321e8c2f707a207fc0fe829f205e255c31f88190c8a244445588a7094e4b9a4abc1fd10c60e5414f81ff04024cb415b82b30c4e0dcc16e82db0c8a034c4ab834106be22ac1dc821692af4e44281889887a30e5c1d793ff0c4e0bdc1e885d706824e4444945d790e248021e8c29f0c4e0f442eb895706be22aa2ebc29f0c4e175c4abc3b923d921c695c879087a30a7c313834107a2175c43892b9106921c61a081ff04021bb432282dd078e21c24aac01f25da254e6f582c71bbd227e44f821e923b1cf40bac7d90dcd03c61ca83b702ea0f6407891ce853f07fc100829e92370f0444f4905872a4a62470c4a72611233e17480d9100d22b61dc8fcc911f0e6c601488b87720ed446748778cc20b7a14fc3c9053d21c69c8887690b71cf43ec88be90a71be46164843896219ba37fc2010406322c646838c866f0eac19b45d7a72222aa19bc20303fa0cdc24083348ae715cc37f429d84b20f5a14cc627278100264888243002a009c0fe802300124e440638357029e214c14e86bb0532210c70f8e1b1c1e38846d885d7242e446a421c2f51085214e0138015029e07f47298e771c4622b46e34299853239ca14ec6c127210a660048027002a053c70881fd1c8a0c54469400980120d5c9c84009848607fc00e802703fa0a649c8829d1cee39547398e450d76175c73a8e6d1f7a1fbc3f680090fca399482191ff1c5e1c34733429d85ea22c214dc29d1b6a0a6c6db4841920a0d9c8ad4299a72216bc2e08697098e00540fe80230d82210406582989083131c121840d03fe07f47298e611d6243f47474299a102138c7298dc71d6239dc747829920490f8618f934b23590dee47088711236225c42942e58a42160a12cc79d0f29087e8a88919043e0f040ff81fd1162234c461889305ca081c76583df04b10b2632282cb05920b1c6fb4249895a488210fc21f06f6459210fc21f203609241ad8015003a0262124d01b22ca0f848b3421f843e1c148b283eb07520e941ad916704922104445424983fe07f41244841804e00540a781fd10b6223c42081211c220a6c70748a384a2363a10fc0591ed2087c2dec1fd03fe3f9210fc3a9074a2464445888f10b6005401381fd205e229c8b7814f1082087c09085371c22383c70e8e19053216f428f92f50ad24df4451491986b64e4244fc20104060e9c9ff941b0719162e1ad86ce843f16bc2e08697113e223c10f858a922f0e9c00a820103fa008c48ac0cf27fd0926a3393351cb609247274901861e2402489c73d1e7a4dac9b48e4692230d7c9c8490fa7222102486c3b51185242e258866c92130ee4482d1931e9a16d2480c311254522b614c884290bb15dc9c44843915a210c090885c81d30ba4074429f8cae0b7214ec29f053a391247ec6570ded23e605a80b313a11fae17087eb05b523d600c823e91df0b8499f88548033006400780c891db48a40f148eb84e248b2472c3b705de4a5c7eb45038a06300a471d171094e4b3a221c57b0885237e31888ba8f871a9c32d94488207113c25287290f661c64081846d09360204200841d088d1bee37d853f0f8523669ba87478e8e1b9a46acf4125e62022466c4c102de1442463c021003621d2462c6af0d5a170a45fc51f0b0522ee1cb918b07b122ce1ca80b1139e50e238ac715232522a61ac81ac914b1cf479e939e914319347be475f8ebe1e3a44ecf391e3d226e2bb86ee912f0ee444ac3912731224639e8f3d195e3d4c36e4889a88e3f5a443c3b918851f0e2b391aa89bb04a426e474b8f861d2a442c093011a00aa025c09f0096005a441cf4106e6076a43fc2f52476473240cc28718e63dca04dccaf013634ba033c0670a02206200bc0171e8521e600b942290eb005ca054873802e5102437c0171da121b600b929290d7005c9384869802e4a72432c01726a9218600b90ac90b3005c9dd4659802e196230fc0170c3d215600b925490a3005c862484d802e49b2424c017218d20f600b928c9067005c9394821802e)) (q (ReplayFast.packedGroup 6 0x489416b8dec80cb0194757419d9cea3abc134825104ce361c72f90a51d05017e1218eaf00723a3473a826904a209741338d871cbe3944741805f1b8a03bc36d8ded103e3ad202fc3ed1d6e01bc75780391d1a429475a85eb033a3a5421a843700be3a7a0ceceaf0bd600e4746848f1d3e10fc9748eab02fe067c26890e91c79028e728825d1ce901961288e7480bf069475540559d5e17c401c8e8d0b96409c3f690cf107a3712029c03922663a3201ec0391d1a10246b1846308ca388475987af1b8900e675780531d2a015472880390f561fd42e685ef0c1500e602f80391b0e10f475580531d2a17bc41d803c80bf015472880391b0e10ec74f843d1d56014c74a85ef007a017c3f68fe72116124471e8ded0416397c0ff804b1cea1fc46e2405f8486015472885cd00a6409c74a40558072361c01e80551d6e138c2f091c706664494794809702a501560298e950bde00e46c3843d1d56015471e908b0f561fd484e40558072361c21d8e9f00a63a5403680551cbe09c483986010845015601c8d87007a043c0cc805f1d6e172403680531d2a1c34121825500aa3a0a02fc4e30e5d014e01c84311b0d00e6757803d00be397c0f48e950bde00e42f08eb7014610e475580651ca2098c3ab881b032606243f68e831c7a3f9c03c921b20dd00e6051803d087211dc23a8eab1b8a3acc0328e5104c600e40bf818900a638f2032c05f033a397a02fc06500bd014e0878053081a11dc239881702a1019673a80f91b8a019423b85fa80cb07f401e80650652089475985c71cea018c6f6804b1c7a40b43f68fe70be2448c26f8eab2116212a032ce750f4a00f403281e9069d01960408e831cbe09f412f8e5103fa449475b85c900ca018c71e804b1bd90d3e0ce8e951d0607fc1a78eb5010209fc40f84f6833b39d40f481ff007a17942ec8e83033a1e9607c8dc4833b3a542f780810f4a38f43d68eab089211dc0ce84c722451eb621c85fa8f4b00f402584f781e637b21a7c2690bde00f41a78eab03263f2c3f687f51fce1c8484584991d9238f427b8dec8bb309bc3d6434f88720d3a27bc04b1b8911f61348e7483d310b4051ce9f01fe39d202fc20b1ca101562f287ac807b39d475785d91bda00f4728805f08fa3a5402a84f108763a7c0f480a31cbe207c21140a384a2028a23dc3ed1d0507a612182711cbe028e7248ff880ab017c21e847d1d2a017c01e8e510bca01542ec8ded1d5e3aac27b91230146090c1388e5f08f6184c71e87a50fd9028e7578e951d5617bc71080a31c7a021484581850f561fd484e8eb707da3a0c0d690ca8147088c110806b1926325487383ab03fa1b2c3468323254a18fc3f38fdf01ca07a405144f79d5e017c23e8e951d5617bc2ec8ded007a39442f2805509ee09d41f68eb70b92182c3f68fe72116439c71e44f7898e3abc75585ef1d06099c0ce86131c7a1fb427b87a584e2025c86c8e5e89ef3f24111447d8862017e6c38eaf04d2414475782691c4203fc74f842d08723a54755805f211900f62ec8ded1d5e388401e825d09ee3acc3d287ef0eaa443c02b8dc50526013c23e90128f4b01a472f8eaf04ba1e9227bc0691cbe3abc12e803d09ee1d543f787a5a1b617ac8688eb48bb303cc6c384311d2a124421d8e9e848b1ff4405420b9cea01a61058d8700d23a5412284311d19091612285d91d3d09163d28ded0416361c12292231d5e43d46e247a59e4a3aba2ecc20b1b0e01a421a8e9484173abc4278e8d0bb201742f8820b0f4a03fc7598eb50cc23a7a427c06910973a5421685fb81fe3a7a034ceaf0bf601a4122912f0b9a418a41ec7e5222207d46f6481d8bde20743e387ed1c423f9c41dc45d211638f2410c18f031238840258e3c902b06fc2bb84b908e23eaa400c4af20410cae195910882c7042c0c181628fe30974871477790b63daa37fc3b9107500c60188e4a8db30e547d2422f872a1e3c3c88f390e7a3c7c0c28f4e80cb019411745d7894e233a124c56904911686381890a8b330e442cc451783823d42283c5c720f91176022845c87fb15e446643d1879223f21bdc013118d0cde0cd8cc285870dfc161432587464e7a187c62310010c2e1cd9368845f09541174309875a21e2156c00705590a9e1d082a685a30ef416842f98a76308a162c00706490b0e1c4883c85831be441042bd8aee231437942178fae3ce49c04201827e49120e3c3b702e503861e286fd05c5033e95391c0804f0a1c8bb4023a5b6340428b401d8b42160a00ac8b1002a0074011401f8592381c1628ee6803b0e9c9ff88c303fe00741e180e1004e197c00f8952804f39841628dee80470054458820103fa008c9ff82b71e620e3c1d7802711d1032620087d0804f234c054886311860ed4a1b81b7015207fc0fe8d2f0e761d1441790b106160c443c382c11c85008e00a88b111d2009c1d986270045009e313863f004e00741d780ce804f080c10080591196009c064838d075e217a067c3b510c60e540db862703fe07f49158217104620b41a08743066e32bc4698309061e1e1c16082c31d8a197c76140c981660af2013c6d11116008e177839705ee1b7c4469391105e0d048d0401d8c4e01647b481ff18c6326c163865f0dfd005645880cf002a00740fe802327fe0ebc43393a70fb240bc3738906804708040fe86270c7e) (ReplayFast.packedGroup 6 0x4b5a17dc6ab0d4a028a0e8c3b508fd06561e185790b7a14d20a4c1d7017603040fe82fa814307440a480a10096065403b847a821f15e408781f289bf21c42da43f187e2137a060c0bb018200aa2ecc1d906e6477a2e6cbed08f601dc05281bb01c9170e1cb83b70b0a0f6407b81e487ef013c80443f58df21b1a1f9c4a928950d3e256834e87e30fc41f983f518e231ac21684a718ed0fd61fb83f50ef2170a2e5c6eb0f3a20e22e1c7d70dcd170633f83818d320d0493b40a18af212e42b581bf03da3d04441810f070202822dec04b03dd16de3548852859f0bbc16745af82d614cc09e88a88b2f13040b781351d7915d632987a688db129423645658a821cda296c1fd03d513de09f81d903ae13da28ad2c70fad141617a83b725924c7a27bd1c106ea02ec09981fd00560dcc29d82fb85f607aa27ac3c7037607aa271c0cb2101137e81788f2844b0ea41e1822483471c0c0d144d38ace46d2268c6d1102a4702257c4f9199112563cb83fe870b0e541a290931ed50ca620683290cfe455ca278627070a3f62248c2ef1049123e33f86df0c4e455a02ac56500a911fe17792cc88fb115407c447b8af245ca167c0d9076a129c7e686e706ca0b3c3eb4475813a2a1c1608aac88e719fca1d4465837607ca231c2c112d90cd6902814b075a44b4155833484a73c246d582531dc910e622f84239f1a223a204c20d201d0f7e7b081c8869f103429c8569027e400c30a84bd0176091c22543298ad24a8c858811b105a4afc30a430f895a112a184d193105a1ed417242d78b9249fa160c3bd094e228215ed4630fb10ac61778fcc853f0e4c456425f8056053c0aa80b9279d09761d781da84971bf439841a38a7e068a004c0090579012e004804a848f0024442424180122312112c00911a9087e0048750802f002400b420b80120c22104c00910e5080e004886883ff002443241fd801221820fac00910b107a60048658838b002430f41bb801221520d2c0091065067600482c0832b0024404418f80120c3a0c2c0090fed050e00487e8825700243f3411180121f12087c0090f7d03e6004814281d700243dd40cb80121ea2051c0090b8500ae004802a80eb189c8b44073828a14e4031c2490aae4d1a004c5bd001100560c2818f1ae5002603a8893002a01cc0049391075e0d049ff8c670c4e018c1d9820880eb224c48c88e880e7246403a88e8802b224c0ff81fd00e6087c149801518ce39dc44f83df04ed01ce43188e9112601cc1ca81fd00ea0f643c893a7001101d600a8293001101ce039821f00ea028c1dc829f11ed028e10f88e880eb24344744073912601cc47483b3271501ce1dc83b311ee1b4443182930b6e16bc2e0820303fa00549d38e4518ca1e4443783db1202234a034c2471dc901967848edd04963b3a031c1bf075e3da202fd163232501760588dc680ab15d4257859680a7084485140418316061c6c0403d9a020144275403ba30e425c37740398cda187433740358e0614b2001c21910d9000673a80011b0e17ec0018e5f00be00046c380391d1a00d401d80f31bda01d475787ef1f263f8422d875503fe324c64a803d032a13d46e28e51013e3ffc02680e5078e215480280cb05a60ebc1c68115022200fe26981ee807b12840018e5f0002361c01c8e8d006a00ec0798ded00ea3abc3f78f931fc231543f68fe703fe172c6488eb30cc23ad42f5803d1d2a10cc7558d631c4203e46e28fff0096090201ed215092a12d407c877a8077017c3098eae800700e4746805f1d5e172c89a80011b0e00e47468eaf01fe3a7c0018e9508663aac0348e5103fa017402f87ed0fea1f9439081f5224203e46f688211b89000e02f85051d5e017c029400180be3abc01c8e8d1cea000c72f80691ca2000474f84351d2a00ec40d8df508f63ada01dc0011d3e10d474a8eaf0006397c2f88e7500be00e474687ed007e20f401d8dc4800300047598e750006397c0348e51008e07f475785f100be00e474690cf00aa3c946e28e951bda027c11282b100e2412c811847f0611000675780031cbe17c473a805f00723a342e5860f00c61fbc3f68ded1f2601ac0ca8dc52222027c74a84351d3e42fc00090610389000e73a805f1d5e00e4746806f000617a42f78e95086a3a7c01e8eb308c603ac728827120e500f675780030bde3a5421a8e9f086e3aac2f58eb500be00e4746861d0c261fbc7c987551d82371401e8e51008234ac095851508b60a4c75b85db0c8500f61388c9c8007000c02f80391d1a3abc2e5860f1ef6116c01f8e9f08c6433c7598dc5007a10dc74a84911bda437482582b11ca100f601c8e8d00be3abc00185cb0c1e00fc74f90cf1b8a1fbc7c98e751d5606ec75b803d1ca2437407b8dec807f00e47468eaf0b961fbc7c9840b098e1fb47f3805f087e10d47558e950376358c8458eb71c4238f40cc871f021e1cbc728400380be3abc01c8e8d007601046e28e5104e23274759800308c63a7c21f84351d56207474a400380be00e47468eaf0b9600ec6e280411ca209c464e8eb30c1e1fbc7c9803f1c42449475b800307e2101426890ff1d56185c21b843f1d6a3a5474f881f00e5017e032805f1b0d019623e8eae80bf3abc051805f1d66019472f806f033a3ad41218eaf1926177c02392471cea088c83982670c0e3a0c74a82ad0932))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b8c9e0919301f921863c4812d0fce2c7c57682ed1e522aa45bc88610a062e1a430c3af0af61d8499881d50fbe066c0cc827c90b30e6c0e7481f8c4e48e23c4d02f16e2216440f87891095216640f88590fea212a42ccc8710b1217e37c92d690b7050c37a8f6690b32dc440f8809109521561d793de87e30fc483e484f94961a1c536484b872e01f21f3c35d07cd20f67b69192855f0ea41574695874e0abe1ae8ffa8293195c1e482870dea440a099c3c7094e1b9c3ec8f3d02662bb48ec943b13f219fc86f8b4323262dfc29d813f238240ec25e814882673cf439e83c7004e18fc3f889f9274e4d845a18caf21620abc1ba939b023619fc5bf853b0d2a04cc39a8417083206ec25d812b1f4d20ee2c28f8b1fa1069622f87d90e7a3cf497f8fd113f22bb41d781a503b22d0c8c98b7e906714e419448258e7a3be2410d16f0fcd09ae1358d96903f1f9c8b78b5c8fd302cc3f4481da2e229d240dc5cf0d1220342d2481787720edc53a47fd8ce21f3635087cd0b491e261db8a5687e31ff43c4409b87e2026a40ac3f121fd00361f8800c8e0f0fc4383400b87e2002a3c4c3f10f11202e1f890748b4b0fc42d2470987e21c2234fc3f10d3d20261da8b14900f14f436747f78d0e4eca3f8c3c7038218fc1d582870c46440c92985ff018604ac95a88ee8fd33c8c69747e7a05e0342187c4410c0642a20e8c40d0a6e0c3a074c4ad0a6e455a068cb711316074407480d1094e1fa417a829f0fce321c5b947e785ea1f9a3f4c7e915c6152c64386e70fc61e5c3f887f587722dca3f8c5b516751fa63f382ef16291f9e1cb871f162903460688b5c8f8b4ff4416454b850e0ebc1e381c10c46494c981812b05c223bc06f80dd0a964ad23dec1bb269d031606292d08f5b0bd414f454b8a96082a270c7d90fc64dac8bc41d181a203a42708995125e07444d385fb190e25ca0e8c3b9116625940e889730dce1f643f193610f2e0eac1ff936b12fd07461cb82ef03a247d42e988ad133a1e44a2f851909423cf424789a089c3034407487bd09c2321c3b083cb0af6435c91e44e193de13843d687c50dce1f6439e93611ed60eac5aa47c5912e1b9c3ec936107562cea3d6c3a30f8a1b9c7b587ad0fb1138614987e70fd213842fd8b3289c34ec41d183b9281e174c98d929911764b34290878f0322173c418867d20fa13848cb47e985de0bdc5998a8b112e2c2410693a7106a1e443ec919707fe160c1728699068214647e48b2c8fcf2e1c1608b1e8f8b1cf43a287d9105e117c2c1858516f21464a0887bf8942123a3dec7bf20b6034c3e28c870fce04b43de47e795da17ec56447c58f7e27e42fd8c8713b91efe3df91db15c51efe4fc8a0d139a0e5c1dc82f51eaa0a7c98a8fa5117627fc250867f0a321484313915714091ef6253880681a303445b84503a76a1ef41c342bda6c205d2068c0d101d2140c3e291db0dce0af44b2450381a203a42df84a7049a16143ec873d13de47647b5946315ad034607487bf0e622c5437e80d10c8a15ec9bf8fd313de0e8c35386fd0fce050c33780d90a0612b45b247e78bae2b8a3dfc0e90f7e25cc16089a68f8b16fc49747bf8f7e0f8c38285bf16e61f1425084a90fce1fa41f28b268fd30ef4337866d0c4e191487b922a8fcf0f944ff47c58b0a1f6439e82c113ba3dac58447bf8e0a430c1f187bf094e16143ec873d0f8a47347b58ad68f8b0b044ee47bf966628342eb8afc8f771c142b140e981d22dc23d7d2c90b6903a652b946101d22d723d6d2751685091683e82450d11123e24786dc8e9f0bd4253829e8bf709648fa42dd81aa0bbc6f9427b872e239207ec67f0c4e302c58440f18f4603c4077c0ef01fa4fd2096c2f514fd03a65b880e9025a0f0432b870128923e441f58377230a0b741ad8fb2825b04b4074827b134e17ec35a892e8bf70efc9b88965239a35742fd427b8d6a09ea1d2c70522e909ee3d68b72825b04b40744239a6c21f62096c70522ea069c13d40e9825a12ac074894512e625941dd82e91fb6175c471899d264224ba074c12d0b1e039c255823909563e441d2874f01d2277405884a701ae36b46f284ad01991d3e4e68ac915ae3f5c8368f6a847326e451e85d7145904b63a787af025a08e43a7427b928a26e451691dd23b209ec92785190a42128433f862714ce455c53647af8e9e1ebc4b983f9134d1ebe3a787ad166628347eb87490e7a3dac8a88b548f5b0efc38291511cee35744f78f6b16751d3e51e870507d639dc1ad82ed1435179e3a38fd687cb18fc7ea412d93162c541f28a9f094e04b21f2c3a907ca2dca096c0d50776021c176812c847308e479c874f0fae20e42c291ad09421c14322866c8473179c58a4079a35e08e403c8ec68f5720c4970440988121b323d4c4a3089e3f5c06d864d106d1e962b381a28f3b08349d3470d822a1c323a8c3b907260e1c1738f2c8e631c04861472f8e4601d439c471f876a3f32386c07902f11bbe09582e08db7128c32cc64d25cd190e14383c90cae2ff47b986f50cf218140a18f668c3f3f4430ecf8b08bd18560738dee8c1f1c1439b866f1d7619b42fe8142843b1a6433f86ca807b08748a5803c8c171cec41186c32455181e81b8e448c0304dc9a345fb8e0a39da2f8c705270d17be34993368bcb1f6422f45bd8cfe49da23fc3590d26) (ReplayFast.packedGroup 6 0xa1c3994789817e083c15b4733875e3d5a33bc0b90c95170e411882d105e3ce43da87970b850ac61c882b08c9705b44374515817219da028c0510a2a191ea308b608c3b0ebc2a384c104ba0f7405f81548a2b2364028400b9062332479c8f1f25c64f0433885cf001512de28a858481932ddc8c98b40813f014c09540518192027c0288a5b1e5212dc68a8529077218741f987a3148d18761f98940896f13c47948a5314aa12a4973845f0fae20c48cb85f30fb23cf49e092e30c5a18a434086a1102621ec40541478fc61e5c3ec8f3d27824b8c98d91f50c4e19fc50b8c0b1465032604f805114ca3ca452e845f0fb23cf43d88147097215ac68a852904ba2914054839d0dba19fc06484e4828f3ca452e845f0fb212a4440893f14be14842978ead1d3231f475186630cca3a9c75286470c9618b47df844f0fde1d9425b880a8143148475640518f12187405080510e66051c59f47339e5205bca1e8885072e222c2908b2f0e662e32445d43d16320e5c1778fa4910b25d4253887985de3f3a028c3af10f205bc05f81d500a2203a43cd43d131e1e8e12c85b48c3b1e240508f29075e13c443c80bf028e0754028861d101e1e8a30ecf29075e203c30e487990f21e223d1c8850f462c1c36d8b488f470ee429082e5110e1ce43ec87e30be63cf43cb91f50f462c12442c97b0db625a2441c397115921e6050816f10f20b0458948799e5205bc43c82c1162121e625492e708be1f5c41891970be61f6479e816f09e20b043d1c3970dba1b7c34286810c5223043e6461d8c3a1e8c1608b248f470e441dc84a908be22b43f182ef0f2e16d44b8461d87220ee430e87a3068a148400e47a3858225ba3c4cb610f463ca41d78879017e051c0ea8051101e1e2243cc7a310f121f603581ec90f305bc79480a10af21e242cb846310ee21e41608b1c90f3129c29088738a5e21cc756487786fe4bcc30648738afa14bc74c8ea30cca3cc4735820d08ea1c6c1288e5882df15e41e38f4103de05bc0dd47a38142129c2c287d91e7a464c5ad45318a624b2a399c2ef09523f3204fc09f14b61e8c2998f290e6629141f98a468e6714cc1d781d91e521ccc42dc4a728951cce52f8a5d0c3b18748c9409f8f460ebc0ec91df10c21ccc1d9809f072e216c43982f700f921ce54c82c11505216e1cb885b06860a7242dca8505de47d498a878f0d0e20c41c38ab885f312e42b482f88d5f0a1c2bb83c90cae0f4435686af10b521c632b808290df059c015486988761392433c52f0e363bfc78c82511dc5213e0b3812f03591e8e0a387a2903b14c440e48218c1a0e3240ec02b048e46e23d1c13d2202469c05c802b02da1a9629988a881430ebc2b5852904ba02841ee45498172029c2a4825c8bb702e4105409f902e21548f0853323be0dfc1d785db0d764b749e3812f0056027c0fa82b88bb7205c35288550e6616bc29991e10bb20ebc3d193c70d9e442434b85db2015205e299885523c205ac97c83fd207a01dc2a3802b013e09723d1c46f16c21ccc2d7853323be0dfc2ec8f29075e1e243d186b726a640f42ed84bf0d2d1e8e3d18503161d1e8e58d8b77154a0bb478247899682140c58147338a6605ac1af871d812e06c2234c3af08d11c3638e8fd68ca7006c007815484970614329824a82033f5c06a810088fb1c3416d4063a51609240318e0108f91bc60c294488d4714847d24677817e00aa006c7330019180625e8600870319dc08b84c4832f0d1c0cb431399b2195c1e486f922ba1bc43518142825b08c404593aa81fb0d7c9cb40efa05e20843c480fd025a0c4c5ae82f5139a28b40778afa862703f409687890fce0e045ae8313141629cc04e83b716a645c42e0c7491e721e3c1cb936b24010c4e17b94611372286c25386e70fb21cf479e93611e424b8c1d5884f149614ec1af831328963a1437c8a7487030e045c28b1f13f2298406a83bb0746039c25392b71bca12b45bc438185de27745988a3d01df03bc3d1412d81fa1e240968b5d05ea28b4a308afa825b2dc45ae8397075e04b40df80fd0fce04cc40b84a70b0a1f5c3ec87e31e7220c479e8797103a4b8c1eb85c1232d04ce14386d107920e3437c8642825b1e24096838101fa1e2409982ef1662518451e413381fa2c7c5308fd71e721f5c09941a5828619a2099cb851e524fac2c240fd8f121f9c07e81a50266219c17a89cd15f622dc6438afd0772219425386e71efa1f5c3ec864b0c8e20c479e919725c64f0433883f18b9e0fc2433cb8515da476c4fc41338266321c5b8886713dd125637387d90fc64dac24a4867857a0e5c37387d90fc61e5c3fa83d726d62cea15ec3ab057904ce5c289f90dce1f6439e92ff0265069609681a507032b241778aec834b0e0417782f713ba2cc454581a516661b9c3ec87e3274e1e5c10683ff26d62c221c0cb85163e0bb4554838105822e1a432d2ff10c73e3422f4381833a0d7c3ef93ac834b1b9c3ec93a70422067207ec7890fce03f40d282f5170a4754099c13316f106963f380fd10c206941cb8afb0dce1f5c3ec87e310623cf43cb92e30cfe321c57e83b9232e0e041eb4861878e0a1c1d78855007e13d40dd81fd26023d0201fc165025e00fa0d2cb8515da009c0d28b7881fb1f9c3c4812d10c20bbc17b8b3115922a2c7948fad164e2cb422f87d91e7a)) (q (ReplayFast.packedGroup 6 0x37ac163920c867b107437c817108ea0cf407885110c4b1a6431245118a66440405e92cb01ce1442312c4a708f5180e41a945d107111ee2158b6088eb01440b885330df203c42f683f5894e16143eb87d90e7a1ec4160847a82e310741fa85ef01e210741fa80510df214a4253857d0bda16143eb8831064a14a437c888d0dd61a641ef847502e21c6c12745ed96fa505444c86e702061f72231c463133111ee58e89d703962c6a1fac57d01e2107423d863f0a5e12b425383f48b9b0b947c68cb287eb3a6c22886f90af20fd40b8871b08ea35fc12b8e5688f7129c02886f901e217342c387d70fb23ce439e85ed08f6217420a831e8bdb1074078857910e60dfc91f45cda87e17b429084628a1b036c8e8445181ce114223dca5f136624fc36b8a5c88a3379420ac0d701b228da209c63f0cd10fd696c824106fe4a9a10dc21b08250f7e1ab8fc882e315e41ef817110f90f7e1d5809925d24f4c022888a817b0d64366816b23a622ac31f9101067a12b49658487017a144219ec3ab0432030c0a0888a81cb025c19e40bd817a039219ec603089101ee25c850d00f6414a004c5790756416c1e580092752004480292f3116d0af629584b9207a05ac23d860322020eac82d80090d5a004403b900b0c1a173410d862501450aee29486a907e90a660b7841521f508a6212822881e303c414c82bd0839051e1dc8a5a81e3114414c80f1072a107418382bb04b2113452081470dcd0aee97e839507561aa437c82e3113615d41be837f0766193c051821b0d220aec374833d01520d0408d83de88a30a6437387d90e7a50840548451050e10741d5920b02dd114614c86e70fb21cf47bb87e30f2e0e5420e83ab0b6e50f41ec83d705de0bdc1a084510c7e20922fbc67f181511463ce8a88853301442288299083a01443f885b70bed0a6602886e70fc61e5c3ec8f3d28c210741d582990d3e26b497193c10d5e19fc31389bb18164c6c17b89a88533107497e80510dce1f6479e85b70bee0a1c1e3862302560b8414c92a08bef1b9c3f187970bee0b044ea469f8fc61e5c8fa45f7a3ea2782266c44f0946126a24fc0db27e91076266849f083a17dc37387d90e7a223ca22811b26922d622fbc41d00a227a2266c41d093e133437387d90e7a4d945ad44cd80a2107424f89f709b21b9a24fc41d166d019e2fb8066839706dc059844f039613343e8444d85de1b9220ec4a700a2113420e845101e21b9c3ec873d1eee3c849b2811b14aa4d245294481a66e12049a44451a8c226c220ec44d08a21b9c3eb87d90fc61ee439e87971eee3c847b5811b093e4d244c3936b083a0ffc5b4449f8dce1f6439e87e30f2e3dac9b287d70f720e444c4841d16de12761dc887a88a301442db852f289627ca226c051089a114407886e70fb21f8c39e8f3d0f2e3ddc7908a4701e2046c9a48a490a5e47d4971944b1466135426b8a4f1d323a242bb86a907921bdc207842d277e07a2228d461135d113646186e70fb21cf4790811b1eee1f5c3dc88310af214bc028845102d6107422684b920aa4d1c34c91971699113637387d90fc61e5c39e942101523c847bb8f3d036e14bc8fa92e32782512c3138b4d16a22c342678765089a12b47c78487081e4a94455865105f5107682d80d30839114637387d90e7a3c8408d87e30f2e3cf43eb87b9072a14bc8fa92e3278219fc2e7944b08a24cdc275886f082a05ba228c84708a22d44982898288a313c437186a920b6482400080d30c8a19c424e849f08a217dc34f484791ba4c1442348c380a2278a20ec16b0d52482497c8645083a127a192c5850fb2236479e873d13662194192856914b921ee9b583d68d2f14a49e285290d5621ea2d9c5b30b4e1aac34b86c6915b3bf46ff80f51b4121be5828f7713a521765328b7d16462066254870c8c3b0e5c1eb45ed96ee21944fb442b8b0a223421545db94e2293c18489468b73070c994451190de02f401543f786aa43aa1e8c6d1050e2062195c3af0a2a183409d81dc82cf036c9f440f38a5e1442028c051075e03cc2b58ccd10ba059c09f864b017207720b3c85d0a521aa42bb84b90a1a01ec2b59323199a0ebc0b3813704bd059e1d783dc81e703cc29980510d520ebc965832b02ce14540ea816708de0ebc09d864b0c1a152435780e6865714cc35485771156144426088ac81e714bc4618f2900a21aa42bb83af0b7203cc19581d507ba151c286807b0a2a0f441fb83f487a31aa400084a708960cdc1219356866f3a647438e170bda3a6a195c5770d5216e47d7842700da1122079c5770d5216e40008f29075e1be41e880e71d5a226c37986c70d9a3ac46f790450cc20dfc8048e77056a3a3c0798337065609d41158d6c8b7314442ed861c860b16e41829046918716dc02845b98b6616e48234241841a3cc2004c3cb0c6e18f412080090cbe482245bc60d0571189632786249163145415c45db8a2622ac21385db04b922b628a825c9157151c88348a989464fd2320c21b25120aea31cc6410c72028a437c86f0055229e01380e691470ee42da48a188aa032a44fd0ef088d09ae1358252913303645914321800e0c82449c3b9111b0ef4587488b85660e0ca068716910b22044c74465878e1192440c345167d0c1618287e090f712e40ff82fb082e472a437c60d1eb51e8e33282b68e67) (ReplayFast.packedGroup 6 0x4b8c30b86850ce220548c140ada8664b9c2f983b70b0a1f5c79c81e302ba1f8c3cb85b50fb23cf40dc84f1072e4f0497186290c5a19c4350881305fa202c0fc8786801328e441d8009144100de4ba893907724b9c9fa85850fae1f6479c8f3d03c6002e030800a801b003401b83b70b0a1f5c3ec87e31e721cf43cb81e30b66275201bca39148226b41dc883b112a16145108a330fb21f8c3cb8478801b25d449c83b712de2114492858527ea1f5c3ec87e31e721cf43cb81e31e4250841ff810b00c2058c01b80ad0019118e273865908c511e61d5847907fd118e273846308f6115c24f8a6b092628c41da83970b0a3f3417585588b670e547908183240115261fc8b7c88c711ec22b8463093e250436d894688c711ec22b846288f7150c2a483b70b6616143ec87e31e7a1e5c4b5839727821b74a0386270cfe0d24588883b08f62b046058a848b67152424f85428a93115c5298457146a150c22b83b50a9216143f1879708ea15642adc465144915661cb87d90fc63cf43cb93c10dba16d4313867f1486302c50a4549876a0e5c24989370df21e9c171857508be193c1be80511f9a1f644a182eb1e7a464c49a86dd12760d5c9604493876a124a2a1c4e7161d14ae2c28b590a231f6479e8fd115b9139e22b85850fae3ce47eb8a5089cb2cac7aa8acc88d7264441d895e88af115c23585b7162200242c287d70fc620c43cb838708ca2bd2235c457001216dc235883b1581124e17388de88f716d4580435387560d4a23cc34106a511d6175911688d71b6c22f87e30f2e2b9c232c3b505ce4c7a22bc5b70012115a231c99112da24fc3d4899888af10b4160845688b350c45914457958620ec58d407580ea19f2228d2fd0d22028a216cb2315e246cc5be442b99fa111a212c6bb0d8a144a20ec397003908a69eb823e80b30164114837887d71f641a9cf3d06a50a2e02383ea841b08345f883eb04ee01bc43a80b905150fae02287172485098e1318eca86a745f441242bb884a0aea182d3cd10410b2e7ce940485771aac304425b84d2096c769426b99420a1c1378231101e428c28a93a3028503d66fd80f51b35007e00f82ca8207040c3a042619c0622b407f80f71ad5095602c8bd10453189c919421b858a0aca0b8c6d1092504de490886512a101fe868827c809b109c03f4021801210ac8ba852f001210ac1f5842b00120e9c070835306b60d7438d813700420fa41bf804d0d56109436385130c124d4c96a86610839013612a866905720ad432e804d0b52088a010c4b9074e03840e0857907860084114825502e1008601080132752043a09bc42b00120f941ae835b06a60e9c09b80e10afa16cc15d856f038215e41e1821b0bfe19a40b8865d0c4216e210dc6370c7a07d40a1821b0d8e1b4c33a8561071a0a2422c41718bfe19a432e83050b5205c212ac63703ea07fc363406983661784223406580ca01a412a82611d89094e129826b1b46095c76e406980d23b4a0c3c1871ad910ae382800888270a1c1d3917f1f0505ee0bd8d6d1af606446c044099c4e4f9c0c981911add0cb62ad832c85f71d2479c82c98e7a3cf43eb81588387070c3e4428b841a4a247af413780121c148ba80090e0a14bc8b385bf01c2039c09b932306a61eec204860f0e6e0ecc38d84a10d3207d4334864505160b2443385cb0a422dba09bc0090e0a04dc1f5428b9efa251c3868974826f00242df80e70e0a14bc8b380e106b61c6c15d856b199a10ac20e8137113e128420982c9010e4cd209bcccd0ad612e42978427084a10b427284e703fe04dc14542c985920bec50942c98e1a0b2450f441da45e109420e442b897214bc873809900e2144c0fa86b710d219ba15dc52f0e36039c2d9841d094210ac17d82ba88571c342ed82c9877a0b2220ec66d00721972209c41308f2036449c88d912e90aee15d8a3a85930b247be441b9d76150a145c28b0056115c053441392961c3449a43f58572177c159432d8ab219ec1c640a78056145405342fb91b22c6215ec2890a910aee51983091271086e25f867b0fc2028a0b8c2fb279a1f82088c44f0fa23dbc23540f18ee24eca02dc35f275901460ff82ba8013002402d85ef083900260b8841d00b603c41d580510012072c8e182bc801300240288171083a016c07892fd0d2614a4363869903ea086c08884a7085617b2004c57902e2107402891bd001102f64fe94151a5d016e0b8841d25fa016c311812b08264bf4311812b050e0eac20d86690a5e3a3c0fa8ead1d621b1c00086cd04560cb471140a18746180a02dc17101e2072c297841d02e203c402d845101420fd431280bc814302842314451963a0b045c143f582e203c4028805b07ea27f44328b7c85333e3497f405b80b6072e07384151bdd05c637c841d039605c407883ab00a20a6415e4325a6c2179215ec4a7064a161411c89fc853314a414c41cb883a05c40e5862325fa04ac95241cb82e20a1c20e86230756106c02886f901e24bf409584a70a5e114488182412542006417082df078e41cc27786ab0a2616140ad87d70fb23ce439e87b1057a26cc52f81cb14b9114633291d702850cf62bc816b08c90af61a88b6082e305c420e833d01e20af43498359094e49dc34c847a857b05c420e833d0a5603c415e80e7082a0fdc253871b08a2377c3318de11bd2))) (q (q (ReplayFast.packedGroup 6 0x11341a4805913c60ebc468860d16022a4439186dd050e0f1c7d387330c4e18a431684631942034c2ff80530e1204440e193a3109213343f687110f0204540338e0c85331e543da845e824b0db418b401180222d8400881250a22117a092c01105320024077846b0a3e0494528854b0b29049600480ef08be1f6479e87b109520ebc0df851f064a2cdc092839d16b61c8c36e856b0c4e19fc2ca8287078e17fc088838d08024ddc3414595858e2c3a192c65d01dd0a66008819790ca27a2008c299002212a410d40118012004407785bf032e0c943dd41978a3e160c3ed8407032e2a8c9c583258766171452d4197810e296c59f815f032d004600880cd11f21c146e340118b72147c25485810fb21cf400883c30f7627cc4478b3e802316e428f84a922a200442ca4299853216fc00480ef08d612a430785bf001203bc28f846b0e0a45d42c187d710620e1c51a429989520d8c19286590a3e0a642c14325874e0c941e1916486c700240774325801203bc432860a839f09bc85140118a3e160c3ec873d0b8a002c4f985d1064a0d8c58c8011039d19d61c389d48cbb11ac528465990762712305c9b108d70efc2e2400b87761712004c0090016261a1d2c78f0c164c7a004c00910e2002c010846b072e0e9432c45ed8bda3e9232cc6250cb22bd45c682f50d4519663a78ade874b002c23583a50c4b0ee45b443a5801611ac1d293230c060a761cb829c893f19c424f91828c070d1459c45ed85ea2b7a2edc3b714a50e9600583a513d5161e3c784039e7222e21d2c00b0042161c11785db080616dc1d244038016161c010840309461b9a2edc02123b628a22c3c1630042002c57491db13e908be1ca83b7045e160c00e85db1b25128e1dc87d90fc61cf43cb8f2107fe0f640c88adf0d861c8a235c00b02c62d62201c393072a27220b1c4a700120f043828f9b0012002c0b18986874b476c57a4163849a16143ec873d017b2ce47b589ea816f26d47b58a4680bb25848ec892a80170174004800b0106191482d80d30c06117a02ec4a300ba008410d405d80ba14bca25405d8946002c02e883b0b7e008456e405d907600842c287d90e7a4bfc4e2400b801221c405e800b00ba251c49f84f109460e5c41f943325ce16142f987d91e7a1b740b186de80bb002405e800b074a24dc3188fd110561ecc38281a7123e02dc7c2400b801221c405e805d0042002c4cc8f5512cd002e01084f109520efc2c28f7d27e611ac3eb87d91e723cf4005835080bb02f400483c10e0a3e6c2c38933080601744b345878012161c30f895c8b0f0f04143858687c3195499d40bd817a21c400440bd817a00841f045ad877205ca1f0c4a90c1d02f622f80bd004200243eb8f390d6a12a445c852a859720c479c835107c2056c7a4421b90762b9a05ec45f017a008406680090b5a17b438282ca817b02f422f4103816a271205ec0090042040c3eb87d90e7a086c05e8f551dc1086e79c937482070934081821a8c4319543364237846e0b7a307c83b144917861168a248b5b21c43eb87d90fc620c439e8f3d0f2e17848cb86990b5a3f444d545ada60e351c2d683ff14560d2429483df142117b65138403136508be1ca85ed045e480439d818b113918361a485588bdb3c841ca822f032248022f2d1bf144d040e3ec8e69020517463ec873d0bc916b67b58d471445161e7db87d708bd0c963ec873d044b3dac59f421b88be1f6479e8fd11389040e3ec873d1ed62b3a02ec3a706490046054821a8013040c2c38009044a040c2c3805d0042002400888d9147101760048705020600842c38ac5019a01744ec45878bce008408180090582161c070801115ea175c50145878042039c5148a6b01b20ba43808dfe858f0ef42d6422581c22caa081c4a30042002408180e1044a1f142f6422580120084081845f0fb23cf43eb8f39058e00447e885d080230ea41e185792626089400890130b0d0b1e8ea88651385040e160800901c20b1c28c87050042040c861870d23aa28c2081c8f923663b8406c810285970b2c6e3458787c607bc80f81d4858f002438280e100420b1c066879b11f214bc6ea42c78a5e0b1a165c0b525e10b1e1d480210b0e0f0c2bc931303de490416385470595161e01080e70b0e1c0406c8e048b0f161c3ec8f3d0fae20c479c8fd7070e3f4451842c79d323ab472c8e6b0cc60b1a301c7d70f720cba2f6cfd1159916562ca8946858f0b1c75345959376165452745e593e6351c57345e19462351c4dd45d18ba20c7c51045dfa0b20cba2edc1830ea5029e30680a68b630d14420432f894645b2190c32f0641092e2d8824a88d30d5423445cb86be3e521f2c70507c91476381880688ff1be423f433587060cd2092c51d0249051e1db81468b73008407745758df215d22d9c06b25d1086e799828707820de41d3821a8a870e8c48944e78746229224fc5cf1029124e1db88ec88f70e8ca2f44798bfe483a231c3c711dd115e1da8b1085fb0ed41dc83b7148101d61a2807509bd00262538008815b0e5400e4051872e1cba01bc3910039003637c87a70aea193c028400988ae13c423d84630a86003401b8009076e16143ec87e31e7a1e5c2da8b1925ce50cc2f980ad117a2c149e092e302c718a431687fc815b50cc97385f30b0a1f6479e84f1264602b44648b252782) (ReplayFast.packedGroup 6 0x146c247892c8b4b046c2e544e58a320ca2262c7390cfa1bb40c8930e88871d840b2905b08de15ec36881c10ada13dc22180a50ac21314122c5ab033907b61dc88b281a30ee42e988830a3612a412240738bf60344580807306b207b42dc85bd287a13944f085a505ee0fdc54745a5872e4b347d28fcd262a22ec59585190a36128433f862722ae2cba272c5d105ee0fdc542407386b201cc0ce869120b6169456091db13a901ce2d780ef0bbe139456690df13c24774927851b0c4e01cc59745df8ba20bd456045af8b5e50f42ef8acd116627822efc53310b517462538882848b0e5c1ec9315117609143c745bd8af60d640ce869126621902122c831048907b609e91a721e202fc05c854503fa07b49ad81a8848b173c79586ed0d3609122d2d0df283a469a2cac2590899164e2de93148b0314bc735429d894e1602068c13301a225ac160898e81a350f42c9839700220a741a085fb1632034445f851f0fae1f647d2872310620bd43138ac119723ca433a40d18afa03442dc8ac105ea22cc2e989d50a424c8c589429da87a0a722c9c5fb160111861db846083cf0eec0f3458d9eea19a211ed0e5047a3c0476c92f686eb14ec365411986ea046226eca2f09ba293200ace41002a382c0c48d6e8ab317f40514517a4060ffa288c5c928e113761038a1c86030e0c18087ea89b7081c55043ef82d614cc0d842cb8f560b2a0fdc39507dd07e60fc81fb0f0d132606c80d7127112ce1d183a112450dbe227863105ea02d4820877b0f6e0dbc3b782a689471e0c1a642d1a76a1dd416844739fae25aa22fc94d068625da22bc63d0cdd10ce34384dc88270e8c4484407a05e26321f7d3650686424a1b1d00d0dea4f6420941cd839a465a085c09b1b8d02f69d18462813702d40598922806f042c04d40118afa00240688011016e00dc28f8b590b060e5c3eb87e31e721e5c05e844d190e2c4205ecb5907de3c7c5294037806e163405b4037801202dc00880bd006e2ce4077851f16b20e74301801d190e115a05ec0bd016e1cc401bc00902ee02dc0088b6516720fbc1b18b590bb6180c01b43ef82be294a01bc51f006d0d8e37e8e3e865f0d1417a942a822b3cf423940b780222da405b8011001204545b2851f117e1f6479e83b900220e5c97193c1003a19fc3138349153a302c2f6411580220d8c45f87e30f2e228c59c40b7816e00445b440b7816e00440048b6508d62d642df8a52816f02dc008800913d62d945b48397117e1f6439e8f6b260e3cf428f83b90eba221c39c83490d361a74197811509450cbe46d87230dba185c40d43258b061c8c3ec873d0d8502de05b8011017a0f8c5ac4279877a510c3c5869b0d3a133205ec363117e1f6439e801101790896146802a816f089400888bf04f21f5c3ec8f390e7a3dac05b8a53117e1f5c79c872500162df41268b2a816f02dc3928b4c84f3280c23589b4844b00240088b648423057c52841118d0e4ee2008c009002204441088299044a320c3228c8704f222fc3eb87b90bbd09e6404839707b22b8c1738b14844b0c9428f88bf0fae3ce479a85e0842300240088111044a321c641819d0c8a03bc28f85830fae1f6c3f187b9080e1e5c3ef91f5065e13240698a8517da4eb4108815b06824edc13c422582220044004829906260fbc112851f0b061f5c79c8f3514690fbe1da847507de147c00585590b050fbe18982248437147c2c187d90e7a086a189c6f90626497a10bc57b07964a7c82d411180220444099c6f9190e427a088c13302220d8c28f84a90b021f5c79c93810bc904ce08883630022147c25485810fb21cf43eb8f39042e4bfc4d981bf075e04cc1bdc4152559085e2e291f90766034c20a828709b5044600480ef09520444307851f0952085c2c0436b8c860f4218ec6bd1d59089658a881914ad086e4d88f6b14850446255801080a3036c9f7401180a212a4008821a80a722041ed82f515cd0046008800901de12a42c9805300a20894088854b14b504462548c5f0fc61e5c3ec8f3d0f621df43eb8881167e0ebc1c885b506ce0dac2d892e30dbe2dbc33f8627089e04442b590a30ef2100410284b3268213b2112c0ef0952317c3f1879723ea2c62106c39307222b6a029c051002200240298b730ba222fa029c05316e6147c4f983950b061f641d5820d26c250f2106c5830fc61e5c3ec83d706920452029c0530a3e160c3ec873d044a27ca029c7f500a5019e1d5828707de145a029cb55112a2832028c0110012014c254845f01de164c3d687e30f2e132418e820d115e289453e91f515820d5c22f87e30f2e13243ec8f3d09524b9c322800901de50cc34e869b0a3e0c1c1dc839725c61b7c33f86290c5a4924a25805106f616943848179101a1fb43448fbd096a113c21990c91a32019c629420d88be1f8c3cb84c9095203bc2c986db07721f6479e820d0a961562106ca8506ae4b8c33f820c863b004422f87d90e7a3ddc25487ad063a2712264c34909910c76008800901de12a402983b9063a0bdc7e744cd8e161692192c61f15c50c7628f85830fb20ee408acf3d072e4b8c36f801d0cfe189c1a0831d197226f2029c01108be1f8c3cb88a309521eb45678011072e004422f87e30f2e228c3ec873d1eee3cf43d887d70f7212a49738645001203bca19869d0d36147c2c983b9003a)) (q (ReplayFast.packedGroup 6 0x362473b84ad01fe3a82007c3070016003c08780ef1bfa0934643857d00921b1436086bb026a03d425681810baa216c13c4181860e002c3f88449089613bc6808d8c81eb0c1c005810f0afa1c3c07a4135878e4f5404c9317095a07cc11b806f05be153c9479281025503d6183800b1bfa15b41d687f1026a02ec25680f501be125c104863b000e0b5433540f59b4a03d46d74135875a07746af813503750126183800b001e02146fe87f104060122042c3ad258901262568da8801f0c1c00587f10092010c0778181060e002c1e3824f001e021436292fb0b4e08840de81618a36147c4c44085849e098c81c910524b1003e12784ef078e0704007841f20e607ac0f785a70c0a0b4c2a98001010a058436282c503790606183800b0fe201240c08043878e4d5c02193d5095a07bc27a85450aa20be20c0c307001601242be870f0fe206040c386c5034239ac81184ad2805061e183800b0fe2098c81184ad01f506060c086c5082106062568411257603ea0b0c3072072340493d8fc1030e05840c68d6c82c309941348e8080930c1c00583c70af23d040b792fd03021b141f585b3009212b48eb816083030c1c00585790f320f1c0f7816f25fa14340c0845d008e0124256852f0d221c5c8eb812b24c91436183800b09ff05bc1f5c52f08210b561e381c101ba037c16a886a85af0f1c93081ea84c70f1c7a081eb0af249841bb83ea84b7098c12d8d9084c73c041318da084070eb406e80df040617b215dc181013106366c18d85031a35f20c3ce731cca4aa47084183a5fa0aec0514181a7a643e20a8c18102a2060c0c341519c7638e47198d7105ae3822022c35725a644fc0228150892f037406f887504120d5c110448d869a204419c410b894e0334085805c890712b431080eb1fa908fe066805d013636ea112c225047d08de32a823688fb01bc04c4475846609f21f5c41f25660d361c1847c85f7037c06e83c7038209fc13e82d3042621aa17cc049090508ee25c823a821f0f1c2cb8dfd03764d3c08742e78b561e32164d23506750a662a7814d083213b2005d15100f20a6413d800a858f146c4c4400b801601cc49e4299930a002e028807900e6002a14ac48d0ec9002e0058295076a147c00882c71a2a22fc3ec87e31e7a1e5c23a82990c7e02b497185f713510b1e14a83b50a3e004445f87d90fc61cf43cb82991e520b1c05689b6858f4c1c4d842998ab60a56005851f058e06be27886f902cf05dc1088e3e82c303ac2424051a2a2014206dc56909ce3fa2028c0ef00a201e4039816702c2036c01093f905321f2a0b3c1611032059a0b0c16104f6002429984a3058229aa0b0c0090a66128c2a48a5c806f0e8c8e88d930b063e3401b40ad815a0d040b0416780424fb2028c05101dd05661d182fa80ff01fc3364051835e01441f5807902ce0a5417c85b90a32128c1cb83f91fae4a443a48f3905ce1cf479e87d713a2056457c429582ce1464251805100f20fac2dc85ef0591059e02883eb02ce01e20d7c5b91bfa15b499183ad00a20fac03c829502ce1464164910106b204f40ee80bb0182192c0d7808b14f24a42164c16707f24a441738496852b4bf41dd86f90d5215d425187a70a32193c051926f06821072028c07907d6014414a853305f2128c27f85b907f23f5c57889fd0e923ce41d082c8852b143429385ef07760a5427f405180f237f42b683ad069a143499184ff0a4e1484028452787f22662286c4a30a32014227fc3f917050fae077807307d601e2251c6f90d5215d43d3864f08a21b1a1f5ca5100424fdc12c87ca869b44041ac8533027a077405d80c10c9602340d742c7858e299206dc0db11510a56290850c80f301e48b784a282c30eac1f58582828b14ec0a283591e3900a61db83970372146ca2a9035083a364c3eb87d905e2058479e834d25c64f043c18681052a00a2251c4a328c22c3a251c07314690f8e40584a280c314cc8e2403780c200dc7a742a98a3e0aa203cc07916010aa6154938080f3454403c896a846b13fc11a407980e601e451a8b0f045e275203ccd1507c600447948a351a2a01e458785830fb23cf41db85c516322c4c4608ac1110e1ce49e092e30be6127e315849e80f3345451a8b0f00f20f8e2908b1280f30edc37c85c5162a1aa42ba87a7083a193c1a084510d9101ce03c807307c62c02039c07900e62c3a03cc0790a4e12ac2ef8073166d09160e08855075e00fc998887703aa0e34122913c80f301e42ef807322de1782293c5df00f214d4039916f0a4d14d629a80790bbe01cc3988ad12366110c5a0453580f245bc2ef8073168e3d14568452795a2175c4f2448f895a149c2474079826601e21add01f0ca64baa11ec54d25be3b1a03cc0730bbe17842f880730bbe1784301835b00f214d41ad87050bfa0bb411e81d28a6b42649ab8ec70a6a07da301c5df00e6406c2f045fd85822a622f0c2c1168d177e2ef85e106b2067437c869125ad17b6436933c8bcb34bc91580a9103d178609985df80e60b041f18b6082c7058c0cac56d1d9a06540ed45d1895a0ca21cfc5830fb23cf439c81b707461c8c36e838b07e109e628f851b134904361de8283073e06dc2c187390e461f5c3ec87e30c9218bc3c3873d071609e40868f4e874b20c41d24117a05604e408b87348b7b14dc24745af8a32) (ReplayFast.packedGroup 6 0x251c3cf893e80cf12cc49b8947127e247c19285d2806f266442b8933076e00da00bc0c70a32147c290801700ce34545b584a310b62dba033c017018e148428f8137045e019c4f641378006147c2908a5500cf17bc0774017818e148400b80671a2a2d6a033c017018e147c183800b00ce043e5b0887116b9019e00b80c70a3e1484001810f0dc62d6c4f4848100cd043e52f85ef14c1031e183800b021e06e406383b7072e160c2e287d90fc63cf41c5879727824b8c31381352376071c57341358b9e221c39c85f30ce2185c3e640c7802e000c183800b018e2d8432b8083035e2d72063c10f0b061f6479e87d71e7206e400b83bf08d61ce462183510be605740638d1515ba239c5ad83a12876127c39140c7860e3cf439e8add13d2031c69782972455043e183800b021e045e1e48657022d043e087800314b5045e37c8bfd1f021a9c0759144821f005c0018a250b061f8c3cb85ad0006294207ac5830fb23cf439e80030772174c44393c125c61ce42f986170ce226c4361839e818f17cc79e90b10ce23cf41d1922b21620e2c3c385cf0c2e133204dc9bb239a28c203fc011130d019e5ae846b16c101764c38fd112b901261db8984806315b4261820a802f0c1c126800a800f0b0c075812b2229000e183800b0006005c024800903820eac1438693078e00c406e80df000e0b14159805d199a082202ed005029a107c02781ef0a9e167a003c0df01ba001c6668874800f0eac143913b2416001a018c03106ae019a018c0090d2600c2024c30700161fc400b400787560a1c1e381c10062037406f81bb10d640ac00392e480630a1c1e381eb05ae0d346b4401780620d5c00b81808063000c00b8011060e1a4c024941d094e481402e80310216026c33286631b8236fc6db8db91b863efc13385f880930c1c00583c703d60c1c0058c87049a000c00b804900121a4c1e3834d018e406403f82e10d9e129c3318030809300240778011094e03d200bc01706ae000c183800b0d260f1c024810f262e0742087c569083205347cc84ed083e4bba024c30700160f1c0f583070016000c349801706ae012487381d0809315a420c814d1f320122063c69306ee0ce42a680c6802f0c1c00580030d26005c19f810f037604e488e410f860e002c1e381eb060e002c0018693002e17bc1e38f410a9e01fc08b873524f2031e3e9827c802f0c1c0058017000502161dc84c480ff14dc00140178ad21a4c1e38017029637f419a8203067649846808084802f15a434983c7021e005c81581ef053213d200bc569078e107c86b807f018e0e0c1bb9289267a49f46808017263a1222087c529047605ba042d35109d901fe16b81bb097a04e41644031802208fa007c6bb0cdd000e183800b078e0704001800f050e090431b818e801f003c183800b049a321c00884a7130a25743d680111076267a001c00326ae0c1c0058c87001e0024253807f03ee00c4143924309e901fe0428003060e002c1e382bb021e48c2001c00f00120c1c005824d190e00441e381c10006129c01882870a9611e416281370c4e01fc0de86c504b5019e14382d680630024183800b049a03bc008806702c204d2001c00f0062129c042800280cf25244ac87ad129d000e183800b0302037c06e83ab0a9644ec407800300cd042e008810a83030044183800b094e002412680ef190e03d609a80f502c32614178829f131d02160078084826b25244af896705ee0342018c4a7001e058409a8009060e002c00883c704c2043c17082db0cbe3e7c222912300623cc407a894882c3129c0424135801e0c1c00583c70942021408782e105b6198c183800b078e1b2485781ea821f003c183800b049a321c00883c703820e0c1bb8389050e16143ec87e30ece1e5c4ae8985072603d417883d9050218c431240f5802220ec4a84085860e002c12680110cfe16143ec8f3d25c62612024c3c7083e07aa021c12b0cd9003e183800b001e012404781c5008501fe2be85d5008b1e849e04043801e0c1c0058049012a023c25683570486116c0b780ef0086120c3108c971d623a843468ebb1f42184c75c8519087a3a5c3f785c90b063a3c7c987d9080a12d414a4043860e002c007857d00920254126816f01de12b41ab87f1190e010c0229023037601fc11991f711d60b64335862701d61a34181833b0d321f4c7168d650baa09e49e08f6d232d01fe007857d060e002c0248095011e12b4126804501ba21b43f89023008605bc07783570486321c15f8277042a01fc3658699061e10c404285d504f2146c28f83b9232e258c1d2892c810b39ac7518e931cb21444754407f800e0c1c00583c703821a343598331066604ac00088490bd21824218833702c23a8c6de90cf1d1101160b783570fe20f1c1f081eb1e82435c2a28551018e121c32f80eb05c20b7c34688eb2511010e04a808f095a1fc421b843d0d721afc021902303761214181865f23d203aa021c16f06ae0f1c0f58045008501261ab83c7038209f489f847504fe08c4003821300920eb417d934f10da21d43468848809312b427f835704fa47dc224827f042608c423a913f009201fc92840498fe21ae435f804303760b6418180eb0cd5010e1e381eb1e82435c2468179018e0ddc18187eb231d003e007830700161fc4024848325fa02140214049801e)))) (q (q (q (ReplayFast.packedGroup 6 0x47cc19e40518046247402840af8046146ca2a87d90e7a4d9402883b90db201f617a8ace80a34d948e68ada809301f4057807300a2337c024871480a301444fe407d815e030c0398391079e506403e40c3876a0ee44f04091938a02444f440af89e6026e02485830fb23cf4011919313c502462d689f2810745bc4fb406f80e6017626c945480a3271c7a289d68093146c07740378a36017a011c05d0122020c183800306b200dc028807300f24fe401180490a3611fc52f83b500dd012614180030b061f643f187671e7a1e5c23283a128763f448ee867f14ba26cc8e4856d075a04f48d44023860e00dc039808300ba4fe4048800306b2014427880790092026c2c194550b0a146425080af0046329425d83df01ca1ac2057c51914be29c41da8f2b043a4c5204dc7e30f2e11945284049860e00dc039808300ba024402880790006026c28d804914be3c9c4db409b8b061f643f1873d0f2e026c232810d136502460418307006e014403980790006017451393f9076a024451883971f4a146c23f8a2a81230c1c01b808300e6017451393f901a20142041c083015e00dc183807900060d647eb8749022a217a041c0af00ba0c1c01b80791fae3ce43c78465018501be98a867f10bd01768b78002806f000c01b8049828a008a01bc049006e000c03780f502161b9c1c983cf06b204f41d687d90fc61d9c79e8797012203ac2a281dd0152020c9f8931f06d20a84102805c81070d6409e812d010502463f187970121042e0248037144903d60248037000601bc8b78a270c3e437c52e40eb8df246f201bc00300de043c01b405da58650ea01bc1170216000c037835900ba03bc05780f51bfa03ac28c85c325c619fc01b91c8822f01bc001916f0186043e37c83fb2379042e037800322de0d6402e80ef015e04f41d68049025a496c04180c301ea15b40ee80bb10ea19fc2e192e281eb03ac28d861f16c503ae1c982f52069030e46c8b6081070eb437c8083237a3ffc94d405d80de02bc02e8003027a071c3c78f391e3e056c352405d800613c48b7805d077e043a057d461000645bc56e40838df2168c5fe838306ee0a3c993818480df0c1c001817f010601bc1ac80c3049a02bca3089c6815f160c3ec8f3d0e7a1f5c0dc9461074634bc45a8aeb18063d3c36e86df015e02ac08f86850d02135c26787790c3218cc3fc87ff0e121c1c3c28421069639ec73f842f1cf1030e041806f0b061f8c3cb81c723ba09344f4406f810601bc06140c791b22742061d4610186031c077851b15c1031e0708adc8187518412680a191b22bc2037c0a110e203bc28d806e8143476c041824d0127518446c89fc8107020c126809281070934024808323b626ec3a789b281230bd40a3931e8107024c048800306b201248ed8519136e146c04180ee81270124048851900060d6451589ab144e146c1d180ef010628c41dc80a108f6465c1ec869927e249dc2e58097066609fa041d2fd0d52024c0414091809226c48ee809081274a1c0f4409180922892037d1db13d9019e8ed89e880bb129c25b4049990e0f1c001835900ba019c04981ad02ca012404881fd03760a3496982db0dde09c4346833a8093000c02e809300ce0f1c8ef835900de0122049c1310282030a037c00300ba024c03781310187066427a406f80060d6402e80670d22450c049868d025606b438b816508c5017600183c706b2070402e8067036606c40a081fd051a0c8413f40678a82000a02ec003078e0d642a081b3036204c40a0816903760892024c33b008e00de11082e70d95000e183800b049a005c001893d006351844c240299c6a14047484017802e00447948003002e00840bb85b90a3e0c1c005824d00521b441e492b500220eac14380370152030c402865b0062057c61f8e3f1c6e494c42886bf0d8a18e46074031917e1f6439e8031284226c201bc3c907560a1c1bc8f5f05720fd415983d124a618e4156830104320c8c1908fb9262e0542018d361136500a6008801707560c1c0058003049a009c2dc851f006200a40a385c48063005c183800b002216e428f8027049a116c0018a5101ea296a014c583047227a200bc017060e002c01480370062146437c91bd0a9e32940854037860e002c1268017002200c428c807f130a0fcc4c74029802e004401480370a36266c30f8962806f00244ce861f12c900c600b80110053160c3ec8f3d00b9005e183800b022e005c01480311a2a14642568329124d00c60148031002e0b1c4c54031860e002c0148519006e37f42b683ad25fa12b40ed8031084e1104224840f0bba01b4047806f0256144c11081830cce1acc35d9289222900de01b8017131e0c1c0058017049a00a497e80490a32262425692fd060e002c033866b0c4e03ac9e091eb0596208a033c645235a028449340498a32264c49484ad0142056466491ad06a20c7c34c864502b6034c28982df282e19aa01bc0290a320c1c005824d002e000c4a3885b127d00a6183800b022e0c1c0058003049a012400b80291a2a131c0338135006d00a6183800b022e0c1c0058003049a012400b80c7026a26944cc89a70052259a09ac98b0372160c3eb8f39077e1ce4621831f046a0d42024c017060e002c126800310e2031c4c785830fb23cf402481b909e226141cb93c125c60e2c09a40c7926e) (ReplayFast.packedGroup 6 0x3f64450936c82a34cbc808403f83820ebc9798855007e0c120a6c56b27c1051e7918858825b45bc099411187360c1c10290ef28a2051a074c5a90b4e03bc4c280110a3e18ec14e87d90f8204440ff80e880c70d7c03083130f8604b47d08541012e018a0a5c64b236200aa0a3d35d2889051628d8144822304445ad4145896a10ca0a0c37724c904e61a283b5083904de3af811682631f5c4188137070e26640988932826f1f8c3cb87d9073a25b4492849d12e904d651a8131876a0462092c89316c1047e32286fe82330e6c3ec93930fc502b65328a4f05fa02b208bc39105d6465208ad42f08b1043e1d48162821b0ea40ca410b8b4e092a07cc079161503961498048802f05fc00b400b860e002a05bc17f016d00460bf8010819f0e0c11440c7875e09aa050c4a10b0a1f6439e8f3d0bca104a049ccfd228e452c9084063885609fa024d16f00922b7430f804900c62d62024d4610092031a033c1250541012630f806300920bd42ed884a80c7019c56e86e70126019c031804900461f5c3ec8f391e7a028406784d11fae15dc01180eb166e464c58e40cf948a0e648c986dd257a297a050c0ef0fae3ce4050802300ce024c3ec8f3d00c615b47eb8b37161e0e8436e805d0cfe2d6c09f853b104e03aa050c06300ce01240118a4500ba0d3c52f409380ce012437387d71e722d849ba8a5080cf1b9c3eb8f3900ce012445c8a2480cf1414033401d87720072033c4a700920bd403383931f9a0ed49358a3480cf012417a8393028e3f32031c0490142008c0738fef00c6024c1d883c90df22ff464c93cd20d6033a031c0a100924f64811806300ce030c7f7802302ae024c37c8dc71c4604a40588aea80cf018c03389c680c7518406391db00c5031e0248a2480c702840698063076e079479c878f038e271204dc8350e921f6404d85828143012404980c701f2028407240c38046030a07cc0a11365031ea3080c70092476c51240c78126018c050c0d72555024e02480c7012603948ed80a08127024c4d940c78092031ca308a24818f476c02480f9018e26aa07cc50500921d3c4dd40e5a3b6289a067c6570a7603ac37c854f0a8a1bc48f7866881770e5424984f90a2d026e257835081230ed451a406b8fb23cf48c989ec80c726c4024c063009201ac29d835d012101ae03183cb0af6012403580cf00c6008c1d8806b01764ea404d88528177416c031409b87961b440e08291190502460ce86f926cd01ae643806380c60244024806301de15e40b590550bb201ac25386992866019c56e409199be03ba035c09100c603bc02484a70bb201ac05d89d080d7024403180ef009217648ed806a8123012403180ef02d607042b484b90af21a5c31a84530fa9018e072809b00c6024402487130a762b74a2584a915bd039603180910136129c02487130f5a14aa04dcae700c6012404891c103b202a41c787130046129c04d80e505ea16147e687d90fc60da43b38f3d0f2e0a841ed8311287503968ea8b7c813747545a64091809213dc031c4a70122026c031802301ca10e456f40e590ca2b4a05dc02315ea2b6c211858481374764048d16f0121018e253809b0b0a1f6479e80492456189c031409b8136274425384f10092032405d89c6819314eca25409ba2de026a05dc35d0a761034256830f0ac9026e253809b23b21eb44f4409ba3b227ca048c5850fc61e5c04840638a72018a035c9d123aa280a028c1ef03d6153c06f80dd01f24d1a024c04900a2017c035809b16c501ae035805108de01bc077406b990e014202fc0830885014605d804900be01441f3806b094e1eb407240bb8092017c039805115f22cbc1ce82e9094e0f9c38f8b8280d72c747a28aea80bf129c02880490106008c02f839d00d6161204dd1d515c101ae3ec8f3d0dbe2d8c3188ae080bf2b548ea8b4880a3014402f806b00de03bc02491e123be0dcc920854719be224c03984670d3220f4375406b80be014427980ef0a36017402483c7094e15fc3ec87e31e7a1e5c291802300d603247e88ad080d7008c1dc8173159d017e02480230ada020c02f91e123be4ea41b981db018201ac03b91df06e605ac66f817f07de0d7c2128a79206e3c047658da10eae3bda02fc04901de12d428d808300e6017c04d811b2335026e250808303ae15b47e383dd01760dcc0fe81eb25d601ac03b93388107075c04181650f7a07f2041c3c709ea07bc097803f0a9e0462028c0510106026c66f84f30859026e02880ef0a36129c02f802315b608b45a640838046083404180ef23be13cc1d98073285e0f6426587908107014425a851b094e017c253802315b60dbc5a64051809215b40288cdf23c205ac8ef84f30a664ea41b981db01824f1c03b835f084a515a028c0ef0a361c540118b3e8093012404d805100e6042c0418aeb13960d7437e8e8526d605d2041d1db0136020c085c05100e60e4404d810b0b2a2b1a085d1db13b60964232409b813616dc024409b809203bca2a87d90e7a026c9b280f5990e01ca028cc870093014402491db15c103961608ac6815f476c57c405193da01260248051273602bc0118cdf0187476c56840af804602bc8ed8ad6815f008c28d91dd159d0146024805100e624749b24051809202bc077805127360ee40b580231166129ca1994350d320bdc29983fd14f6)) (q (ReplayFast.packedGroup 6 0x147c037807b068a0ee420e406f8002008405b800d001601cc5918391068a129c62f87d90fc61df43cb85b507b60d9c08a80c527864912010c00d004225ac01bc5b900910086006802122de25aa010c00b00e60004037802102621b9a010c037004201ec29d885a80f700345874037801a01ea010c06f0016003403980bb0042125401b406f801a01bc074896a80df00340378b12806f129c01b8b1c81770034005807300022cbc0a289e080df01bc005400d8582003203cc7d90fc61cf43cb8f6b11460c244fb405b99be043a006c00b00e60034184839d00b601e42dc80ef017602ba06ac91d1ed502be00080af141101e61ce8309000202dc3bb88bf14121f6479e84ad0b79016e0058073073a000400680b702fe0c1c02d83c3021a01e40779295117e1f6479e86df0c4e092205dc001016e016637380590fb1016e05d800100b6003205dc00b00e60e740068309000216545c140ad8002016a03cc3c30ada0ea47c48ecd0f9e0d6a006c00d0002263a006d16f001601cc006839d0b2900360058073009216e402e8079001a00044fe8b830a7615a431f86e70fb2104c2ab824880f3002c039839d001a00c403c8595005101e6005870502c500c600089330872267a014c00113fa50545be886310b100360058073073a00a4074800d0b2a00044cc8f291f12259c05482e90dce1cb4470400d801600a407480730002267c254800d0b7e2662014c00b00e600040148185134a01748c989a7105e043c3cb899908ca3ca44b34029801601cc000816f01de01744d28b8d095200341f38b82801b0ed4158400b801600a451a400b80520034018800b00f20b040008947149e02dc184877714e2120453a407980020b044dd4031858201240068029000226ec4328a6b006229c403c83e514c901e6000886514d60bf41779315120a19fc08d9218806301242dc80290002515428d805d0fb202b4527835d06a5003616080290002003400589470062293a02ccf3d091d00c6000830900b629c2006c029000200c4538800d0e2629ac53284a905fa21e2018c0490b7200a400094550fc61e5c8fa916f14c900a6018802900b2179c03c80ef02de2364000848113c101e646c8079000227843bb897480b300a42f388d9009200044f0805910ca0f945954091817639fa014c8d9005201ee0008b1880b7056405b4029806200a4077815902dd00a6018805b00920fe40ac802880b713c4018805b0e261c140bb881900fe229c6ed816080b700c4794805b07f200a202dc011075e0eec0a680a91fae206406a805b0e9a45843b98b5905de23949b9810106ca0e443ad82cc80b72064000827b16f901660009461164500c646c80010bce01e4597805d061216e4024897480530044000899f103225d2010c07900ba276a006c2010091000600680f50062008c2dc802107561b4402d83c90cae4ad40a48623050e3dcc31f8637230a01647cf884d02fa0dac30286650002129c014405b801a01e42fd810b06f500c600680f5001a290ca30803100b600340858a4512f20aa44388b4280b701241898031801a01e42fd800d0216179c522400d8df2016c0898345001a21c45fe80ef1d0a147c18e400d80b605fc099811300b6003411780911129003602d83090062044c03d86f9006203bc3d3800d0c8a04d2089c6f900b605fc085811310e2321c0b380ee82271be402d817f021604cc0e5407b8b32147c09c89ac80b701ec099807b0062012437c8c83033a321c32287df073a016c08981650dce138417782f71509059602485b900ba04d429d93670682096424889d4826b0b3c4ed4113833a012464387df00b61be4018810b073a16e41e5857b13d201744328b5b0a764d9c347834127b605d439e8f3d288a1b7408d830d09d6044420b81d3154901ee37c807b0062044c0b28871062603bca30805d0302247c4a185370ba1044e018804906261be40738def28c2044c09a86e6822703644d6407b821600c437c81cb062601244af91db125100c603d803081d33eb4024403181d200c40c1811302b20606024801112823d540c0418380620e441898113094e16143f18797089a28d2089d461006103ce12c83da81d30c1c07485770d5200840b780490ada1be417183730f9e0f7480f8155022603ca074c0ef006203a4024805d28c2250c515832f0dcd03a601880ef06260e4402e84a70b0a1f8c3cb9461089a28ea03dc07b026500c601885b7006201ec08580e9033901ee1e5857b060e1b440248861048900c60df86d1030600c42bb86a902de12e47e1852900f6115406584e308e23e8a018c10b01de061c37c81771c7e0844018893e830f060c024813f0626042c25385850fb23cf418380e70df210546eb839d0dba19fc18a915f242243bc6f841838216060c37c88710395060e08580ef03061be40b389848307060c0c2cf290091060e085801103061f6479e818500924f920c2c10b02de03bc253805d14be0c4c3868b1c830705bc07794550b0a12a45bb4181809224da0b7c009004201220b4c28706c50596264861482c31d1c239410b8b1e042c0b081328217058407081650e0203bc08580e702ee37bc71f84c902be086a0b2c4ab0045058e9c3804882c312ac02441418a362d6a085c59d02160f1432b8141229d057645c8b6082b312b40e8840d0a6e180422080710182) (ReplayFast.packedGroup 6 0x2d9a011c00115c900860008b6723662b9200ec00100160f9c5af40178a062d9a005d02f001600460008a58801740bc000800b162d00360008b168017002c1ce88e4801740bc8b7800680070004001400780022d7a001c4db15c90006001800d000e000400580230fe20a1c1e381c10756494c311812b05c24a8431380448007003400380010016008c3f88003234a065c5ac4001800e000c01b8023001646941d580010022005c9b088350f221f64528931b0b0651548cb82f70a32295434c83df1429005e008800d1361004600380230006002c8d2800d000200dc14983ab060e026c79e936113d2034497193c105ee19fc3138c0b137900060008a5b000e000c00591a50002191a003c0010042007400b80b7000e493c3138052800f012401487e7003a005c2e68001016e0044003848115a900a600e80170b9a000405b83a30022001c28f88bf23ba1c8c3ec8ad50c4e1cf469780a92515005e00e80110092001c8ed895a8023008402480070b72007403580110a32146c4be8865002e25ea010c00700420074014805903da2b3a014c01d074606dc0108007052616e401483b901a20bdc018945b0a3e22fc04288870e461f5c3ec86170d3a1a6c0fc8f3d103642c2018c0070061016600380c28093002c0248695003a00dc072817f000e008401480d105ee00c625383b9074606dc97394330b0a17cc34d87d70fb21f8c0fc8f3d0f2e42c491583ff0b9e185c1f14029800e2cda010c00700e50076006800713c500462dc851f00d500261ce83b900e9001e0048021003a0044003802901de00c42b484e702e900c601485b9273603540184029a736146428f8029002e00c68ed89628053146400b84f10afa0f94952811f0ba9005e1948569081a0282003c011003a0084004801701de0e7428c800b095a00c4014840d266e475c347868b000e07fa014c39d001a1b9c3ec802900f100c600684a70dce512c3ec892900533cf4382932a802f0e74006851f095a1e842d740118042004421c807e8023004400b401d80420024006801d00524e6c01885b901de12040574031800209e425684e4805300740068001282624cc28f839d00b203ba010c04900420d7402e4021804200a402d804900de002428c8031028200da037c3b90dfe046432285850942434a02dc04900161a540108029092a008421c8b58805300a401080090a32016c018c5690061016e00480370a3600045b74031881a0284419402980420124006800b00621a54014403190ca000425385850c4a0462010c0090092002c34a806f0a320034253944b13d1007600680110061005e00689268013005c00e80090042160c3ec873d1ed6016c03591cd12b9016e2c187d90e7a3dac9b5875d1309008600b8009073a1c8c3138021003a00340008927016e014e3828fd480430074006839d0b061f8c3cb89e9001a01f42af4009802e0074029806f00d6008407780db0011014e00b801d000201bc03d85b901de016c00484b90a5222142b4841310fe1e44029896680f700043bb898e803b00742c187d90e7a511479e936b061642c433f830d0a7639fc726835f022100760058049050e0034037801d07820e9c2c187d71f6e46044d8401d80de00341ce85830fb23cf44f486dd003a221c33f853b06821a64365406b815a002a02ecf3300150086000877723ba259a00bc00b002e160c3ec87e30e7a1e5c010839b1ed621649b280a913120124391936b0c4e0ffc7c18b5a804300340358582802f01740108017006d0086010807a815b0e9c11c858280bb00340008a090612017401b893280fb0d14493407b8b7200dc2c187d90e7a3dac9b291dd12c501be006800113e5008600087770041016e006800113fa47745784021828a269200bc00d000227cc0a28b6e801b003400080b702b201bc02d8001001a02dc00580270042005c03d85210e9e2b5203dc05b00de000400680b70016009c010801700fa174a037c06f0b7e00340108017166d01be0068017004201bc521407380022cfa037c8d900b700040068021002e2cfa010c05b0016000400680b7004e008405d834500020c2457c82f501e5014e00b800100a50086010805b815a0032010c021001a0c2402d85bf14a9008646c802080b7000400680b702b20c245ad402180161ad40008b60801b0034001897700420034005805b00de009c25387ad12b901be010805b001a05bc077805d1312261c25485372895016e010800d130a16fc46c893c804300044c7800d801a00840c2805b00160124430803701ca01bc03984a9148e03441fb82f7143101ce00582870b0a1f645218f3d01a24f0417b862704822852037c05b006e002c024886114a6017425480c914a9016e005804910c21a545284021801a002c02488610002296a006c18511b206e401b8001094e035c37381e10fae00342278b68801b1ee43bc84fd0935002e00580730042035400689d5001601bc1e18001004202dc00683a90ada3b347c3805b047a1c148038d89010e2a12037c001004202dc006800b00e601bc062807b07220d141dc88a30f221e5439e8f3d0f6a3dac17289db083a161428c87be818b01bc010800d001601cc0008b2313c250f444a406f80de01ec010800b00e602ee12c88a280df01bc0008021001a002c0398b23068a16e43738115285501be010800b00e6))) (q (q (ReplayFast.packedGroup 6 0x65c0338073016e081c1cc87690ece00f43bf87910182024c18b8367194d024e05b820708b60a4c06680b5012500de00d819700ce01cc05b820705ea00da01ec01b032e019c03980b7040e0bd422d8293019a02d429d803d1b91024e26b84d50a82372c6808dce80e70bd47bb8cd50e820da43b582a680cf0a4c00d8197016a01cc02680d100ce04a40988093003602d41498073009a116c0668dc880cf0e6403381c8832f00fc0a6419581ca03e41a180a2832702d405880c4831f0d1401841238246028c1de80a082470ee41da808c821f048c08741038166040a0b7c2e902dd061e0c38062831b018c01881fb00e1061e7bb8136830b02dc05980ae8307117c819897883030ee40e6417da05e008a032c25321ca0192033c7410e7e1dac3bf806682eb4d5c9b14173832604e20b8c09b23aa022a0b7c2ed01c505b606c80e482d70e5c8c6416784e611f20b2c61707e10006000939c82c70004203416180024a0a0a6c00126b1052e00093828293000492b4145800215520a0c00124b904fe00088f0827b0004565413b800228fa09cc0010a4904de0008b66826b00044d1413180022e02097c001170904ae0008a4c823f0004531411980022dea08ac0011695044e0008980821f00045a7410d80022d12085c00116ad0406000898c81eb000449840f380022bca078c00115dd03a60008a9681cb000454640e380022a0206dc001143903560008aaa81a300044fd40c98002283a062c0011401030e00089e68183000450340bb80022afa05bc001138102be0008ab0815b000459440a78002277a051c001164102860008b88813b000453b409b80022e3a046c0011669022e0008afe810718f49d740798da61b54051407786e643b201ac37f051214b200bc001002e2c5a005c03500160d54234813d01de0bfc8d3885501721454325808b035101c60008b6c80c700044f8402b801a04dc035401b801603bc299801b0056001a02dc00b01de14cc00d8001005600d45778b4516f6016c5c0813f0b9601cc026806280b718c48a687f6803b002c07791e1003a477a015c00b01de14cc00d802b0df2002c077802b08de00d417191c306e60ecc038806106820d7c03c806f0c0d00ae000800b01de14cc01a805b23c2477c279925d27520dcc03880830ada076c06093c700ee0d0434c802a810700d400580ef00b613cc03891df06e647840b58533248222ac34c808300024974015408380020d049ac809707dd016e01a800b01de14cc041813f100612e49a3805a80ff000403f40838002020c5178a77149a29bc17a8687281d020e00093e30002020a02dc0010cfe016c68d8aee80b70e5c33f805d00b61b72042c00116ae464c5c8408380b622e479c878f02e601fe56c919315ed01f6000934515dd01ee2f587c680eb0004933407380022bbc9e58b4480e30004151406f8002137202fc00123cd01360009342806b45bc007c00b01de003c430828710aa0ebc299803503ea3d9c15a80b9009a0d7c02f814b01c6178a02fc427011a227a026c00b01de213c40e4035801603bc1d78533006a0134097819b1156076c2988514809b21541d783dd03aa19dc4554035801603bc0078855050e0ebc0ec8533109e207405c825d03aa22ac0cc8f6707ea03ec332841a801f000400580ef006a1a64354800f0f4a477c1d9804d06820d7c8aa802b000d013600580ef006a003c0fa91df06fe47849d483af0a664f1c458402b872e0f543c788310dd600a2007c00b01de14cc007801b8ae2134a007c00b01de00d435483cd03ea215479483af0a66039c15e864b00560d7c84b801b00ea01cc1ee81ab0a8a143c21a800e8037002c077801b048e0132015c001001603bc325884f036200ac045935900bd00d600580ef102e039c00580ef10aa14cc15e864b115600d4000800b01de205c42a82bd0c964be429988ab23a60ebc1ee806f00e206c41af83411e5201ec02fd15500be001a03dc00b01de14cc42a82bd0c96474c1d788ab07ba01bc97c842900e206c41af81bf0aee05c437c84bf0de61b1c0a1837f26a501de0b6807725f101e645c8f39072e45aa03ac3af037e04ec097806f0aba0c12039c3af0a8e1304195832c80bf0f6c2c3805e80df04ec09780a680bf000451f8a690a0629da005c32700160abc02f406b80022a82031d0410eda0a9202fc001000e002c02f808314b20004005800700be009c2828ae480bf000402f8b6700024754572405f8002218452c8001062606e45b38b75089e129445c80d70e921d348b087650e3213ec24d405d800228bc8ea8a6880b7100c4114059800222e452c40538df2018a024c35f0d9d01163a4874d1e7a1c649d9937b271d00de1ce863120520db4078400b806e002c02291b7160101168b780370ace068c0228037236e002c0248f2900a6140c52340538eb22cda024c045006e46dc00580490eb23d145114049a36e14fc56891b310022d02022c0370df6159c8db800b168e068c01b86fb001646dc16e8a4e807f000404e40378002002c04e803180022cf200ec3732481002e00587a50002007458b402980022dd200ec00100620074014875115c900a6000802916e900c60148f29002f000400b8b748053000400e800b060e1b4402f857b07961be49538c2d238200fc0148b8b23662bda014c00105de1a1c01182832052) (ReplayFast.packedGroup 6 0x55c2638138811300fc14380c91cee398c331866505c20b7c1b981ce805f12c401f80451fde03349ec8243008a12b40bf8097025235e46db8e771cda00bc00286630cca02247388e6f0e4217ac2e39136819b4c640648e771c5e398c0b08425086a0332009c28701be027c009873301fa087c33080c2819b058c98c8d791c5e05840c48580813f0a1c1e381bb19424e8c0d28143013d032e08c81a1014503260c78006817339b473281b50c25029e07381971bc1024607f80e280cf048c048889500cd028628180a08123029c28180c8811b04542c4810a808b12c402282ef001a12c402283cf035600fc029818f01220234256816304aa01d40d983af050e1ccc06690a31ece081405c85b100e215ac06e867f00c214dc9248463019612f427440dd872e1b74414882f0efe1e5c18c836707ad03360d986270cca05ec0a584de808b12c401f8091011a12b425080cd01ba04dc2278045001a0094a168022808b12c404880cd0b7e004406b803f006212b409b80dd09423f5c0d7864d00521c0402240258b7e0f040b483a90b7e0f0401282870dea031c7c186652165037606684b1007e19fc04885bf09620234018868700e21c1429b858b00d60bb4179800d00460f040b440cd8962001a048c4b1095a014c046809101861be401f81a3000e00fc029818f02960f5c3c8873d030d030e01f81630cd2189c04d8133002206f4003409b8136032406880c30772137a04dc1b31ed61d043d980cd112e043c04d40cd821e0462048c4b1095a014c04680cd00a6058c3828091029205140d940cd83e215ec2bb84ab02c205dc06680f31b65023625880e1011a195c07b84ab01b9023625084b1095a191407d8135011a03de80e80e0811b023405dc13b05da036a046c0bb05da02b407b808c826b038433184b1095a069c04840cf819e3e0a05dc0bb015d033e1d485ff050e02fc09a82b50446033c2d593d0817702ec07bc44f01ed02468ba859d012206ca0a4c0ad05da16740574145828a16740d44145824232bc39d87b902e903ee070901d01c2198c1e180fb07d10246079809110b21d043d9802305e603fe82080ae81f712b4258805302c6038433183c30ac606cc2df8661074e03340798091024237040be8db1228e0a6a07bc0d7106e4dd2072c1bd0275038632284b100a6058c0d9839d000e0d14177800d0cae19f40144099856e01dc107814f20624ea40f54041808212c40d5406d810e01aa020d02f00da03948178149008239f2036c05301d50106020816300a6150425080fb0b421c0c28e86cd08ae00e40c6404181ee12840bf815d028a038429e804101f60a2c04c931700da37640c58de681f7056c53c404182ba051429e80ff094236a402080fa82bb05740bf84a1274a03dc2d98de282bb03fc6bd40eb807e0d82070c0e102ba0bdc075415d953640cc59b415b8e0615cc29e85a10a3a1884421865121563aec22881ff279105160298148827b033414388f481cb40bc02940dd82de0394179813c8123271417980b680a745bc026c0070362001c0ae80ef01ba00fc00d81a30a820bdc0a2804d036600a4031801100d60d7c0e2809102364dac0d6874902b6078a026c03f00a60c4c026415d8076001c01f801b00c603740d980110b820572027c04f08ee401206ed02f22de0374177800681bb003481780dc8397018c01f8c87005204dc05994210e761d14418882f25c619fc8cb81cb0d320dd20e5c03103934e6c03841c59e9e4a8c39d867f10624d7c36540dd81ba45bc0d5c00705ee01aa06ed16f190e150427983c706be03741f090ab00ea3e9c33180971b5103761af854101ba06ac07e81fd0e3906ae8b78074833f00341c38028831b19cc2ac402ba05e00aa028c37f06e606aa015c02b06ba001a015c06b033e0d0417b81c500c60e540e483d30f221cf40c3834100d6071401f819f05ee018c0e58029072a07241e9878f031a00c4201801100a200aa0e5c39503920f4c3c78f390ec201620e4c1450ec2052a0e3c03100c615a40c6807106ce0c6a0e2c03f037d05769ba815c81273ddc04941bf879e006a092d43d0249060e2848380819f0df4067417b993e0daa075c3451521038622f8183129d00ee81785b700760384030c011037a040201dc5770d5214cc37c80eb02f6039c0cb803b00c21b1c6f48ddf00d6095c6ee83ed1ac1063e0c7810082f70d7c37c806081c303840034135850e0e9c1e0838c80430084006412982c6404c0059004808305ec020804b1ae1044e0008e10821f02cc8ce40f5a7423dfa074c0e906920d1c08640e981aa0d140744001800203d4089812902690006000810f018506f60d983b70f5d06ce01f803083630bbc006400fa36e003a0d7c44f111101a62a08069211e06c20d5d17f00ed06a605b82ed014d068e0d1810d072a030a0d1c391073603420d0c2d10141000e0018030833722e406d419984e6398a0cbc0d701b204ea0c9c09701d905d601493b50019010e22b804282a303640514075800e0bd4011404d80ea0132081c0cd1b6e03ce081819301e503060a8838c817b35e40ba8e10816304840588e111fea36da049c03f111e0432028c53b078e0142039c44f08d9019e0508503014500f61e383af0e6602f40a14037832e006c01b810d10fe030a01bc0370036065c0338073016e081c17a82a50036)) (q (ReplayFast.packedGroup 6 0xafc018830d050a0dc2009c007007e06fc00980608013000c0044013800e00fc0df8101002a003c1cb86f902960f5c3c78831005219f4322819f078e004c1438ca1000600f43354013801e1be4003803f037e040400a839702960f5c3c887b100020564009400f800e007400f800f0266050401f80c90c3a1e3c418819e801f007400c8001003e321c01181590296040403a800e8047321c0a58101004e018c010c8950365006600f83c7190e0074080803f03820004001866d0cde00e432a862703fe026c010801900861ccc14383af00f20e3404f867905b6031c3644021803a00fc064814b00ea05aa00fc01d00c2001a00ec0010a76012433f86930036018c0d1801d0c4e1b8441687430b4a32ba00ec0030cdd00660018456802b05fc064400f80c60e140d940018366003c0008007005201c44848100801f00fc018803f0036072403140018002003c00c803f000600ec080926901ce065c00a8de105de039200cc003001e014c93480a680030f1438085631f220ea42c8800102a6388a00ac11f026204bc08680a302be1a1c9dc874b03cd003e099876120b604b401f801b00a615ec1e581c10da21be4643819d185a48f410b92a70306029400a80190106001c2b7814d038e01aa005c00f007e002a00cc6d10af61582005c00b0b7e006a007c0550b7e006400f800f0ace007200fc0190b7e00b200cd02f007e002e81785bf0082058c074800a802f018c09081b2802b07041d880c080170d847314003895a007c0b184b1007e005c12a800b008a1c1400a85bf00420064036802300063912011d0e51b4100860cb80e71bfd00662df80250cc2033a00ac017095a007c0b184b10016011408180150152061404383a70e0a00fc9c2837f00a235e402382b2802b005c25884ad008a002c00f81030e0a128400a81df270a0ecc1e081970be900560b1803f036636dc8bd801901ea4e8400a8087015e02dc06d87e90786034c09e816c802b058c6ce81091ade1c9c00081210f6214dc06280731b360054200822b02f2111c2858d9e803f45bc00bc4b1008a002c00b8007007e006c0b180e90042007c1d78e770942198c33283db1ece1e3c3c980a91e721ca4395810901a6021c2dd819a803f12c425680450016005c003803f0036058c0748021005e0f6c3c984a1004612c4256801e805f00fc0b186f90cae017c074858d2386327c72280ef08c201ba011c03f02c603a439487630f660244043810906c200bc9fd8022805f021c05a8115040e09b411380648047017c03f808b0a6e4dbc0c04021801612c401f80170036058c036800b096200fc00b801b02c603a4022802106c23662010c00b096200fc00b801b02c603a40228435213200840758eeb09323bcc3318ef4804300fc07483611bf1005e25884ad026e12c4022800b095a005c010802300c600fc1a081a32476300a011c03f0942035408c810d01a200bc0598023028e0a1c06980d7023e0f1c2dd82db0caa449c0f5402f81e200dc08c4023807e008c0868151028d008e01f81a3005e1ca408280d3032e00cc01187910e7a024c06c80ac8047008c1e9930b032900ce82d8122805f1d043c980930047045408b80ac804312c401f800b008a05347314017896200fc005804502c603a4731800b096203aa005c4b1095a005c00580450205005e258901d000e002c25884ad203a00b40b181bd0046011402e802102e2005c98d4021993e0082016c03f00b5008e258800b095a407400fc07d0df205c41dc8045072e0f6400bc7910f62004e09b90410045002e80e84b1007e00b41d784ad001600bc2588017050e0f1c00f80c71ee60b6c3318012803f12c402280c91cc5005e016801f095a002c0b1802f008a12c42508e770cc6199400b9333006616c401a80a28067023407c40179cda39bc2e38e710526090c2f586110fde1fcc7dd87ed0fca1d5405f83af02c6005c953854507ba012c1558e450172015c21d80331af1012e63381c3056a097c0aa808f0a6e35e473581730312398c717826f009639544aa848a802f0f2c00b402d803e12b40058163005e0a4c1218045096203d473b8e6d1c22198c33280011ce239bc26385eb0b8e18443f787fb1f26141c016933300ce06ca016c4ad2742011414383c70b762014027802d0816399200fc00b005e0114258801f00d239dc331866500ee0adc04c8f73019209bc73140698016007c01780451cee097433285450ad601dc3c4901f03dd007e256800b02c600bc02284b100d210ec21f8095003e198c0428e2903223bfa00fc0890102020c12184a10192003403d816704ea067415b80350cca041c069801e80f738947788eef1dd201ec7794089878e032404281991ee502163308663056e09d477a4069810612b40058163005e0114258819d0112021429b840900d20f1c7b9809704de1e8c0614085800e0e5c0a583d90f1e1e444188f3d010a1bb43228113012f0f1c6508287075e00f47b34089805e12b4041819d0962005a01ac0a10231002e01a835f012e09f48688227095a12c4005802f008a320c0448c07024a164c06540898396001a01ac045006a01a63318e76806b025c005802f095a064c8f093a106be4eac07e8f9f006a118c034402f8486011425884ad014e00fc017808902fe002c04b80ed1cda184c9d087f30a82172c07e8fbb1cd6) (q (ReplayFast.packedGroup 4 0x2c000800922de001a002c00122de00fc00280010202005c004800d074e1c148a7800f01b602ec04380bc801f001408081b300c600040068f6b0e763ce41d3870507d20ecc8b8400d8012001c005c17d05e601aa004d01d0001001e0028101002e00fc0d98063016202f404380e2800b00042df8005032e039c80e80031bc236a49128de91bbe094403540058d6a0006003800f000200fc0068041029a0e5c1e9878f0f221cf479e81b3001206e40de81f9020214ec00d80631eee32bc69791cd024e0474055922b21620c2c2e7867f061a0dc4088861b0a8618cc01587f91aea00143834009802600a40078041072e003401f814d07a61e4479e873d001203bc795867d0d3a1a6c09f80110016018c7bb91cd245605948584009801e01041cb800d007e05341e98001002a018c0df800b001100563c8873d1eee139c2b48136801300fc08081bd0256004c004809c8027003401f800f000201040a6839707a61e4439e80130016067403181330d1e3ddc657853b023613ac20b81368027003c0208397001a00fc0a683d30f1e3ce402c400d82960edc1da800d190e0042007c007001e1be40098063029600540108100802b003c0098063000e1be40a588b3007e068c02683d9259a22ec98a878f0f2220c40cf873d1a5e02ac65785cf036e) (ReplayFast.packedGroup 0 0x1400180070b360002003c53d000100163818001800200142f88001203a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29856 : (runProg 6 (evenMask 217) (s29856,get4 s29856 0) p29856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [12] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h27 h39 h46 h47 h62 h64 h80 h88 h91 h100 h103 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s29856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5160,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z6128,Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z7145,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z141,Z4209,Z141,Z141⟩,⟨Z1042,Z5322,Z1042,Z1042⟩,⟨Z1971,(R (R Z6324 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u62 Z2952 62),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4528,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u93 Z1287 93),(R (R Z5509 u27 27) u91 91),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,Z6538,Z2209,Z2209⟩,⟨(R u120 Z3299 120),(R (R (R Z7677 u64 64) u88 88) u116 116),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z567,Z4986,Z567,Z567⟩,⟨(R u93 Z1492 93),Z5733,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R Z6786 u16 16) u80 80),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,Z5208,Z932,Z932⟩,⟨(R u39 Z1784 39),Z6172,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2719 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4288,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1116,(R (R Z5358 u27 27) u91 91),Z1116,Z1116⟩,⟨Z2030,Z6362,Z2030,Z2030⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z471,Z4905,Z471,Z471⟩,⟨Z1341,Z5537,Z1341,Z1341⟩,⟨Z2255,Z6586,Z2255,Z2255⟩,Z3357⟩,⟨⟨Z605,Z5036,Z605,Z605⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5942,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2495 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u91 91),Z5234,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z6236 u16 16) u80 80),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2779,(R Z7336 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z291,(R (R Z4373 u27 27) u91 91),Z291,Z291⟩,⟨Z1149,(R (R Z5419 u27 27) u91 91),Z1149,Z1149⟩,⟨(R u109 Z2122 109),Z6440,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3091 124),(R Z7495 u116 116),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z499,Z4928,Z499,Z499⟩,⟨Z1413,Z5599,Z1413,Z1413⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6648,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,Z3455⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5083,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),Z6012,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4140,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1004,Z5262,Z1004,Z1004⟩,⟨Z1934,(R (R Z6298 u16 16) u80 80),Z1934,Z1934⟩,⟨(R u120 Z2869 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4450,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1198 u88 88),(R (R Z5447 u27 27) u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2178,(R Z6480 u88 88),Z2178,Z2178⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7612 u116 116),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z525,Z4957,Z525,Z525⟩,⟨(R Z1460 u91 91),(R (R Z5662 u27 27) u91 91),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2328 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3506⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5114,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1645,Z6076,Z1645,Z1645⟩,⟨(R u113 Z2556 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3843,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z906,Z5177,Z906,Z906⟩,⟨(R Z1735 u36 36),Z6136,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2626 u116 116),(R (R Z7173 u16 16) u80 80),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z165 u36 36),Z4236,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u93 Z1076 93),Z5331,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,(R (R Z6332 u16 16) u80 80),Z1975,Z1975⟩,⟨(R Z2970 u60 60),(R (R Z7446 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4536,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1310,Z5515,Z1310,Z1310⟩,⟨Z2231,(R Z6548 u116 116),Z2231,Z2231⟩,⟨Z3318,(R (R Z7722 u64 64) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z574,(R (R Z4995 u27 27) u91 91),Z574,Z574⟩,⟨(R u93 Z1497 93),Z5746,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2466,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2466,Z2466⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z957 u27 27),Z5213,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1811,(R Z6188 u88 88),Z1811,Z1811⟩,⟨(R u62 Z2742 62),(R (R Z7237 u64 64) u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z247,Z4309,Z247,Z247⟩,⟨Z1121,Z5367,Z1121,Z1121⟩,⟨(R u8 Z2045 8),(R Z6404 u88 88),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u124 Z3031 124),(R (R Z7471 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z478,Z4910,Z478,Z478⟩,⟨Z1347,Z5554,Z1347,Z1347⟩,⟨(R u124 Z2271 124),Z6604,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3395⟩,⟨⟨(R Z612 u80 80),Z5057,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),Z5964,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R Z6863 u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4076 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,Z5240,Z992,Z992⟩,⟨(R (R u100 Z1869 100) u116 116),Z6252,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2802,(R (R Z7402 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R Z295 u72 72),Z4385,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1158,Z5425,Z1158,Z1158⟩,⟨Z2138,(R Z6454 u88 88),Z2138,Z2138⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R Z7506 u88 88) u116 116),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z503,Z4937,Z503,Z503⟩,⟨Z1430,Z5618,Z1430,Z1430⟩,⟨(R u109 Z2315 109),(R Z6660 u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3462⟩,⟨⟨(R Z692 u16 16),Z5093,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1594 93),(R Z6028 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),(R Z6947 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1008,Z5280,Z1008,Z1008⟩,⟨Z1943,(R (R Z6308 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4470 u27 27) u91 91),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u8 Z1204 8),Z5455,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2185,Z6496,Z2185,Z2185⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7633 u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z543,Z4966,Z543,Z543⟩,⟨(R u29 Z1474 29),(R (R Z5679 u27 27) u91 91),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),(R Z6742 u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3530⟩,⟨⟨Z767,(R (R Z5127 u27 27) u91 91),Z767,Z767⟩,⟨(R (R Z1656 u80 80) u88 88),Z6092,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2575,(R (R (R Z7076 u16 16) u80 80) u116 116),Z2575,Z2575⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3850,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z5193,Z922,Z922⟩,⟨(R u100 Z1751 100),Z6144,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2652 u36 36) u60 60),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z181,Z4264,Z181,Z181⟩,⟨Z1091,(R (R Z5340 u27 27) u91 91),Z1091,Z1091⟩,⟨(R u39 Z1984 39),(R (R Z6341 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2987 124),(R (R Z7453 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4604,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R (R Z5523 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2238,Z6564,Z2238,Z2238⟩,⟨Z3326,Z7750,Z3326,Z3326⟩⟩,⟨⟨Z581,Z5003,Z581,Z581⟩,⟨(R u29 Z1501 29),Z5846,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2473,(R Z6805 u64 64),Z2473,Z2473⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z968,Z5221,Z968,Z968⟩,⟨(R u100 Z1848 100),Z6204,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 Z2754 62),(R (R Z7296 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4322 u27 27) u91 91),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1140,Z5385,Z1140,Z1140⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6416,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R Z3051 u91 91),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z488,Z4916,Z488,Z488⟩,⟨Z1351,Z5572,Z1351,Z1351⟩,⟨(R u100 Z2277 100),Z6616,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3417⟩,⟨⟨(R Z616 u80 80),(R (R Z5061 u27 27) u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1552 u126 126),Z5980,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2511 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z996,(R (R Z5247 u27 27) u91 91),Z996,Z996⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6268,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 Z2817 120),(R (R Z7409 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4421 u27 27) u91 91),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1173,Z5432,Z1173,Z1173⟩,⟨Z2150,(R Z6462 u88 88),Z2150,Z2150⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7546 u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z507,Z4943,Z507,Z507⟩,⟨Z1451,Z5637,Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z6676,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3467⟩,⟨⟨Z714,Z5101,Z714,Z714⟩,⟨Z1611,(R (R Z6042 u16 16) u80 80),Z1611,Z1611⟩,⟨(R u49 Z2528 49),(R Z7008 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4170,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z5297,Z1018,Z1018⟩,⟨Z1957,(R (R Z6313 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u49 Z2895 49),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4493 u27 27) u91 91),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1212,Z5463,Z1212,Z1212⟩,⟨Z2189,(R Z6512 u116 116),Z2189,Z2189⟩,⟨Z3259,(R (R Z7637 u88 88) u116 116),Z3259,Z3259⟩⟩,⟨⟨Z556,Z4972,Z556,Z556⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5693 u27 27) u91 91),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2409 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3536⟩,⟨⟨(R Z774 u80 80),(R (R Z5133 u27 27) u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6106,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7094 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3856,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,Z5199,Z926,Z926⟩,⟨Z1756,Z6154,Z1756,Z1756⟩,⟨(R u49 Z2687 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z188 u72 72),Z4278,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1107,Z5351,Z1107,Z1107⟩,⟨(R u39 Z1996 39),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2999,(R (R Z7461 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨Z1329,(R (R Z5531 u27 27) u91 91),Z1329,Z1329⟩,⟨Z2242,(R Z6577 u116 116),Z2242,Z2242⟩,⟨Z3335,(R (R Z7822 u64 64) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z593,Z5011,Z593,Z593⟩,⟨(R u29 Z1505 29),(R (R Z5894 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2484 u80 80),(R Z6818 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z983 u91 91),Z5226,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u100 Z1855 100),Z6220,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2770,(R (R (R Z7301 u16 16) u80 80) u116 116),Z2770,Z2770⟩⟩,⟨⟨Z281,Z4350,Z281,Z281⟩,⟨(R Z1145 u88 88),Z5402,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2110 109),(R Z6426 u116 116),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3084 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z495,Z4923,Z495,Z495⟩,⟨Z1356,(R (R Z5589 u27 27) u91 91),Z1356,Z1356⟩,⟨(R u100 Z2283 100),(R Z6632 u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3434⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5067,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1557 29),Z5996,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4120,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1000,(R (R Z5253 u27 27) u91 91),Z1000,Z1000⟩,⟨(R Z1920 u103 103),Z6280,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2828,(R (R Z7416 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4428,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1193,Z5438,Z1193,Z1193⟩,⟨(R Z2157 u46 46),(R (R Z6470 u88 88) u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7577 u64 64) u88 88),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z511,Z4951,Z511,Z511⟩,⟨(R u124 Z1455 124),(R (R Z5654 u27 27) u91 91),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2323 109),Z6696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3496⟩,⟨⟨(R Z720 u80 80),Z5106,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6064,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4204,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5313,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1966,(R (R Z6318 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u113 Z2934 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4512 u27 27) u91 91),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1223 u56 56),Z5493,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2199,Z6528,Z2199,Z2199⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7660 u88 88),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z562 u91 91),Z4980,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1487 93),Z5719,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3555⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5142,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6118,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R Z7107 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5164,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1730,Z6130,Z1730,Z1730⟩,⟨(R u113 Z2615 113),(R Z7151 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z146 8),Z4212,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u29 Z1044 29),Z5327,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1972,(R (R (R Z6326 u16 16) u80 80) u116 116),Z1972,Z1972⟩,⟨(R u62 Z2953 62),(R (R Z7442 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4530,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1299 93),Z5510,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2212 u47 47),Z6540,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7684 u64 64) u88 88),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z568,Z4990,Z568,Z568⟩,⟨(R u93 Z1493 93),Z5737,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R Z6787 u16 16) u80 80) u116 116),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z933,Z5209,Z933,Z933⟩,⟨(R Z1789 u36 36),Z6178,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2720 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4290,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1117,(R (R Z5362 u27 27) u91 91),Z1117,Z1117⟩,⟨(R u39 Z2032 39),Z6366,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z3026 124),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z472,Z4906,Z472,Z472⟩,⟨Z1342,Z5541,Z1342,Z1342⟩,⟨(R (R Z2266 u36 36) u60 60),Z6588,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3359⟩,⟨⟨Z606,Z5037,Z606,Z606⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5946,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2496 49),(R Z6838 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R (R Z5235 u27 27) u91 91),Z989,Z989⟩,⟨(R u100 Z1866 100),Z6238,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2785 u126 126),(R (R Z7398 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z292,(R (R Z4374 u27 27) u91 91),Z292,Z292⟩,⟨Z1152,Z5420,Z1152,Z1152⟩,⟨(R u109 Z2128 109),Z6444,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3094 124),Z7497,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z500,Z4930,Z500,Z500⟩,⟨Z1424,Z5602,Z1424,Z1424⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R Z6652 u64 64),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,Z3456⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5088,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z6016,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4142 u27 27) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,Z5263,Z1005,Z1005⟩,⟨Z1936,(R (R Z6300 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u120 Z2874 120),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4452,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1199 u88 88),(R (R Z5448 u27 27) u91 91),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2182,(R Z6484 u88 88),Z2182,Z2182⟩,⟨Z3211,(R Z7617 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z536 u27 27),Z4959,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1468 29),(R (R Z5673 u27 27) u91 91),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),Z6735,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3512⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5115 u27 27) u91 91),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6080 u116 116),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3845,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z5178,Z907,Z907⟩,⟨(R Z1736 u36 36),Z6138,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z7176 u88 88),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z175,Z4254,Z175,Z175⟩,⟨(R u93 Z1077 93),Z5334,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1976,(R (R Z6334 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u124 Z2975 124),(R (R Z7450 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4552,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,Z5516,Z1311,Z1311⟩,⟨Z2235,Z6552,Z2235,Z2235⟩,⟨Z3323,Z7734,Z3323,Z3323⟩⟩,⟨⟨Z575,(R (R Z4996 u27 27) u91 91),Z575,Z575⟩,⟨(R u93 Z1498 93),Z5797,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2467,Z6793,Z2467,Z2467⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z958 u27 27),Z5215,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R Z1817 u103 103),Z6192,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 Z2743 62),(R Z7291 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u8 Z249 8),Z4310,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1127,Z5368,Z1127,Z1127⟩,⟨(R u100 Z2067 100),Z6408,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u124 Z3033 124),(R (R Z7472 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z481,Z4912,Z481,Z481⟩,⟨Z1348,Z5558,Z1348,Z1348⟩,⟨Z2272,(R Z6606 u116 116),Z2272,Z2272⟩,Z3397⟩,⟨⟨(R Z613 u80 80),Z5058,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),Z5968,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R (R Z6873 u64 64) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4078,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,Z5241,Z993,Z993⟩,⟨(R (R u100 Z1870 100) u116 116),Z6256,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u39 Z2804 39),(R (R Z7403 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z296 u72 72),Z4386,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1167,Z5426,Z1167,Z1167⟩,⟨Z2144,(R Z6456 u88 88),Z2144,Z2144⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7511 u64 64) u88 88),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z504,Z4938,Z504,Z504⟩,⟨(R (R Z1436 u27 27) u60 60),Z5620,(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨(R u109 Z2316 109),(R Z6664 u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3463⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5095,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1595 93),Z6032,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z6952,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1009,Z5284,Z1009,Z1009⟩,⟨(R Z1945 u46 46),(R (R Z6309 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4472 u27 27) u91 91),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1206,Z5457,Z1206,Z1206⟩,⟨Z2186,Z6500,Z2186,Z2186⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7634 u88 88),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4967 u27 27) u91 91),Z545,Z545⟩,⟨(R u29 Z1475 29),(R (R Z5687 u27 27) u91 91),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2362 109),(R Z6747 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3531⟩,⟨⟨(R Z771 u80 80),(R (R Z5129 u27 27) u91 91),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6100 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3852,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,Z5194,Z923,Z923⟩,⟨(R u100 Z1752 100),(R Z6146 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R Z7191 u16 16) u80 80),(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z4266 u27 27) u91 91),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1095,Z5343,Z1095,Z1095⟩,⟨(R u39 Z1987 39),(R (R Z6342 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2988 124),(R (R Z7454 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4620,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1323,(R (R Z5525 u27 27) u91 91),Z1323,Z1323⟩,⟨Z2239,(R Z6568 u64 64),Z2239,Z2239⟩,⟨Z3328,(R Z7753 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z585,Z5005,Z585,Z585⟩,⟨(R u29 Z1502 29),Z5874,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2475,Z6811,Z2475,Z2475⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z5222,Z969,Z969⟩,⟨(R u100 Z1849 100),Z6208,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2757 u56 56),(R (R Z7298 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4324 u27 27) u91 91),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1142 u88 88),Z5389,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨(R u124 Z3079 124),(R (R Z7481 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z489,Z4920,Z489,Z489⟩,⟨Z1353,Z5576,Z1353,Z1353⟩,⟨(R u124 Z2278 124),Z6620,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3427⟩,⟨⟨(R Z617 u80 80),Z5062,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1553,(R Z5984 u88 88),Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,(R (R Z5249 u27 27) u91 91),Z997,Z997⟩,⟨(R u109 Z1905 109),(R Z6269 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2818 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z300,(R (R Z4422 u27 27) u91 91),Z300,Z300⟩,⟨Z1186,Z5434,Z1186,Z1186⟩,⟨Z2151,(R Z6464 u88 88),Z2151,Z2151⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7556 u64 64) u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z508,Z4945,Z508,Z508⟩,⟨(R u124 Z1452 124),Z5638,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2320 109),Z6680,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3488⟩,⟨⟨Z715,Z5102,Z715,Z715⟩,⟨(R Z1627 u16 16),Z6052,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2529 49),Z7009,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4172,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1023,Z5298,Z1023,Z1023⟩,⟨Z1961,(R (R Z6314 u16 16) u80 80),Z1961,Z1961⟩,⟨(R u113 Z2921 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4495 u27 27) u91 91),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1213 8),Z5476,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2191,Z6516,Z2191,Z2191⟩,⟨Z3260,(R Z7639 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R Z559 u91 91),Z4973,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1484 93),(R (R Z5697 u27 27) u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),(R Z6767 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3540⟩,⟨⟨Z776,(R (R Z5137 u27 27) u91 91),Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6108,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),(R Z7095 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3857,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,Z5202,Z927,Z927⟩,⟨Z1763,Z6156,Z1763,Z1763⟩,⟨(R u49 Z2688 49),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4280,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,(R (R Z5352 u27 27) u91 91),Z1108,Z1108⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z3011,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3011,Z3011⟩⟩,⟨⟨Z459,Z4706,Z459,Z459⟩,⟨Z1330,Z5533,Z1330,Z1330⟩,⟨Z2243,(R Z6578 u116 116),Z2243,Z2243⟩,Z3337⟩,⟨⟨Z594,Z5022,Z594,Z594⟩,⟨(R u29 Z1506 29),Z5902,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2486 u80 80),(R Z6822 u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z984 u91 91),Z5228,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u100 Z1857 100),Z6224,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u120 Z2772 120),(R (R Z7304 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z282,Z4352,Z282,Z282⟩,⟨Z1146,Z5403,Z1146,Z1146⟩,⟨(R u109 Z2115 109),(R Z6428 u116 116),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3085 124),(R Z7489 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z496,Z4924,Z496,Z496⟩,⟨Z1357,(R (R Z5592 u27 27) u91 91),Z1357,Z1357⟩,⟨(R u124 Z2284 124),Z6636,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3451⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5072,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1567 29),Z6000,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4126,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1001,(R (R Z5257 u27 27) u91 91),Z1001,Z1001⟩,⟨Z1924,Z6284,Z1924,Z1924⟩,⟨Z2831,(R (R (R Z7417 u16 16) u80 80) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u39 Z320 39),Z4433,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1195 u88 88),Z5442,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2158 u46 46),(R (R Z6472 u88 88) u116 116),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7582 u116 116),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z512,Z4953,Z512,Z512⟩,⟨(R u124 Z1457 124),(R (R Z5656 u27 27) u91 91),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2324 109),(R Z6700 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3498⟩,⟨⟨(R Z721 u80 80),Z5108,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6068,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7067 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4205 u27 27) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1039 u116 116),Z5314,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1968,(R (R Z6320 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u113 Z2939 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4518,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1254,Z5494,Z1254,Z1254⟩,⟨Z2203,(R Z6532 u64 64),Z2203,Z2203⟩,⟨(R u124 Z3296 124),(R (R Z7661 u88 88) u116 116),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z563 u91 91),Z4982,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1488 93),Z5720,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5143,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6120,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R Z7111 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,Z5172,Z883,Z883⟩,⟨(R Z1733 u36 36),Z6132,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2616 113),(R Z7157 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z147 8),Z4220,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1065,(R (R Z5328 u27 27) u91 91),Z1065,Z1065⟩,⟨Z1973,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1973,Z1973⟩,⟨(R u62 Z2963 62),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4532,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1304 u91 91),Z5512,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2224,Z6542,Z2224,Z2224⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7686 u64 64) u88 88),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z569,(R (R Z4991 u27 27) u91 91),Z569,Z569⟩,⟨(R u93 Z1495 93),Z5738,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z6790 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R (R Z5210 u27 27) u91 91),Z934,Z934⟩,⟨(R u100 Z1799 100),Z6184,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2731,(R Z7227 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z4293,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1118,Z5364,Z1118,Z1118⟩,⟨(R u39 (R u8 Z2034 8) 39),(R Z6378 u116 116),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u124 Z3028 124),(R (R Z7469 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z475,Z4907,Z475,Z475⟩,⟨Z1344,Z5552,Z1344,Z1344⟩,⟨(R (R Z2268 u36 36) u60 60),Z6592,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3392⟩,⟨⟨Z607,Z5041,Z607,Z607⟩,⟨(R u93 Z1527 93),Z5956,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z6856,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4065,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,Z5236,Z990,Z990⟩,⟨(R (R u100 Z1867 100) u116 116),Z6244,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2787,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z293,(R (R Z4376 u27 27) u91 91),Z293,Z293⟩,⟨Z1154,Z5422,Z1154,Z1154⟩,⟨Z2133,(R Z6448 u64 64),Z2133,Z2133⟩,⟨(R u124 Z3097 124),(R Z7500 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z501,Z4931,Z501,Z501⟩,⟨Z1425,Z5603,Z1425,Z1425⟩,⟨(R u109 Z2313 109),(R Z6656 u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3458⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5090 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),Z6020,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,(R (R Z6944 u16 16) u80 80),Z2522,Z2522⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4144 u27 27) u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1006,Z5267,Z1006,Z1006⟩,⟨Z1937,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1937,Z1937⟩,⟨(R u120 Z2880 120),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4468,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1202,(R (R Z5449 u27 27) u91 91),Z1202,Z1202⟩,⟨Z2183,(R Z6488 u88 88),Z2183,Z2183⟩,⟨Z3229,(R (R Z7622 u64 64) u116 116),Z3229,Z3229⟩⟩,⟨⟨Z539,Z4960,Z539,Z539⟩,⟨(R u29 Z1470 29),(R (R Z5674 u27 27) u91 91),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),(R Z6736 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3525⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5116,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1654 u88 88),Z6084,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,Z5182,Z920,Z920⟩,⟨(R u100 Z1749 100),Z6140,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7182 u116 116),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u100 Z176 100),Z4258,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u93 Z1082 93),Z5335,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1978 39),(R (R Z6336 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u124 Z2976 124),(R (R Z7451 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4596,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1317,Z5520,Z1317,Z1317⟩,⟨Z2236,Z6556,Z2236,Z2236⟩,⟨Z3324,(R Z7747 u64 64),Z3324,Z3324⟩⟩,⟨⟨Z579,(R (R Z4997 u27 27) u91 91),Z579,Z579⟩,⟨(R u93 Z1499 93),Z5801,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2469,Z6799,Z2469,Z2469⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨Z959,Z5216,Z959,Z959⟩,⟨(R u100 Z1845 100),Z6194,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u62 Z2751 62),(R (R Z7293 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z256,Z4318,Z256,Z256⟩,⟨Z1128,Z5372,Z1128,Z1128⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6412,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨Z3037,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z483,Z4914,Z483,Z483⟩,⟨Z1349,Z5566,Z1349,Z1349⟩,⟨(R u124 Z2274 124),(R Z6608 u116 116),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3399⟩,⟨⟨(R Z614 u80 80),Z5059,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z994,Z5242,Z994,Z994⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,⟨(R u39 Z2807 39),(R (R Z7404 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z297 u72 72),Z4404,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1169,Z5430,Z1169,Z1169⟩,⟨Z2145,(R Z6458 u88 88),Z2145,Z2145⟩,⟨(R u124 (R Z3103 u116 116) 124),(R Z7516 u116 116),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z505,(R (R Z4940 u27 27) u91 91),Z505,Z505⟩,⟨(R (R Z1437 u27 27) u60 60),Z5624,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2317 109),(R Z6668 u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3464⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5096,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1604 u91 91),Z6036,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u49 Z2526 49),(R Z6975 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4164,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1010,Z5292,Z1010,Z1010⟩,⟨(R Z1946 u46 46),(R (R Z6310 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4488 u27 27) u91 91),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u8 Z1207 8),Z5458,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2187,Z6504,Z2187,Z2187⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7635 u88 88),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z547,Z4968,Z547,Z547⟩,⟨(R u29 Z1477 29),(R (R Z5688 u27 27) u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2364 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3533⟩,⟨⟨(R Z772 u80 80),(R (R Z5131 u27 27) u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6102,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,(R (R Z5196 u27 27) u91 91),Z924,Z924⟩,⟨(R u100 Z1753 100),(R Z6148 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R Z7192 u16 16) u80 80),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4268 u27 27) u91 91),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1099,Z5345,Z1099,Z1099⟩,⟨(R u39 Z1989 39),(R (R Z6344 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2992,(R (R Z7459 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z4656,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R (R Z5526 u27 27) u91 91),Z1327,Z1327⟩,⟨Z2240,Z6570,Z2240,Z2240⟩,⟨Z3331,(R Z7775 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z588 u16 16),Z5006,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1503 29),Z5886,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2478,(R Z6812 u116 116),Z2478,Z2478⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z972,(R (R Z5223 u27 27) u91 91),Z972,Z972⟩,⟨(R u100 Z1851 100),(R Z6212 u116 116),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u120 Z2763 120),(R (R Z7299 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u8 Z263 8),Z4325,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1143 u88 88),Z5397,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),Z6420,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3081 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z491,Z4921,Z491,Z491⟩,⟨Z1354,Z5580,Z1354,Z1354⟩,⟨(R u100 Z2279 100),Z6624,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3430⟩,⟨⟨Z618,Z5064,Z618,Z618⟩,⟨(R u29 Z1555 29),Z5988,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,(R (R Z5251 u27 27) u91 91),Z998,Z998⟩,⟨(R u109 Z1906 109),(R Z6272 u116 116),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2820 120),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4424 u27 27) u91 91),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1190,Z5436,Z1190,Z1190⟩,⟨Z2152,(R Z6466 u88 88),Z2152,Z2152⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7567 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z509,Z4946,Z509,Z509⟩,⟨Z1453,Z5642,Z1453,Z1453⟩,⟨(R u109 Z2321 109),(R Z6688 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3489⟩,⟨⟨(R Z718 u80 80),(R (R Z5103 u27 27) u91 91),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1628 u64 64),(R Z6056 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2530 49),(R Z7021 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4188,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,Z5302,Z1029,Z1029⟩,⟨Z1962,(R (R Z6316 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u113 Z2928 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4496 u27 27) u91 91),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u8 Z1215 8),Z5480,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2197,Z6520,Z2197,Z2197⟩,⟨Z3261,(R (R Z7642 u64 64) u88 88),Z3261,Z3261⟩⟩,⟨⟨Z560,Z4978,Z560,Z560⟩,⟨(R u93 Z1485 93),(R (R Z5701 u27 27) u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3543⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5139,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6110 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7101 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,Z5203,Z930,Z930⟩,⟨Z1765,Z6164,Z1765,Z1765⟩,⟨(R u113 Z2708 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4285,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,(R (R Z5354 u27 27) u91 91),Z1111,Z1111⟩,⟨(R (R u39 Z2001 39) u47 47),Z6350,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z3016,(R (R Z7463 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z465,Z4708,Z465,Z465⟩,⟨Z1335,Z5535,Z1335,Z1335⟩,⟨Z2246,(R Z6580 u116 116),Z2246,Z2246⟩,Z3339⟩,⟨⟨Z595,Z5023,Z595,Z595⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5910,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2487 u80 80),(R (R Z6823 u88 88) u116 116),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3930,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,Z5229,Z985,Z985⟩,⟨(R u100 Z1859 100),(R Z6232 u64 64),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u120 Z2773 120),(R (R Z7305 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z283,Z4369,Z283,Z283⟩,⟨(R Z1147 u88 88),Z5407,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2116 109),Z6432,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3088 124),Z7490,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z497,(R (R Z4925 u27 27) u91 91),Z497,Z497⟩,⟨Z1358,(R (R Z5593 u27 27) u91 91),Z1358,Z1358⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6640,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3452⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5076 u27 27) u91 91),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1568 29),Z6004,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4130,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1002,Z5259,Z1002,Z1002⟩,⟨Z1930,Z6288,Z1930,Z1930⟩,⟨(R Z2839 u103 103),(R (R Z7419 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z340,Z4441,Z340,Z340⟩,⟨(R Z1196 u88 88),(R (R Z5443 u27 27) u91 91),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2159 u46 46),(R Z6476 u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7587 u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z513,(R (R Z4954 u27 27) u91 91),Z513,Z513⟩,⟨(R u124 Z1458 124),(R (R Z5657 u27 27) u91 91),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2325 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3500⟩,⟨⟨Z722,Z5109,Z722,Z722⟩,⟨(R (R Z1632 u16 16) u64 64),Z6072,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4206 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z5315 u27 27) u91 91),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1969,(R (R Z6321 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2942,(R (R Z7436 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z369 8),Z4520,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1278 u27 27),Z5498,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2204,Z6534,Z2204,Z2204⟩,⟨(R u124 Z3297 124),(R (R Z7666 u64 64) u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z564 u91 91),Z4984,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1489 93),Z5724,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R (R Z6783 u16 16) u80 80),Z2435,Z2435⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5147,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6122 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7112 u88 88) u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z894,Z5173,Z894,Z894⟩,⟨(R Z1734 u36 36),Z6134,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2617 113),(R Z7169 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z158 8),Z4228,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 Z1070 93),Z5329,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1974,(R (R Z6330 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u62 Z2965 62),(R (R Z7445 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4534,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1307,Z5514,Z1307,Z1307⟩,⟨Z2225,Z6544,Z2225,Z2225⟩,⟨Z3317,(R Z7706 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z573,(R (R Z4993 u27 27) u91 91),Z573,Z573⟩,⟨(R u93 Z1496 93),Z5742,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6791 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z5211,Z936,Z936⟩,⟨(R u100 Z1800 100),(R Z6186 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2734,(R Z7231 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z244,Z4294,Z244,Z244⟩,⟨Z1119,Z5366,Z1119,Z1119⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z6402 u88 88),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u124 Z3030 124),(R (R Z7470 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z476,(R (R Z4909 u27 27) u91 91),Z476,Z476⟩,⟨Z1345,Z5553,Z1345,Z1345⟩,⟨(R u100 Z2270 100),(R Z6600 u64 64),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3393⟩,⟨⟨Z611,Z5046,Z611,Z611⟩,⟨(R u93 Z1528 93),Z5960,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R Z6862 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4069,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z991,Z5238,Z991,Z991⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z6248 u88 88),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u39 Z2801 39),(R (R Z7400 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z294 u72 72),Z4380,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1155,Z5424,Z1155,Z1155⟩,⟨Z2136,(R Z6452 u88 88),Z2136,Z2136⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7501 u88 88),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z502,Z4936,Z502,Z502⟩,⟨Z1427,Z5607,Z1427,Z1427⟩,⟨(R u109 Z2314 109),(R Z6658 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3460⟩,⟨⟨Z671,Z5091,Z671,Z671⟩,⟨(R u93 Z1593 93),Z6024,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1007,Z5279,Z1007,Z1007⟩,⟨Z1940,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1940,Z1940⟩,⟨(R u120 (R Z2887 u116 116) 120),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4469 u27 27) u91 91),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1203,(R (R Z5453 u27 27) u91 91),Z1203,Z1203⟩,⟨Z2184,(R (R Z6492 u64 64) u88 88),Z2184,Z2184⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7629 u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z542,Z4965,Z542,Z542⟩,⟨(R u29 Z1473 29),(R (R Z5675 u27 27) u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),Z6741,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3528⟩,⟨⟨(R Z750 u47 47),Z5122,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1655 u80 80),Z6088,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2574 u116 116),(R (R Z7075 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,Z5186,Z921,Z921⟩,⟨(R u100 Z1750 100),Z6142,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2651 u36 36) u56 56),(R (R Z7188 u16 16) u80 80),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨(R u100 Z177 100),Z4262,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u93 Z1083 93),Z5339,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1983 39),(R (R Z6340 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z2986 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4602,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,(R (R Z5521 u27 27) u91 91),Z1321,Z1321⟩,⟨Z2237,Z6560,Z2237,Z2237⟩,⟨Z3325,(R Z7748 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z580,(R (R Z5001 u27 27) u91 91),Z580,Z580⟩,⟨Z1500,Z5810,Z1500,Z1500⟩,⟨Z2472,(R Z6800 u116 116),Z2472,Z2472⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z960 u27 27),Z5217,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u100 Z1846 100),Z6196,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u62 Z2752 62),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u8 Z258 8),(R (R Z4321 u27 27) u91 91),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1138,Z5383,Z1138,Z1138⟩,⟨(R u120 Z2070 120),Z6414,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3042,(R (R (R Z7477 u16 16) u80 80) u116 116),Z3042,Z3042⟩⟩,⟨⟨Z486,Z4915,Z486,Z486⟩,⟨Z1350,Z5571,Z1350,Z1350⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6614,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3413⟩,⟨⟨Z615,Z5060,Z615,Z615⟩,⟨(R u93 Z1534 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z6894,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4086,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z995,Z5246,Z995,Z995⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6264,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2815 120),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z298,Z4418,Z298,Z298⟩,⟨Z1172,(R (R Z5431 u27 27) u91 91),Z1172,Z1172⟩,⟨Z2146,(R Z6460 u88 88),Z2146,Z2146⟩,⟨(R u124 (R Z3104 u116 116) 124),(R Z7521 u64 64),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z506,Z4941,Z506,Z506⟩,⟨Z1450,Z5633,Z1450,Z1450⟩,⟨(R u109 Z2318 109),(R (R Z6672 u64 64) u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3465⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5097,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1606,(R (R Z6041 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z6994,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4168,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,Z5293,Z1017,Z1017⟩,⟨(R Z1948 u46 46),(R (R Z6312 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4492 u27 27) u91 91),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u8 Z1209 8),Z5459,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2188,Z6508,Z2188,Z2188⟩,⟨Z3258,(R Z7636 u88 88),Z3258,Z3258⟩⟩,⟨⟨Z551,Z4970,Z551,Z551⟩,⟨(R u29 Z1480 29),(R (R Z5692 u27 27) u91 91),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R Z2381 u126 126),(R Z6752 u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3534⟩,⟨⟨(R Z773 u80 80),(R (R Z5132 u27 27) u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1659,Z6104,Z1659,Z1659⟩,⟨(R u49 Z2578 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3855,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z5197,Z925,Z925⟩,⟨Z1755,Z6152,Z1755,Z1755⟩,⟨(R u49 Z2682 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u100 Z187 100),Z4269,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1105,Z5347,Z1105,Z1105⟩,⟨(R u39 Z1993 39),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2997 u126 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4672,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1328,(R (R Z5527 u27 27) u91 91),Z1328,Z1328⟩,⟨Z2241,Z6572,Z2241,Z2241⟩,⟨Z3333,(R (R Z7807 u64 64) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z590 u16 16),Z5007,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5890,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2483 u80 80),(R Z6817 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z981,Z5224,Z981,Z981⟩,⟨(R u100 Z1853 100),Z6216,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u120 Z2764 120),(R (R Z7300 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z267,Z4345,Z267,Z267⟩,⟨(R Z1144 u88 88),Z5398,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2089 45),Z6424,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z3082 124),(R (R Z7486 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z492,Z4922,Z492,Z492⟩,⟨Z1355,(R (R Z5587 u27 27) u91 91),Z1355,Z1355⟩,⟨(R u124 (R u100 Z2282 100) 124),(R Z6628 u64 64),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,Z3432⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5066,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),Z5992,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3679⟩⟩,⟨⟨⟨Z88,Z4117,Z88,Z88⟩,⟨Z999,(R (R Z5252 u27 27) u91 91),Z999,Z999⟩,⟨(R u109 Z1917 109),Z6276,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2822 120),(R (R Z7415 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4426,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1191,Z5437,Z1191,Z1191⟩,⟨Z2156,(R Z6468 u88 88),Z2156,Z2156⟩,⟨(R u62 Z3176 62),(R (R Z7572 u88 88) u116 116),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z510,Z4947,Z510,Z510⟩,⟨(R u124 Z1454 124),Z5646,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3495⟩,⟨⟨(R Z719 u80 80),Z5104,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6060,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R Z7052 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4190,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5306,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1963,(R (R Z6317 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u113 Z2933 113),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4510 u27 27) u91 91),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1218 8),Z5489,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,⟨Z3263,(R (R Z7659 u64 64) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4979 u27 27) u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1486 93),Z5718,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5141,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6114,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7106 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z5207,Z931,Z931⟩,⟨(R u39 Z1783 39),(R Z6168 u64 64),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2714 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4286,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,(R (R Z5357 u27 27) u91 91),Z1114,Z1114⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6354 u88 88),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R Z3020 u60 60),(R (R Z7466 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z466,Z4904,Z466,Z466⟩,⟨Z1336,Z5536,Z1336,Z1336⟩,⟨Z2249,Z6584,Z2249,Z2249⟩,Z3352⟩,⟨⟨Z599,Z5028,Z599,Z599⟩,⟨(R u29 Z1508 29),Z5914,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),(R Z6827 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4053,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z986 u91 91),Z5230,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u100 Z1862 100),(R (R Z6234 u16 16) u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u120 Z2776 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z290,Z4372,Z290,Z290⟩,⟨Z1148,Z5411,Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z6436,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3090 124),Z7494,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z498,Z4926,Z498,Z498⟩,⟨Z1359,(R (R Z5597 u27 27) u91 91),Z1359,Z1359⟩,⟨(R u124 Z2287 124),Z6644,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3454⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5081,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),(R Z6008 u116 116),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4134,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1003,Z5261,Z1003,Z1003⟩,⟨Z1931,(R (R Z6294 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u120 Z2868 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z343,Z4449,Z343,Z343⟩,⟨(R Z1197 u88 88),(R (R Z5445 u27 27) u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2177,(R Z6478 u88 88),Z2177,Z2177⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7611 u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z519,Z4955,Z519,Z519⟩,⟨(R u124 Z1459 124),(R (R Z5658 u27 27) u91 91),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2326 109),Z6724,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3505⟩,⟨⟨Z724,Z5110,Z724,Z724⟩,⟨Z1639,Z6074,Z1639,Z1639⟩,⟨(R u113 Z2555 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3762⟩⟩,⟨⟨⟨Z139,(R (R Z4208 u27 27) u91 91),Z139,Z139⟩,⟨(R (R Z1041 u88 88) u116 116),Z5316,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1970,(R (R Z6322 u16 16) u80 80),Z1970,Z1970⟩,⟨Z2946,(R (R Z7437 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z372 8),Z4526,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1286 93),Z5502,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2205,Z6536,Z2205,Z2205⟩,⟨(R u120 Z3298 120),(R (R Z7672 u64 64) u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z565,Z4985,Z565,Z565⟩,⟨(R u93 Z1490 93),Z5732,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z6785 u16 16) u80 80),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5159,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6124 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29856 ok29856)
