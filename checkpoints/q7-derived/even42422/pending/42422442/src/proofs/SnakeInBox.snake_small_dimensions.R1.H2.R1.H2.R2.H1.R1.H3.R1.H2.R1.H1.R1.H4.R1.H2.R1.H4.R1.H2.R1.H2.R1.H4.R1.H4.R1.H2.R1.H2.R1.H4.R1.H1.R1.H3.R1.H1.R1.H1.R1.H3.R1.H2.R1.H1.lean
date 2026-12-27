import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 7231754255613330292744) (lf 57349)) (node (lf 10920940896786378424328) (lf 864785690951942188) (lf 118757322850326) (lf 10920940896786378424328)) (node (lf 46734412161093) (lf 6420241642551826022428) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 7896071254737473241142) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140924421) (lf 3350935) (lf 891787498379329544) (lf 1140924421)) (node (lf 8781442908838841073806) (lf 963875879145439267) (lf 127554489745446) (lf 8781442908838841073806)) (node (lf 119310502109321) (lf 1080958476085461032) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722466349) (lf 9298122893429356281928) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1543675923) (lf 3309929) (lf 1062926485121794060) (lf 1543675923)) (node (lf 135802102669491) (lf 1144031961552699459) (lf 134153572876356) (lf 135802102669491)) (node (lf 5839167571) (lf 9371729710346070769708) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 1130534357481406472) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478164998020038557708) (lf 117653515821072) (lf 96766956011540) (lf 10478164998020038557708)) (node (lf 2056363) (lf 864790088797028368) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 900815591039369262) (lf 1810643) (lf 1810643)) (node (lf 66528440393833) (lf 11141341222) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1335443) (lf 3391773) (lf 666607517010395144) (lf 1335443)) (node (lf 11068532865973856059428) (lf 864786796906020910) (lf 972874287541846052) (lf 11068532865973856059428)) (node (lf 1026932878448541828) (lf 783712105122873372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 100063611879478) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3293511) (lf 5534662810227242549260) (lf 11476787339)) (node (lf 7717969971) (lf 963880277192015939) (lf 127555160834128) (lf 7717969971)) (node (lf 1679437) (lf 98964099989544) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 9371909871923351961676) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 29139004465157) (lf 3195253) (lf 8559964868217642598414) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 85764591550480) (lf 15838576720) (lf 9076653868811560468630)) (node (lf 102762974708232082422267924) (lf 7527172396562072010796) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16309182643) (lf 85221547048972) (lf 16309182643) (lf 16309182643))) (node (node (lf 352291) (lf 89620666974236) (lf 9002983966861419020308) (lf 352291)) (node (lf 12953559197) (lf 1135007169977434128) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 9298122879135705120814) (lf 8389369885) (lf 8389369885)) (node (lf 1040507) (lf 1130537659237564472) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 6789140484234552836104) (lf 11074084997)) (node (lf 130303739076749) (lf 864790095440904244) (lf 8707745998485074772004) (lf 130303739076749)) (node (lf 48933166964805) (lf 7896107269240841109532) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129453998121) (lf 9371846814931498893376) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95118293049483) (lf 3244369) (lf 6051207673089068548108) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 1080976071694614604) (lf 107764488110136) (lf 93091568025198314593337364)) (node (lf 100344827939109294114897932) (lf 918844280247222312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856897071) (lf 1080981566367072342) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5838921751) (lf 3473789) (lf 96766553358350) (lf 5838921751)) (node (lf 4362543145) (lf 98959536488464) (lf 4362543145) (lf 4362543145)) (node (lf 135804250415303) (lf 8855401020266358947884) (lf 135804250415303) (lf 135804250415303)) (node (lf 138554908754148) (lf 828747553519894548) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 125906229502117) (lf 963856087935901724) (lf 90170020102166) (lf 125906229502117)) (node (lf 516143) (lf 112155823800336) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 8855301945472603127860) (lf 1892581) (lf 1892581)) (node (lf 1139548160517701820) (lf 138005084799056) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 1107982274484158472) (lf 4764852231)) (node (lf 97318524510375) (lf 918834390481076278) (lf 8707908128071660404772) (lf 97318524510375)) (node (lf 48933703852041) (lf 8855401011470265925660) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960491) (lf 9298239982621621616704) (lf 7449960491) (lf 7449960491))) (node (node (lf 3154255887) (lf 3391835) (lf 90169349013516) (lf 3154255887)) (node (lf 9002857885867424645268) (lf 138549404860500) (lf 129754720993336) (lf 9002857885867424645268)) (node (lf 16040648847) (lf 1080981565829988392) (lf 16040648847) (lf 16040648847)) (node (lf 16040943791) (lf 738675560167014408) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825377289) (lf 94562496643088) (lf 675621313334919188) (lf 3825377289)) (node (lf 1007679) (lf 918828887084204048) (lf 1007679) (lf 1007679)) (node (lf 5973401673) (lf 7379517380278345973806) (lf 5973401673) (lf 5973401673)) (node (lf 69826975031351) (lf 16845553686) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1035927981531652258) (lf 109964249595944) (lf 8781478923887937257494) (lf 1035927981531652258)) (node (lf 175926223011896) (lf 1135039055815114768) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 1080962874132299828) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 1130537662727225452) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3440913) (lf 76974940848136) (lf 1106053)) (node (lf 7181033515) (lf 918828887084392492) (lf 130851950936086) (lf 7181033515)) (node (lf 97926681115943860034904130) (lf 7379472334386467536924) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 7527172402059630149686) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605864921497911300) (lf 3473729) (lf 972852292208951304) (lf 79791760605864921497911300)) (node (lf 106114751783085) (lf 1080969474624847936) (lf 1044936280431722552) (lf 106114751783085)) (node (lf 972888033719779464) (lf 864786790262095912) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016824881924623630630988) (lf 9372026963314640552008) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12013707411) (lf 3244397) (lf 129751768203276) (lf 12013707411)) (node (lf 101717107859607) (lf 1135039058432458864) (lf 13288210502) (lf 101717107859607)) (node (lf 14430134419) (lf 8855247897879028072492) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 16845438984) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832345229) (lf 131952334995472) (lf 7969822183543728963604) (lf 14832345229)) (node (lf 4362575925) (lf 963869282075574288) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 7896125293534955274286) (lf 1728715) (lf 1728715)) (node (lf 66528440295481) (lf 16845766736) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 872488965) (lf 3522845) (lf 81372987424776) (lf 872488965)) (node (lf 97318390292645) (lf 95668451049518) (lf 7231952429390097743908) (lf 97318390292645)) (node (lf 12027736542807803314182) (lf 810733700471226396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911047) (lf 9371909859828724056118) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3424585) (lf 6789041407241773760524) (lf 1155085)) (node (lf 16308936883) (lf 109959216431171) (lf 1044953872617767000) (lf 16308936883)) (node (lf 42336231399437) (lf 918834384642424872) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 1135019264605880396) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626117) (lf 3277175) (lf 6789140487533087719438) (lf 99516339626117)) (node (lf 66524279136309) (lf 819740897712504848) (lf 127557845188696) (lf 66524279136309)) (node (lf 48934106488855) (lf 900814491527741484) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329415253) (lf 1130537656284774412) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1400995) (lf 783715955829489692) (lf 127553281785876) (lf 1400995)) (node (lf 16980091061) (lf 105558753935376) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1135002771931463726) (lf 16980353229) (lf 16980353229)) (node (lf 2056435) (lf 1130533261996294212) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221601413) (lf 3375401) (lf 7305658325498614562824) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 98961684193332) (lf 107763145932836) (lf 8707709976289488486540)) (node (lf 57729796874311) (lf 9371846795140289593372) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751456828358694338600) (lf 918839885153534016) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112710479093893) (lf 3391829) (lf 9076473701182937939980) (lf 112710479093893)) (node (lf 134702591025331) (lf 112158239719491) (lf 108863999754296) (lf 134702591025331)) (node (lf 130306960629957) (lf 109959216431144) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503521126143666995246) (lf 1144031961552978006) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145159) (lf 3383707) (lf 8560117990604973473806) (lf 118209782145159)) (node (lf 106115288719541) (lf 112155286634512) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 1080958476622889004) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980596) (lf 1071941933398343700) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1026919682161262724) (lf 1134992876326379548) (lf 828759098526203926) (lf 1026919682161262724)) (node (lf 12953575599) (lf 1135019264605519888) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 7527172400960118521908) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529086) (lf 1044953871208480856) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 828737103596027912) (lf 9597689991)) (node (lf 131403519221927) (lf 1080963977066709046) (lf 129753378816036) (lf 131403519221927)) (node (lf 99135164195684672269221896) (lf 1080949680529866780) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 918844280784126024) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222795) (lf 3539291) (lf 96766419140620) (lf 11745222795)) (node (lf 65424767508519) (lf 139646433132611) (lf 7969885260326791331908) (lf 65424767508519)) (node (lf 15973531790) (lf 131949449314344) (lf 15973531790) (lf 15973531790)) (node (lf 9372026984762366017710) (lf 828747552714588168) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1261056275651919880) (lf 100066497314832) (lf 6125057704176870785044) (lf 1261056275651919880)) (node (lf 1548467) (lf 94566053412880) (lf 1548467) (lf 1548467)) (node (lf 8120901717) (lf 9371765740242601426990) (lf 8120901717) (lf 8120901717)) (node (lf 140204310421687) (lf 1130504672546062372) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31338833174565) (lf 10939433000) (lf 7305793441184017317910) (lf 31338833174565)) (node (lf 12953559217) (lf 1144052852273938448) (lf 12953559217) (lf 12953559217)) (node (lf 7852630117) (lf 8855401024664405458996) (lf 7852630117) (lf 7852630117)) (node (lf 3449251) (lf 1130538762373087342) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 792711608869699592) (lf 1597573)) (node (lf 15772000427) (lf 963864884029186092) (lf 6789149506826970382372) (lf 15772000427)) (node (lf 125907840344261) (lf 8855211860285916020764) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 900819989085880374) (lf 7047274535) (lf 7047274535))) (node (node (lf 13422895238) (lf 3178821) (lf 8560262102494514708488) (lf 13422895238)) (node (lf 105564995961004) (lf 1135012670153392192) (lf 12349472824) (lf 105564995961004)) (node (lf 1044953874296242312) (lf 95665565057064) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057873069) (lf 963882476215369804) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161436819) (lf 3285391) (lf 792714907807285262) (lf 14161436819)) (node (lf 135801968418967) (lf 1144046259834699888) (lf 129755660517446) (lf 135801968418967)) (node (lf 64327135158341) (lf 7896026213243641315372) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 738675560435449868) (lf 7986913395) (lf 7986913395))) (node (node (lf 157236471185422) (lf 8053612560) (lf 7305793440084505690132) (lf 157236471185422)) (node (lf 4094074925) (lf 1144013269854748688) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 9371864819434403758126) (lf 1663131) (lf 1663131)) (node (lf 66527500640313) (lf 138004682637422) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 7305586267904576503816) (lf 1409392645)) (node (lf 130303739125925) (lf 1080959579020197934) (lf 8707691955289546227748) (lf 130303739125925)) (node (lf 15503794375) (lf 9297969746852769595420) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 1135007169977974838) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 3375437) (lf 5534689831825006821388) (lf 24740957921293)) (node (lf 8929043885775664726162) (lf 1135017070347386952) (lf 15839133804) (lf 8929043885775664726162)) (node (lf 59928820162573) (lf 1144014369366392872) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 117655797940308) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810733704834072708) (lf 3473785) (lf 8560027918612425900046) (lf 810733704834072708)) (node (lf 66524279136297) (lf 85767544340496) (lf 135255500439656) (lf 66524279136297)) (node (lf 103366625961301253300994070) (lf 7896125292435443646508) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867061) (lf 1130494775464869902) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 24741763391493) (lf 900805692213190684) (lf 6125057705276382412822) (lf 24741763391493)) (node (lf 1564735) (lf 1135012667535654928) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 7379517383576880857140) (lf 778327) (lf 778327)) (node (lf 14020088513050675347516) (lf 1130531063107223622) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 7231862348606289805445) (lf 3375405) (lf 828759097586679816) (lf 7231862348606289805445)) (node (lf 25841409253391) (lf 98966986227764) (lf 8781541981979301953572) (lf 25841409253391)) (node (lf 57729259986953) (lf 918820093944234012) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 105561170018368) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918820095354028164) (lf 3539285) (lf 6789140486433576091660) (lf 918820095354028164)) (node (lf 134702591025317) (lf 1144026466477916236) (lf 12348686392) (lf 134702591025317)) (node (lf 990904631520952460) (lf 963882476215304232) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192090799) (lf 9372081028500401651824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870385950048390) (lf 3506559) (lf 118756785979406) (lf 963870385950048390)) (node (lf 12886417590) (lf 8053391376) (lf 12886417590) (lf 12886417590)) (node (lf 972895731106496662) (lf 1144008871808794668) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66528440377431) (lf 138000521674774) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 88859811120685952419553314) (lf 1144021518205829148) (lf 1098975076168925206) (lf 88859811120685952419553314)) (node (lf 17114325167) (lf 8053751824) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 900818889574252596) (lf 1892515) (lf 1892515)) (node (lf 140204511772910) (lf 16846094424) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 10134610055) (lf 3522869) (lf 9002839845076273135624) (lf 10134610055)) (node (lf 96218744414351) (lf 1144014371850010678) (lf 1044931881714122790) (lf 96218744414351)) (node (lf 99135754527527676485861384) (lf 1144000075715772444) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 9371864833728054919240) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898509) (lf 3195235) (lf 7231952416195958210572) (lf 44531361898509)) (node (lf 65424633159703) (lf 1080981571400237142) (lf 1044942872669454404) (lf 65424633159703)) (node (lf 62127843418129) (lf 139646433427496) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 1130512367248523272) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1286299) (lf 109955995164688) (lf 7969732111551181389844) (lf 1286299)) (node (lf 1564851) (lf 900815587817930768) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 7896071250339426730030) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 11007123492) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57728185999399) (lf 10939727912) (lf 9076689879462610255894) (lf 57728185999399)) (node (lf 581699) (lf 819740897712603164) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1080962874669400116) (lf 7852564517) (lf 7852564517)) (node (lf 3383707) (lf 16846323828) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 3473689) (lf 78074452492296) (lf 1597575)) (node (lf 1417261) (lf 1135001675037114412) (lf 9002758795676143108132) (lf 1417261)) (node (lf 1026932878649893058) (lf 7379481341585722294300) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986798663) (lf 8855355989767643299894) (lf 7986798663) (lf 7986798663))) (node (node (lf 9814001136676590682123) (lf 3293509) (lf 129751499767816) (lf 9814001136676590682123)) (node (lf 131954281685164) (lf 1144019866924638272) (lf 13154779204) (lf 131954281685164)) (node (lf 15772262603) (lf 900818886352863272) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091621) (lf 1144026463994544204) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3557007381) (lf 3457393) (lf 6789077437138304417806) (lf 3557007381)) (node (lf 9076653869361651925158) (lf 139646433427523) (lf 14496235600) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 7527136367765052981292) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 828747552983023628) (lf 16443662547) (lf 16443662547))) (node (node (lf 1573020) (lf 138551552344080) (lf 972858889278717972) (lf 1573020)) (node (lf 8389107757) (lf 100061195714576) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 1135002771931168814) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543862660726840) (lf 2056368) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 9076473698983914684424) (lf 4630683653)) (node (lf 130304007577765) (lf 1135002771931029550) (lf 101166076067876) (lf 130304007577765)) (node (lf 14430036103) (lf 7379562406379015110684) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642341) (lf 7896107289032050409536) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217674757) (lf 3490125) (lf 666609716033650700) (lf 42334217674757)) (node (lf 31339638464533) (lf 112155823800387) (lf 882806687403638840) (lf 31339638464533)) (node (lf 100344237589254090412032012) (lf 963875879145439272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 1135039055815114836) (lf 1957999) (lf 1957999))) (node (node (lf 5838659603) (lf 3375485) (lf 90169483231246) (lf 5838659603)) (node (lf 66524816023605) (lf 1134992876326060048) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038389123694614) (lf 9371864818334892130348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 112434676557187077582389300) (lf 16845488142) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88255274378863047984037892) (lf 918820090991370268) (lf 8560027923010472411158) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 1080973869248479248) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 9297978767246163886132) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 127553751547984) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 972874285662797832) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 864791194952532022) (lf 8707836070477622345764) (lf 11142328850567594852390)) (node (lf 57730333745221) (lf 1080949679992766492) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108541542600) (lf 963875881427320896) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171471) (lf 3473751) (lf 8560027917512914272268) (lf 1171471)) (node (lf 9002857885867424759972) (lf 117660831105108) (lf 8781695115361749106744) (lf 9002857885867424759972)) (node (lf 1062970472097415308) (lf 1144026463994478632) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114734831) (lf 698136016694919176) (lf 17114734831) (lf 17114734831))) (node (node (lf 5972877333) (lf 85766403489808) (lf 6051207677487115059220) (lf 5972877333)) (node (lf 499755) (lf 810742494416699408) (lf 499755) (lf 499755)) (node (lf 1777753) (lf 8855247898978539700270) (lf 1777753) (lf 1777753)) (node (lf 69827109511223) (lf 1130533258909286422) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100617059360903) (lf 98966985670696) (lf 7305739397988488773654) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 117655797940240) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 7896125296833490157620) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 1130538761970434152) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 7969876220142187741192) (lf 13355901063)) (node (lf 131403384938639) (lf 918839888039215168) (lf 108862791794726) (lf 131403384938639)) (node (lf 128107668906183) (lf 819749693805658152) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478765) (lf 1135017065582329928) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1225023080250851340) (lf 3342691) (lf 882782498147827724) (lf 1225023080250851340)) (node (lf 93696104703966975552176150) (lf 1135024762163740707) (lf 118760409858116) (lf 93696104703966975552176150)) (node (lf 12396716465226405969936) (lf 783720898799976492) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1657386792662138960) (lf 1130522262853320712) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1279055281468375052) (lf 112163272884240) (lf 9076536755975767752724) (lf 1279055281468375052)) (node (lf 1466539) (lf 1080959575597105168) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 7527172397661583638574) (lf 778315) (lf 778315)) (node (lf 1144050111280234678) (lf 1044926383417786406) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 57727112224777) (lf 783720904101576748) (lf 1098960780235767830) (lf 57727112224777)) (node (lf 1630403) (lf 963856087935942684) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1144013269855305780) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 6051162634893771505672) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 630578719991365640) (lf 90117)) (node (lf 1400875) (lf 900814488306286627) (lf 8707908120375079010326) (lf 1400875)) (node (lf 55531042086981) (lf 6641602571436743295004) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 8855301946572114755638) (lf 16443547845) (lf 16443547845))) (node (node (lf 2751602697) (lf 3375425) (lf 7969885227341442498568) (lf 2751602697)) (node (lf 8781505959783715651726) (lf 963875884313002048) (lf 135251071254566) (lf 8781505959783715651726)) (node (lf 128106595131529) (lf 94566053412904) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429645) (lf 9371909869724328706120) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3422740499) (lf 3342697) (lf 1098955282677628940) (lf 3422740499)) (node (lf 105015777091751) (lf 131952335061104) (lf 972886377069412422) (lf 105015777091751)) (node (lf 5704933395) (lf 7379508371979579588652) (lf 5704933395) (lf 5704933395)) (node (lf 132507057856689) (lf 1130537656016338952) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10537312397) (lf 117658683621392) (lf 972874286468104212) (lf 10537312397)) (node (lf 2056347) (lf 900818886352863248) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 9298059828740921819182) (lf 1810635) (lf 1810635)) (node (lf 66528440393817) (lf 16845684774) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 1597587) (lf 3440925) (lf 7969660047360073564168) (lf 1597587)) (node (lf 11068532857727317475340) (lf 864786790463569966) (lf 1044931881579905060) (lf 11068532857727317475340)) (node (lf 1630279) (lf 9371729701549977747484) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 8855401025763917086774) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3342663) (lf 6051171644292049518604) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 1080973869248479299) (lf 134152230699088) (lf 92487031301390908245950482)) (node (lf 44535388921925) (lf 1135006070465789992) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057627309) (lf 1080976068808933452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801187861) (lf 3277173) (lf 82472901722126) (lf 46732801187861)) (node (lf 1515577) (lf 774704900767711248) (lf 16375513168) (lf 1515577)) (node (lf 102762974726248130400518164) (lf 900814489111822380) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056519836713138) (lf 137998105182220) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 417827) (lf 774708756574732316) (lf 118757188632596) (lf 417827)) (node (lf 16980123837) (lf 1144014369366392848) (lf 16980123837) (lf 16980123837)) (node (lf 1810637) (lf 9371909855430677545006) (lf 1810637) (lf 1810637)) (node (lf 1007723) (lf 12349300792) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221568645) (lf 3260711) (lf 90169080578056) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 900818886352863267) (lf 8781532974780047196196) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 8855337961075482624028) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 918839882737614912) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112710479093899) (lf 3293521) (lf 6789077436038792790028) (lf 112710479093899)) (node (lf 93091568025196665124454420) (lf 1080976068271767619) (lf 891813886658396216) (lf 93091568025196665124454420)) (node (lf 130305886871749) (lf 109956800512040) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574767) (lf 9298239994716249522262) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3691175955) (lf 3506557) (lf 972874286065451022) (lf 3691175955)) (node (lf 66524816023593) (lf 100059182333968) (lf 66524816023593) (lf 66524816023593)) (node (lf 119311441649815) (lf 963864886311043116) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980596) (lf 1130504671472320532) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810742502000967812) (lf 963856087936163868) (lf 792724803948953622) (lf 810742502000967812)) (node (lf 8523341871) (lf 963882476215304208) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 864790092555223092) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 138005219033168) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617434119) (lf 3277107) (lf 11812274184) (lf 2617434119)) (node (lf 97318524510351) (lf 963870386754863158) (lf 9003056033251550101540) (lf 97318524510351)) (node (lf 57729796874249) (lf 963856090218020892) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176133265261412394) (lf 9372026958916594040896) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3154239499) (lf 3440987) (lf 792724803277864972) (lf 3154239499)) (node (lf 1499191) (lf 138546787287107) (lf 130854232637496) (lf 1499191)) (node (lf 15973564614) (lf 117655797940264) (lf 15973564614) (lf 15973564614)) (node (lf 17114718439) (lf 747682759421771784) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972860937) (lf 107213926793232) (lf 7969669061156398088212) (lf 5972860937)) (node (lf 417835) (lf 94563637493776) (lf 417835) (lf 417835)) (node (lf 8120901719) (lf 7896026214343152943150) (lf 8120901719) (lf 8120901719)) (node (lf 113038991888536552793096246) (lf 747687708499165220) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1035923583015338118) (lf 112155286634531) (lf 9002839852772854530070) (lf 1035923583015338118)) (node (lf 12953575609) (lf 1144046255204073488) (lf 12953575609) (lf 12953575609)) (node (lf 7852597349) (lf 98964100251700) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 15838961772) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 5534662808028219293704) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 94568939421740) (lf 134150485868566) (lf 90068884478223274941366282)) (node (lf 97926090784102505085681668) (lf 7527046286976412385308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449944167) (lf 900819986669961270) (lf 7449944167) (lf 7449944167))) (node (node (lf 9195012228) (lf 3506497) (lf 1044909887320621064) (lf 9195012228)) (node (lf 132503030849709) (lf 1080969471201927232) (lf 1062950678941237304) (lf 132503030849709)) (node (lf 1044945627757707400) (lf 900815587817930792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016382146554406048989228) (lf 1135017065582624840) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161191059) (lf 3162479) (lf 135249326424076) (lf 14161191059)) (node (lf 135802102669479) (lf 1135039055815114819) (lf 8560262136579375169606) (lf 135802102669479)) (node (lf 16309182611) (lf 810742498980167724) (lf 16309182611) (lf 16309182611)) (node (lf 132507124990128) (lf 698136016963354636) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 8117414155484147122316) (lf 131948912074768) (lf 8707691946493453205524) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 1080962874132037648) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 8855355985369596788782) (lf 2056403) (lf 2056403)) (node (lf 66528440164409) (lf 127555161251944) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 6124994647185017716744) (lf 1409359877)) (node (lf 97318390292621) (lf 963865983540641827) (lf 7305739405685070168100) (lf 97318390292621)) (node (lf 98531217821732469624815622) (lf 7896017197248293535772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 1080963974181027894) (lf 16040911015) (lf 16040911015))) (node (node (lf 42332338626571) (lf 3457353) (lf 7969633027961332547596) (lf 42332338626571)) (node (lf 12282388627) (lf 109964249989192) (lf 14496956504) (lf 12282388627)) (node (lf 51132727140421) (lf 963870381587218472) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127393965) (lf 1144026463994839116) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85771907383428) (lf 3375481) (lf 7231862345302922264590) (lf 85771907383428)) (node (lf 4362543159) (lf 864776894657298448) (lf 129756868477016) (lf 4362543159)) (node (lf 65426915254295) (lf 9298059827641410191404) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329415221) (lf 10403020812) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1466531) (lf 783712101566103580) (lf 9003074038853966594068) (lf 1466531)) (node (lf 12684992669) (lf 963875879145439248) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1144009971320422446) (lf 14832738461) (lf 14832738461)) (node (lf 2056427) (lf 1130534361507938372) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3424553) (lf 747672310303211528) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 107214463991860) (lf 7969885242734605287460) (lf 8707709974640019669132)) (node (lf 44535120453641) (lf 918820091528314908) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487591464) (lf 9371864829330008408128) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112711552835717) (lf 3424597) (lf 82472767504396) (lf 112711552835717)) (node (lf 103916265447589) (lf 112163273244748) (lf 1044936275599687736) (lf 103916265447589)) (node (lf 121509793800333) (lf 1135017065582231592) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584177088541540398) (lf 9372081014206750490710) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 100065692762246) (lf 3408255) (lf 101164599672846) (lf 100065692762246)) (node (lf 105565532897460) (lf 5637472272) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116164759) (lf 9298239971626505338924) (lf 135804116164759) (lf 135804116164759)) (node (lf 138554908639412) (lf 1130537656821645332) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1368103) (lf 1135014318951071772) (lf 96767090229270) (lf 1368103)) (node (lf 17114341567) (lf 1144026463994478608) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 900818887158333492) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 1130533263338471512) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 7969822176946659196936) (lf 10134560903)) (node (lf 105015240155279) (lf 100066497855542) (lf 134151425392676) (lf 105015240155279)) (node (lf 99135754491495030974873608) (lf 9298239962830412316700) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040943819) (lf 8855355999663247949896) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 3318163) (lf 1044931879969292300) (lf 11745222791)) (node (lf 65424767508503) (lf 139651063988308) (lf 8560181070686570725444) (lf 65424767508503)) (node (lf 130855441318030) (lf 1135039055815114792) (lf 130855441318030) (lf 130855441318030)) (node (lf 1974385) (lf 1130504670667014152) (lf 1974385) (lf 1974385))) (node (node (lf 1261056277933637652) (lf 105564055535632) (lf 6789140490831622602772) (lf 1261056277933637652)) (node (lf 1548459) (lf 1135001672419213328) (lf 1548459) (lf 1548459)) (node (lf 8120901705) (lf 7379562416274619760686) (lf 8120901705) (lf 8120901705)) (node (lf 135805995245751) (lf 972867689868099620) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 22542605918217) (lf 5637693480) (lf 882787995705966614) (lf 22542605918217)) (node (lf 12953526449) (lf 774704900767809564) (lf 12953526449) (lf 12953526449)) (node (lf 7315693637) (lf 963869284357554228) (lf 7315693637) (lf 7315693637)) (node (lf 3482023) (lf 16846274670) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 6789041405042750504968) (lf 1138823)) (node (lf 11745452171) (lf 1080958476085649452) (lf 7231871364596804927524) (lf 11745452171)) (node (lf 112713432342661) (lf 774704905868115996) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 9298059833138968330294) (lf 7986864231) (lf 7986864231))) (node (node (lf 13422895236) (lf 3195205) (lf 118756383326216) (lf 13422895236)) (node (lf 131953275027628) (lf 1135012667535679552) (lf 891820490170613828) (lf 131953275027628)) (node (lf 1663051) (lf 1135002771930857512) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 1080976068271833164) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 6051207674188580175886) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 138546787582019) (lf 135253218738246) (lf 105015642742935)) (node (lf 46734814781461) (lf 8855256905078282829868) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896979) (lf 1130493675819008012) (lf 7986896979) (lf 7986896979))) (node (node (lf 157236471513110) (lf 13087211536) (lf 9002893894868871446548) (lf 157236471513110)) (node (lf 4094074909) (lf 864791188308672528) (lf 4094074909) (lf 4094074909)) (node (lf 1126020867216195738) (lf 963865983540953134) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 13872496543863466164312) (lf 138005085290612) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 675614716265152520) (lf 2483134469)) (node (lf 130303739125901) (lf 95668451344430) (lf 8781478931584518651940) (lf 130303739125901)) (node (lf 13490512007) (lf 7379517370382741323804) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 1144014369366933558) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143965709) (lf 3391821) (lf 6051198665889813790732) (lf 42333143965709)) (node (lf 1482805) (lf 1144024267454660680) (lf 15973351534) (lf 1482805)) (node (lf 51132458639373) (lf 900825483422728232) (lf 51132458639373) (lf 51132458639373)) (node (lf 9298240007368015970476) (lf 1135024762163740756) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 98966516703364) (lf 3539321) (lf 8781388847497343172622) (lf 98966516703364)) (node (lf 8120639543) (lf 963856087935844368) (lf 135255768875116) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 8855355984270085161004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305913909) (lf 85221681266702) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 55528894341157) (lf 900805692213452828) (lf 7231862349700968775702) (lf 55528894341157)) (node (lf 4362592311) (lf 1144019866924613648) (lf 4362592311) (lf 4362592311)) (node (lf 1040479) (lf 7896026217641687826484) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675216444) (lf 13288824902) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1105927) (lf 3391789) (lf 882802293115224072) (lf 1105927)) (node (lf 61026049810447) (lf 98964100112436) (lf 108862657576996) (lf 61026049810447)) (node (lf 48933703852101) (lf 9298077833243826683932) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080992019110461640) (lf 1135012667535818816) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828891447050372) (lf 3359063) (lf 7231862344203410636812) (lf 918828891447050372)) (node (lf 134702591025301) (lf 1144026463994478659) (lf 9076770962947600744504) (lf 134702591025301)) (node (lf 1062962225558880396) (lf 1080976068271767592) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735783) (lf 1144052852273938552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117659959222406) (lf 3539327) (lf 127552879132686) (lf 117659959222406)) (node (lf 12886417588) (lf 138546786926608) (lf 12886417588) (lf 12886417588)) (node (lf 1108004270019068054) (lf 9372080991117006307372) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 66528440377399) (lf 828747553654112278) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 88859811084653856798556166) (lf 94560953106467) (lf 1107982275423682582) (lf 88859811084653856798556166)) (node (lf 1144019871287656622) (lf 138546787287056) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990891) (lf 9298059832039456702516) (lf 1990891) (lf 1990891)) (node (lf 1148555360443678910) (lf 1130533264412213352) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 101164197019656) (lf 11208351879)) (node (lf 131403384971431) (lf 900825489529700416) (lf 11812519974) (lf 131403384971431)) (node (lf 119310502125765) (lf 9372080982320913285148) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930667) (lf 963880277192114248) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44531361898505) (lf 3228003) (lf 828739302619283468) (lf 44531361898505)) (node (lf 93694038668630720082395158) (lf 117658683899990) (lf 1062957271447371844) (lf 93694038668630720082395158)) (node (lf 62127843385361) (lf 1144052852273938472) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 85221278613512) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269907) (lf 109964249595920) (lf 8560027921910960783380) (lf 1269907)) (node (lf 1564843) (lf 918829986595848208) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 8855301942174068244526) (lf 761939) (lf 761939)) (node (lf 135805189939383) (lf 16845668388) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57727112241161) (lf 138549404860456) (lf 108861718052886) (lf 57727112241161)) (node (lf 614467) (lf 900805692213231644) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 9298239976024551850036) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 16846340214) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3490073) (lf 5534689829625983565832) (lf 1204363)) (node (lf 24741897609229) (lf 1144008874291871788) (lf 91270471270436) (lf 24741897609229)) (node (lf 918844288368394372) (lf 7527055294175667142684) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986798631) (lf 918834387595395126) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3162439) (lf 130851011411976) (lf 9597722763)) (node (lf 1466419) (lf 918844280247222339) (lf 108863462965318) (lf 1466419)) (node (lf 13758980235) (lf 918833285130780712) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823949) (lf 8855401037858544992332) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5704491029) (lf 3482023) (lf 7231799294908138962958) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 1144052854756982908) (lf 1062977062656868432) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 7896071249239915102252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 1130504670935449612) (lf 16443662515) (lf 16443662515))) (node (node (lf 1335331) (lf 139648916504592) (lf 1062930883168305172) (lf 1335331)) (node (lf 8389107741) (lf 963870381587218448) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 1144009971320127534) (lf 6241820701) (lf 6241820701)) (node (lf 13872496542763149099064) (lf 972878684984377400) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 82472499068936) (lf 4630814725)) (node (lf 103915728511117) (lf 1144009973803499566) (lf 7305793448880598712356) (lf 103915728511117)) (node (lf 8486466154191170060422) (lf 7896071240443822080028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 8855337980866691924032) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 42334217805837) (lf 3539277) (lf 7969660049559096819724) (lf 42334217805837)) (node (lf 64325255864357) (lf 112163272949836) (lf 8560172056890246201400) (lf 64325255864357)) (node (lf 100344827885064449117683724) (lf 105561169854504) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826572574827) (lf 1144046255204073556) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 188423) (lf 3391869) (lf 792724803412082702) (lf 188423)) (node (lf 3825639465) (lf 1144000075715018768) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 963864884029325356) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676543674628493180980) (lf 738675560972320788) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88255274414891845003001860) (lf 918841536836894748) (lf 8707601875600417259542) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 109959216431120) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 7379562419573154644020) (lf 876645) (lf 876645)) (node (lf 1139548161054703836) (lf 138004279394384) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4764803079) (lf 3522861) (lf 1044931879700856840) (lf 4764803079)) (node (lf 11142328842320922066958) (lf 900819985864507427) (lf 8781623046772594769956) (lf 11142328842320922066958)) (node (lf 48933166948361) (lf 85769960718364) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582792) (lf 9298122889031309770816) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1140973579) (lf 3490135) (lf 8781388846397831544844) (lf 1140973579)) (node (lf 9002857885867424759956) (lf 131948912214083) (lf 9003056044246666379320) (lf 9002857885867424759956)) (node (lf 16040681671) (lf 8053751848) (lf 16040681671) (lf 16040681671)) (node (lf 140203907735727) (lf 1130481580922486792) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3825393673) (lf 107212852920336) (lf 792716007721582612) (lf 3825393673)) (node (lf 1007677) (lf 819749693805658128) (lf 1007677) (lf 1007677)) (node (lf 48934106603593) (lf 810743598491795502) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440279095) (lf 1107970730551590934) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 127005875364007) (lf 100066497314856) (lf 828744800177422358) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 1135024762163740688) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 8855355988668131672116) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 15570526312) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 8560172030501967134728) (lf 13356032135)) (node (lf 131404458745999) (lf 918839882200670272) (lf 1044926379995037734) (lf 131404458745999)) (node (lf 119310502125705) (lf 900814488306286632) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722662989) (lf 1144024264971288648) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1225023080250851336) (lf 3178857) (lf 107761535320076) (lf 1225023080250851336)) (node (lf 93696104730989123407757334) (lf 1135024762163740739) (lf 127556503011396) (lf 93696104730989123407757334)) (node (lf 1513271052884049936) (lf 7895990184446622285868) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1657386792527921232) (lf 1044920334828765192) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1279072873654419468) (lf 10939432976) (lf 90169885884436) (lf 1279072873654419468)) (node (lf 1466523) (lf 95665565057040) (lf 1466523) (lf 1466523)) (node (lf 1007711) (lf 900815588623450158) (lf 1007711) (lf 1007711)) (node (lf 1112522164304265398) (lf 1130531060959739942) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 57728185999369) (lf 810742501865848876) (lf 1107967979624726550) (lf 57728185999369)) (node (lf 1663171) (lf 1080949679992406044) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 9372080995515052818484) (lf 15638241445) (lf 15638241445)) (node (lf 3457291) (lf 6124949611188743929864) (lf 3457291) (lf 3457291)))))) (node (node (node (node (node (lf 286725) (lf 3375377) (lf 8559919828922833928200) (lf 286725)) (node (lf 3154485291) (lf 900814488306475052) (lf 127553416003606) (lf 3154485291)) (node (lf 46734412128261) (lf 6715389547731715719196) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 864791192066850870) (lf 16443547813) (lf 16443547813))) (node (node (lf 4899086345) (lf 3408193) (lf 8560181037701221892104) (lf 4899086345)) (node (lf 8781505959783715618958) (lf 963875879145463872) (lf 101166881570872) (lf 8781505959783715618958)) (node (lf 128107668906121) (lf 1135001672419213352) (lf 128107668906121) (lf 128107668906121)) (node (lf 59930162339885) (lf 1080973869785677896) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 5570224147) (lf 3359083) (lf 9395896332) (lf 5570224147)) (node (lf 105015777091735) (lf 131949449314371) (lf 1044943972181082182) (lf 105015777091735)) (node (lf 102158438002440724053245970) (lf 7527082324569524437036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507124990184) (lf 1130538755527983112) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12684861589) (lf 117653516083216) (lf 11812372500) (lf 12684861589)) (node (lf 9224227824150015983770) (lf 918833285130780688) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 9371846805035894243374) (lf 2056413) (lf 2056413)) (node (lf 66528440393785) (lf 138001058758712) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 8559955857719852957704) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 900815593925050414) (lf 1062946280089419812) (lf 11068532865973856059404)) (node (lf 12027736550504451858498) (lf 7379508363183486566428) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257831) (lf 963870383869182006) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3375433) (lf 6124958620587021942796) (lf 13624500363)) (node (lf 12282405043) (lf 1080973874818842696) (lf 135251742343248) (lf 12282405043)) (node (lf 59928820162635) (lf 864791188308672552) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590605) (lf 9298239989218691383372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840616371454885892) (lf 3211639) (lf 6125057700878335901710) (lf 83418980840616371454885892)) (node (lf 35737953558581) (lf 783712100156669968) (lf 16509747280) (lf 35737953558581)) (node (lf 1761367) (lf 7896107278036934131756) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1130531059214909452) (lf 2007157) (lf 2007157))) (node (node (lf 1351843) (lf 774704902311346204) (lf 8707908119275567382548) (lf 1351843)) (node (lf 12685058221) (lf 900825483422728208) (lf 12685058221) (lf 12685058221)) (node (lf 2072797) (lf 1080959576134516782) (lf 2072797) (lf 2072797)) (node (lf 2072827) (lf 16845832248) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 792724803009429512) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 900818886352986164) (lf 9002893903664964468772) (lf 8707709976289488486564)) (node (lf 40136939708425) (lf 900805695434719260) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820872) (lf 7896125303430559924288) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112711552835723) (lf 3162451) (lf 675616915288408076) (lf 112711552835723)) (node (lf 93091568025198314593222676) (lf 1080976073842098252) (lf 7969885253729721565240) (lf 93091568025198314593222676)) (node (lf 112713566560397) (lf 963880277192015912) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324271) (lf 9372026971011221946454) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838921751) (lf 3539325) (lf 11812323342) (lf 5838921751)) (node (lf 8120705081) (lf 105557411561488) (lf 8120705081) (lf 8120705081)) (node (lf 135804250415255) (lf 9298122878036193493036) (lf 135804250415255) (lf 135804250415255)) (node (lf 138554908754100) (lf 1044920335634071572) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1026919682631049378) (lf 1080949679992627228) (lf 7305658333195195957270) (lf 1026919682631049378)) (node (lf 1040447) (lf 1080976068271767568) (lf 1040447) (lf 1040447)) (node (lf 1990885) (lf 9298023803242437673012) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 1269840) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3309875) (lf 7231952413996934955016) (lf 4764917767)) (node (lf 105015240155303) (lf 963870381587324982) (lf 9076843009546522525732) (lf 105015240155303)) (node (lf 57730333745161) (lf 9298122869240100470812) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 1135012667536113728) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154239495) (lf 3473755) (lf 7231871351402665394188) (lf 3154239495)) (node (lf 31339772796967) (lf 138551552344148) (lf 134152767569976) (lf 31339772796967)) (node (lf 13557612686) (lf 1135024762163740712) (lf 13557612686) (lf 13557612686)) (node (lf 16040911023) (lf 1130494775062216712) (lf 16040911023) (lf 16040911023))) (node (node (lf 5973155861) (lf 95668450738192) (lf 8707538824106122330132) (lf 5973155861)) (node (lf 11585104751533025017898) (lf 963864884028997648) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 66526426865737) (lf 8855256906177794457646) (lf 66526426865737) (lf 66526426865737)) (node (lf 113039213249465437307715638) (lf 138000521789476) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1035927981061849222) (lf 112161125400616) (lf 9076626829067826954262) (lf 1035927981061849222)) (node (lf 12953575601) (lf 138546787581968) (lf 12953575601) (lf 12953575601)) (node (lf 7047258181) (lf 1135006070466052148) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 16846258284) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 6051171642093026263048) (lf 1204357)) (node (lf 11745468587) (lf 94563637682220) (lf 135249997512726) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 774704903452196892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 7896107283534492270646) (lf 7986815079) (lf 7986815079))) (node (node (lf 109960357789828) (lf 3522881) (lf 1062924286098538504) (lf 109960357789828)) (node (lf 132504104607919) (lf 105564055994432) (lf 1098979475960266808) (lf 132504104607919)) (node (lf 8560262138234951729288) (lf 918829986595848232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091627) (lf 1144024264971583560) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013723795) (lf 3211631) (lf 5534689832924518449166) (lf 12013723795)) (node (lf 135802102669463) (lf 1144046257687216240) (lf 118760544075846) (lf 135802102669463)) (node (lf 1089988771729391762) (lf 7379517379178834346028) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507124957360) (lf 1130481581190922252) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 6375530511) (lf 131954482479120) (lf 9002839851673342902292) (lf 6375530511)) (node (lf 4362575901) (lf 98964099989520) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 918829989548884014) (lf 1728667) (lf 1728667)) (node (lf 66528306077785) (lf 138004279984232) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 792716006916276232) (lf 2483101701)) (node (lf 130304007577771) (lf 963865988708352046) (lf 7969822192339821985828) (lf 130304007577771)) (node (lf 12027736550504384708614) (lf 8855247889082935050268) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 9298239977124063477814) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740152582149) (lf 3490121) (lf 8559928838321111941132) (lf 24740152582149)) (node (lf 16308953267) (lf 1135017065582231587) (lf 1062977067220303976) (lf 16308953267)) (node (lf 59928820162629) (lf 1080963973643681832) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167116) (lf 9372081008709192351820) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 98966516703378) (lf 3424633) (lf 7305649321597894688782) (lf 98966516703378)) (node (lf 66524816023607) (lf 900805692213133328) (lf 129757942218856) (lf 66524816023607)) (node (lf 65426781003799) (lf 9371846803936382615596) (lf 65426781003799) (lf 65426781003799)) (node (lf 64329148440629) (lf 16845471756) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1351717) (lf 864780749122306076) (lf 129752305074196) (lf 1351717)) (node (lf 16980091053) (lf 1080969471201902608) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 9372080992216517935150) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 13154607172) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221666949) (lf 3457321) (lf 8560036922513145774088) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 1080962874132037667) (lf 8560181053094384680996) (lf 8707709976289488437388)) (node (lf 57730333745223) (lf 7896125283639350624284) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205353373736) (lf 963875879145603136) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 112711552966797) (lf 3473749) (lf 6125057699778824273932) (lf 112711552966797)) (node (lf 103916265447573) (lf 1135019264605519939) (lf 1062950674377605176) (lf 103916265447573)) (node (lf 130305886822541) (lf 1144024264971190312) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 1135039055815180400) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117657878806662) (lf 3441023) (lf 972855590743834638) (lf 117657878806662)) (node (lf 105565532897460) (lf 117653515862032) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 9372026947921477763116) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 10403086356) (lf 2023543) (lf 2023543))) (node (node (lf 30239724216359) (lf 1144003926019784732) (lf 972874286602321942) (lf 30239724216359)) (node (lf 12819292335) (lf 117653516222480) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 7896107282434980642868) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 1130537661385048152) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 8560117987306438590472) (lf 11208302727)) (node (lf 131404458762415) (lf 100063611740214) (lf 828759099599945766) (lf 131404458762415)) (node (lf 99135754527523827993837576) (lf 9372026939125384740892) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040943787) (lf 918844283200045128) (lf 16040943787) (lf 16040943787))) (node (node (lf 95667109314694) (lf 3514795) (lf 1098975075497836556) (lf 95667109314694)) (node (lf 30239992635415) (lf 1080981565829988387) (lf 108864805060676) (lf 30239992635415)) (node (lf 62127843418185) (lf 1144046255204073512) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 882790748243132424) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261056277933637640) (lf 105557613084688) (lf 7231862348601457147924) (lf 1261056277933637640)) (node (lf 1548443) (lf 1144008871808172048) (lf 1548443) (lf 1548443)) (node (lf 14564384969) (lf 7527136368864564609070) (lf 14564384969) (lf 14564384969)) (node (lf 140204310323415) (lf 1044925283906158628) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 57727112241189) (lf 13086916648) (lf 9076680872263355498518) (lf 57727112241189)) (node (lf 869299194305118384) (lf 783712100156768284) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 9298122882434240004148) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 1130538762775740532) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 8559928836122088685576) (lf 1204359)) (node (lf 15772016811) (lf 94568939716652) (lf 7305658340891777351716) (lf 15772016811)) (node (lf 125907571875973) (lf 9297933718055750565916) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927751) (lf 9371846809433940754486) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 3227973) (lf 8707908112678497615880) (lf 1006739467)) (node (lf 1080969475564880044) (lf 1135014321366990912) (lf 107763951337540) (lf 1080969475564880044)) (node (lf 7181279307) (lf 1144009971319816232) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639725) (lf 112158239785036) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 3408241) (lf 6124994650483552600078) (lf 1220629)) (node (lf 135801968320663) (lf 138551552344184) (lf 1044953867785797712) (lf 135801968320663)) (node (lf 64327403610181) (lf 819749698234925100) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896947) (lf 1130494775330652172) (lf 7986896947) (lf 7986896947))) (node (node (lf 157236471513102) (lf 138549404860432) (lf 107762072190996) (lf 157236471513102)) (node (lf 8389107765) (lf 900819985864507408) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 1080959575597416494) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466033208) (lf 138005219508342) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 7969669054559328321544) (lf 4630618117)) (node (lf 103915728511141) (lf 95665565229102) (lf 9002839860469435924516) (lf 103915728511141)) (node (lf 118210990497927) (lf 7527091322972686172188) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 7527172407557188288576) (lf 1908841) (lf 1908841))) (node (node (lf 42334217707533) (lf 3440973) (lf 792714907673067532) (lf 42334217707533)) (node (lf 31339638579237) (lf 1144024264971190339) (lf 16510222454) (lf 31339638579237)) (node (lf 59928551661581) (lf 918839882200645672) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 1144031961552699476) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 3187075) (lf 9002749776382260445198) (lf 1237015)) (node (lf 35737953542185) (lf 1080949679992307728) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511405016791359471638) (lf 918828890037256236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329300533) (lf 1130533258372415502) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 55528357404677) (lf 900827138327379996) (lf 7305649325995941199894) (lf 55528357404677)) (node (lf 4362592303) (lf 918844280247222288) (lf 4362592303) (lf 4362592303)) (node (lf 1810649) (lf 8855256909476329340980) (lf 1810649) (lf 1810649)) (node (lf 14020088513050138345532) (lf 16845946950) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1006706695) (lf 3440941) (lf 891809492369981448) (lf 1006706695)) (node (lf 61026049777679) (lf 1135006073083625524) (lf 11006509092) (lf 61026049777679)) (node (lf 57729796874309) (lf 9371864809538799108124) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957033582820) (lf 1144019866924777536) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 918828892453707914) (lf 3408215) (lf 7305649320498383061004) (lf 918828892453707914)) (node (lf 134702322458773) (lf 1144026468625399884) (lf 118759604551736) (lf 134702322458773)) (node (lf 1062970472097464460) (lf 112158239719464) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194343) (lf 698134917183275016) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675913) (lf 112161125400643) (lf 129751902421006) (lf 1543675913)) (node (lf 516157) (lf 139646432772112) (lf 516157) (lf 516157)) (node (lf 1108004270018969750) (lf 7379508373079091216430) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 69827109511271) (lf 82471627128854) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 88859811120682653817520134) (lf 94568939094056) (lf 11812388886) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 139646433132560) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 9371846808334429126708) (lf 1925315) (lf 1925315)) (node (lf 140204511772862) (lf 1130534363923857512) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 7305793433487435923464) (lf 13355835527)) (node (lf 131403384971407) (lf 900825483422752832) (lf 9002839861568947552294) (lf 131403384971407)) (node (lf 128106595147973) (lf 783720896249823272) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722712141) (lf 1080973869248577608) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 44531361882121) (lf 3260771) (lf 8707691942095406694412) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 117655797940291) (lf 13153992772) (lf 93696104730989123407855654)) (node (lf 1513271052884082760) (lf 7379481350381815316524) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1657386792662171752) (lf 137997836746760) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1269899) (lf 112161125400592) (lf 8707601874500905631764) (lf 1269899)) (node (lf 1564827) (lf 95663149137936) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 864786794020339758) (lf 761931) (lf 761931)) (node (lf 1144050111280365782) (lf 138000521805862) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 31338833158153) (lf 138546787147816) (lf 972859988790345750) (lf 31338833158153)) (node (lf 680003) (lf 918820090991149084) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 9372026952319524274228) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 5460866824533992112136) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335435) (lf 3522841) (lf 792714907404632072) (lf 1335435)) (node (lf 59926403915789) (lf 810743601377476654) (lf 828759099465728036) (lf 59926403915789)) (node (lf 8412634141899923931268) (lf 7895990175650529263644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 963870381587464246) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3211591) (lf 135249057988616) (lf 11476770955)) (node (lf 3691421747) (lf 918844288233209928) (lf 13288996934) (lf 3691421747)) (node (lf 1925323) (lf 98961684070440) (lf 1925323) (lf 1925323)) (node (lf 132507057823917) (lf 963882478497087564) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5704425477) (lf 3539313) (lf 7305586271203111387150) (lf 5704425477)) (node (lf 9076626847213796245654) (lf 1144052852273938499) (lf 15570108496) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 8855301941074556616748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880275) (lf 882790748511567884) (lf 16577880275) (lf 16577880275))) (node (node (lf 303139) (lf 139646432993296) (lf 1098959680724140052) (lf 303139)) (node (lf 12953559221) (lf 1080963973643681808) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 8855401021365870575662) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 1044936279022436408) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 6125057697579801018376) (lf 9463472261)) (node (lf 130304007577741) (lf 1144009971319988270) (lf 7969876235535350530084) (lf 130304007577741)) (node (lf 1646665) (lf 7527172387765978988572) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 900825486644019264) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000833945388945089052676) (lf 3178833) (lf 9002677717688710758412) (lf 81000833945388945089052676)) (node (lf 64325255864341) (lf 963882476215304227) (lf 8707746009480191049784) (lf 64325255864341)) (node (lf 100344827939109294114947084) (lf 1135012667535654952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856929839) (lf 139646433427540) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 450583) (lf 3416479) (lf 91268994875406) (lf 450583)) (node (lf 66524279119913) (lf 94560953106448) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804250415315) (lf 1080958476085788716) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 1130493676355878932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88255274414894044026257412) (lf 85767544659996) (lf 9002749780780306956310) (lf 88255274414894044026257412)) (node (lf 516151) (lf 1135017065582231568) (lf 516151) (lf 516151)) (node (lf 942187) (lf 864790090139303988) (lf 942187) (lf 942187)) (node (lf 1139548161054703804) (lf 138004547862608) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 1062946278210371592) (lf 1543626759)) (node (lf 11142328850567594852366) (lf 900819991971561526) (lf 9076770951952484466724) (lf 11142328850567594852366)) (node (lf 57729259970569) (lf 1134992876326518812) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033566408) (lf 9371909865326282195008) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 25839664226315) (lf 3539287) (lf 9002749775282748817420) (lf 25839664226315)) (node (lf 9002839869819446395028) (lf 8053751875) (lf 127555697705016) (lf 9002839869819446395028)) (node (lf 13624729743) (lf 138546787287080) (lf 13624729743) (lf 13624729743)) (node (lf 16175194287) (lf 698139315229851656) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972877321) (lf 10939072528) (lf 6789077440436839301140) (lf 5972877321)) (node (lf 516147) (lf 864785690750451728) (lf 516147) (lf 516147)) (node (lf 66526426882133) (lf 9297969756748374245422) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440148023) (lf 10403102742) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 127005875298439) (lf 105564055535656) (lf 7969822184643240591382) (lf 127005875298439)) (node (lf 175926223028284) (lf 1144031961552699408) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 918833288083767348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 16846225512) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3506491) (lf 8707745983091911983112) (lf 1122313)) (node (lf 7010555477762724118670) (lf 105564055699520) (lf 11140726822) (lf 7010555477762724118670)) (node (lf 128106595147913) (lf 918828887084204072) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 8855401035659521736776) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1225023080250834952) (lf 3211625) (lf 972854491232206860) (lf 1225023080250834952)) (node (lf 101717107957927) (lf 1135024766928781398) (lf 129755526299716) (lf 101717107957927)) (node (lf 12396716465226405969936) (lf 783720901215895596) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192107241) (lf 1130531058946473992) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1279072875734867988) (lf 5637693456) (lf 9002758786880050085908) (lf 1279072875734867988)) (node (lf 2056371) (lf 1135002771930857488) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 7896107279136445759534) (lf 680011) (lf 680011)) (node (lf 1144050110474928310) (lf 1130533259983028262) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10920724715757726105608) (lf 819749701120606252) (lf 10066984982) (lf 10920724715757726105608)) (node (lf 1728707) (lf 85769960357916) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 7379562420672666271798) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 792710509358055432) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 8707493781512778776584) (lf 77978150488493595035746308)) (node (lf 7181017131) (lf 918828892922937388) (lf 129752439291926) (lf 7181017131)) (node (lf 55531042021381) (lf 7084324429206577840156) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369543845) (lf 9371810780636921724982) (lf 15369543845) (lf 15369543845))) (node (node (lf 4899282953) (lf 3440961) (lf 108860778528776) (lf 4899282953)) (node (lf 8781505959233624260750) (lf 1080969471201902627) (lf 972878686393663544) (lf 8781505959233624260750)) (node (lf 1044953874296258756) (lf 1144008871808172072) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792233005) (lf 9298239987019668127816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 3195245) (lf 127552744914956) (lf 10134659219)) (node (lf 135802505339063) (lf 131954482544752) (lf 1062958370958999622) (lf 135802505339063)) (node (lf 16309215443) (lf 7896017206044386557996) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367919587504) (lf 10402988040) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12684861581) (lf 117660831105040) (lf 828743700665794580) (lf 12684861581)) (node (lf 1548349) (lf 98961684070416) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 918829987132964910) (lf 1810587) (lf 1810587)) (node (lf 66528440295513) (lf 138001864065092) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1089541) (lf 3490077) (lf 8707529810309797806088) (lf 1089541)) (node (lf 11068532865973856010252) (lf 918829992434565166) (lf 11812503588) (lf 11068532865973856010252)) (node (lf 12027664485213765386246) (lf 7527082315773431414812) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577847527) (lf 9298122883533751631926) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 3408201) (lf 792711609138135052) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 109959216431139) (lf 1441872) (lf 12148170899)) (node (lf 59928551710789) (lf 900819985864507432) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 9372026965513663807564) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 3252619) (lf 792723703900438542) (lf 99516339626131)) (node (lf 3825655861) (lf 810733698323546128) (lf 8707908156658962727000) (lf 3825655861)) (node (lf 65426915254343) (lf 8855337969871575646252) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727597867123) (lf 1130533258238197772) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1368227) (lf 878296495806578716) (lf 9003056024455457079316) (lf 1368227)) (node (lf 12685058205) (lf 918839882200645648) (lf 12685058205) (lf 12685058205)) (node (lf 1810589) (lf 9372026949020989390894) (lf 1810589) (lf 1810589)) (node (lf 2089211) (lf 107762542051396) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 6789149491433807593480) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 918833290969448500) (lf 9076680879959936892964) (lf 8707655931444491223180)) (node (lf 48933703852103) (lf 9298059818845317169180) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807456308923179341512744) (lf 8855355995265201438784) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95118293049477) (lf 3375445) (lf 9002686724887965515788) (lf 95118293049477)) (node (lf 101716973740197) (lf 112161125761100) (lf 9076689898154307928120) (lf 101716973740197)) (node (lf 130305886871693) (lf 1080973869248479272) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584177088541573222) (lf 1135024762164019286) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 118209782145171) (lf 3359103) (lf 828740402130911246) (lf 118209782145171)) (node (lf 8120639529) (lf 109955994943504) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164807) (lf 9371909854331165917228) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706416615604) (lf 1130533258775068692) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1026915284114751620) (lf 85769960579100) (lf 91269531746326) (lf 1026915284114751620)) (node (lf 12953575607) (lf 112158239719440) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 9371810779537410097204) (lf 1876163) (lf 1876163)) (node (lf 69826975227999) (lf 2056272) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 4765048839) (lf 3326259) (lf 7305739390291907379208) (lf 4765048839)) (node (lf 97318524477583) (lf 963877534855512118) (lf 127554355527716) (lf 97318524477583)) (node (lf 99135754527527676485877828) (lf 9371909845535072895004) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 1144019866925072448) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961448974183116652550) (lf 3490139) (lf 828759097855115276) (lf 9961448974183116652550)) (node (lf 31339772698647) (lf 139648916504660) (lf 891820483728162884) (lf 31339772698647)) (node (lf 15973564558) (lf 1144031961552699432) (lf 15973564558) (lf 15973564558)) (node (lf 17114718383) (lf 138000521560072) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155849) (lf 98966985670672) (lf 82473304375316) (lf 5973155849)) (node (lf 1564861) (lf 1080958476085461008) (lf 1564861) (lf 1564861)) (node (lf 5973385289) (lf 819750797746552878) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421719) (lf 828752501791981604) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8486322024707295297670) (lf 112163272884264) (lf 101165136543766) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 139646433427472) (lf 12953559225) (lf 12953559225)) (node (lf 7047258149) (lf 1144013269855010868) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 1130537662861443182) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 6124958618387998687240) (lf 1335429)) (node (lf 11611234443) (lf 963864884028997667) (lf 792724804888477732) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 7895981168451274506268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 8855337975369133785142) (lf 7047274567) (lf 7047274567))) (node (node (lf 109960357789828) (lf 3547567) (lf 9127460872) (lf 109960357789828)) (node (lf 132504104607917) (lf 105561169879104) (lf 1107986675215024184) (lf 132504104607917)) (node (lf 1044953874296258696) (lf 95663149137960) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057873101) (lf 9372081006510169096264) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161207443) (lf 3244399) (lf 6051198666989325418510) (lf 14161207443)) (node (lf 100617327796375) (lf 1144046255204073539) (lf 127556637229126) (lf 100617327796375)) (node (lf 48933972369477) (lf 7527091331768779194412) (lf 48933972369477) (lf 48933972369477)) (node (lf 132506990739632) (lf 698140415009931276) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 157234323701774) (lf 10939727888) (lf 101165002326036) (lf 157234323701774)) (node (lf 8389140541) (lf 1135006070465789968) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 9298077843139431333934) (lf 2056395) (lf 2056395)) (node (lf 66528306077753) (lf 138004548419692) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 6789077433839769534472) (lf 4630585349)) (node (lf 95119232770189) (lf 963865983540813870) (lf 8560118002699601379364) (lf 95119232770189)) (node (lf 14430052551) (lf 810733702887145500) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 9372026953419035902006) (lf 16577781927) (lf 16577781927))) (node (node (lf 42332338626565) (lf 3539273) (lf 78074720927756) (lf 42332338626565)) (node (lf 16308920467) (lf 1135017065582231619) (lf 15570698344) (lf 16308920467)) (node (lf 44535388872717) (lf 100063611633704) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167084) (lf 1080981565829988436) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 98966046916740) (lf 3449251) (lf 7969732108252646506510) (lf 98966046916740)) (node (lf 3825655849) (lf 918820090991050768) (lf 134155988795496) (lf 3825655849)) (node (lf 65426780905495) (lf 918828887621337132) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867093) (lf 1130485979371716622) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29140078370853) (lf 864776894858919964) (lf 134150351650836) (lf 29140078370853)) (node (lf 16980091037) (lf 105561169854480) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 7084369478396991160372) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675347548) (lf 16845930564) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221798021) (lf 3195179) (lf 91268592222216) (lf 13221798021)) (node (lf 1433647) (lf 1080962877555081268) (lf 8707755005684329529380) (lf 1433647)) (node (lf 48933166964745) (lf 8855355975473992138780) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404873) (lf 1080969471202066496) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 774704907278172292) (lf 3490133) (lf 792723703766220812) (lf 774704907278172292)) (node (lf 101716973625493) (lf 1135019269370642508) (lf 1071957873766563896) (lf 101716973625493)) (node (lf 1062970472097464516) (lf 112155823800360) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194347) (lf 1144046255204139120) (lf 16175194347) (lf 16175194347))) (node (node (lf 117659959222418) (lf 3473791) (lf 9530114062) (lf 117659959222418)) (node (lf 12416630964) (lf 131948911853584) (lf 12416630964) (lf 12416630964)) (node (lf 1108004270019068102) (lf 1135001672419835948) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69827109511283) (lf 16845537300) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 56628540203047) (lf 1144000075715338268) (lf 1044931880640380950) (lf 56628540203047)) (node (lf 17114325175) (lf 131948912214032) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 8855337974269622157364) (lf 1892547) (lf 1892547)) (node (lf 140204310388927) (lf 1130538760896692312) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13355786375) (lf 3506485) (lf 8707691939896383438856) (lf 13355786375)) (node (lf 131403519221903) (lf 1135007172595253302) (lf 96768163971110) (lf 131403519221903)) (node (lf 99135754527527676485877768) (lf 1134992876326813724) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9224444023324234301610) (lf 9298077857433082495048) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 3162467) (lf 11812306956) (lf 9346855575561)) (node (lf 65424633258007) (lf 1080981565829988419) (lf 972885277557784644) (lf 65424633258007)) (node (lf 44535388905489) (lf 138546787581992) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946257) (lf 1130511267736879112) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1261056277933621256) (lf 109955994902544) (lf 7305649324896429572116) (lf 1261056277933621256)) (node (lf 2056381) (lf 864786790262095888) (lf 2056381) (lf 2056381)) (node (lf 14564376776) (lf 864786791604420654) (lf 14564376776) (lf 14564376776)) (node (lf 140204310323383) (lf 1130537657895387172) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 31338833174537) (lf 131952334995496) (lf 107762206408726) (lf 31338833174537)) (node (lf 565315) (lf 810733698323644444) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9371909858729212428340) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 16375832692) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 9076437670186895654920) (lf 1335431)) (node (lf 8633859947400709554314) (lf 94566053601324) (lf 7969741127546529169444) (lf 8633859947400709554314)) (node (lf 125907840311429) (lf 9371720694350722990108) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927719) (lf 7896125297933001785398) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3260741) (lf 127552476479496) (lf 2885804043)) (node (lf 131954281685166) (lf 1144019869408149568) (lf 972885283463430212) (lf 131954281685166)) (node (lf 1679563) (lf 864790088797028392) (lf 1679563) (lf 1679563)) (node (lf 130307900154029) (lf 1135019264605585484) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465171) (lf 3441009) (lf 792716007318929422) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 139648916504696) (lf 1062968266563715152) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 7379562415175108132908) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 138000521592844) (lf 16577896691) (lf 16577896691))) (node (node (lf 1581213) (lf 138546787147792) (lf 9002902902068126203924) (lf 1581213)) (node (lf 4094009373) (lf 918834384642424848) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 95665565368366) (lf 6241820749) (lf 6241820749)) (node (lf 113643491687329514818043960) (lf 1441947) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 8707538817509052563464) (lf 2483200005)) (node (lf 97318390243469) (lf 1135002774548742190) (lf 9076626836764408348708) (lf 97318390243469)) (node (lf 15503909063) (lf 7896026204447548293148) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642343) (lf 900825484228100160) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42333143932933) (lf 3457357) (lf 6789068428839538032652) (lf 42333143932933)) (node (lf 29140480991253) (lf 112161125466188) (lf 7305793459875714990136) (lf 29140480991253)) (node (lf 100344827939109294114947140) (lf 105558753935400) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007367613317292) (lf 131949449314388) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 188435) (lf 3219847) (lf 9076536752677232869390) (lf 188435)) (node (lf 4362543157) (lf 85769960259600) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215052822) (lf 9298077842039919706156) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329169461) (lf 10403037198) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274414894044227608610) (lf 918823944650850332) (lf 7969732112650693017622) (lf 88255274414894044227608610)) (node (lf 532543) (lf 109956800512016) (lf 532543) (lf 532543)) (node (lf 1802456) (lf 819754096281436212) (lf 1802456) (lf 1802456)) (node (lf 114852565098911132447113276) (lf 118757658394704) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 96766150705160) (lf 1543577607)) (node (lf 11142112669538808283150) (lf 1144013272338382900) (lf 8560262117887677497380) (lf 11142112669538808283150)) (node (lf 44535120437257) (lf 963856087936303132) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 8855401031261475225664) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828892453707908) (lf 3424599) (lf 7969732107153134878732) (lf 918828892453707908)) (node (lf 6936804533563976614036) (lf 117653516222531) (lf 8707908139066776682552) (lf 6936804533563976614036)) (node (lf 8707854107422429315212) (lf 1135019264605519912) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 1130480481410842632) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3825393685) (lf 89620666875920) (lf 134149948997646) (lf 3825393685)) (node (lf 499763) (lf 783720896249823248) (lf 499763) (lf 499763)) (node (lf 1108003719927611542) (lf 7896017207143898185774) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69827109511255) (lf 1044920335768289302) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88859811120685952352403462) (lf 95668450738216) (lf 7231952421693516349462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 1080981565829988368) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 918833285667848244) (lf 1925283) (lf 1925283)) (node (lf 140204511707326) (lf 1130537662458789992) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 882780299124572168) (lf 11208417415)) (node (lf 131404458746023) (lf 900827140743299136) (lf 101166210285606) (lf 131404458746023)) (node (lf 110514274869385) (lf 810742494416699432) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478797) (lf 109959216529480) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1224988445433233416) (lf 3309923) (lf 101164465455116) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 117660831383638) (lf 8560262135479863541828) (lf 93696104730989123407855638)) (node (lf 1513254010118275088) (lf 7527055302971760164908) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1657386792662171728) (lf 972862740790706184) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1286173) (lf 112155286855696) (lf 9002749779680795328532) (lf 1286173)) (node (lf 2056383) (lf 963865983540641808) (lf 2056383) (lf 2056383)) (node (lf 778323) (lf 9371810776238875213870) (lf 778323) (lf 778323)) (node (lf 1144050111280365750) (lf 828753601303609382) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 57728185999397) (lf 139648916504616) (lf 1062931982679932950) (lf 57728185999397)) (node (lf 1614019) (lf 85767544438812) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1135006070466347060) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 5534653800828964536328) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597579) (lf 3375389) (lf 6789068426640514777096) (lf 1597579)) (node (lf 11068316684945203691532) (lf 819750800632234030) (lf 891809494249029668) (lf 11068316684945203691532)) (node (lf 1026930679425286276) (lf 8855220867485170778140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 1080963973643927606) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3227975) (lf 5460875833932270125068) (lf 13624254603)) (node (lf 7717953587) (lf 109956800512067) (lf 118759067680848) (lf 7717953587)) (node (lf 1663115) (lf 1080962874132037672) (lf 1663115) (lf 1663115)) (node (lf 139104396091597) (lf 9298122895628379537484) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5704687637) (lf 3178869) (lf 675618014800035854) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 1144052856904466556) (lf 1099008059235991632) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 864785694508711980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 1130511268005314572) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 139651063988240) (lf 9932767252) (lf 319523)) (node (lf 12953559213) (lf 100063611633680) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 963865985822670894) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 1130533261190987832) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 792723703497785352) (lf 10000343173)) (node (lf 130304812884133) (lf 819754099167117364) (lf 8560172045895129923620) (lf 130304812884133)) (node (lf 44535120453701) (lf 900805693018800156) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642281) (lf 9298059838636526469184) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017446539126980612) (lf 3211601) (lf 81373255860236) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 963882476215304259) (lf 9002893914660080746552) (lf 64324987297813)) (node (lf 100344827939107644646129676) (lf 1144019866924613672) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826572574823) (lf 1144052852273938516) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 712727) (lf 3441021) (lf 828759097989333006) (lf 712727)) (node (lf 8120639541) (lf 95660598951952) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 94566053740588) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461493) (lf 138000521658388) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99517413499013) (lf 107212853379100) (lf 9076536757075279380502) (lf 99517413499013)) (node (lf 8523341879) (lf 1144024264971190288) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 7896071253637961613364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054572732) (lf 138004682096720) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 1098975075229401096) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 900819985864613942) (lf 118758262374436) (lf 11142328850567594819598)) (node (lf 57730333810761) (lf 1144000075715477532) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 1080969471739166784) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973575) (lf 3359067) (lf 9076536751577721241612) (lf 1140973575)) (node (lf 9002857884217955877012) (lf 13087211604) (lf 8781713129760258621496) (lf 9002857884217955877012)) (node (lf 16040681615) (lf 139646433132584) (lf 16040681615) (lf 16040681615)) (node (lf 17114718443) (lf 1130484879457419272) (lf 17114718443) (lf 17114718443))) (node (node (lf 5973155863) (lf 94568939094032) (lf 7231799298206673846292) (lf 5973155863)) (node (lf 516139) (lf 900814488306286608) (lf 516139) (lf 516139)) (node (lf 5973401685) (lf 9371756733043346669614) (lf 5973401685) (lf 5973401685)) (node (lf 69826975260727) (lf 10067337238) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 819750800901554310) (lf 109962102112296) (lf 8707691947592964833302) (lf 819750800901554310)) (node (lf 175926223028280) (lf 131949449314320) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 963869282075836468) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 1130534364192292972) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1140924423) (lf 3522875) (lf 107761266884616) (lf 1140924423)) (node (lf 8781505959783715651750) (lf 105558753960000) (lf 9003056034351061729318) (lf 8781505959783715651750)) (node (lf 128107668906181) (lf 963864884028997672) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930605) (lf 963880279473832008) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1204243) (lf 3228009) (lf 1044912086343876620) (lf 1204243)) (node (lf 101717107957911) (lf 1144031964036055126) (lf 130855037943876) (lf 101717107957911)) (node (lf 1728595) (lf 9297942734051098345516) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 1130533257969762312) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1279072875734867980) (lf 13086916624) (lf 828759098391986196) (lf 1279072875734867980)) (node (lf 1400987) (lf 1144009971319816208) (lf 1400987) (lf 1400987)) (node (lf 12765696389844770111562) (lf 8855337970971087274030) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372058511608756486326) (lf 1130537658029604902) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10920940896786378440712) (lf 864785697394393132) (lf 9002983967960930648086) (lf 10920940896786378440712)) (node (lf 1613893) (lf 1144000075715117084) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 864791189650931766) (lf 15906676933) (lf 15906676933)) (node (lf 3162383) (lf 6789032397843495747592) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p38255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52ae1f886190a4e10aaa54c26927b14d46004801926a1529e00494a5802a04aa11dc23b04560e12a51d3a3113952860048015293f0b4c097549d80120054a45549b8ef21dec31393eea93323ac422489b91362242a4bc5d30dd1525629f8592a927523432454918c92523e214948da81223eaa45c183025552262e98740a90f0fbc2f78515081d109e1f88426a82f0fe423b9416a90b1c5c30185dca907145c20754818c065062a3fc3f726a151b6022818328791fde178946c863f23ac3fb431d863a0dc418f547d807a1df2a3dc5f70cb151e63a082a90d6d51b60cf946ca8ef0104a3ac06f011d200e4938802a8e7150c21d5471801a00240a5546f80120532a36c61100c60752a35c7170ef50b86242809085bb0b841b482dca8d34d0c0c95467885e153a9d0c07b2741519636c87d0a75b0f449d64153807a022c00980d2829f054c00a814ea8c70cd4a2f5461834a011c0e1545f868e0d046e1474b892e13923a2c7370e62316a35bc74b0b8a1d12359c6b70b861acaa2ec79f0b3a02d43e08687044a516e4a088579236215a729c7310e66394a051c4e909c6028c076485b911e216aa2cc60f0c91515e102825ca8ab026c06754538c061d0aa28c3cd062d513e2ed8024a89b041c0a6544b8b82170c37452cfa5964b3c37692cc9207220448154498bfe4e5244dc935113610a20dcc19d006608740dc5447820e04baa22c6650d69510e04d80ec8efb026c06947798ef217343be44c187921302a20c95310ff0d94447887e90eb24bc43a543f87ee181c210543d81360342490c9371241083e0d4820f0049508602d9420a8770ba40ea5439802e1772a1bc61d08530fc4214543587e2019c21549239222248aa19c2a5070950c6026812aa85f069c31585dc8fe720fc3f9542d821e14fc286542b8c5601b40f15429a8522e3c3978b86a8531cc43998bd29073022441c9427926e1fd2a12c83f11f5230e47588c2a847502445e542187e210a4044889b126a1fca4a3c9471292231a7a5c20d04f90ae67d082b91e95507e28d941d927e232e49788caa8371b9c07684e4a8330fdc24094178086107aa0ac5dd0f521c742c9541388fe194aa08c61f0ca9503e19983451bf950361da83d8925b24fc3ca87e98fd224b2206c3ef081910961f88424a81720dca04c9351135501e2c3859109a150160ce81b88f631e7c3d8540380d602323d7c79f0f5d4fe63d493f8a803190c5a753ff85920e129fec3ef0bca115420653fb845a0e129fcc7190b254fde2f284590c914fd610680a101d9035e083812a81ab035400580d6a7e71e9c3b887d4a7e30ef409e8192a7a30ed49e847c187321a1c3da45758f4e0f2c3ea8627074616943e08665025913061068289050512ee25d8575098124562ce867d12294fbe3d383cb0fad4fb629993eb91ae20ba9f4c5a90f8104b63d287bf0f821c5c2fe85dc812704b400681328123024c0048090a7cf01ac04847df809a106a3eec0070fbe1f7240bc92f102d4f961e887d2a7c717e420c53e18bce06e29efc1a7061207929eec3cf0fa54f6e2a0843aa7b3069c31281e2a7af169c0cc53d5855a0e129e9c2a506314f369e680eca7a30e3c1ee53cf809a04ba9e6c01b02994efe0b893bea7970f8462880b518254f262ff84c90841242e49a890aa78f181c027841ca78b052c00d80eca78724dc41c53c182120e12053c175014d0986132826107094efe2c9836f03154ef6314863104fd4eee2d193b9892e13429dbc6b905054ed631781e4821b04340a553b3820e052a9d8c5d30e854ebe1068282a75b1e9c37387d683cf069c31881e6902324444084909924e24229d5c5a50b4e314a9d4c7170e8121c62d184d08fdf1fbc43853a78b4a0ea49d2c7a50f814e8e49b8892a74318c40f248d39292234a429c93d10a5236e47688da91af1fa446b487791b623b443b4899913223ac41e539f873e4dfa9cec86d125e208a3e9c7a70fa54e6e3249399912624dc47e53978e620e543d953958cca1aba9c3d3870ded4e4e436892f127d4e46106827ea71f17043bb465d8ad2330a32dc65b0b8219729c6c82712854e2e054867126fd4e263138776a70f251c4a4891292331bdc3f5c7eb12314d9e1cb9366a70b4d0449c537987264de29c1c32106f20a1a9c0c1a903560e129bfc20d04914df624d8592a6f71e941d686ab0f854d4e3cf93528fe31fc443982f6a6f31e7c2d087310f654d561d99354a6ef1fac40580f8a6eb2214410c93d104120369ae83d88fdb1fb44065373871e0e2c695537185822214435c93d10d54dbe1fd83fd0b254db62808532a6d70b1c9b053698cfe08929b3c5a10cfe1ed29b2c2a526c14d8e1c7838d188d4d8610683a507094d7e2d0817ca6bb24ec442535b8fe2234c2995359876a0ecc6b0535784ba0d8c17b5355853a0bda9a9c5a10f654d46301841ea69f20dc41fc935107d4d3699f83de91df254c1ec888d8fde22323edc7db11de16fa42fc91b10bd4d2e12e891310bb252442e49158dee1ed448a893b927a24ea9a4c3b707ba4d1e0ca9345910620ae4a4882aa6872544419c8ed10654d064a48946a67f251c4a48882a67b0e341ee80b1111605fc413c7ed104d4cee058817f01f24ce6410893d100d0f861f08d3501662da21f0c0b101762f1a1efc3e106aa0f7a99bc32b07660f7a99ac49d09c5) (ReplayFast.packedGroup 6 0x16e632685b90c95556e860852921ad55662ff9534a46f48b492b81f1242d1e2e3c592370f0e48baaabc06f1279555624d80a6a7070f349c15553895e1032aa8c80110064e8c44f9501aa021032a91c0f1219d54863ec8890a99b00340a65499a7325172a42c88307b5520ea2e85e5007223f49d1840ea8c7127c273545d8bca191aa1fc6290875504ea1b93e1a93252ca9e6c4af27f94f160188517095e102a932c5ff08391e2e3c5879124c94e6e2c484e4a72f17e4a7b5369a76a44da9b3c4af006a17949cd93fca6ab09a499dc62b03c52526318843a927b188c21d49378b06139249ad36f2a4524563cf8914925f0e5c99d49298c4e5482493c39928b9246e027943e922301c49e2490580e24f3247cc39926d123de034808a91eb17d4a6648f387ee5212476c3d528c523ae0ce93e08f831e7c3e045758aea4fba474c5f928251ede3cf87b6836f06740db41bd833a06f20ddc19d037510261f7840888170fbc20548e7864a4d520ebc19f03ad10ae1f8842a83a7067c0e941d1833e07423e4c7a10f911f2e3d087ca91cb1e7c9b348cf8f3e4e5a3d9c79f0f6510b61f8842c8f6b1e7c3da47cd8f421f32447c459290520d644788349053223c414481d911e2072407c88f101d21964768864917323b446748ad91da22e2440c8ed1159206e476881a8ff722043fd47e791021f9a3f2c8eb0fc9228647588a08133246c04c48b7923622da455c91b1155213648d884c9017246c40548a9925e22a2436c92f10d9212e497884a90c724f4431484f927a213a459c93d1165198e4a4866290cf25244334873929221ca3f1c9110fc5238e48889289183249c460420b926e082a282c9350a091f6649a87d88cc7241433145bf91f216fa470c8f70b7d237e47a85be918b23cc2df457f91d215fa43ec8e30afd21ee472857e90cf237c2bf486591ce15fa431c8e10afd1416462850486cb21f41b2484f90f60d92151c86505451fee43382a28fc7218c151420b909e082a04cc7fb0131001e3f180068fc31f8400347d98fb2001a3f2c7e5000d1f9e3f38006aa9f174c35754d380c2534aaa6c06b29dd52ce03394b2837317b40dc542d87fa50b2a32c7a728c950de0339436a7d31e949f447df87ee1f7a9e4c3f727914f8e1fb93e2a7bf01dc9ef53ab8b464eaa089c17302251c8e3d48722842f06a410b47d18f4e1f423eac7a70fa91f5e3d387d683c7069c0f141e1834e07820c5c171031507260d281c8838b06940e241c7834a071a0efc1a703bd106e1fb841a88430fdc210466f8f5619ba3dfc7a50f7d1ef63d287bc8f771e943dd443b87f210ea158c1ab056114361fe850c838706940e147c38f4a1f0a9a9c39b26a510761fb841c88330fdc20c53b580ee4ed2a89c62d2a2552c603b94b0a9af01cca6b53f3879e4fca0f3c07b03cd4f1e1fb93c6a6f716a49bd554b80c2019c892552d86f20dcc18c47ff8ffe2242a35c4592a5950962dd86c8849b18b4186946a83ab18440cf942503a9091e123836b049955262c184e6aa8f11ec0485545808611dc0475543812a039aaa0c6dd0e19520e01c9482aa7f006c067542b8cca1ab29b2c06d0115132e2ff84ca84ef0a5c14c8273879a4d920f2c06d034e50ac315827304ee0792a9ec2b3025d54ee0368902908f220442354eb83e253aaa9cc03f280507960f2953785fa0e12a9ac49709a954ce034808caa63010c2409402aa5f199499a552d80724fdc9cc9482a84b509432453b5834e0c549da548da91a191aa95c5890aad54a60d3830b0c5e0782a93c49709c50b360d381e503c60bf41304133859a06140994903834e240a464c93d1191520e1f785e52905107e1fb841eaa4b4dd41eb551787e2545aa91d3f90b26043c2865521a92e1dd2207c3ef081d547e0cf81d4a9d7067c30894eaaa3b0ea41c2551b8c1e10a2a5ec1a7297954660748024aa2f14a421553a1834e0c549d054bd86124e82a47c60f291d240e31794bc8ff31fe44818646a7cb1b9c9f25515908e16fc44088f8a8e701e4a39551387f201e42a6843a883f013420f551182ee543e1ea8198920f24dc483550d892e164a3ffc9350ffd243e493890eaa17010c0464879929221e41b2550987d60a62a5fc623297d541e2e58654aa0b0e9416f55038e2e1dd2a80c5b9085153fe0709420a9fb069c9d054fb807e0232a78c09529e153e61cf8242a9ef0fdc20f54f5807e022aa78d4f1295553ce21494f181ce52be401889e9127224c49b8067295d53be01e808aa9db00f404654eb85ce0752a74c5890a9d132e1fb80490995539e186814ea9cb0b4c1a954e3861a0d42a70c3eb29b1537e24b84e68c37067c30d54dd8cbe1a2aa6dc18301a153660c18198a8e7188c1fc847928e5535e13393d8a933526445044cb899a1072262c4cb098a164aa5fc5f9297d4f6e1fc862108f24f6aa6ac6150d91534e30a8428a9a3060c02280d0a99f1c6c1c254cd8e061952a65c3eb052d23c649b88f10b7d53260d381e4a98f188c23a94c58bf21962a61c2d30e8d52be44e9436845701140c1809d0456033aa1dc5f9295d186e30d943aa983199435854bf88ea194aa5ec30b03c952ee1f7802f081d52be1fb94aea973522435654b7904220b2a5ac2150709509ea138892a95f0134a5754b3833e18740ea54b18c4a4f7aa57c47f083d52b60c1804501ad)) (q (ReplayFast.packedGroup 6 0xc34ac690dea4b349343c8922aa48b1e4491c5135895a4ff2892c64b09f1242e485921508f6485a485c6cb00d6067c02f890b08f6569c926490b80be067c92b958d21ad1b2e365847b24891b2e9258477247909363e2889112161b2a09cc13524a611dc91f87910f0e1e34126922881ff024421e925501fe121423e848302724494897912d2256552c30e9259222614a4215889d27460564887803f011600540af9129226a53848515135806a521ca4f9134a4b35534ad190a3004e00fc257910f0a2e224c2055171a86e508c27b4139812203fc241847d090a10f492a8139242a485c909806126ce46c42948427113e2304ad090cd02be056490894e122d104e604880ff090a10f492a8139286e227444f93a3118255ccacc95a121ae00f4a77954d002600548db9579291645c4ab580390e0610342f59258aad745c4ab5803907d6103414c85eb2aed5686078864cab334954048843d2ae650dc44f88c1113a4e8c30e95992b4203c4ad8803f01160054a4590e0ab634954048843d286e22749d1889f118255cc30e95992b4203c4ac8959d02b245eaad0d2550122121431a843d00fa1934ad0803f01160054a4595afa182556c0af884b2b570fac86855a18122121431a843d00fa4954ac8959d0a5253560af94d52ad556768ac80390a2e102c25084ad02a608f48dd5591ab224f12accc8a3108e227c460889d2746017c035954d2b4600340138151290e0b8c0eb82552b2603c486e90db0bee565e3809410ab27193487053c5a1824f148ac55738122495424184852aca03c4869803d29de553400a91b3291655caab2c0910906121491e863500fa4d9c8d9852902be48a4a6ac3eb10954d9e03594cca48717dc3108654a48312bc28b90b28273024407f847d090a492c09c803d2a9a46d4a77801502b2566291dc70109d148de24b84ce8273024407f847d090648ec1f784852496017c0cf8635087a01f492a90d501e2025401a84af246e49041f58323236a495442584f7117e04e43ee5241a36a057c9155237806a017c0cf806b2b4600fc8b785172b2503fe07f91388b770f3c1c240ffab2e48dc048843d24aa569492983f100c2486c0cf9565286e03fc44e88a301e24e8c42385bb247e436401e954d29de46e4009801522da498411e80cf030645cc01c81010fba03740eb82e305ce48bc1f58350a2db12b42f5840d007256822ddd21b286e502447d88a3108e227c48795652b0645b4aa6936724720fac2dd85e50c8a1bac14c823d24d116ee920823d05320a4437586ff049e191492185bb29a945b607890e081ff03fc933464d895e13da07fc43d24a603fca1b940911f6228c423889d27465594ac1936724720fac32695ab033246cc8b6818300724562326c43d2b56193207fd4371146211c44e9565033e01841f8806b2a9a03fcace55ad85c60d42ad5c13f17b156a609b9520ab4f563486a55a58902497a8b6d1b323764ff411e84a102a503fe9d1805f033e05340a7944d01fe0b8c0eb80e30fba45b48698039216545b69e6803122d94d9e02f936729d646ca927c4a1095a054c11e924eaa430fbc02f819f2a414d9e2f281f10c9223f447d93a326ce4f3403594ef21c1568e035808aab2f48dcacb55a1a91645ca425cb4d17560804425959f910e0f7aacec06b29de436404a814d289a03fc8b980310fcd566e2d287baab33522c8b755978ab2563e49b85b6ab0717843798644a6cf017c41f940929d650dc8da5237a43644e40cf809108ee01bc23d925500be48dc9b39257247a0fbca7790d7012a4f3401a958d112246dc09b87d8a6cf0244037843d24aa4d9cac194f500de53bc02f819f2b1e46e48b9959921b1563e308958eab230564859558fab0a17941f5958eab0b223cac2558fa74623f432286eb053206649eb83ab031502f605e90d8ab1b0fbc04a93cd006a56344485367812211dc037847b2b06563a91bd36700be067c048847700de11ec21e9255246e5644acd94ef21b202f4acb91b8817b12bc01a809501e20fbcac9958d0a2e1ff48b980bd007e05dc06b559387de0254257958d2b25566e0f89238ab3300e404a84af2b2948c611e9230ab2348fc0f89228a6cf024423b806f08f610f492a94ef2b22495c91e90d70c224d9aac8c06f29de017c0cf95832b1e56448dc90d92b2f025401a84af2b2a53d48b9559587de040428b87d92b272244205559180de18449fb946b11fa4e8c9e694f52165563ea7a9573236556363ec80ff0299562e8d9958982b245b2ac3c15f237156169e690b2ab0701bca66d4cd011556060b2910ea48b120491d424da366491c1269244aaff060c049548d88521bc4a46557d908a2284a1b9252aaf7168c2675579894212b40699577847a4962a90c095006a54823ffc0e70ffe102aab5d56b22d605649165575a36a46cc8608061012a12bcaa8d55101cd55ce8b681592479226e91790d1113648a2ab8c5e30f1e19229e6c035279955be2f7840eaadb04fc09e8e0c90032004073556b82ae057c8b847e18fc2039aab4c0432acf17e420e55658c2218749265563854a0b62ab0c04328e946f62fc85f7236646f401c9486a37f46dc29391be813f027c068555f8c42540aa90d52127991f8640187e0913700d49e6860f1135557603693548c9b43048dc91b52366183c030803511364f32325c8c11129) (q (ReplayFast.packedGroup 6 0x7223e4d4410f91200e30381c689b308dc0e344d387d60a42213c041038510969e181ba8817010404541e5807654f40dd41518c2207cc0e940e789a6160c26c40bd84f24cea013d4992799000e04880bd0006009c896806d01ce444c23d912f011600fc0ac910e81cf11eca5e912900da039c8974027800602f40368091087a4954045800d004e010c01e803f2256428c88784af224e4d54899861502a244c4242912f0a2e102c4489409084a079429393692225054630a86f10bca4f3444893a3281223f4214864500ca444c9da8151226e0c243c4912883cb0194a8b413991c6225a073d4f52b01000e05e806d012210f492a8139090a11f4312848303c6093ca77800301e2548ca7a808b21aa434c86b90cd2166009c30a94d30a2e227444f93a3121e102c20784f12849000e05e813900da53bc31281e3049e0244241847d090a10f492a916b00c245b486d884b0006435c04a84af006a5542001c06d0c4a078c12794ef10960184485955b21823c447898427113a227c9d1880301ce056400190b3290e43740af90d105a607941f383529217018404a803501ce55d44018529113e109a425c0611216212ca578426a2db45ac0309255017a04e403694ef0c4a078c12780910906121421e94b1276a45b486b925d012a1864a79516da2da51348b790d122e30594859516f80c2025401a80e70ffe200c28b889f295645e28b6c06121a653c4923516b817a04e4048847d00da13a4a54921ea1b7024409c90d988fa13a2485d23d0a5246ca3ffc095095e1ffa45ec3c707d9223e01a84af09f222fc45e93a328125402365c4cd084104e69138139084602f4036935509d1193615282d683af18bc0f14139812204e423d85590c9a1b2c05e843d24aa487c036935529de494486a86f101e2075a09cc139244d212e8d990d300ba550a3c8c2150bb91e2e2c484e684ef125c24f94da827304e41f5824da7ae16da09cc0bd00da495409c827701e2242c05e806d29ea4d54048925524b211dc31881e3049e093486c4277827202f403694f526aa024492a8277017a01b4048925524b21e2c23b86312742078c127916f049b1e443c69233245245ac425860b0de209344474139817a01b492a90db01e204e4485d4ef21ad04e692a90db01e204e448550d9a9de4362485c0bd24aa03c403694ef2182057c8684139817a01b4a7a8091087a4954aa690cd21aa4364859860b0de2242c44785e50271436e05e809124aa436c13bc6cb0c9a09dc92550dba2da45bc05e806d26aa13a405e806d26aa024421e9255121653bc9b2803f2b0a225446095a121b6182c2f286f10c8a23f49d1888f22f545beac3922ea2db02f403694cca2d3164427251598c1e1794a4850e18b961ab2866c06d26aa53bc86d490b812211dc924409d8cda027410b48a3842a083435a484b8f16540c91a464d8c9a4934242924a8c9b11ec23e925684ef01b421e847b24424d54a77925b21ae1bc40ebd3cd095e449209cd3990c8902f605e922681ff187c2fa86fd0ca903762fa8654817b44e4048843d24aa02f4242847d0906037490a9217242601849b391b10a52109c44f88c12b42433401e94ef002a0564a45916881bb024405e848524be0244241847d087a495406e861d286e227445193a3108e03fc078813903ae193401f808b002a48eca458f131e2243040af827721a1193630e9437113a4e8c451884701e2075c44f88c10c9a1bac38184f5095a45d40ac91ba8c9b1874a1b889d2746228c42380f103ae1934ace815f02b245ac79e8f3b04ef0fac1a8827706a519360789437113a4e8cac841d780be01acaa695a3001a009c0a8948705c643740eb85f704aa565c86d4139a1a655348d9815f24525384ac440ff81ba4954048843d286e22749d1889f1182121431a807d2aca1934425917109f61284ad786eb007a53bc07f801329b503fe048848308fa121431a843d00fa495407f813929aa5672425d54d2b2504e629491bf22b218848de865481ff49549e28529126e4ee45e1924117990376048847d24a502f607f80bd24364954048843d286e227444f93a31182037409c9257090248fcad090d9007a53bc009801522da498411e8153019e12840cb84f50dd60a6209cc43d24aa50dc45188470c3a018409c83eb06a20b8ca0981d70c7e093c14895a5109608f4924890b095a49a2485c89f118213d244dc23d0e09212ea1b889f118243849244139887a4d9ca1b88a3108e22749d18061238253ac9168481113648a401e94ef002a04e49fe8039291645aa09cc4a1095a48c40a940dd81224954211807d0ab2121c02195a301ba46e4294815f245e0fac42580f102b24364a70917281bb1e3492283eb06a647040ac917b05a649aa05ed21b24aa024407f80bd02720374926847b24ad0376365843d121611ec8da91b724560facad680dd22de5384ad490d481bb18441f7805f033e040401c952121aa493c9fe8891112a20fc3ec88c12a3e075c31f80dd09f146de02f957d29d5242e8db924b00de53bcad490d68273553448540bd80be067c048843d24aa04e4926806f08ee53bc045923f21b202f4013803f012a12bc8dc959522e504e692a80910272494c21e806f08ee53bc045803f2b16561444a88c121c3568487050df80de022a09cc78700be067c035954d2b4604e40068151248a) (ReplayFast.packedGroup 6 0x1cc9aa9622ac57583c63e80b117e958a62d98194ac4f18b421d56258bc207cc32356238b221f6427156218b220244b0fc47b09c558762d0839b0f69586e0a287611eb53cce9a283da8fb301ec3ec43e187c22cda785cf0b1e6603bc0788ef29e673b540798f209e173b6478580f51e6558660b88198ac2f16cc927934327e1195e2fa86569e1f04f40588f0eac2b00fc098561387f2138aaeac11f2ba958465da8b2d01762d7ab07cb21169202ec59e560d80865542a1bc5b3286d4ec69d886ae96af02ec5ab560b8ba61ad28d8c05b236158262c884e28857016c21556078c1a1e1c324560582e605c4095544f82e605d42ec944e908b172c35a442d908a2284216560388fe1962b00cb5f181202cc69055ff9816046c69755fd8bee194a892d125081957ee1849470abf305d40764fa7876e0f6a78ecfa7096212b478e4fa79e4212d47d349638166258aafbc13f0321225e318807b112d57d605d817e8d1f1a3c34d85dcabe70f6c43a88868cd71eac3358592abe3084c14155ef87ee0fec26755ed8d321a342ee55eb8e7a1cfc2ee55e9810603f2af3c5cd0b821d1aaf2c60322de53dcaf1c0c90315089e2c485528447089c1ac8222abc34d0441583c52b52065435c80d909d554aea9584eaabbf0e5c058817eabbb4bc484584452609419e21f845720cd576e22b8455212d576697a907f08c64beaaebc5c10b961ad4384554d8f3e5532aeac5990e6e1edca0e95ccaba745d427255d18a0214c2ae7c3af0f7d5736280855f0a3d56162d69584a8f351e416b55cb8716561a161c0750aad0a161b182c285030a141b98280ab931b6cae2554daa9a1ed24a6c7cb129a52f619c94bcab8f22342bf557d8eae55f2ae2c3d10fad4cfe99f87caab871cc43998e78ab8316949d241e18c5e0782adfc205124d56f62848112ab7702d488455b987464e92adbc63f199556d62c08552ab6701cc0ef55b1a9fa13a2ad7d51312920c62ad6c6c32b530f142d987cc867b0e440d7833d0589029e24f80a6ab4f0e641cb8c46ab4b18040e354ab822a52aaad0c7bf274a48562fe92150d61525e2e69496ab3b16743da5599a2ea15baacbc11f235d56563ca894d0f954ede06c93b6ab27218412e559180ee077a0e2c601038956363d0879f1d1d21864198860ab17073412b5589812218fc0419096ab0f08141125585875e4e923e0c59d0f8121561c59579110a0f641af835d044a0b044368854aaf3214c4359578ab030ffc08a851caafb14042ae8532aaf308941b182c0a98317f4a6055778aee147aabac7e511c155ce34e86910bb953862d794e0aadf0ee43e5556b8cca17f4356556589e21bdaaadc94524b5555e1ca87370f65236e46d8532928f14042ae87570a3e251c3e555018b4a0eb41e793a50faa1f5c34a9500a49b16c41e28757249a496aa8bc3ad2a2d554e36187ccaaa317fca7b554d90ca250a3cbc74d0c6a1e5aaa5c80d0f651fbe3f788d0a49f16cc927524b8b321e5492587b2aa8719f41ec953da6ba1ed2a91c5a50f7d22b645684b6aa4318fc3cc5393872a4e4c3d9551d90ea20baa8bc5a52919540e31581e0aa03189c09654f383d649c2a78c82911a124ce4468932a9d724ec3d954e18eae1f2aa6dc24329ab18040e454d38c7e1beaa66c39b0b4219c43da54bd8e661e52a57c4370bb952ae39282daa953073417a523b8b8a48eaa4cc0e1222d524639787311b95523635093a4a4b31d64927872f0ad24962a45c2d30d6d4e1e9c387cca88322cc25e5437878a1f2ca12d34303294f169fc8746a76b1d643b08ec0a74304640be5393a7260b029b4c379048949861b98244a4bf166439787b2a4bb15e425e525b8e5e4d4a635c68718d549663ca894d8fd2253292bc8cb0a35494e3b087caa4a3050417b524f877e1d643e5516ba2d612da923d247097106060918180a49b4e143e5524b8fd224fa923c8b71049236e46d8950915b22b44a152458c0a0712920c93f0fd21e6a91fc821102948f60269264a477174c35652338096070a8e2c1350e9a0c6a824c687221140c62fd81c4a057202c4184065879a54dc143405780ae40c40338065205540c602b904900c640c202bc05700b2016c8e252318bf648be02081c6a45b11f4aab522b8c3a074a914c7470e820a94a8e52218cda0e128dfc4f1237d487e28c956e817b01cc05e5217856606ea90ac5d30e8d484e2fd9410a37f224c206512f809644ba0f2c5f303c9225e303804f112d46f6025860505aa07228ddc049083546e623994f6a36f11cc20d51b58c0610828d9c5010afd46c63078451005a179c3fc466d8cda085a8bdc3cf0fa9170e2e985c30e8d45e6303804f29ed1fe63fc8088a2eb14ec2c951738c1652328b7c04d28fd45b625e916b916e21ea3fec5f90ff944de26e8592a267060ca2a512f8bf644b616781c8a2270aec889512b8be61032889c5f10375443e2228428a1bb17ccaa950db8c46195a86ac2a50635433602493968fe701ec16646178c2e0164079825501121fcc0e950c18c4608d623c8658845308d416685c10392071c163822904c20e1418181de846b08d416581c28ffb11d420e47d98c62078a05fc7d90ffa02fa859c40d2732191a789c06305ce547a212c42511f93c4615283cd0635242e2fd81c6913f17cca028899081d225ea6481e3039209cc0e3484b8c0e)))) (q (q (ReplayFast.packedGroup 6 0x16ccb2b5253877e494a3cbc39b0f2d599e2d19534a25700ec895522b80ce48aaaabc5992aad487e01c921eaccb01aca265663809a46e2b1dc6032c7558de1fc96369007013c401566187465702ae7c5ad2b9d55a62419568929301ec4a4565f878a20ac9a085b32cae064c3a681350aa557d62cf95f4acbb167c1ed93752be9596e9e384cb048559664a2888d27a1595e1e287caa9570e6c2d08821127605f4a559352acab166408d839b02f9494e2d79252a67f16bc1dc8757267e5932b29c38b07ad579620c85ab2bc959462cd95deac8f167cb23564f8c5a151c21d5559aab21342b26c34507bd4d5e1de8333027a063c418882f10be21d49ab53ed8b4616da9b4d3ed032548f60ca902b01f547e627385830b6d47ae2d8813f0325474606c8194a39f0e949b482d89eab0e3c92f47978b4205fa254cf5509520f2c1e88d6b174a03841e78dfd07620d9c9d28e3f027a063c4168831105e24ec40588170fd216dc2ac8e371c7a1664a07872f02d6045408d8c39031602a43cb8e3b01f21ebc379879a8f2f1b64a3287970e0946ce27880f8a18f020c6594f5587960f446b58ba501c20f3c6fe83b10b2a169c2d185a5187238d471f80b3073605fc40f882b14ef04f40c744a987962e9433891cf1c6a12a42ca85a70b4a30e471f80b3073629ce0bf889f905225143da44b38b3e02cc07c8805100e20ac459925d032912a625483cb239e38d41e88d6b174a03841e78dfd07620d9c09e818f106220bc405881701f202a40598c390316045471e940f02d615a471b44a9895247441e591cf1c6a2e941e78dfd14ee29cc1e884f11c7651942db8e3d0a8215143b3876d014613a499a85dd2bda38dc004869d0bfa38fc09e8d170efa1cbc05a90c689530f2c8e78e3507a235ac5d280e1079e37f41d88e390b6205140ca882f11ae12a42788e3b28ca16dc3a685590a66140471b44a98796473c1d883d11ad62e940708e390b620654418880b106a0f3c6fe814506ce053c0cc8f551c6a03ec07c91cb0052020c05480b50316345c91e823923d6495425484b32366227a8e8c3cb239e38d41e88d6b174a03841e78dfd07620dd41b387a70d721b7c36c87cf0dc638ec27891d11c7216c40a28195106220bc405885f102e03e412f80a9016630e40c5814f022a16dc8fd855905d205aa8e8cba51c6a38ec2788d6b01c237f48e8859309be0a5c8a051d194ee29cc2c485071c6e17742fe87bf1c7e16dca4a8e3d027a1cbc8fc51cf87960f446b583cf1bfa29dc53983b106ea1e9c24b85a30b265934aa893b92c861ae436f86d90f9e1b8c2db964f1c72141ca4a81990bba38f409e80cd0bea17f414a91cf23a21e048e9564f974a03842d881951062217c12e82051a2e03340cc5643ac86139ab26c5a3092e0f441ba87a70016002407684e70e9650fcae985b6ac970134aa856498d564fa2b23c0b302fd590ea21807509c51b6e1e886db0fa513261b183b307ae0b9412b42fb898613242c942f985f60d7417c487b86b621ea0a8c05902a107969e181e4ac77013421054178bf2505a89dd127227607ac80856358a821de2a5cc5fd2971588e30687810c91588615f81baac0b019c8b95507a7463ceaa1cc519057e32724f0c17302ea27844ef80249f3717cc7cd540780d213927cdc03b1f354d3e01d85f328093e7600c94389f37103444c94049f17047c08d8b269eef4d3c47546cb8bfe01243654f6b823e06ea79dc5e5081923d647a8f969dbb011c7b548f59fc63b7479d8f791eee17d411c963f1e82011c38188f50b96501c3584f798bea1c0c7b3c6250ca93d8e025963e9e83013cb1f4f3b9e763c1a76ecfe32c5a3cec76e8f411ef23e2a7a0cee92c0a3bea76ecf3b1ec658fc0258f411dd23b740b28ef69e833d047e481671f393d060fd8f4102c63e6a7b1cf3b0b22161cb168f630c0258fc11c8047009e13447b38ee32c4658827b3c7032a0e590a771cf671df63b8c0f88ee8ac4316447b1963f001258d27b1d62d1e76164477096232c423ba4b028f631df5588679d962d1dc2588c2c896211ec63e2ab10cf3b2c5a3b84b1185911ef23d8e32b847909c93b867b18ee11dc607a47744f779ee207ac7c04f6d9eda58ec77d4f67ac42591a7b1cf6703ea07bc7b14f679eee07ac7b34f8b9f3a07e47b34f7983f63e2a7b6d6491ef207ac7b6564983e607e47b156479f3a07cc7bb563b9dc607b4770562183f607bc7bc560583ee07ec7704f8b9df607d47b646578e06189432b4f6b8c0209040e34f3b9e7601ac0b98587029a02447a2c56d0b6d3ceeb028f3b1e8a3d4e2c385b69e8b3e5c38184850cb53ceeb1d8f8b00823cec7a28f9d1eda07a47bc4f459e8a07dc0f88f629e8b3d9c0f68f769e773e5caae8f451e763d4c7a081592c423e6a79dcf972aba01040fb8f3b2c4205947b54f459eae3d140ab8f9c9f1758ecb238f9d1f1659147b681e926ca3de2b23cf972c765914b2381f703da4d947bb56479ece07c49b28f62ac8b0104b1f56438e0617d435856418e06436e2fa90daac7758ecb0c563f84725692b02c03f2c0958f601f812aac770fac7cb49a9935202c44fc5639a69e5012b1bc17302ea069c03d8024ac6b4d54273483990725012b19c59102ea03b413784e2ac6316440b8858702ea03540678049099d58be06c84e4ac5b0facb0c562384ce) (q (ReplayFast.packedGroup 6 0x46c2b48522aaef207c4119341119655dc3e657cf89e603f2be6c63d0df55db608d976caf970d1c0b657c98fb213a2be3c62d0eed5e160e59784af8b020c07080f6a83b0f0442e975104b914ce3ae85010aba14ca826c8292839411e1e59704a07b411c81e81f720995f0e27386d50bba1a3c30184ceaf8303d480957bf903e0f0c41596aaaf7b15dcbddc8c90a3d5ee63509584af6f1d74bdac50126d316c49b457978dbe5e5abd9d33901f948fe91f816eaf5b166cbd657a1a8860024a1e5749a9de00f4ba454f3a9fa13aa911d7a1244653cc82d57a1af4207cc0fc920eaf63020c0ff57af8b360e34bd6c11b02f9246648c8888af5703bc82857a98eb21e5216ac3a505aa09040c557a787920fb2930d26107d95dee041977aaf4b53bcbd1d06324e607ac91357a1a07e07b4822579f82365732bcec3c905120fb2b9fc3a5037e5cfaa52d4f5007e5292bcdc62b0dd15e663eb87d50dbe1dbabcbc6e32bd55d6e310975b0eed12ce27884b2af2b02cc0bd57938b321ebabc8c39b2c8d5e3e35c95a8ad235a4441744a7894e146a9afc39b26bd5e3621884e8af1704f489156c5aae65b142ee57898a024da2a34c3c50b6651a4ad4578788864202ba6c3c52e995e161528316af0702142b5816caf033d840aa8f4eaeff418c8c2815523a95df60ac91d494e70e6c2d08a72aef70734822577982b240a2a0ec9450f6d429ea0e87aea023404485380f522813e167738f8503f63e32bbbd0111ffa03c482b47c980d6052a172c2e50f915dd621784e2ae535ca482757738cbe24243455015a01a404c0fb90149033202c40c575f8b42595408d975eaee301a4bb5808aaedf18843bb576d87364d7caadc8292ab55dae00580ecaed318f437c57678f2e4ce407b57658b620f14929814528d15d8e1e09744aec35d7496e575fa9e25732baed75503e207bc84b575b8b8a1952bacc873103d1f261dd82e904a21f22babc943104e5952baad277209e07d490d5753a5aa48040ad9092923b03ec37c880f12395d4635c87d6ae9f01c49fa574d841a09f49c880d90d724d0cb1451cf8382473aba5c06d29915d2600980d0ae8f10f432457458d865aac9a1d3432b515a06b408944ae87020c8315741a8e2568ab9fc0c704854db62af936cae7b04f417b573b8d720972b9cc3cf2e095caea81972aae6f16cc9f857358b3a12c43da573380ee54aab98c0cd0b5654d2b97d39b0aa15cb607080faae57079cad984e8ae53410c0f69096ae4f020c83956238766588ab92c1410ec20be2b91c38f0f655c863b887d2ae3f1b0cac9571d91060f7ab7ec6b92df95c6e0548178ae3354940bc571786b20f5ab8ac0d9031d5c4eb6996aaadef19c411255cbab960e2c42996f6ae23180416f570f81c24512b86c42f09115c2eb6b9646ae134dbc09657078e9a4f92b82c6d90fad5c0e34f93e8ae031a8c12256ff871a591ab7ec0d929bd5bee36c9642adf310bc2744435886a15528e2d657238a064ab7bc88507b95bd60d596c2a76f56a49db9628ade712d495c56f18f5608441c242ed905621741768878ad5716ccb5556bbad7603eab60c0cd2d815bbe1bc82daa6ef4ddc41856ed87820652b75c93b0f6954660759518add316841cd96e902f9492e39785692495578e09495e2ad1b03841e0968cadd34e349a956e7ab965b9642b8824adc7510c004877cadc30c6cb6fc07703c55b763a082daadb7049c0948024adb34d140c756d7a6ea0f72b6ad1eb2da74d141ee56d1876e0d1479991eaad9f03840c756cd8a1a164a1bfc37906d60dfc3c856cb86f20dac16c56c985521c8ab63c04b038d5b1624e866ead870a9c0125361874a4d849c082a90bb90bb612b82ed031d227e1cc85a1113e59d2b60c5ab03155afe76e82dead7b1c9416f5691902e05b23b7c76f2d215aee3f6888aad7309fcb5982828937126424d8216ad6f161c2c8963109a91e469c0879107090bd614d837905ea072c14356b5808e242a299c1410a655ace03994c8ad63011406956afa6ea0f7ab56c2a907095aae0708194ad5305140c756a78b8a17043bd5671ace20b7a41dc9091075584e1fd9612ad2f0e94b4b56a59e664fc2b51c29925615a8638e85dcad3f01b40ef569d81e243ba9b5c20d074a3e5c9b58242ad370d8c12c56998142085ab4bc2452d2b0b1c1c256938b3219fc3da56918ed21772b47c6d90e0959b6343966cad1b16c40ca568b876e0652b44c6b90ded5a1e1d580cd04915a160708a76ad070e3c3e08927128a0d7cb40c88d07b959fe442964c89b3011c26c567d828a59ee2d88192acf32514b3bc88d2c99567633e959caceb1684aef48e591ca16849c695deace70d041ef567186f2092a394c72911e159be123824b041a0a5ab36c0b5044959ae12e885d1105589636786d50bb957a605a95e88daf10bc2aa46d18da21b5c2ee562386560f5a8dfc4f3237d588621f948e911f10fc447560588925812b01c6112c491fce31887f2a2e711248b9402788aa009a8acc44322b1579630195e4aaa70f0caa95559892e55622f1c5e32c4517c62f89620a21f016c88755d5872a5752afbc5b12bed4e862fc9602a3630e4c9d04277808a09da86ec1f923611e8e038814c806700cc86e46638f46198a282c3f50a090a8e0d182a28ff7068c3fd47e383461f8a105c1a1041559a61cb95f4acaf) (ReplayFast.packedGroup 6 0x2032c7cc93b0f8163de2c484eaa30745fc82c816123055b7616d87172db94a1e8e6905902aa460a8bfd28720a2058c8bf58f587160e3c5b556bbad760f7ab6ed8012db963ce1998b9284a30f0412858f1acd24dd4c0348ef877223bca7055f581761a04afa58ef878247aaa60d5cf29825612c76c803038a5184073586f8b0e61bc47a58eb82d6204c40a887310420bdc1ab97acb1d3158cc4bc13f300a47aaaa9c733312d4e16aa993852b390bce2cf91b084a320ac4398879031e094417958e7867e024c8c758e582e216b4b8458ad877a62b2c71c6712e6163861e587d4b1bf4b4487b80f520e544c6c4a91310bb95dae034976b01191d263028748b1bb03bc882522180360aac91058db8de64a9a473c3b311cd636601e943cad43006c00a80eca2934dbcb50859289670f0407084b2a2633e7400f80eca02b40540fd9130a25344a48a481f92029635e2708486b1ab06ac0108017029a0c82922d245038a1eea38fc71f056154761de951c83030e4c0c0569b84e20c820c0c59b030152a60e683312d3652a2c69c5fd0e915b061d596c0b1a307cc93958cf86a64a42c66c0b32f66591ac65c077021963260f6908ab18f038491e56ab87865aaac62c65524454e2e1e6938ab14b6294a7a47b1aab21aba15ad5e70f7d086e1c8821b05760ad43d858c3a48a07143de58c1a9ea00fcc5258bf84aa49cac5ec389058162ee08593ceaa2b012c12141d1833e54540e858b9847a0a52c5bc38907b962d61c787b4b16701243be58b18a0e164aa0ac62d282962be27780fcb15b20bc43a973cb15715ac0b758a9840a0e4442758a78d465a1ab9ec29d064e5cf2c52c015025d206e40d82c0afd70f14bf558a3864e0b02c50c00b003604bac4fc0c70315627649d959cafcb20b4418884f10be0a6cbf28256ac930eb4b24589b875a0e12473c32511cd626630086acb12f0e4cc259856b12b007400b80ec8d831b0431b86f8b1270c9c17b58918e665732c47d39d2361614e1cd985284bf0a241e4839f04bd60a61e29828b11b0ab418c58178772605ac45c50b0e45622683190ef01ea4a9ac43c7a9055e0e12c42c01b001a0342c41c01b01a14ede4159341276d4e4e39b8599023e4e4ac40c38930ed61fe1c683dcb0fb10bc247570b871a5c2ac3dc3952b3961e6c2b938d2aad612e091984ab0c36184441587787720ce41ed58758d3e1eeac38c82b268258a4ad480d930e161ce24b826909cd61c635c8286b0df19c4adc5721879e5c82c01c1230e660b02bedc6230bb95bae2d4869f2a695b9624b97daabeb561cb7295f4abe7220cb295349a7a24d2444285712dd521fec01882284eb09bc14a40a184ea0282437d5f330b5206e40d886e8fcf045c09087e68f6321fc4a287b0a76317f49d8586d840a5072c35c60130b961a6187827cb0cf08349bf9865848a618e02381c98bf60722c30c82b2c51617e0fc9288b0bb01040e4538b90564d048e28379276d097e106938b129620b49db425b84be0d7c12d513183ea44c2af9c829128a4de2473d5f311cd616e2d091b0b0b31894b5958578726166c091817cb0ab0ecc1ed538b87361684410893b27154ede1e293b6b0a75e449c6959cacfb0ef4b3e538b8f2e4e2c3da585183f24b72425c04f109554760a285b105ee54740c957a7851a5e9ac27c013042d61362fb8742b0974e7416048279286209c8d85849801a0054045584781c25d9a826c5a1073641343cb5845803a003c0685843808e011416b57e9afd2220a8a3d0f320d203bc8a357ab8716088289fd0e72f5644fac20c5e7037560fe1c58224b07b199c275583b827a47528a6d14d21fa03bc84440d781ae604ac1cc2db00960b62c1bc7e9105d60d6009800901a560ce00f8011019d60c62d983c5032558a61e29628b05f193c218848ab05b604c02082d6b05710f4895524fa682493ac14c3db268a5cdaa79d4f3050d609e36e94deb04b07c482758238bf617dc16e5821885e5cbac0fc5fd0d6940ae815818eab6356c4140581d8ba6172c3bd581b902e20bac0cc5fd0d5d605e47787ccabe3084c053427f8352069c13f545baa3257c247cc3990cfe23e4a2d87b0b02b4a2c90e821d21cd5096ad483c50b665092c09c2d73002071ac08c6010d5d603e1ce97a6a96b1eaca5a46e18dc21b942ee55f1850257c40ec802485df0efc2d9965705de064ab56c7a92d595dde022804705b919b6141827d0c5718aca6440a1814219b2874d4ef007a004c0675011aeee404407780f321d1578e2d583a72bc56036a7a94ef03154e3e38b938f0e8149463ae9250b01714242c95809822a05bac03c38b07b960164179803902e05aaa57c4e709d21274a5748db8b5e1d84929855f0a02050446d51c58b660f1441593412389600616b860505b55ffe36c84972c855ff63a68556aff7127435a57f98ff616fabe1c49709ce1b3cbe1436586ca5aaabc4c5b10abe5e22bfbc2052e3f0f04070971e8f6f167433e87b6ae3f5c7cb55436590660d92bfac39924bd5fce2b384010a3615f425b57f1810640ac07b57ef821604aabf6c01b02555faea708951106647aabf4d3412cad5f9eb728224afcb072c18c57e38c024e52bf0c3b907b95f7e038814aafbb0d1c041816eafb754d426797d980925152bebc3dd26ea5eb2bead44300125152be8c59b2fa15f4e256912aafa3))) (q (ReplayFast.packedGroup 6 0x69476e86011e4a177432786aca95b04541b78585015212bc0c58ccf02362fd27f3d99f33063c6c30794ad095e009c66786f10a323e4c7f3999d1fc152b678d999f3306183ca3b8f290a32333ca4184f11695517630786f328b93ca67f08edd1e513c6e78d8fc69eff08dc0a94f59806a668278dcf4f1efe12b42578f591e35501e2fd94071e4d3d6602585fb1eb23b74a03c4d91f1d3d66793963f1e2d3c6e25784ad237a501ccc780911eb23c6c7948f251dae1e3c02d962133213d6676e8f9f1dfe056ca568f58b31f12b4a03804b0846122ccc798490255663e25791bd0096022c02981831e363ca4792878f22b16296a778f26a80f46f421194770f4a44b416786011fc2501ccdd4f7f9e9e667c21194771982333c7bf912f280f62942454f7fb33e1e9466b8f7f0e5e33527d0c58f280e022a7bfcf4f333e1e94a3b91bd0f563dfc7eb860f1f423f8476e86010d5a3ca437580269f43179430786f30c8e23f447d93a32812663a7bfcfa113ce1eac3d4837706fa06942fd85dd0c4a188418c8f7f1fda0ba465459838c0a660acdec7a90f4e18bc1858776b36322749d199b0b37366e432359bb9996330c39b8c98b14b010416798a4af371eac3d382692f3566e678481f31f0566c67f88faf33623d3a896c04b2259669e7ee87811fe1660e3d487a50e8126664cc867d12f151decc19477087a669accfc58f0b0a134476e84ceb303163c2c28f4133021352a3bd477087a667acdac2e9195d51decda845508ba10f4a3b8ef4b36b66dccda8efd087a51dacdbc1a50bf65f6acdac4571f75666e3d487a70c5a666aca3c02f2269241e3d587a907f2651a394c9070e521a22cd9c7a90f4e18bc3ba59af8f521e9ccd757c78f521e9cbe359b18886487acd7c62d0a821dd2a5dc78d27ed1d262f2845d29750b463d487a505a21d22ccec6ff333966b63d487a70eea1ddc29282e3334966aea078e11065638f2cd4c7571fe5669e8bc89231f6966969f09434afb71eac3d483f92fb5668e02382370ef9523e228805b291d00a601480f50111668625a840cb33f45e47d7599d8f561e9411c9810b33715043bf49239f5e111478448439246210acccc32b1cbd1e267d287891fe53e463148f90b32f12b42f59124b32b0e8c3df59938b8a14325e2d99317c21a1c5e259938d0219fc5e459918bca110ca2c46498c221922cc7c43f095a17ac214800108191a2e377865f043a1a2a128c3b707120a741eb8251110561a61bc9868b31b046c43f97acb3170ed41ee835904b961561969854b31304f49f883273009661ecc3909302ca40a2cc3c16702c2468abaad75503de07a48215979b2f24c249768453261966160af903ab2f365e497c843f263165e6211844732f1660e21e8090b30308dc401597f85c64ecacbec163231d65ee11b96b4a86b1874a1a5979a5ea110498441bd807606f2cbbc0912e4d65d669e86871d2548960fa9224b2e701b40f15971b2e2331a930c39f24c165c60428b4eb2df169c0c5596da6be52dc0c95861b0c20f7acb5c63f06621e6acb4d7230f0a0f6acb3c38f0cfe54f4c03596587465c0acb1c6e309c565861e294e0a25301cc9ec5015a02a44a2c45c88d07bd14ce2d88532af2b167cbca56a9877a5aa22f8c0370be157c607495f0855f0abcc4555a18b4a56823ffc0f10ffd55361c7954cabc316ccaf049478b5e251aabcc3912af156be03c95ae929b0ee44a656f5874e5b6cb7a82deb2a70e34ca9588782e6621a8e7c5f7239d657e2a1994ab2bb5fac65f595ba0f21154848595985b245bc16b595787321ecacaac39702fd654ea92817ea4df415c0f5926eb2a34e343e0594f876e47aab76c0e12dd965362c784e6b29701e421d594980260024067524d96a22c845a98b4b249a2d52ca3c6310bb95b165a2834516a149ee0fc81eb24f559c6b38841a8423177410896c4b25f64b483c992f212165162e0843ab2870dc41b382d8b2830074067593f80360034069593d8b5a1f0ac9dc58f09c564e6c219454b26f02140b64633886218cac9ac45d25dd64ce02494f6b2630e340bf592db25a4bdc222930aa3eb42248fa8155233164be2219082b25b114422e92e8afc30e3cbf0592b8c021ad2c94d7770ef93ceea2e93991e7552262fe94890d69649e2fb85fb05b164963ac87611cb1648e1dc9680917322e44455671809e59c2b2ec3972cb96486bb68bd4b23f3aacc8ed76d1d31646e1d495eb0f8564662d484cead9b04acc0942a7854e5b32b05c5c52c15645e5908b5116a65db45a556cd86fa0aa4b6642db874e5bd416d82d9034a5b6ac8ac5ab099d107620e800f0bb9644e15283cf062d64461e08c88b21f180491748458b822112c86c3b707b9642e005800901d958aeb1580b3016a2faab79d6f325995d86981931508a24222baecf1d1fc55a562ff8418a8f30e94a3c534786e20d9c16f5211896a3482820c3b7268d0b2e16596948b771e9c15285baa07b5d84bae904103da07e481e5041a08207cc90859098c061d02b38c3a500920134b3852898c16191a938d28924da49c40fd9044a5134a2482d81f120a14a260f981ef2511641e010800f02555c76415971cb20b10ec2e6850cb2070e2c1c78a18b20320ac9f856c3874e05c49c096c3070963fe9ae83deb1fb1a8cb9858fb8b06138ab40c38f2d025c8a406cf55071e) (q (ReplayFast.packedGroup 6 0x1bcc7c384ad328e4e8c47e8f93011e3e141858f950c1a1e04322408f9982178c24899af1f29017e4f199b71fba3ebca3b8005004e3f1c3799947274623f4b018f82804f278ccdb83f9000a3f1cccf94770f561ea40d2802700be3ea47e9802f095e3c9c023808f1fbe18a42ee86051fc2067c7be861103e601647c799a3046e3cd40e180f301121fd418f93a31202487cab88f47059e3e7a0cfc05f13c6023c7ef807b26aa3e3a047c05f1f1e017c4f1808f1efa1f6435c819e811f017c7e380271f5212bc79389e3336e3f4c002802f333e51dc0f986171e6a668c7c7405f804e3f1cccf8edd13da017c2578f1680bf667c3764027b33e1ca44f199b7333e13e4002802f00fa278ccdb8fc700be1244ccf94770f4e17949fe8891274620fc47e802719b2023c7dd89030dd64a22047c5e5004e278c0029477011e3df430880590c92547c171875933364cca047c5e5004e278ca3b81a5120e18147f085e3335e4cca013c9e3000a3f1cccf9477004e07ec0f989ed1f3e3df416899af00f64d547f093331fbe18343c086f10c89017e4f199b7000a667ca3b858f1982009c4f68fd303e63df43ec807b26aa099c273402793c666dc00281a51f1a3e3c0f98601120e3dd2002c609000a66dc01340058c120014013cef100823e82002d99f000a16f40138eff13da3b9a013c06f0d12240cc5286890e72009c4818fcb034a1ea43d583f91fbe18a42ee86051fc2145433985e500de3f1cccf94770f4e00d425793cd274623f404786eb0dd23e3c270824f26aa3cd47be805f0ffd023ea3b86450c22023c7be490387f2667c3d587a9034a18044f68f910bb91ce61fc87ab0f5206947d48fab0c0218a42ee4689b33e1a24394cfa90ddb27b47c34689a8ee182c7e386f10bca009c339864511fa4e8c9e6806f333e629476e89ed1e2d19ce1fc999f0f520694cc186730f1a1e1c7f08fed1f761bb431695728ce70fe43d5858f070616140d28fcb1f9a18043c094151f9d009e0378041004d16f6002999f09f33f4c4f68f8c800b279c0024409a6aa067e133994c811f1f6436e8e92804f11ec0474005804e19c41fc8fc7333e51dc3d587a9034a3bf47808eef0bc21bcc31483ef095a17743028f03033e1a2476b89032b0623f447d93a3124244d490f8409000a3b7c39485bd09f23b94773823728c20acc16787391dd607c433949039dfa18443068ee51e0a01ec9aa89031f0a1c3c66946898de617849e693a311fa19143088ee509f301ec9aa8ee6833f1e043c68f05335e3be2013cfc728ee197c37789e71dfa3bbc2f0860b095a3b9c56a8ed7004e4f3444888952746242446088fd0d12560c27c8edb033e3b9413387d8833f3bbc1f7819f03e21f6c775872705a23c0a27cc6ef09f12b5635c999f334665324f3c04121bd278e3048fb493a7521c9cc94ba8ddb1eac3d2992a8ce719cc63e89d30cee1f6a339c6790d0e278c3ed46099f8e3ebcccf84230f56163c3d487a7034a3e2430485fb0c3e1774008890b0ce61bb437484e5017a09bc7c783770f4e12b4ba68ad48ddb1c047cc46738f561e9437e86ac8c133ebc4f384ad095e18247e98edd1e49182678a8f891f5e279c25684af0c12667c21194770b1e27b43398fd31e4e3df411b84d9334607c4a3086051e6a3e7c16799b10dd9279e7c48faf333e3c344f38f8d1f763f4c2f594772f363dec79499a31eb23c924f3cf0d333e108ca3b89e71cd6122c02088f71e51279e7c48f0d1e2a5e6cccf8fbb0c12108c2c786f31efa07cc77f89e709c93c567bf8f889e1b3e24ccf8fc11e2a3b744f68f251faa3cc47864f7f8846163c2728f31817a3dd430481f31f7d3c567e08f890c12667c211858f0e1e19cc7e18fd51e62668c78a81f313ce3b5a798cf311e1a07cc7bf8eda9fab108c2c7962e9f87108c2c78f25008e08dc3be84e49f831bac7c48faf084651dc2c78fc10ce63f0c7e98f7b0bd63d664498f589f87163c2118f890ce63ebc03093cd274623f47d785e50c1e51dc79c89e733713f06ccf89ed1f313efe4f38ee680c30184078888e9f771eac3d298989f13108cc9d4f2988463c6e2c784e489f312c407884f893db1eac3d2860104721ad24f3c04111ed1bb6030951a8ce702f427246099f5e667c1f894770f561ea43d287a7034a3c6c01c89ed0bd61bb42fd8fc7095a330466b89e713c6336420685dd1122182430f86210c9e335466986ef0ce63fa43a787da8ddb27b478d8039333e51dc3d286ed0c0a3ca43078f891f82146466e8ccf0cfa520a7c4d13527325172794cfbb1fae12b428c8cce8ddb27b42f58f1b0072667c1f894770f561ea43d287a7034a3f9c3768fbb095a335c4f389e319b2103466986730bba22443778609107e3f543ed942f0c4e3dec7ec875f29651bb67f389ed333e1bb425686f319a51bb630789ed0bd63c6c01c999f07e251dc3d587a90f4a1e9c0d28f8909b23ca479186ed096a3d647df8cd713ce278c66c8891274619cc2ee88fd0fb6189ccc8874f1f853f9e4f686711e3600e4a3b86eb1fce3ca426c870e9fcf1bac4f685eb1e3600e4ccf842328ee1ea40d28fbb095a33044f3840d091622540208909038e0864a6e96251fa93ca62f5860f0c8e23f49d191351eb23c8a4f6cfc71e36667ca3b99831fce52b47948519198627b4b1f94071fa558fe3d587a90f4a) (ReplayFast.packedGroup 6 0x5ea4e5d3d113774d14b5549b5886e54aa4d3c6b30bfe13424cfc1af04450c7e18f833f066e32ea18fcc97068a3282044c31f01112666006946e93270d0c1ef498d833a17cc01d9574930f0ee4c034979871a61524b9c8cb1169258e1c687fe92b70f3c3eb48bd810603ea324c3c70c91225e8a298bf25651ce61e4828927211abe1cb97ac8c930d2486a4605a516489482e45d9878a47aa2eac3470f35171e041923c87fb5ca40f581f925010fee0fd81f720850d963d083c506c90fde1c08a6680471124231907480230044b094019a4de4952008c011032e008c3d680110b4e171c2ec87410031008e00886490e7218143578a95163e2c5455883b90ada2bf4a70895110663d6200cc3fd1369004600885a300323b5c35183f707f660cc268401f87d640f2008c6af002226ec5674011917a1abc0cc8739003217542e3801107ee007c2da80d1112e1ad4bae936f004602ec4b1402387ee008c79384ad1e3d22f635781990e720064008801f0b6a03444ad88bd112f0a3c44b48bd939617542e383f70d6a269cbae8687016a3c9c9b748979f2e4dbc1b78381000a090a357c7390b6a00643d2936f06da3e5c37f93a480471ce47908f230045191685884af22bd173e97a89ed2611110e1ce88bc87f30364a1240199f0a006213dc3b7300d006600c85cf0baa1ba42e383f907f6168c76b84e504f609e41378f9726de1e943578fab2e9a274200cc5cf0baa1ba439c85c707f20fec2ec8fcb0d5a139413d827904de0064221856d0eea225c322899f1326266473589868c8b171c2ec87410c8a2c7c57e97eb1629191632284f10b6a2aec4da489796222c1cbf58af0888725cc44b8ac5131a13bc22148978baa171c356889712f2264c4cc84ed0c7a4c6a44bc8971ea125ce5528a9d12e613c43224f519efa13bc2798ac48033171c2e786530ada0062533c005048900667cb85cf0bb21dd400c80238b6a4dba00cc023003205341be832114ce3d42221c3f907ee4bd4984844326393f36aed95d89f97173c2ea86e907f60fe427287a504de3e5c2d2936e9f87046cbca4fc1872e57d27dfc63f220d27464e88b1e9f7700141c0836f051209127d5c3fb07ee16ac06684d09f434ddc0ca4eef85123bba7cfc3b730fd3e560b091629f270e3cace4f91b29e4d147d34a67827a04fc5334f8f810640ea7c4d89d11093e1e15298129f0b0fe400c83fb003e506c2714f7d87f20fdc7be95dd08863dfe22890769efb0fe41fb92e713ce4c127bdd7ad023648fa7acd94f15f93d2e1d693a49e8f047ccc44f3583da454a798c11902d53ca61e098c69e4b20acb764f178d3e561278ac59b31213c361d6948c9e0b615ca78851e9e07159c043816e9e0305bc40b888707b52bdeca7813f30091a8635095b895d74d747d34ae592661e6a56fc3af031522f61a488bc95b30e3cb684ad58e5e2aae1c7954a94974dd40be49bf871e588a448c2a5069218261e3831687fb008c00883f707fa4dbc0b8836d1f5a1efc0958f4d0a322b9430489be87fb1e943d385cf0bb20ff444887751fe6292c3978b1f0eae2bf2525c7a70bb2173c3ba8ff307f23ed4011801915ee14bc0a68f6091230ff439c856d0f4a3c04558872f15550ff61fb8faf0bde00141b7837d15aa292c16c8ad907fa10f478043fd8a4a0fdc7d780051ee60fe47da85cf07fa017c4489409286a3e0ccde93df0aad2b6656f87a715d6173c2ec8ad90eea66a2780c3f91f6a0fdc00c8011011a248a56ac0051ee6008c00882b3057e04bc7a749b587f60ff47f78ff10b251ce639c85b715aa26d24e8c60913a13bfe1c596d08c9305c42d386489df30a249cf49b58b4a169c558860913693bbe1e48f4a9dd716942db4ee5b25a113c232845b25d53b7e220844d20f526ee30489ba959711648424abb95761cbc5654ed78b4657ba735c7572665182630486058c0a0fe41fd83fd15aa19142da843f1f663ed42c94ad587f20fdccbc460587f20fdccbc83f70b6a18124f6c445211d279e22e978693c75d5cb0e497f887e421a490c45708964bb2376c6ed26bd2426ca8966892071fd4bc848978032004404647298342068c42746738b4222b4b0e46098ce61824322c5b51f8a3f1c9b746098c8a1ca433981770022007c06893190c122aec4bf80b32209224e14e98928e5319cc39447f58166491a394c3f725e919ce33987290fea1ce42b6855907361684bb68af70a025eb408d88399046232c28e47298e5220e43228aba90731ca4322976d15951ffe1dc83da8feb00440bb801f0c8a03441fb897f157602cc39490fa8e730fdc1fc8489003200440454729895e12b453946eda71a5872344c725022a5ba2339c39b02ee004400f8645153a25cc06880b32c8e20a44a2961d07ee43ec25691048c931e9c9b746458b460fec1fb95ef09a2185e33880a914e5182628a85172dd118167d68faf26dd015623185e5005e1034a13805486070c0ca9b45bd8cca19a414144f98b82172c3584409afda534218fc11f02322fda044cc9d02362fba02ac05501e6118c04442d180b600b441c41c38bce191a0cfc6cb2c76062a047c43f11265f4a02fc03b081d013e2d29994804f013c0029637112d00160028f993302246a002c9e300be1f6403d840913c666dc7c681a513c6017c48386050bbe53f401399b7000a01f47e3999f28ee))))) (q (q (q (ReplayFast.packedGroup 6 0x155a02fc03b27464f0c02f87370375075617481dd03ca66f47c181d500c63ed40028f730bce1144cd686271fd658147e341e583aa018c7da858b1fe60244784845103ca3d842ab852f198907960318fb501223c2422880051ee600b47f981d50c1e179c31a83f1033a1e943d381e51f06523ca2c99a7084a0b8c20e94b3334a3f9442088470eae1d449e185bf1d1e19e4475442580c63ed422880051ee600b430785e70f4e1094255875d094610aca059404895766943ab8e148947086431a99a708a200147b9802d0c1e179c1f8819d0f4a1d743a9842b113a22849e188f1120206ec33c81c305663f9437593b0884b1e943d38e8f0eb2384a20ec7a90f4a17f43a041e5800a3dcc2f380631f6a07743d3830908a2183c6668ca70ec21d64a49842a83ab00147b981f905d1018e32b81d51fa207940318fdd0c464e82031c1e500c63f1c23195611e110c5603794ec80c700147b985e703ca07547e880631fe6163c2c283151ec2109420e8f4f2cc617fc3ef84d5293a53b40c18f09012600b490b4425906e4f0c41f88fd0fee178c7c18ff1034e180c483441d800a3dcc01b87a90f4a06ec2f882b328a63fc218ac1d51fa20bae2a1856e83cb3e647e380911e1207947d781d51fa2018c7f987ab0f3a1e943d382eb1e5a332c6668315198212ac25684a31fca08f442286b50d66590463d995f0bfa1bfc7ee87c11ec23fc47f589430e22178c3e3886511f60414288852d0a090c560f280911e120bac79680051ee63ebc2f9803b00c63fcc3d5858f0b0a1e9425084cf225608f4b2093a31fba23f430690b30bc61bacc0c8ff085d73f1c7d7858f0b0a02a407a84af09a22ed20f2cfaf03ca3f7422e82e883cb3ebc0f28f0908ae3f1a0f2c6231f5e00147b9836f06fa01bca7d947b1e9e0b7ca1c8ff083ab018c7f9837706fa162c2ac81d51f5e07947b085530a5625247c1832105e2383422c845b1fba48b478441e583aa3ebc0f2845b05d3024478441e58022018c7f981d503ca3f7431187ab0f520ba44ef85dc85d33ebc2fb8ff10a2a330a0f2c0051ee63ebc01d81dd0f521e94306878708b2274ca3593f71fe23d3c47e82d3020e079402298d31539075603181d50c62188c7ee82e905d61194784804328050bae03181d50c62188c17480791f060c541758f0885d33fcc7ee87871f0615641bb837d0b163d842a983210a560bc471241d58ab2018c7f980051ee6162c1748fdd0bce0754b0388fb107e10747b085530fee25247c1441d80c60ba40ea81dd00f20bac784831527be3e0a18ac0051ee63fcc7ee85e72c0e23ec41f860d00b2058ca8f997f1e9d0bae03c950a83ab0ba40ea8fdc85d300442ac87ab0f5217e49f6841c80c766bc03186571fa21974664406380c63f74cd78fd1298e2a947d74063b35e3f4403181d588be3f1a031d5131ec207741748f092a763e0c03180051ee607b42f382eb03aa0b8cbe342eb83ba544c7b099af1fa21e943c68ff102b2522c7a742e9aa263d84cd7815d1fa107767d280911e12077430d82e91fba0bac18a8fb52a262c4218ac0051ee6179c0fa802d08a2516447e93c306290bae7f982e91fba077430d80911e123e940028f7305d63ed4a7e861b1f4a00147b98f0903ea66d47c142eb8bce07d4016845128b23844193842485d33e940488f0905d2059c7e842e983ba0ba45678ff285d300447d28afd03ba186c04880050f561ea41b7837d15e20b646e88db714a20ba41758f831ec21894caf85dd1f6a17e4491461b9f4a186c5678ff30f0a2bc47f8461b9f4a1e943d38fdd0f1e1e249c78ff083bb186c0ee8fb50c6202447848fa502b6059c7b0995f1fa10776008861b034e1eac3d481dd1fba189458a85dc83bb3e940488f0903ba2c4218acac50375077630780051ee6179c0488f0908a2186c0ee8fa503ea0c543c4945902c223ec7a79409020e10ac292814c8c370b8c7d280051ee6024478481f5005a0ddc3d3837d1f060c6418b95131f6a52cc42093c32226059c7f88fd1158a15140dd955f0bce3f720eecfa5000a3dcc0488f0903ea00b41bb87a706fa186c1718b0703ba3e0c18b814900f23ed4a5988412786444c7f8955f158a61047ee41dd8c363e940028f7301223c240fa802d0f561ea4039807b03ba076479c8fb51f3a2c547ee84510c1e53fc6454b159f4a00147b980911e1207d41b7837d0bee17e4c938ff112460aec64c4b0786ee0df418c80770635186e7d280911e12186c03b8b108c37186c7f98b072f8e3ed2583cf830c3a186c7f98fa5000a3dcc0488f0903ea00b43d487a702ce3f445838ff1222620dc41f922b1e263d8403885451e721dfc12a86271fd52c1e3d287a7271d186e7c180531f4a00147b980911e1207d401682e90c3621049e191131fe22c5403c8fb5160e504a58acfa501223c24588c15b1ec12c1e9a8892295e31ea43d28af095fb00147b987a90f4a0acc15d984d1fe12bc62fb8740959f1ea43d3976e958b00147b987a505660aec35b8ff09577111c7e34ab18b821dd2552c4531f8d195e00880051ee61eac3d48f9901223c240fc81eb1fba3e0ca6b81a70c4a195c79c85dd0bf23ebc7f2858f0b0a3f1c26780f308ae12b45da4a9d9f5e3f940028f730702163c1b785851e5a092c26b821d24212a56ae194911ba5299eb6b817e93db0cdc7c849d18236) (ReplayFast.packedGroup 6 0x52644cd43658032268c0108019078e005c0a583c9003a03b400783650116282c50e895d01c227ea50ec1a7034a073489d920f01c206bc4b34a0b801e005c04581a712be5dec4ea49fb827a445a1b2c0190792005c00e80ed078e003c01081a513fa28fc4b48205072203841b29127025e0adc88849a3878e0f2450f8a1d002e00840a5813d078e0f2450f832707c64722413cb07148d182609a860880333e640d481ab00320e8c58443a18b92176c3a34019904e006450c83a113460e744fd98791415006600c8826960f1cc456340198742006458390ef034a3f9e10e9226960f003cca04827835206ac58440199f2e4e0400c882693b3487482881eb24d9209e1d0839d12ae26544b382bb8b42209cb0e40199f2e4e041d0800f003a033c1ce81a7034a2c1c1f38019219e438c87381e9134227644f982bb209900660d381a51fce006407a9051207e07a48224b099f2e0e12527ca4f16061cc4584526f931e26543988966a48f175c2e481a9034a6114356824aa47f29bc4fe968314c148b619283dea44b2214475c821127623aa518c98901c228c290fc177033118260d381ab0c11485e39282c0a4230f34c3850d5876e4354aab5187801e0074a8b970301a526de4d180b5136d458e27f851ca2bf159c7bd5153801e00740679649308944d609a9830a2673e949c05113834e069481e89a0a1ab251444698b6a16705c43d283af2701204604298aa824b204409250418b663df27f9c9f113b21cc44f94ff1b0e2220a7f7d04107bd3fae3b893e49fd30f341434fe793aa02c44d0466f8d1a1f5c1b38373274a160c3374fe58cae4f723b6c76d0fa13f8605a80b3182d2f165e28b6116ce19f45b54fdf9fbe40cc8ed816122c13f7e7ef902102b6461a7efc15702aa41a2336cfd70cd93f6676f90749faf004c00480d09fab10bc3a54fd190fe4d7a7e7c55d2f6d3f2e79981929f6b167c05999529f571e7c2cc88629f3b167c08d89d10802209441188b7119612e42be851c9f0b0ed4c784f7d876e5b4cb764f75910662da78fc82b2682597cb1495a90b120364716c6b909cd387e2cb97f29acb04d40c7419f833e3c9a689c0e12db129a6b9784e9026a1ae4a34419f9c563dd47168e1f075e2e742d381971c065704ae787250bfa3df41c58d132c9238640cf8a691c5e5fac711856d1c1e100427792f494d3165c5348f131e3e0f446b24f7d8e4a0d141db855914d25b441ed8e231106221c2b6882b2682205c3f48e0f0f2a02143a6816f023e36d439e8f7d1c5e1e243e84f7dac5256a406c86b90edd3dd671581971c060e3c70f8f55128a22341a28fa69edf1ccc28f4f698eda1d9c28a4f658b0216da7acc38f2a7a0f727a8c5ad0d560334a9a4b1fab9a2c7c8f54f4f885e1542053c20d018203a40534f438ad20d14cc64a4b871a292c4b14f3db00a064a793c5a70b6d3c7e534852d1c060d142b483b701c23c7cb7691eb0aee388c7938e0f1e5b15b47754f27880213bc042851b01f6203c4684f1f81c20edc418882b10be220c1eb965306b2344c12e86b91e3d3c8e1d487be9e3f3c7c1d883ad14d21f443a685a5274a1a54096876d192e388a78fca69075a3c4e2d287d5154a1f5a782c38d068a3b5ea9297ac9cd7166c0918f04994f0f0464bc13f2f112c7e465882e962b1b8c36f85148053115c0144b11805a07ac02c96392a3d08fe118823f07092c1e007801701152bf6b19916895e309b414b83cb0dd12b3e9cd9466958b112427a94232a352aee401990f01cd2a9631393a50cca04b254ec119066e5abc0bc4a518cca18a428a49df81ee4ce40bf49d3871e64324a1c5b310c9248e40f893911d523ee20980c909a123ae3cb961d01522286338966690cb0f1441593412c525bf43e64847871e497c41fd35d137d20de3bd85bb0ee90b6e02486cb0842180c3e1401180220b6a3fbc0112de9084600882108f8f0044c8d479d80225b0a3c8c0112db51e3e008945a8dc30044370478980225e5a3bfc0112f851dbe00894ae8ea30044b1246d180225e62347c0112a3119e600893608cbb00443c8437f80220dfa32bc0110edd186e00895728be3004436845e3802257b22efc0110d1d177600895ea8aeb0044a80420f8022083a296c0110ae904b6008812c8a2b00442ee402580220092288c23d0ef9141607994208387187403391bf2c42070a255c0452265128e021841a8857075c18d81de884b1eac3d285f50d590af619598288573001415c8f691ede0af479e42b985720aec15f8f42883b5db473d40338c4a5d2a014c033284e00a2174c08d007e062a0f2c7a90f4a64220eec06d0b82078a0eac04326c9018e0028f751eca07ac773405f8cae017c0ea8fdd00c63ed40ee858b05d2188456781e5061a15449d0842485d3017c0ea8fdd00c63ed42c582e90a9e155c20e842585c2248a20ed5311e12112c7e342e980be018c7da856f15763f420f2c7a90f4e18843ba405f8f4e0794292805f1f0666cc66699a91991017e00881d51fba0ba47f5861f03ca14940318fb5000a3dcc3d587a90f4a1e9c4ef8ccb199a51ec2ee8ff10bbe17e47d7805f108252cc17187610efe3fca174c0630d7264ea0f2c0633276004466281d51fba018c7da81dd000a3dcc3d587a90f4a162c30f89df199651ec2ee8ff10bbe17e47d7805f113a50d47c194b1337a)) (q (ReplayFast.packedGroup 6 0x1eea089c30905fa044a0dcc4b10bda06e441d868aa3130e64c7f87b4a0d746240aa906a84ff0f3413f423f800a08fa47dc5ab11f53b5e1de8ed693db0e244f649d18b36274278ac1231e293b7e2278ede93cf11544f3522186e261a28e7c0d92021461e1cf979c837b17cc0de437f86e60dfa8a9c5fb30b90fde1b783f6920f069c4834f73800a3dca10dc21d04350b9612a82e485db0eec17651358f4a5c2281fc7a531c92c361dd94a885eb0dc417a44c986ae1322581c3a32b411e3e0b9922084ff09fc3c74af3876a572a567d6952ce108463a88210854f0dec15348e78712239a563c26730e52ace199925094d70e64b364229800a08a2531c5f5239d0b2e00282ca94c30ef4b9e46d1879e1b421bfc38106fd29767b487d494830ebc9bd86ab019a5b048de966e94630834c534a2d876e6442512c1a731a90ade15b8878943f06a40d587a707960e1250ac7a5313527f61e88384936f4d34ad6413382664a2a3bbc58909b6153a237c38b1ef90e862cd81230672292a098c3e530de4e02076c0170b4a03b485983af02620e84a8b9187031611bc1e698950eee53d4808477787aa0a42237c0ed075e0e84b8185a52a2e461c0c5813107aa40fc23795c9312a0a4400b94f5158d11be0108017029640fc1ea846f14e2286c568813d016a0d44861446fa07e11bc81f83d514c227f405a835121ed11beb0b9829071628521d0c13101da42cc1d083d1079a11bc0cf8b032c2e2c32237c021002e0f340a585db07a217443bb903f07620f7c441888710564d0440b89b7143e1b5c1ef88891156220c9a0882b2b526184b9b86b901b229ac52e952b09e618f42b58085084611ba50fcaf32fd6585c53146d78ada1b5a4dbc5db0ba21ddc58b8a71027a59f40c78aff01b25e0c559856d112f10bc56743a18042005c07690b307420f3c0a59895112e067c09e8a312245225e07683a12b0a19c409890b3079e40fcc4a83d5136e0ebc2d283df1106222441587eb112e1ae437b84f109e6287c070800f004245148a598b9293e062a50fca27144a653c7ea8a2c912f008400b814b207e62541ea81a7143e0d34169818b3172475444b83d2943f069c93b92e32296479c12a83d3827a287a1d0c131136e1c9407690b3076228cc1a283a10e9a24cc2ac8eea874304c41ea80ed21660ec4519834507a6069c1d08a41063929f658685b314623fba520c13507be220c4158a412d9e28ea520c3df110620ac89a4a3396062c5cba28a32874303b409883d50bae17443749895136e0ebc2d2801707420a5c169818b29de069c0d288972f46275a1d0c3a1136d278611e9584936f573c076413181da0ebc85985a5034e005c0d29585026226dc4f09517230e1c0c0c58291079a2774a7a8351207927864db8a8d01da42cc4f08131136e2a2454680ed2b0a573c1d790b30b4a005c5108295312a0384bb1823d152e062c1e78a5927660ccc09e9119140f0b4c1a649b7832e03b2098c0ed032e03b41d795cf0262461c4db49e187a20f3454b961714b126de2e885c9034e005c0d289dd29de6312098c0ed075e169400780170316065c546808b13ba020c1a394e520a103b6a8780ed135a26dc8a9813121dd26de05880b313fe592453c413387822882098d50f01da2a344d681311512454c2e885c90caa277414c863f2c9229e4059910681db06a43d283a30356454c99983e5070a61bcb3081310b4a16dc2eb85c9001e005c00e808b1e0e3c2c042963301da2784144847327761ac2098d1530f4a003c0d48017035604cc09883a326665e9cc4a83e501163c2c1c24131aa2e454c9ae9351136e543c2e4800f0042176c4d68a8d14821d1c0988a7c8267545c8a9935d26a226dca8785c9001e176c50389ad151a29049b081330e8e29f653e81230e6642f29b0d35d0b4a17242ed87470f7d4d768a981ab034a0ea4c8382d70332281e1f59332936f281c4db53518b4a17242ed869f0e8e1eea99cc0e1215d484604597a2a27f0ee41da8a3a958f0d4489f4a9d871a2a72560c3b72e15291e0d381a9148e29e45688ac1158e0e24c3b83b72e8a220c9088a269fd3069c0d48fe8a66706a40d283a304860062945ca2112d62a24ba28a96a51303849bb526d81c23fba90ec38d0b3e05f2907c6c328d13e06a878a408e6b069c1cf83e51f063e049c0401f834e069400f472b8e6a1cac2df51c3835606941d282d6a07f0d1481f513bab6a16da503c0b10166281a893ca2701c225d288bc1ab034a5412871c5011cd5433e0d581a505b21a2416b503f865629aa579caf324a629aa575c38f06722bac4674fcf8ac61d743ca4ed7827a3f3a583c38d1dad2b86849920102aa468a56fc943110516a62d4987494ab295408f8ae0947f04f45054a1d8ac62bda505c569331905e6058817892671e5449983de93f70e9ccb749a38b5a2b7a1b2d7e912c500661b2801907920f1c1e580170042268c2ed801907960f1c2e8877706ca0f2400b80210296069c50589fb0eb228cc0e6813d2385282e4f8875913f704f48e9436586ca00641e389db06ce06ac0d28a0b13f60f8c16c4a0b834a489a4fdc3c714d6176c1e585d10eee29c40d38017004206944fd81ed2f464ad4957875728f6052c531847d090a15524fdc1a724e50d961b2801907960f241e38a71002e00844d1c14b027a28ec00b801d01da) (q (ReplayFast.packedGroup 6 0x1b24486820b2d0625543ee88f1156e1084056840721c906ae2d58171092e17442e4800f0bb606acbba805f0cba061ca7b93b885cf086c56f97e085cb007c01086dd0266086c14581a70352266c4af97e11106221449d87c112ea125cc38825584d6139a10dc021275a04c458d8021003e0a340988a9107720a2cc818a19034e06a4c03888330e20af41e68a6e803f007c099d3ad0041007e098801f02662a5c58d83b7071e0f74442893b15ce497c58b41338262007c010813304aa086c17382e5034a3dc42eb85d10b92176c30486792a1e1d0c7c08a91151a1cc493542e58262007c01085d70ba217240d28af1079a09ac1728a891522537c3568a790cfa49a2172c1a506820d4491c421b804204c400f85d70ba227cc4ee821b07720b94578826b29be16744f242e78ba217240d3800f002e0694045865507f909560108131034e003c00b83771ee63e0c10d81eb26b9086e0d381a913e6493c4ee41338532007e01081310ba21724007801707d60a240cb808b0caa007c889895d13e6275447289ee804317442e4800f002e095401081330116195400f895d13ae27dcbb189ee8267095414b40218266095410d8131066a1cd4173802114411cd609981a7001e005c0d28a5907d60fa450f8aab13b50086098821b04aa04cc19a82e712d6038409985db0b92175c2e89131002e00840a5978a85cf005c01083eb07d2287c39a814b1f460b9c7ae4335876e0cd44ca8a3714de03841e9d337027a5b6219ac3b7071e0b942b8859912f63df451442e5871e0f74442893b2a1e3d64b4086710e4a0cd40c180cd222e293cace882682670954a6581a7002e00840d58133079e0c5c18c8771029904ce2ed85c90bae17448988255043604c437482e5032e04cc89f94df0d5a0cd40c191c307a628cc523834514fa4b848c7867d14a90f4e4ca8965131225d4937838f2cb21eda172c5d70ba2095437485db0b9244c410d81312a1e04cc1f494df248d095610d828f04aa2774510896b05ca175c2e885c90bb6069489880e107a6073452c83cf0fae44e43808f348c1305c41d5938087a7069c89e425585ca1e9c10d81312a1e05c41d5860927020ec41e788ed04aa25d42ce96811eb21c943388335131e060c88b425584360b94a8783ab0f4e05c49c083cf0bb617242eb85d12262003c00b80210116052c1e9825513b604f4070912284ab020c0d381a52e52413c80c870104aa426a1e9c0170042052c4eb83d31f1d23b62ed85c90bae174489881a7132a28dc4f98a6f01c2073489e42e584360a3c09882e5152e28ec58d913f27a2221449d950f0c122b442ce96811eb21c9433883350306445c52b42e584360a3c17289dd144225ac2eb85d10b92003c00b85db22620384045808320310b96098913f05ca23b44f98a3701c20d04c3048ed8262086c147913f05ca003c00b950f0c12022c4ab859d32463d643928671066a060c88b8ff306a623b4b9349579396289a304c0cd0d460cd2172c13112ca26549e88883268220ac2eb85d10b92005c2ed91312c5260c4ad48943224e04fc35c859d13061e2c0518f592cbe43043388704843704c42eb85d10b92069c2ed913113f20fac1f283e91e6e26a44ca895f12ca1e7c1cc83c10436287c899938113363e0c172825512d21824a34421b8f3e257c00781a5003a05c47b88fa3019e255c79590cf0436259a4d4c9f907d20f941f5800f003a3ce4820938102e2033c4d48f2aa083069c7c18f731f4a07a44eb4f398bb617242eb85d1226227e41f283e901c23cde79b8f39270127e614a85db0b92175c2e89131026227e44ca895f12d625949e88883110a24ec3e08975269a250c4cd49f9826241044ff8a1913f24dbc50d5041852a04c49ba9351144203841e093610b4e176c2e485d70ba244c454b962910c241029bac13126c2169cc81936f076e0f74441882b10ba4dd40708a3714765a0c4a18a26a6eb176c2e485d70ba244c48209629147541062eb85c9001e0074102825d0d72537c35a80d320814dbe098829526a3176c2e485d70ba244c400b934d0d6a4d42820d36f15222c6cc819040a6df56fc9b789cb2a6a2b429b7d4df14f14d862ed85c90bae1744898800f003a033ca87896b13fe28844d680e1016242ba9aec08b1e11295e52b955715cd4d4636c91f9014651949ed8704a69b1b64a6f49f9939627e2899c3e507d244ca927cff12fc12b561a18ad4a1a30e942dd50b3902e567a7b6c1352ff92aae0458ee0931f263c4ca896724de0ce45554335835206941d5824a826303b44ae83350b4a42cc0d3800f002e069409893a50e06022c81e413181da257419a813112d6263c1a1800f002e022c7b641318f4a04c219ad0b301da257400781a5003a0fa41d683a9075e25ac14c895f019e259c4ab8335035e434405d935112e942ce191800f002e0fac045924f21663db4a8b8351079a0a42927c0ed12ae0fac4b58017001e022c191801d1eda545c4af80cf01da0f7c44288212cd25bac4ba4f6d81da263c4b5895d0f4a17442e481a7034a0a6414b8655075a3db49c083df079a0f444418969249e266a999d50303c21f42189c313061e0e123f0c05d012a1f82971c2ab2b794a2e2e986b08a0b112c2825251926e24442a8483b85164dfa345c68b08a2112c98e468ba61e118c98445ed875e64f217ec5f70bea) (ReplayFast.packedGroup 6 0xfbc1fa8a5694b30fbc1fa897d14af166c08d88392f5d295644293d0915b19f4456959c94a30cb44064a4f8b42166c5714a4792aa23542984a3b8b420fbc1fa811b1072595251bd4f12f5928ce1f783f513a928a64b681a51339289e1d7868e8feb0fbc1f996ff0b3e1fd250bc943110609ec7cf964d138e3d4450b4a1b8b660f1450d4a25ae060ebc0cc4a1ba3d6157c50d4a21916612da2cac34512c50d862ca85a506c216da4ffc1cb0c7e5ec24fcc3f507e6167c059916c8b2b16541b08a2107de0fd479389f915ae270c2cc811b2caa208c465851d0ad22bd24fcc79f13e226f42d089ff15b927c62d883f507e6157c7d589f88b2b0d84510879f0b6e16042ca842f0aa204d44f883c50b6615fa4f8c36113e22ba41b085b7085e24dc06c85810aa204d42d3859514420fc451289c70ad24c32512c3ef07ea046cb2a881f104620ac465818f0a3a0f042b48a35275a2c6243ec79f07ea0fcc433881f2caa271c2b4887c8aff0fd41f9857f106a064a510c3610b6e168c2d38ae3159a27244cb811b0b2a0fbc1fa97951046232c28e85691625275e4eb80d9032a50dc419874d12a25e3c2178a1fa9d25dd250dc82f11ae25d250cc38f1f4d27fe1fa83f30b62158c43189f991aa25d24fbc345101927ce1a2948493572564b7693ad135527c621785b7275a4fcc2c0925093df167433e954c93d30fd41f9857f106a20a40ca80f102fd27962d0859d1371277633e961c8ce719f433949db87de0fd43978599283e3d524ebc42f14d126b63ae83bd028a4da24cac38f076e65a24c7c59910f90d862b6855907de0fd44c788c908de16c44ba88dd106a653c1b08995135226b40d289cd135e166c4eac11b0a3927362d8897511ba20d41d7868f076247aa4d6c3ef16322a6402787252fa2065c4e749a98b6225d446e88350bb126860cb89b932ca27124cac3610ada263c464846f0ab216c44ba88dd106a653c09f8a7f034a60c457443618ada263c464846f0ab216c44ba88dd106a653c1b0899515c629fc2d0899b832e26f24cac3f507e63eac2cd8a93032e27221b0c5b112ea237441a895506c247aa237c55907de0fd456b8af508de2bec4bdc72f0b32146a237c97b0ae2165c2cd8abf13860ebc0cb8a85068a26144ca8b010d1e59241e88a1108de28ba4cac3b72c92284456f9652931f15b42ac888511aa263c2b8897515ae2bd42cd89c3032e5934542498f905a15b42ac83ef07ea263c2d985b116022b5c57a899515f61cbc28d88cb127e3d54542925b032e270a4cac97b034a23449d68a85105228bcbd783b713860ebc3478985079e038453b8a64931f2354416855907ea0fcc4ba8ad715ea21f457d897b118e234443388290f422c040d28a852f5e4fc44e18a6513130ebc4c1c3cf0d1d25ee2ac83ef07ea146c28e87250236573c4e1487d87de0fd41f9879f0e5e495c43e497587ea0fc409f853092d71c94027496981060cec0b74523873a50ca290c5210ae6148a4b3c1832a2a04ba165c22f05952066041816d103203f24b2c1ad2d7907be96e909703de4a021b4c20d06d20aac122883b008e00724afcc55323e3ab24aec0b325125bb24abc3bb2b15224e8d89759112525561f983f510c524f64328882921b108c3a548f387120464b8c48ed8d260092193c3270656370a413c0751279102602284088fef0e3c3cf83b706560bb4a4247c7a0c607bc939452b8a56149c8ec479182ca40723c4c04b039102b633e80ac8eff47648f2852723b91dbe3b78119023e30fa3b7cc250236372a3afc6653079003e0078a5c8ea3003c7f24743801e294239ac00f16291b860078f688da3003c552468f801e3c4a33cc00f2fb5195e00787f68423003c108461b801e1f1a304c00f229117c600787908bc7003c81f45df801e1b822eec00f0f11176e007877e8baf003c3b745d1801e1d422e4c00f0da115d6007868e8a5b003c32b4515801e44d2203c00f0c350ff600785f0866b003c2f1423f801e177a0e3c00f0bb906a60078574834f003c47941a5801e14b2096c00f025900960078514803b003c0124019847e071a00bd4cf0f7d003e00c801d034e003c00b81a5242103b60ac81632059006600c80ed12b900664f9801913ba0edc1c783dd110a24ec4f48f5513e100664f9801d0352069400c8335073e02a41228671032e29cc4d04335803a06a40d294f900310b9e9f89345266d0b961ba87d684ab02ecb739668843743dc96884b125c106aeaec8fcd263a1174847419b825e268a0a1d75524ee48e40f59072826707a49404131a5ba49dc0f69238815b16747ac4021a012087484c401f87fa5ca490d81f324cd00760d381a90042007c146828b043604cc36e80ad12d627fc54b801d092e139c06c826b2c5250dcc3888330e9a207c4a89675135a050c5419253144a296200ec021003e0a3414580ad13fe25ac10d81310bae1724007801d0d6a034c53c86872b7502b60998021003e1b741db82e504360e3c145813107ba220c442882b104202b41738a1b2cea27340a18aff0b6259f40ca8a7101b23fa20a1c01f092e008436e8255035502b61c783b707ba220c0d3800f03520074069814330e20f34056923e8287286cb418ad0815b4d0441583b7071e1e7c375824f0b92069c007819b2c5260c4b2b95a905de037c06d82f10286184c3af88790cc2)))) (q (q (ReplayFast.packedGroup 6 0xfc431e8a9692e30d843fac9b312b2021454187f488db25d41b08a7d08da167c4b884ef1546411c2db85a513c925c64ba859f06c229f41f783f512e2262c2db90470b0225f44ce811b0ace597c463851c93cb13bc5578ab52b1a16cc1e2839b13d111b623689b293b71e842d989f88c830d8432089db208e262a4edc4ef208e2a8a320c1a5094219048238b0b13162714481c3ef07e6240a4bac36127da2a6c4bb808515121fd245cc15926bd1a2e235836112ee25645148a7d0ce6265a320c9e51392167c566456587ea0fc452344b791721482237c7330a4111ae2b2868b08de0d842358a9b096e156452c96490dd60f541f7864112ea285c55a464188de0d842ac864092eb0ebcae78a712bca0a5494c468b86c211ac2378a9b0b4612dc55185650ab20fd454f8a590d3e4fa43dd958507521c944d98e6b14891596237836108d64fb454d446f88d611bc55c846b08de12dc1b083ef0aca276c5668a57137225dcac280852d2a2a42237c46f07aa25d40cc817127da125c2d1836107de0fc402f91750b26574ca9392ed0a0e1b742e8976b0bf21a2c843497586c223a62b793ec90fb125c2d193ad269a5becc8593bb2ab253da237c4970b4623a41db83d506c20fc402f93ed0ab221f4b248a13300e220c442894311922c3c9d68375052a164c4ba846f0a764a72529c943124523a625b846b0dd618f45298a3509e623a44bb4a53896e2a942b58eeb14a52ade56f827a954b12dc31e83ef07e213cc55248e9956e0fbc1f89527261e4bb430f88e8956f125c2da836107de2adc91b90db25f52ade2da836100be52fc7ed9598946b0fbc1f8930925ea52fc98e49ef95f615845574991a7d614c225bc46b159212dc2d18a5f0ab20d8455b89ef132205c424b8aab162628d4a93805f22e928d636c86dd1632272c51a4ab794be15644ba8af49557125c2d1869f2dd664643dd8a79809251fa25bc991096e11ac1b093ed14f112de1b08aa91322156458284f3010a11a425b88af115202a4407891701f60364555966729be19c4b444aab88d62b2253cca9b14f22a262b38ab894f311ac1b08a9b010a1fd61f783f10fe919063208a9e94df017c2c94a6da87e1d2a534c0e1205603ea235c46b14bf16dc2d3950e9443157c55049a58ace158456b48ad8fbe46eccb74881817645b23fad09325f25584986446d89de2562235c46b06c215ba234c3ef07e20214234446b88da15641b083ef07e20fcc2358ab516322ba44ce808509de165c52b89db08d2273c58e88a714425612235c46b0ab20d8444088ad13de26943fa8a57149313bc54f49a586c226f44d989db09de29bc25b9517016a2692440c46b27e615641b083ef07e220245298a4915522c4c536808509de0e3c1d9832b08d222041eb4a498ab21284235880914a629249f983d506c20fbc1f8834514b202142778469115e2074408811513f665bc1a68367258615043ea4a59955e276c54f4a53932225f44ed899694930d848dd86d90b4e05c4ae487a706c20fbc1f887d10a8a150429e91e90b2609dc27491912ed6055483a4809ab9e56142fe868d0dc25192235c55908d60d841f783f507e22a8c56d887d1316202404285972b9e13bc39284690a36232445349ef94d2271a404c809138927ae2d98866932b106c20c8009328925560428f0091631064b4a86030f7522b652c895890fb2c1456d89db1615202652b8ada8f030d845518aaf2a2e2812320ca57136512de04283ef07e203f423488a9101111b62d987a10ab20fd41f9846d096e167c53488671106165225bc5b307721e84235836107ea0fcc4e289b3137a271c2cb887d068a219c53c88832a2e0f6c1c589a488db0d842d983b90f4215641f783f507e20fcc25b864110ce25542bf8883114a231c4a598b72cae29245298a450a3614743c0815508d91906250836107de165c2ce8a9f15c65614b4a92f509de25f225bc5a706c216cc3d0855907ea0fcc1d384b71106221c43387e90b2e167454f8add15c60d143df87250f36190c4f544b7877211ac25b85970b3a2b6c56e8ae3068a545c1ed838b141912de2d983b90f4211ac1fa83f310ce25542bf89391296595c25b8adb15ba0d144ca83db15c60e2ca8b8a0c896f0fcc1fa8867118e22c41d385a70ab20d841f7851b0a3a1c9408a815713f612dc05487bf132e12e42778aae896f0fd41f9859d2b8e2862235c4b70b2e0d841f783f114fa2a7c4be8085115a2224455846b0c8227aa456d64d15b912de1f788ad0f420fcc1fa85b310ce22c454484b70ce2220c4f78a5f0b4a0edc1ee8387274927be1fa83f313dd297e1b08aaf09da0d8455783ef132e021452f8a91812241fa52fc99706c22abc04283f12612558484748ad951222b45488a5f07de0fc4589863d154b0d142b58467311622ba548ca891522543a54bc56b08cd2a461d7836107de573caf292f4951b12dc4b9c9730a35297e54488ad2a1e0d8455a8aaf06c20ebc2d393a50ce2260c52f83ef07e62a3425b8597153d2a3645d888d07be0cb455448ad87de0fcc4564a8986c229f24bac5b112ea4facca74a838ace26f253ec4ed09e225c2445c11f1e012206440888a8ce70fbc1f98672944319c4510437586ea0db43474a7995c6159c5374a7187a21a3a537c9c914ae2b8a456c38f0b3a22b2534ca5715b929763998e6a94af) (q (ReplayFast.packedGroup 6 0x220c13983cd10564d045c4838530621f341c4829b02761aec43c8097041519061d5864117b6260c53895cf17362ddcac2814f027a0cac7af91e704a247545c4823d05a665ba320cbd9076e0d142f6c80d17991596416894b2cae60c43a681350c91082e10588008ac30eb4b2484192d2a180c3de455b8c06106229cc6df001d14561e787690fa5132628396c885cb1e9c3eb82e506ce14542c98667274912e614e83292aa512de366866e89070ed4b85446f822a268a1f8d80707e2220a113c22709cd11a621787cd0f961ae43a68a1e88cf0ebc23495e508ce268a061c0c301920072236c5f70bea17b2235c67f231111a6026916f2aa217b2233c6cb0bd90fd689b855687e70e2439984b707b50fc614c938a87df132417b4361840a255a16dc3af0b5a0b6c4d1804d2c7610842ff85ec86b70d6c239847708ea42421adc35b210611fc842435b8902120c9854191823e11ba046c08d03220d6c0cb846706c20fbc4e18a1b139d0d860c8808d06c2269451043ef87e206442cd846907de0fd41f987a110ce231c4ea43f188d2119c0468b01027e0fc2234c467011a16cc2d88b0088cf0d6c0cb846687e306442cd835b07de0fd41f885310aca23543cf88c9163a25ac28d435b832202342358a8506c229d42ad83ef07ea0d6c4d7859b0236147446388d1105620a40be835523d50d6e0c8808d08d62a141b08a750ab6286c4f88a99139a2a4a0c8c46b14fe0d6c046836107ea0fc40cb846716022ad44ce85b1027e158429888d911ba22ac41a846903225a3427784f301b228f45699827161d119ec70874d034a02341b083f508ce2bec4f7813f26d20f049d68a3888cf4fbc046836108ce2a844e189850b42021482386e715de28bc27980e110f6240c497976714ca2afc50880a90b921aa4b334467b1c21d342d8879f07ea0fc41f9813f0a72235446e8863106a16844d5435b811a0d8456b8a9f134a26a2046c4670972167c046846d0ab211ac1f783f507e625f408d851d118e234441496552f5a265c1ad89eb145112e6233808d08da15641f783f512ee25f42cd811b0a3a234441496550d5e265cb24896088cf02343208958811b0234236855908ce19cc45284b9157211a445388c91102207225cc8a50ce6023423685590f0211a445388b313360fbc1f980b30b3e12e23c0c673011a11b42ac8781115e23340cb888113921fd44e348af914a19cc2368559115611a2452c67308ce0234236855906c22a6c54f8781115e2aba3c0c597011a11b42ac83ef07ea0fccb30804f0ce21c94546467388ce0d843398781153629f4551478189de13cc561467386c2119c339808d0dd622943c084ef159a065ca8b89b914122204a7886ae8f03119c046846d0ab20d841f783f507e62a6c55787810b2e598402780b50ce21c944b984be914b0d8423684670ce602342ac88a5115f28ec0cb89b2914b0d8423684670ce602342ac84ef147620760cb89b88ce7292455c4467811a0d842338a9f0ce613cc56d8197208e65944de8ae914a62b8a339c36108ce2a7c56e867315b618f451a467388da15641b08467153e11a44538821011a65945718197137a293c3cb95df01522834351966688cf11b42ac8673147619cc046846d0ab20d8444088cd11a222ac414881d16262aa4cb284692c921abc233481d8ce62204468881d08da1564452811b2fba27d2452c8d1105223344558673011a11b42ac836132ca59243578a0508ce11a2440c59b08da156451946738c821284046846d0ab20d844e389b30ce611a445388a91192245c3fa89c92cc2268433897cc8feb0fbc1fa897a8ce70d8432089b308da271c046855909e627148239965139e27242d9898e8c83065c0464467942613cc502408d88da1564235836107de0fd453a8a8f14fe02342338a930b321cbc28d88cb127e1904545896d09de28ec53d89af31fa655c500464188d60d843398a7488cf0234235896d08d60d8453a84ef09e629ec5558a8a811b0234004846b08da29fc547836114ea15641f786411526119c4d795cf075e25b4af2808520ee1a2ea7694fb13450236235846d14fe2a3c1b08a750ab20fbc1f886411526119c4d7958512da554404292e720ee10e4046446788d60d8453a83ef07ea0fc42cd811b0a3a233446888ab1052119c357863d1402545c545464188d60d8453a83ef07ea1664397868b0a3515fe07091b288db11ac236857f0c822a643fa8a7e90f70eec09e8a688feb11ac1b08a7512da02142b38469275a22bc511880f2e591a2e46688ab08d225b22bfc46d08d615fc9f68a7a8ce713cc4b6457f88da11ac1b0857f14e91906235836108da29d49f68a7b0afe11b4235896d08da11ac9f68a7b0f420d8453a83f507e616cc3208469114a219c2cb8a7e8c8311ac1b08a750ace29fa2bfc4ef12d911b60cb897506c211b433986410fea0fd41f9859f0d161e7c481899d0b660f14433857f103e22e498c468b8b3e0fd41f9868b133a265c4c587a12cc2545c2d9867111022582345c59f07de0fd41f980b3097222ec45b88292c8e21ec77585b3163919ce236897506c225c42cf86730d1622d455781a52cc22ad433889da8d1712841f783f507e6265c34596610f4216cc338916a916b167c1f783f507e602cc25c88b5117622dc45488292c8e21ec2d989e51626069458c49e587de) (ReplayFast.packedGroup 6 0x1cbc3d78939127e250441588cb10165bb40c780fb0aee1cae0aa851e8e2b0a2c5184707876a368a344d71704b91a161da82052cd6594a339d6752f2234c2337cec12eda3aba320cec92eda3ad230bc617246d0bce1798c628bdb0cacb5245c790564edcb9b83cd1c0116fe6d18f7d1cb90da66a38cfb1396346a179c8cf18550bbe1a4872a85db03841e085c68417082c6cf42d9ad565cdc6b14285829e60ec71342599b425d8c7614253827a3892110cec7068e339210fc3c50f425aac0708205286e1d34bf2420b919e355a0dac5690e5e490492d41b3866649620c6c40706d1040e1d6868e81cb62b49f840e3801a143205fc11f1edd02e634482d8812f038c05f80b9012e06943208baa81c702e405f83ad012e2ccc0d2898317562e6c5ec8979110a2084bd78bcc817f02e404b80bf01c62cca05fc0bf17b5038e32081b2817f2f64bb68bcc8173025c5b280b901c62eac1db838b017e2f6c1d780e50af6260c53895cf2b0a2e6c5bb8671040a2bccc0380a91106268c43c82ed053a06340a78b8906560b4c8f340e5817202fc5ed83af01c62eac04b898305ce2e6a05fcb6501c62eac1c583b7012e1e7c05f857132ce2f5c36c95c90fae2ddc1e7820527a22e6c7ac888305da1a1c06c934d178502fe5b280e317560edc05f8bd732ce16645e640bf81c62eac5b280972b922ddc9e880bf110a63e45e140e3832e02e60cc80b9034a025a05ccb3316ca025c5ed85a112122f0c05c8bab076e659c5eb95c911d629545bb40bf876e025c9e88883105647449a640b996662d945ed89091786025c2d193ef208e1b7c5eb867f14e602a43d89666812f2f7404b8b7702062f5cad68953111a02e40cb8bab2c9a2f6205ccbdd012e2ddc0818bd72b5a254c44683c5166602e4c3f8baa817302e45ed8bdd012e2ddc0818bd70d8656b44a787eb2cc219c45ec86f50c7e2d3205cc981017208640818bd717ba025c5bb86c328d256b44a5882112762544419962901ca038c05f8b3312a622349e881b3832e2eaa05fc08d073616849af817f2b3a040401880be820702e4081951717b5040e04680b917ba025c5bb85b3078a1e844c081b317565f84b2c838f110622144159341306258a43e587cd01ca184c12986c505de213c0818715036a2cccc7e8bc30b3a62d4b9185e911e216fc49287fb119e1d8a0dac08d26a6587417985e92ff106ce2f6809716ee2f742d983c5073606d441593412c521f3412981b305de2e6a0dac0b9051e0e7c5ee881f12721e5c9af870726a65874054811517121c94338820b2dde09220d9cbd9036621bc5c441b384161caa05cc08d17ba025c5bb85b3078a1e844c08b65040a09645d5838b300e220c442882b268221e41778853306258a43e587cd2b5a040c06c80e501c6184c38a86b90d8a2f5c142866f17b616b41d781b529be4e945e1867115e6088405c81b32ae906d6046898105461f8c3f288df036a088410f868501525bac5e1466fb00e221449d8672850b2ccc7c2866e84b3025c5bb8b65040a2f741e287e717ae56b4361894b129e51a442f813504b2072c1428b7717ba2f5c3618b650f420f1c4488b8931520a6c190892905264aca3f3c1970fce2f6ccb28bc3012e2ddc5b2820517ba0f143d08b3301aa0e5c05d966921de207c1f583e510f20bbc14d91c517351f9e5b287e70bd90bbe1e287a110564d0417788788fcf0e6404b8b77040a2f742d983c50f4224245e1892310564d0443c98310f960bbcb1487cd053604d43a68b9b01b21ae41e384e90f7b1f64190472b873a0a94a5585648e0f616c2f6c19716650a1609e8b9a822f08341e682732e9a5ab41fb81db080d025e5ee85ed022e0a145d5870717b60ebc2d687a5171205c43958f0d17ae0cdc04b472bab0a573c2fe85b3078a2e241c483dd11064d043e686b9105658a406c888510a61cac4a187818d621274273476988760054286472bab0a1a7c5e18b650ce20ebc5c482db169a630c0d7899f24aa12bc924470797122eac2d983c507120f7444193410f9a1ae44159629110a24ec39583ab12862f0cace859d17ae3d64145867130ce1c1a395c6b901b22d94339c7c10cdf537c5e14285832e045a090c14f3075045e04685ed1712093c5ee83c513022ccc1c9828517560f74441888510562084c18962912862f0c2cf921d3262045c09087e085e702341c983dd110a20842d096811eb21e5c9af865f012a1f9c3954285966617b45c48bdd0cde2f6c2d282f3050a2d92179d6610792083414486ab276e2f0c40f82f28cdf21bc5ec428587460e4cadc87bf179a19c45a687250246615c0d788251046215c4368285044117b65ee85b3078a19bc0b883a70b4e17b45ed87a517b2585c5cd83cd054a09cca5a838516ca080c1098197175659341a2838b11062214c3098171f964d0442980d90d7204d43e5874d2706076c0ec861b038e17c433882df035a5eaa2f6c3c5032e2eacbf0838f057a220c5cd83cd054a471419185ed17b119be5ee85b3078a2ccc3378b65072e19cc5d598f1300e24f45e1467397b22f34b0b97ad173620842b2466f811a093c1e289810cde2eac1c683dd110622144158821306258a433989431786487405b81010fc119cec98859b179919be144980f04170d245ec96171735025e4db8b77041a16cc3d083b70432618417383df1736))) (q (ReplayFast.packedGroup 6 0x3a6c7508e9d057a56a41a296291c2e1ae406c83cd050e1f864ff8cd08ec70edc1c783dd110a24ecace88b9071e0f74442893b11064d042ce959d1eb25a045768ec50cee1a0cad49657057a184c388876311c61f9210dc07f0436237c45087e1076e168c1c783dd110622144a188eb1b46234460e47e191e2168c9e8888305e6081404b93d11106217424b83b50fc2590c35c80e104b91f861da838f2a6a19c43f08f5891e3168c1ea819911a305c408b48a191be086c03f83b71142367467d99670b32364a450c09711a2025c9e8888310ba20ac24b83b71a82081407096ed04ba15c435c8f592c862282468c3b711a2350c1a2880d1a75234633f88d091c363f40cc40e381c653da46fc07f11be0edc48a48df843601fc04b83d503324f44442893b071e5cc433898b50fc315c47be408d811a1f820e8c08d03a1001e0468006918b023446248b5811a2382452c08d11e11f9604688de8fb702343ed47dd811a1f921b4c08d0fb9086e03f88b50436025c1b48d891a6208144e580e10fee240c750436986d25a0c67d4369876e0f5445296831a225ce41b4421b876e086c48acd9f068a20346c9421b876e025c9e8821b110620ac4e580e1031e3a8409e8903ae0a0f3c70b421b8b3a025c7ac821b13964f44444880b110a24ec1c780e11206020c673421b8ce20f54a329705079e23e4b53835125a2086c0cc84ad018e1084960490381f65cd407b48f9868a0cac71248d99d921cbc75a48b5916a01fa468c38f01c24d22466ce9b2d06350245ac3b7116a3b0445cc345101a3aba45ac3b7071e0f74442893b2b3a3a7492f8e90915f221441097af1d2122969e8813d1a252206146864111011b160549666841702cc3f1407f80fe082c36246418dba4fb4a9384790e19185ea9f814c85e7250c6a3420b85e6082c320820b05e6168c9f798e10dc61b7c30b88a4914f367c4538e248c2f1e9c24b88af0b9255642088616915f5a9c0a786091eba04f4712976d1c392296474820a8c83248c4a186408cdf599caa893ba85b36524536420b85e619bc105828d2b92229416c8e9c914b19bc179820b012e5e444148945051a1b74a66870a8d230a347cb85f5073e461c10684c10e721a4431296b3004a1ea4181420b812e082c6c488a50f2e207c41596ab208e3a82452ce9d016234c4147904705b33a84b0b886f1c2e110c6ec420b812e5e44059881f105220ac4a290471212229416c839b0b420a3c221820b01c25aac673808313bd0b6616c8e291b46229e1de9684914b33ecb558d468cdf0bcc3378e9d2eda3a42337c09730a619ba440c6dd304e1c3441395268b8f599c2e393ba85e72204179904727da319c452828d0dba609c386952708f2209a452c5b3078a125c2d18097183a5aac41989510f9a228e35c94df2a4e590cc8593bb2ab246e2179c097110231348238c670b3a229460e83c9051a1b74386870b0bea318cb0b8c3708860bcc49c88a3276d22968238c670b660f142ce96ab01c256fc41688311066303c49d885f12a20a3c3e686b90e1619c43da8359072a30ac2218c3712ae2fe2440cc611102025c4528c67128624e44538c0f073219fc3da859918ad229ebb18c1d0792250c42482892e9a072c6318bf901060d1c31f81fe914b025c2d193ef31c24eb435c86df0e9a30740708c630a364d5c6208c370a5a315caac84110e5e48dc2fe91570d525f5228dc4f30a3522066308097189a19f445388a51102319a453cc4d012e303c35980d52b752296bb18c1d079219f42788289041a4edc4898c6329a62fe2440d3ef275a1ae460e886381c2213e33e84f1122a1bdc1ac8355269520761028a6a900302cc27785671f391fd624b92370b260ffc8b147b3810a62ba3cfc3bd027a1c4e08d996c8d8b01fc0cc4521810a5f3a28dc0850c7a247203fc19700fd12969bb962880ff146c03f85210e2a346c1cc95c91cba609c06c9629105a24ec2528e588a43146c290807e8b8f642caa84521b1fa346c1cc85a702e2396408b8e5d128624e4252d25f1c99045e24b87a728ca4d342c9871d01335a84286407f8a3601fc04680972b9239742d98e450b3a1e7c36e80991a361f0434380b512722504415934110ae22dcc1896292b52595c09b813b01b2036c30984e7092612fc4338223124e1c4c103898c8133572472e8e450b3a05c41d5828b041a171c72c8939119e585c6df81171c0101fe28d8e45011a396404b8d7101c21674540879f0fea39742d996ab286e20b441888330e9e1d54464893b12a256a43628801103a1ecc3d783590d06129425684b111c2218c04c807f1c9a02342b485210a0604743f2407f9016038403f80f6903b1cbc726480185da32e23face590db21f5c1e7814f1c0204f4199835123cd146e28d87f51cae20749d68e5d128624e4400481d8ce219fcb988d1a900339342cc95570f6a36fc1cc95e31a360334b609731014e4eec2f8955101d61fee219874a8feb396472b8e450cfa025c2788e4d0fcf1cbc99094b926451ec604284f310f5146e72b87b11c8a025c6b897631cba1e9c2d38171092e164c27f8e591c9a16642b4872f0fce346c102995711f224fc05488cb27760ffc28d47e78b325b04b9881150ce2429c28f47b1812e35c472c859d09e219f43d88e4c8fc7038407c8805100e20ac459925d2dd91ec61e080e10ad2) (q (ReplayFast.packedGroup 6 0x1d3c45a87dd010202bc07e420b8416025c72b8e4509e2001c1418d1b016a1a043888c3b0b3e59a4497882501b222dc3f584bd092638b437b47119c8a395c04b800704160a0c68d8681016a13c41d78a711cba0f142d984a501b24e1c35c95852b9e17f43c047078cce139a306c3af054a17c40e3861b2d7e268a141ce57075a29c472e85b3078a083472284f10b4a39649d28671270e1ae43838c3b0166129406c860d079a0a1c1418cb91ef208f47df460d9cba38043bc99250c1a442a383c3ad14e2397472c87a502e2585c700827319720d4c1a392d08c5b15642db420b812e395c72284f1000e16946b8862d1876167c7e0820b1a3619c47a5462d9cae18b4bb18e5c8c5b395c72283af130613c43168dbf1c023964194814f069a04f48ed462d875e260c700868f06e6573c0b88e4509e2177439e82db0fa220dc3d8887b0c4218b471c807d09150fce19b8569023e0fca2edc49727f2176a37cc38d14cd1bd6c0383df068a350a364c34524d91b06063801c8c1b08f495a429f9d425d8c6c44139866e15a43098733023e52f40c8829f053a0b143cd88110c1a44ac09c8764817f15a405f4691816a1a0411246898e3a043c286467b8d4e1a5401246738106534c25a80fc8c271ccc08f98bc8a37367c74e848318c5145631c867b0df51046bf4897887df3b149da8e2287a732ac671875919cd0da62e2954e86b72b7c1ee42a3865a503212cc2a30e620962151cddf0e5e37aa12dc3b90e0d026604b80d5013243ba12cc7371d6108863ee88b4822f07ecc1240abaf7e5e4204cc099016a02cc60740999a6202c46264007800e045c72d80ab01323b2c2d988651106096c1ef4099a75a026208bc0990156220400380970156026476185a3275a3b2c2d988651226045c06c94df0e961ae42118ce51d8e020c31f86f90dea13cc3388e81246e0d6c2b48eb2822f16cc4328849100a58a441989512b521ae4763822119ca020c31f80f703fe072c0cb873918ca02c46a240998132001c6d0809705460f540558199022e3b2c2d98f7d31fa0e2c6a2411785460f54055819902e202642d181168133001c04b82a307aa09640cc8ecb1d8e0d1400382a31b42025c07083df1106217410d8e270f4e02ac24b85a302e2164c0038da1012e038415183b501321ae4342825d1a8a080c06696c121a262ec9dd4099a9be145404c42a3800e396c0038da10156168c04b82a31d965aac4198951092e4fb445195a88547001c0cb8c6507964fbcc7086b90e9a184c0038da1012e03840558ec70a364d5c7408e270b4617247599559082202a491b89d10d52207cc368d44850b06c40c782698e9a20c441587d110be220c35c868883630edc195813d031e20c4417882b10be21d444183ee82f70a2436e870b0d221c32055c00702f6396c1db80971d3e2be4b858c6502e202ac9d68ecb0f4216cc1738e27079a09a46a2838b300e220c444882b26822134b1498312b52595c06c80df01b604d409b86b90e9a4e0c0e58ce5329a020c1a081fd035e06c46f687dd074e0a9476383850e9e080c151887884d3001c04b85b305ce389c1e683b72e1631940b883ab041a3394041834107be6184441888901b24edcc38880b051609a40ec8ec309e203f4054996f09d26534a7a87f320d102ae6d080e101563b2cc30825b86823392055c0e10436389c1db83cf1d8e0d141ef88831056063c09d81372e0a3b0c7138ec7068a0f7c44487eb1016220c42e83cf15f213c48d996bb0d8202bc055808306d22104a8f975104b5086e1db83d282f7001c74f821b1d96025c33983c9032e3194059817b1d860a347cb8f9921de03541cf820d230e5d34181828482f7001c74f809704363b2c339819718ca167c05986eb09e205ec6a280d50d661a04884417b894a03641e4820d051213049db86b9100a207ca3480fd02aa05ea339cda12d5620b4410819718ca02cc4e88eb28437001c04b83cb032e319410d93ad1b41086e05980e1043646cc309d7051d85086e0708125900a201ca0e882106b2591a03fc091207901762d983b7015a16741c78f592d020f74341867711064d04ab795a90c261c44364400780fe086c3b18007275a01741db9807110a24ec441838f05e6497c09242f392863b22092c9431d6901766a397e105e6220a003c763043601fc04b93ad11a25f8444288210ce6025c03f876304364eb446888d90772093c1c783dd11062214444888710564d0449d884d102e233437586dd11be5a0c55e96292cae60c406c805d01b61d3409a8137270633440e58083068207fc0fe8e9d0f0e06bc0d8925f2fba049400348df87720e3c1ee8883268234c4507859d2b52595c7ac96810cbe184c38886830d931b2448788c4919b0ee41c7809707ba221449d83d50d662334ace8d310cfe5a8a46cc38f11b25a0c15e8e1691b30af468848d19d425a0c6a347e5868a0cdc6f5476380fe086c3b193ad0fca543a45cc411246d22863d493d48fcb0edc1c783dd11062214415934112765cc43f286710d7262d42b885990f9a3ad23f2d73129be19c406c98b50ae206523b1c07f04364eb404b8763275a0a2c1db820d071e0f7444187e51d420af49db83cd1c2d1f9636e83b7071e0f74441882b051608342ce968111b24edcb1483cd01b256c23b1c3b7041a0e3c1ee8883111220ac9a0884d0ec6) (ReplayFast.packedGroup 6 0x1efc28793a491034a9c8a280f320c521ee023943c8ec750a43b18bd090d3136c8ba4865965a2edcc2b8b828e3f1c7c403485582e6602a107c49709c6556439a40c5841e031400e48499f162cc408c8b86906f123c24485f90841201e3d3820d13f91ec63d896c08ff70d14c7947e182ae4b523d8c5ab019a125c37a43278fc20c9c3d88e048fc30c9c3f047e58292051c00e47e1868a0cdc6db47cd865638c23d8c33f1b5d1e1e3c38dc31cca1cdc72847879ca637143978dbc8f030ccc652476585621734a64476397ca1cdc5c6432786660c9a190c2a506411a5e35486970049083e107801c822f045c0f7472bad3a4a9a388d3a932851bd6268964b09a91b6e955977d23091b06aee89e71efe4b9a35fd2d523ce057483946738a0e154a330cf9b247118ee84798dd229d083e10795548c5b17cc588460d807e268a2edc3451bed066e28387228017002c0cd45bf8e2a2902290c0c10d81146e1d58171041a0f3445095cf2b0a143e353874687df5d8c6b743918b8a4a2a15bc52d0db50a7e00a8009025d0a160cb803684b705548c740af82ae480201bc0070b4a00dca8b80af0d3e3c5c3dd96b72a6a176cbec9236815f02bc0cc41c3a20643e428c90b883630ce442a4121807617cc0e140af824200dc00395172b9e561434c868d0b4a16dc057825b0ab2025cae795850d3205c43a393f90926573cac286990e8e1c6c3f283b70e4a19c41d78171050a594c4418885110e20ac40b81b12d5658a4b9b829f056e02a4077980913450ade42987a5307e55e4101811f002e364c1e68e1c853f355c6d983cd06a647120d8cea11d6a06c46f74285876e351c6988d3b1a0e350c2d98597023e0e24c408fef1e02221407780f3288102be16d80af0add096eac2868d075e545cae486d928ca178c31082910e1906c605a811f2af1048601b80070b4a16dc04b95170ab239647228d1b016a573c39295850d1a1a643388e4d05b615bc0578dbf067e047cabc881512d232e2057c73d038e1744c17978d086251f403484e31346127c2f84037815e04841db8037000e06c476289431106096cc3f8c6084b73d4437a41b183620662105c34504035abcbd74121824206620fec38d2fad0746399879a824302bc003803703623d440e8812102732b7cb264121806e02bc0038f51036207441a28d4704f6221c3f488171112202c44288c910d6214c441885d07160edc24b83af02e2025c25085a50f4a3ad42b481391bde578c15381fd0402082c054825b070a52d4101983f0ce2048212dc3cd029e38a410d813d01b205b4a6f80f304da472a105d5e3134657c409385f10aea1fea100ce830cde02a429041fd800e3d446a381710b4a1e9424b859309fe025c6d185bf01c215c4a2b86b92c86268cac093ba83a3350c13d82f3110506c624b81710b4a573c775958527f21a9434980250ade10c4cb141218c3610c43729526815f066401b8007012e02bc72e8e571cb20ebc2d28f511a3639344a1892b118e21a442888491026125c2b481211b7e0e440c8811f067e1ccc1ff82c1277664541b180a92ded04867268569054e32e431f834701065f74100879b022a2592057c007075e00dc53889832c92380414a812081334e0c0ed865c806f082c04b8099275a02bc7628e9b07720a1405780070132082c04b8ec1068a4eb476283df11064d04b2b83ef068a4eb4762986101b20f7c44193412cae1d344159831026a56a435c8ce12706076c0ec81cb0eaa1d3c44388171112213406d80df07721e8457685a5026e020c0ff81fd0c761e1c0b7803709ce1f7424f849d116a18343308de907120ada057c00701324eb41058097036202bc626838d1d420ee412d40af812e001c1058099036207441dc970b138202bc63141d1a75a319c76496ff104259fa0d8c3af14e206c42878ea08363573c39295850ce20ebc5388171049e16943d284f10b6e156416d81b1068a24cc95392f507be4b44444880b0fd619cc28a86fb0dee18dc35c8ce70e9e1d6435d81d124fa099c3f984e8836313c41db8ec91d62165c0d8829e8a1f3a742d99617068a59347f78e171106222406c882b26822134c1895a92cae04d435c874d0fc24e0a14fc7e507be221c40b888326821e846f585b330c256a408f80d90d72139c2498ce306a6219c4b4850f257106c62d982e71c4a09cc6a186f519c6222440595e88133082c003809701323a6c6ce83b503620a16b858c6083633b041a281b11d820d141d789831c460a0e07083b5027a0a120d8c3df13763b1204cc20b013206c4626838d1b120ed412dc8af07b906c604c8d89012e082c00383af053e260c070821b1c2d026604b820b000e169427881b105060ee428d80992e160eb460e93a50d8619c412d4283812e082c1db970b18ce082c1db8097000e0264b8581a9183a30dc134c0e10435026614a80988363025c10581b107720a0a12dc9192c9906c600385a5075e082c04b87bf0e4a13c40d8825b1b463b2407083451fde5aec1ef85710aee220c44285b7105623242ac8eb50e56063a0d8c1b1075e169427893a50ce21efc392834507be22243f586f70d721f443a6862d126506c61db83af1306367c0708e25114e23e413481b085075d8c5158d9f015f16cc27883452c9a6184441888901be036c415934110161facc1887cd2cae145409b86bf0d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30a2549c0930f21096e12d816102b6459a548d03b20e6055c8144a35946a5eb2198c3312a411e063c08cba951f1d745d14a8d86665ea2545c7570ec22e7a544c3a92e052a1601e945495074abcc68906285830cfc1604a8186d2143253fd4d72f9129ee22c8a7a94fb1f640f1807309d1116653e845914ad29f6229845f08c241ea226d08b2ec211348404a7bb2b6422252ec0790299292e0aa919a945f041ca1840eda50e03b48ad815d203928763138024923f16bc51747db878a1d5c64b473b8fb6247c39d49db840a210e1cb89da834f039c0d387d4867b04640b5833d14611fbe421873a8ae713e406e41d18ad2074219ec5731025048e399812330ae4e7419e40e5a7e20394cc4882d0f061fba4fec13f28d11fc61ab87f092c704f41998a0a90c3005400496cc8fdf21ac3b646639e2a1fbc33144c98e7a1322394c86128ad14b634986a50a591be61a28a1c8af7220c2bd99008d7b0cdc9b898b68ceb52d44fe45338a664facb5441018b3e1be205bc439138102361c683b90f42258c44287290b660e342cf83b912c6654c4d58a4b110602dc080882b011a0652331c393300506061c981810e66612a0e0c18129e23c5205cc1c10172600224ac6df0bba1cd437084c88413125435e86750412198a0a2c5b1065a05143ae951d06ae26aa43cc5010aba29720d0c1a1034621e253ac34307b129b630f846c8d1f0ea43474827904e139a234c56d08d129ae296917a94d31cf419a4a6784062812532d69527c61c3a50ac5a50809284e27384e9093e10cc2f842c9854a0b7a158c04f2cc217f41d185a50f4a0f24144820d230e3e5c50a8017032e0b242ef8a1305620034c4289188e0f1efc9d285fd0d6219943834a598ada5c32208c7590821295e978931508b6422a52ac353140a0d42527d92f1dca3f62524d29921de12bc9534a47a58243dc25792d0948b038435c884e824b04948d946d38ae23e8215bc1710756201a005d5850d325ee42d684b7075e05c43d383cf0da60adc0054a31946246c243fc87f236115ce2b9935a8da712dc20285c10da528f6c9f983502991d463a88c27023e312a3a8c1190236375a369c6d30ea128d651a881e947719c4ac34a39972e02c4687487f82320cfc43f4a3591a64db2519c74d07825ed2518c11910fd1e3e1cd8687040a276a04ec5f10315002e3a886d30f1e0cd4450809d0016085a517c1410ec24db21b5c36b07d928ae19582f8856f12dc15b8699274919361a4864c9453020cbe54a23966259a45b14a21905657da109c2131409287e0f0812e943704fc8ea4a178f822ce2509c4c10e7221ec0ed867a942364943ab8e048bdb0edc2f64a0f81060cbc0b64a098d022822506c1c705bd28261c598f106be276a502c3cd28652806a7a982c93ff2ca405a8c0493fb16b4ac284f908090636002818c93f359a46a4431f863e0ceca2f49f586920c924f8d241119d27bea9786b093d71a0463549e98d0e3b424f2c13d06663cf24edd66901765f9a050c0a1266a5a624ead0471b21273ebb68d2e939b239462849c9aeda2f024e3c72f1819271621789c085a3179c22882d093870cfc79849c1a68220acaf098312cae16247b649bd93a233e24ddc9bb016602d460049bb96ae2c924dccfe1167602ec5b647c3809a1f0a309c3450c2523ce19b88f28033180400c498ba92e262a29cc53927dd1db61c9876c832315a40c84523878e148a187c30f319526ce23b9560935f01a4a7743258512603a128c32504a126ae1db8fca93530fdcb4b49a586663f3a2f1c3af0bc5225e61e8f051cd119aeb7c866b0c4e225a4d0d3f31c5502960528216880b0ea40e387be880710142018220933b0404046499b8656258a2e9c5d30cd248a24cbc38b2819263e6a6867d1aa51b0e3618b72931b51d4306c03d0c19262ea258742831b08340c649858eb22ca23e3c7c725210c260fc922683bf077c3ec95290612155a4c0c043084125f629081832b7919ae21791690cd524f69e3965b048911b623686528cd710bcb7c893d273619aa4b8c7a52b0a16b44b8400f8d9a003a4bdc6cd004925e68a180f320b125de386870b09d217d421784370cb10c063b58773060125d603693d892e70fec84b4971802e19ea4b6c6650c3e1bf4374496ba33e47f40aa908e92cb642c210400f8796003a4b0c5810a9d14e61e5853892b30f1c450472b8e5645123eec0df01b61f720c6c1d9031a2c224a7c1db129d21ee144820d073e21ea471c0710219063615681db03190c0618088e2929f1dcc18e47c3a4ca45bc3e1493d885e24da0a3c5210306051c9714925a8e23f5c492492992223d3a43dcef910f60912124d86504912496c41814a83df49cc95781ed244d04ce02191b4826304c409981f103ee486a08bc1ef022e41cc0f99276923b661c839997d25a904ce099926684b7096c8f34919851208341cf94db1df11e468c1917f02ce1e420f3c5c121c107860b993c083bf079cad9950303be0784b99466b8cd61ba248ad44300e210e42aa4903ad42642c09748f98492180412148f18b1e5dd402f48e3ade200923b6c29d0232628a22cc46508b241da262d7ef09891b8e371876c91bf0a7c9d948d9890e010c24748d190aa15d2466d4650db21504a9348af8ba210dca9346038832180c56748a78dc21f42451d179048d16061d685810a0e) (ReplayFast.packedGroup 6 0x168cb724921937602c460d47b38b4648da394c6b3221116361e080e10e525a322c3c58722ca477c0b090368b0f161c8c5815520dd161e0ad8157204d14ce2998ab502ce059480d4533a05e47740b1915c89af01f449085ce870749e48e3852f25050dee4dc80b118a90db64c7836d0d022bb21b6c9e91d4d0c66605867f18a5052e60889eb189d01467cb8289051a5424075826705120a3402883c904de052c18c817306da0dec0ba801d029a60e4a28871729350c661c1859106da05c42c3837b27a61f4c18c88f50ce214cc0048a011dc2200cc3784d7178a020c7748ed5065e28e2299c8f718ad0c660b997df06320e0e1b6817106f664e218cc3191e560e0c29980b11686586c04b453382e22fc4b0d8bf8870731e4b0d8c7e863305c46438b5517fe3c3c658414b80a20a34144826f04ce16440b9836d02e20dec2c681750792052c9e987d32fbe155c03a801d2eea610cc1c8437012257f47718319190e2d545ff8cb119e2337c3d98ccc86333cac18c838301622d44b0b8b42870705c45fe961717e10c6663c96171905052e7a9854104de5822028c28d051209bc133859102e60dec1e480512a120c5c18c8071029a15342714051851a0a24a84805102e2024c0b997df159d0146146828904de4fbc1338c4d070616440b981710b0e036407585750b6e052c27197750126156423984792c6a11ec29981c51e0e014406a8fa318ca2934631815b1ead29366568ce919da32045268b4e98cb05847a44c638de23f12299cfe32cc258c4b5b80071e3a14ca626c5910b0e3134048961f0b6d3136a848c4c8a6732a4667853319a9315e770890b1dc5313677090311dc530ee1be800505ad30b600b8746971718349b24add8ae253aa54cd2410f5d016602c802983d600a24cec39f051e5c0241ec5f90bfe1c3a202c67d0dd906561cd89dd0dda29cc49c8031105606840c9899d03290b0622b999683770a941e694b5080a04161e6877315b900ee1e287a10ad20e5c2cd811b0d5e207c41288231056068442b881710da232cb1498312fba5f4428f810501620e5c56b822306c617cc01d87dd107a0b040dd4a4da76a293462c87db18c12936171814f072e02c4199813d147e43247ad8eaf098e2a642c94811854a110c1e383490ee60c640ed82928f670ccc042839722bd1c4e2d8813f0e2511be5c58df108de30b43d9811b1bc11ece2378c2d0f66208c40b8de10ad25f7464f47b3a6be5e546f98ddb2c9234240bcc39702f111be6268df1171630ec6fa85b3149a0d1493697eb1bd20f7c4418889110e250c4e2880b102e376c6e787b300ba2044054846f1be51a2e27480690d1531360cb8dc09877065c6e08c3b075e29c44c18d591b6a2e2c141c32b050530ee6f881971b8237cc1db8345101a378261ac091211d275e2d989d6985707dc0f89218985349fc93181e925b501e603c806b0915309e7c681f91dcd0cf619f833c97bb0d1c7814b1f992e2c7c3c298e897b715a44f24bd98b3e02cc4ef4a7b8bea50aa52bc7a90f56009226ec4dd22e9116653d845917b2295c22b92f697b3118cc9a4bd7a0a24a1407a90e6979b2f3466e873119392f36397873319452f0e31e9400975739a4b418d2297371664cb34b89876e3fc41ee4b778eae0f14aca4b65877253825abc0b50d02088a1f8c3b907e12a3ecba867f0cfa34ba1c8c3910a192a2e5458a8e969b0ed4799968c96671c642864aa182e21b745504b25ad3622822dfd7eb175d09161068970831b03342df86ab1df1029e1d58171014e1b74145820d079a228458481db031a101c1224b1daeca2e4a550d4df01d6549c2d5849711e2215421b85930186141c5504b1b823e046462f4b19892e23c4c588aa2962f04fc01b4b15822a63a2589cb3510de2f7a588d81b14512c3eca494ec951f2a3c5f34b0b80d6053251cca3913fd2c261459390960b137c2c946e18d4a1a4c3704a119422399c3ae8e06960358a435c934295ff0f34ad84afb871e550a57cd8010b91074619f81d0942314945084971875625c24aec4f112b92bd62cd979e95e716bcabe44598ab21162573c3b715cd259e1d197a6860f259c0494301860e0c024b8c17112e10b9617287d0802f1ea400b41af8c7e06bc93349ff93fe30d23fcc45d03f21fe2578c7370e663aa2577c88304f52bb633f8eac95d3125c9e24ae7878a0f046bb498b8f16262c9cd43e1a1720afc8814329a7960f8214ec9b91795060605d829d06520602331c29d0652198a53ac38b14e924b6496995685f73e5c17d45ad8b5a56143468404931f263c69c4973a7ca1b9c17ac74d05e90fee1fd897320e50fee1fd985124710fee0fa83fb24cd084e0ba82129447288c5e04a39816628e2571c3cd03b20c8256ec1db064113ae24b8575086e177c2754adba68a09ea56bc3972fce6552569c02d0375035e4cc80d695a30e5ccc64acf81222a42566cbd12fd62f52565c7571961234624b88d0949f64bc5278ee51dbe2b2a564c1e102552b0e225930a92f325e494f4abfa6624c3c297920486134abc18490629523096c548479dabc61e7255ec3eb25552ae65e786af16692ad67ca9034955f0024ad24aa98f4e5432552c8832ce5285eb348a169547125ca939643086e2a8611f9534953f026c00e4a9b906220ac42f888333152a6627f89ac885710ac4484a978e5e)) (q (ReplayFast.packedGroup 6 0xb7c15283508a5714ac96346c188fe196a19ed27503da30a2011c33d0d82279c0114abd887210cc2b74ab98a8211ccb134ab58b664e12546c75d159529d61a08347065e3812532c4b1095a439486981e921e128fe95e92cd095e43d24f2d1753209274e1a28341065632ba4aac59915a91ef67c489d28ceb28b44fb433d8d820cf422b843f21090cf683d844b25d50c4e189959080771fe4753803b147e386201dc6751c8e00ec75287bd0ff23a9c177833c807719d472387bd0ff23a9c2d2804f2b723a8c0cb87250ce23a4c1e285b3016e313c2b4811b13ca386401d8d330562271c66947bd8cea391c4aa8135027e04f474d8e19078e299475285a5009e56e42fe8b030e8e0ac42c087170e361ef42ab4a659d4619d4723846f032e21bc627495588de1fe475386751c8e065c6279831072620b441097ad1d25253619f98e88ff302dc3fc93ad1b151fe675180e10cea391cc70874d27de1ae43fc93571c311fe61e093f31d3647ac09f85631622334a33ac6751d36653c41588832ce6334a33ad511189e05c405b8e931d460d143fc8e1914ca3a9c1dc880d1d4a1e941d785b324da362c1e6894d08de0a941398674929b0ee42b48345023e0e24c408733129a0fcc4aa8f01110e1d5404180810fd23cec3cd4a658ff24fcc70c47f99d463a4ca888c4f016e211c75283af147e3a9c53887f8947f585c75147f98506362a19ec197189d09062b1833c816f1fe45d680b704822f840cb8b128ff32c8c120c24103321fe45ef4099879a02623fcc3af016e09045d68bcf0aa62f8c538898316f209445ce45538ad2047c3998337076e0e242d99881129a3cf4442888707e63c043aa813b10d61fa401782c503a217cc3fc4241816e090404b804f0e4a2f3c2af819721c62cd2120caf917be02dc5e7833f02320e4c02785a52b7217f41d182b330ae282c2e187472bce208c09a812d0a0e205c2a9856d169e2f745dc40b7816e2e741208be32c2e2f7a05bcb4f08de09045f180b7175a15944108a3f13ea2d9c0cb8ab8947f02dc5d6846f04822f8c4e38be105de2be24e3c3c7054a0e743d285a52b72110cc3793fb052502de1208be3078a2f7c05b8b351e0a2f3a05bc24117c60f145ef8b4f016e2d9c5328a74816f2a342d3846f074e28fc4e382d303162d3c5ef824117c6585c5ce82a52fd6025c4be8993016e220a546c5a708de0e9c51f89c705a6062c1208be317be5fac04b9617173a0d142d98135029226ac0a3838b16cd271e2378ab517c228fc1208be317be5fac04b9617173a0f142d98af7026a271a532cbdf147e1c941208be3078a0d145e785692fd6025c44387e90f362f0c4eb8bb8938f2d3c392834507aa2f3c2b495950e9a0c747888b8b0fb20a5c2aa89c720a128fe23783a70b4e2ad43df8be0938f15b40438bb88d1f1b8c33d4241938e1c945ef846f147e2cd42d38197074e2eb41a28a8d157a2f843478a712b0a260c1b88b79179e2e742b48a65105e20ac40b888302d6265c08a8b67031609041a882d6957b0e3c50c89ab15ba2212546c345076e04f45ce8983151a2f8251fcbdf157a2e741999511175a06945f0839b147e2f3a55ecabd08dd271e2378b43138e2eb25a1c46f16322c8e5f08ab5876e2ad45ef4b198b4a3c8a57cc19716692bde5ef8abd17c660c441588832c992af61e78bdf0d1e2f844e38bad076e2ad61a28a8d901a2f3a4e3c197166a06945f0839d275a2de41e089c7173a4fcc1528349012e16c409f996d022a2be2532c9c7175a59f404b83bd065604f40c780d914ca2f845e7880d17bd29962d395cf0dc6177417287d10a8e63da4e3c1a5032e2f8459a8bdf073604f41998a0b179d24c695898db255d24ae33f8ea891475a5445148ef871a3d0a1dfc333077d065633e819491ab157c53247f1868a23ba1dfc759077e1cbc5468793a4961fc449541b3aa1e301c0d98c1118262bdc60b93ef0d722354604863d0ad62c8c279879312621facbb44793834a3054c70874d138e1e4a46acc1311aa2ad42b48c0c956b304ca878c0715ee305c55a8c0f27e630141998abd25a92ad6609950f180e2bdc60b98e10a4a04fc2b19201029e0c3496a834717d52356609950f180e2bdc60b81a5182a63843a6856d181e30342d8813f26da235449d925f06aa2ad24ebc56d13ad2bde57b8c132fd6303c576c56d15d92bdea878c07036630446048b23010a13cc61a4aed878a275a2bdc5b3078a5a440c94251827a48b42bd8250959f18fc5729672956b325c76b874d22f63012532c337023e2bda0d9cab5182629940d94ab58332304c6078c0d156a1f6c60b41b398022b3c60a81b3208e305a0d9cb23078230342d987db2d5606cc607883307d625445f58469068e65da567cc01181a013c0d2966132ca16943928c170ce2302c3ed8c0f16465aac41688b3119216dc2b68c0909de387a532ca65159e304a532d5c9182e16cc1468a65182a06cc6094a65981a0a3460585a5164616dc2b68a651812021420084ef20ee0b84aa041b3981a1eb439781b315d92b3e6069965182a1cbc5678c01051a572460b961715db30142218c0301261adcacb4acf8b462c8c12780e1208e305ca1286b929be2a8ca938b1900ea642ca274ab5b1c21d34ae48ca71801293627898cc9473065cbea4a019286207a4f5d1750a1927a60cb8c1a931f) (q (ReplayFast.packedGroup 6 0x173c5f98091068e020c7fe83eb1ffd18de3928b1881bf311431b8c4901be310409f8563165a1b14afb882f102e28a45f946c581c24eb460c463781be5fac62040df81be30e46228c3f0b321cbc3ca8c3d0b4618dc01993f318921b1492f87af119e0e1c3388c25054a0d2491b917932b118de31b8c3f188a156406f8c392c2e0ef409e8c490f261d34c7047b589525c123cac637187e31142ac80df18721ed462498e127e61d3401983bd027a1e4e199872f0f261e523dacc45187e166406f8c392c2e00cc3da86c5119e110c61246c58c6e3114b0b8033187e1cbc2ac80df187224fc49d86c5102e21b43f48565064630943b7879b17e60e54561816e8f6b037c61c87b507d61b123dacc45187e1cbc2cc80df18721f043d78c090cfa0a3c62146c581be30e4622961700660f1c61f8939127647142b2829b184a0cfc9c946378f5a1b146218863036619fc31b80d50d66173c88446378d8a310c43181b30cfe1eb4ad386371892250c49c87b50b3230fa431c63718921b1462193ed165a5d8c60c80df18720f24144820d276e24e402f8c3d1f2e61ec61285230066585c62246c581be30e49f68c3d0c6e312436281b30f823c7c49c46c5965a0a3c0bd8c1901c25094a1b86b90e9a47e448a976b311118de9f680df18720f2c9f786b92e0a310c5968c3d275a218c60c40df81be18dc62486c5076626c69f98032925f4fcc2b046c5988a27dc61f4637965a272c4d897e100ba220c4a18c3c8ac30a0c01940df87aa00dc06dc3b7071e5b52019c0db1bfa2e5406f8e13034a38542b08c330c6e34343628e0f32ca382406a9669103e20acb5596291ac2036414686dd239e1c3401982808d8b158461986371a1a0e5c5ca80db1bfa037c70981a51c2a1b1449797f71ac124be9f685592cc21a4c0d28e150b660f1402785a50f4a24bca6f952701b20144211913709ba58a427f8e0d2ada2642497d3ed0ab230cc39286b90dca2854705876f0b3655dcbd646c581b637f45ca86371a1a158461980df1c261bacb30804f0bfa3824358859f09e23f04332849d0cd224bc6b080d9079253ca31bc0db1bfa037c70981a51c2a16cc2b08c33172a545cb248e0f1c120ac44ae8d608ac3036c0cb8dfc81bf036c6fe80df032e30ca201c8210d461b143cb40df8806384206dc3b701b6384c06f8e1088075db470540df93ee382a06dce1107aa503c5ca8a9d1a1a545c70796491c1213c42d283ad0f7e1c949d2867114b60f7c441888910561fac37d86f70c6e1ae470585610ad224cc3a687d11c2a6184c1886bb0e9e4bd406d80df026e100a54ecb95155630cc0588c07153a36c2603c0b10b4a0ea49d28e0b0ce2166c99e835f15ad2aae10c83d5281e0f7c4428853075e2e546038e1507be220c2d28aab30c203644a18706980f561433895cf07160ebc2d28a711ac2561c05480b532de38248b793b8955738442d285b71c162aac70495171a1a0e2c1dc83d50ade503c78283db1866220c44295852b9e2704429886b172a19c43468437016a071cc1f8db106c6184a602cdfd2c2e38f2601cbaf0ad22ea2600c05f06f52f860bb876f26be374a586cbc10ad22f1a400cbb70ad22eea3fac08b012201bc243442b854a0f1c2154713acaa207c42e8873161919361ce864c87e30f5437583f08ddb20ac7ba4259971a1bb46fb82590f0e2f8461787131bf24eb4b9c8d5b050636da389c38f057a272c6db8d5b014e342cbf096831106250c6ee42599bc6065c8238c2f1bf20e6cbd683c514a6207c3898ddd04b220044e28dd08ddb37dc6f1859908de2e346008c2f0736024c08d97ad1046232cc2986ed1bba19c42d18a531bf21e9c7a693ed0ab21fd2600c1970f0e0edc6fb846f1bc6166460099671a1602b47ac98e31bb930066178be19bc61e1cbd78821110a59cc1574bcd88de2f8476687371d6d247e2d982e690ef073448f88772e492bdec47876c958707e416249e385164eba226c44d1586278c57b9082855f2f341578cee97e304f409f8e1697d731bc3998c5c956317145584be3acae3b3a5f0c7310e663ae232eca570cb92f7631e95b6855f1eb45e68cdb0e6e32820cdc19b055e05321bdc5a32a190a7610c837b0539173e10c85cf2c2202c461e4035806a12bc22b80f522492f0e5e18bb6979f188caeb4bc39c6e2eac73c48979cda225c71a4bad9d1a15a473d4b9d9b0215a46bd4a9596562ea4bb68bb092ff2a548d745cf956a58421dfcb3916762cc459483bf166d135e26b85cf12fe41fa4e6cd35139a3aa25c5cbc9178e2e5c5e583bf17812de635b809310921d8c8d74b678d6e024c424876323191f8690087e12345059695c92c3088a41a2057cb67015e057c0b29166815f02bc8d14b67a5aa463c0ac91e68ff71fec5d7832b173d143e3df93a5002e143a5a7c5a505692d0e1d5989e966b159cc9b4b238d6e46ba0e4c1c90e1d22be34d88af047d2ad605980b5036523b635288ec832b0e6c55a8194811b26dc0464b13876e5c748f541958b661e840ca4b11a40a425c0aa91a895f34b3c57c92df0de64b6257cd2cf15f21bc496b4af98dde4b3a57bcac30892424256ec95b26652b5692a927b3192412a561c44d13c6117c223908493c7118c2308ac293a719f44f147bd871e1ef2226c44d2ec2119422793048f03274c3c042c9874a0b22565c2dd13cf) (ReplayFast.packedGroup 6 0x4e45de896f020215fc1a2809501bd04e60408139071606c405b951716bd06c61ea81b1006e4cfc08041b182720e3406f817107120e2c3d280810b661be408086c9006606c4a8b8d0319ea16b40828c7b026a264c9a298308363349c23782731afd04e62d2808107720f540808139177216cc37c8f7d1cea00cc6bf87f1068a15a4782803707b626ac06f8887026a05c41d78817198e5f7408f81bb08dd04e608083d502721fc401b41398272040437c803305b216cc7be85a52a2e1e941dc83d504f606642d6834502e20ebcae795850b860f6c4d598170e4a19c419a812d110604d435c87190e3627041fa898d110209846aa8cf51af202d40d88d7a84c309849c142d98b4a16dc080808107aa2edc0cc856f0aa609ec2d68b8284f70ee421b89c113e506c608f81b0827304e408041d1931e54d416c94de8103020413d8943154902060e8827b077259cc1a08083110622244159341109a02042d99763123e61840c996572b5235e401980d9026a1d3435c9383039607fc31f8100810302040e8c27b176a1ef45de8101176e0d0c4c9863f110e1fa440081d10f3618dc5c1427b968e09ec0408cc084f71bac1ea894311063e7c13d97e101be31ec5208cca949b0af4019491596e202046bc46f9ac2e04022bfc7ad07720e3c1a283db110620342bf9617006515fe415817100be0f54b148bb701c235ec4a182731785100e5de83f11b050d96681951708dd0a0608097eb000e025c37c9517056239f4bb18d7c82ff1a04ab24101977615fc746817f1c7a0ee408080df071a5c2c1ee8adf1cd904062bf8e8d02fe38f4080894311061ec44c38d2882ff0d941408e8b122a3a145dd857f1d1a05fc694817b1b025aac055882d080639b20bfcbbb01620a04745839b0b422454742857f1d1a2934736817f103e20acb1496ab01b2609c6c04a4d89422454742821905023a2c2d08bbb0afe3a34aef80ab103e360441583c9051a1b74b14870d0e1603642fa85bd0d690a060cb80df0afe3a345dd85a5122a3a143508d2932ca39b4b34881f105658a4b55973701b23604019828d0dba0a0248acbbb122a3a2c0cb80df149a592469480b1154e207c4158a9c954f274473b4a9d922a3a2c526857f1d1a4fb424b85a50f4a58a42ec80d91cfe574cc378cc8949b065c06f857f1d1a2eec48a8e8b0b6639b44ae8d81056234a41cb8a4d0106332248ac57f1d1a2eecbb18d81122a097c1b24915977634a447283648aff2a9c06f8a9d122a38f42bf90471d092a9e54e8197122a38f22bfca9d1cda2eec48a80b31c7a06947459791104a202c2bf8aa6953b2a740d28197275a2eec74580df1b020e6c4d8882d10425eb473b49b181c20f04b46818f000e04f44d84a9d9c7a168c90f80df02e21ec45548d2904f6220c415994f006e141c73b8a9d1d165614555c6e311d92a9e9d68d80953b2adc74683b70b32659c74288cd919a4fb21adc38b06b50a06140870d03b60bf432c4a5b8066017c1398a2582e2543a44bc3b9071a05dc1ee88851042037cb7f83d5112d24560808bba90c712cc73847f39b92615c734475f826e2efa0fec3b903f91c9e0cb876e8df33494bf58d2886cb065c06f42219d1a088406f83651c8217a61058e7a86cb088406f8e831d1a158c1b28dd502320e4c19f813f31d2270c7e8835d102a3a3c4359217009d0d965df822101be3a0c7468563027e33340488347010628a4409881510562084b3d967d2bee0ec41aa803301b2591c15283491ce240bcad7874a844308840cb8e4084433a0c1108e8f15b23a32110ce8d1d060edc1a286f9329e04544158883177e594c69695172d8204ee7448137810239c204ac38f07720f6c44193412b5216cc415968b1356221449d882126be58749a987970bd21c9c0188365027604dc04a87550cbe088237bc0d501de42fa35dcb4b168223545a24645b2ca28922e7c13f027a32aa2bcc64522c114565d490e31701095606f8ba516be2ed412a8b7081df173cb0040818dd61bdc08084f1076e0d141ef88890fd614544419341105602b40778aad1d1e16ccb1498312ade56a435d874f026e1d5445a87dd17ba196c0488081212d03be08083d5076e5c2c06f834507be220c4158885116613c495382972b0a19c42d392d1186a02443af8193031e15e42b880ef09791d7eae795850bfa0ebc0b8813d02aa00cc8cf83cd03060b4ca5094c30c7648549fa80168def4eb42a3c1011582151c06f45e3868a203473a4547876e169c1a283f11afe02b427883df1b06220c44483af2b0a20ac3f589830ce247ac37b8033050a1ae410d86e30fa203642f182e50a8e1d7a1f8c3d504d349b449785b1006d040613481011d0a39b41db80ad1d165c2c06f83af13063a34bb18d81079a0f540b8805f2b0a573c2fe87f30d6234a4334838b07e20c0c5c447f3879a0ebc0b8805f041a29544b8865b199202440ed811682030404b9c8e8c820339b41db85b310c63a2ca8b8d29071602d413d8f7d1106360436e882b268260c4b1487cb199204d406c874d270620acb1480d900be0edc08080df02e20ebc8f58091050a22041a0808313821fcc8394863954e272c02e4269806609a46c0891f275a3a32134c26900651e5667a95171b051b160d2819881bf311406f8c43165a2fcc32d958881bf066406f8c472a2e06cccb28b2d01aa)))) (q (q (ReplayFast.packedGroup 6 0x16cc36e8171023a36ecaf38747067e047c09682ad0a0e3cf409a83f504c225da08ec3af0f4a05c400585ad140a04140ed8773026a54b419180959966020c2bd4081801657247208ba50102345c05a81711c7e1a1c3e0805f180a250442b8cb3133e36ec49383a714cd020600595c91c82029c04a40658aca00ca02ec00b032e38d402e86710cfa561471f405d8016065c040805d1c82019404ac6f9006501960058197174a020402e8e41078a025437583cd023a58a4c1891eb01b204d401b806529821b941224065879a5614ae785fd075e1e940b88137041a01944a78970826f1ac414c85bc823b002c0cb8e35174a20c43f584f10202534c659409580163904bb18d6a80bb002c02e4081832e002c5d28e3509e21bac0058e3f02021f9c71b405d8952289a005c05d010202546c283b50016047474793d1015a221473888eb01be1ec473d8b9b1a590476080805d012a2efc0058137068a0f7c44288530b4a017404a8497023a133c23385e901bd0476338805d012a2efc0408d850d5634b41c59587015202c49dd846701bd02560808345023a02541da808107e206c4201411d8016020437583d50b4a3bac2ac813904320eb40d49649274a548c01987252a1e4cdc19588870fd2040408e996b317208e44d187c3140e4b04523866082730f540cc800b01021bac1ea8295023b289c7758559023a1f3c95a83cf00665614ae785fd07aa0404a07875d252200dc24a834c823b573c3928a27079e0f543e881010e9a503c49940c9ab0a573c2fe8a27079e169435884f929820b943e8853d303902560058081122a168c1ea80951b060dd40cc95cf2b0a125c9f693f9155615ba04ac081076e35ec4fb810080170204080800b023a02546bf8f17068a360c1db80c8812b0254005887d020204e41da85e28273047404a813917723a1c51383cf0ac104e61ea811d012a002c0808f17177a0d14134411d812a04041ea80df023a04e40d083b5034e4fcc09d8e78834f06841da81010bc604e404a88cd0015068609c80df012a040404083d527e635ec9ac813ba81e2c1a08ec11d027323a4005411d820202549f98033065a02049ac80df071a0f5c4428821023a2ee400596491a4e2084b288e74823b025406f838d00165c0c544869f0b5212dc1b3876f2bce5c6c0d340958016020402e8d851d122efc1da809501be0474a8b8d2d151202c44798dd4823b04e408040958016017474481011e2e04e2005c00b02020f5409d80df068a020402e83b703420254110803715b2653c41588832ca61e54ca7883110be0edc0708283169a00cc1ac973b12b502560808345010201740dd8d851ce20254747811d1a5a0e2c05a89971112215c51d95848377020440493f3125e00cc6c188471af50686005808100ba3a242a387f880170f5409d80df00ba2efc05b810103762ef4404800b176e00dc76b8032827704ec0d08bbd037702045b88101076a06c64fb8bb68343020409d8b71076a02dc5da817702020f542d2951716be0954b2e867106724e941d48b82827704ec0198081034206c424197391afd06c6040805d090636120d0c13b0066017473897390ff104ee09d8101065a0ecc0408fb51af104ee02e838d0766040419683d7110a2084b7f82831ce104e6040805d1b0a3a3c73d83b513ed03264068d7a81034eb402e80c901021d7c744408180ba0254747810104420d140648e711cf61e941db808107160f545df8199016a594c0b883af2b9e561444188850bfa19c4415885310d6089410183630dba184c6ea8a050e7a00cc2eb813d2e29032602e8e7b177e025474785a50f4a08841db8081300e221424b882110aa594406f817108ce164c91b93bb0a0e1a9406484eb11d90256080805d076e27dc73d408180ba02049d6809500ba04e46ea805d023a3a3c86a8e7a82730174106805f012a0e94a8880df02e22814019811d1d1e39ec4238100823b0174b2495170275025602e93ad177d02069d68d2c80bb025404089cb0342047450197e100ba220c4a18d20823b025404081a107725a0cc038883128633045d589550201020609c81a126e60ee41ee88832682595c09c80811d0e06c46c186dd07aa04041dc8bbd034234ac9b983dd11064d04a708037110e205c444884d110a22cc4158aad0f421d343aa87590e9e00cc2d99629306256a44a18e7901b204d47378ccb09ce089c9c180b50b2e0d0c24985590396219c28197dd0106047428981ff0fba12fc2f0865f116906c61dc8139177a06849b99712834306c404a81390342374c2d981bb01be4d8c7be8d830202104452d41bb834204e40d88dd300be05c40dd8d8304e6247c01941bb8b6602543648100834306ec06f81a1019a09ecaf1866e84f706ec06f81a1071e06c404a80811b9e1c542d98f7d1aa906861c781b1012a06845218dc90b663df402e41a1871e2934bf088830376037c0b8805f012a09cc1c783b90f4216cc7be81a100ba35e20ddc1bb0066266c04a9225112d06ee04a81bb074a0a940808595110a208449d879726be58749a980a9022a19c439282df112e45e407341bb871e06c409c83b907ba22144108be08363544406f8389012a04e404081b11d0e16cc7be85ed1b06029c01941b1aa22037c86a8389012a02042d98f7d0bda35ec01980a71ce9025609c8bbd012a43545db40959706) (q (ReplayFast.packedGroup 6 0x142c2ef438d899223b20afc38d02be14ca0c4c18901a90a7614e8d3887f316d426e43f58046138438643f18c460f6e26e843a834f451c0d397c121510256ae7809508f2188ca3d42fd95ca6202116cbc7068a2e9a04ad5cf2b0a0ebc0cb85a505fa15643d283db0ada12141f88094828704fc8174095806e1c94a088655248615cc7b395e70fa20b5404a97a302860a5c1168a54812b18d414083f5267e16bc04a8ce905ce5d8c657827319210fd6678994f068a60dc3cd409596a25b1404a43f1ab0a1c0c32785ad063e633a1edd58507e21a2c1ed43f18dfa29b21edc00b05b6135a1ebc06708590596005831f06a602440b2438d8a6641ac0ac815d203d0ce68fa833902b2058c81943658c6218940114339a33245840ae9020865b1164248800a85f3073472c42f78ac63a4216cd13709ba2cca162c4ed00150ab658d8d5e8537262c2ef878a8503657465d415f82ae057c0ad902284f711bc19f83371cbd09a6573989684ab12c4b7941ab8356002a122c14f1521089e2ff9418800313d456288bf0002541a110c0e1072e020c5ec41ff83fe3af439b8df883ff1cbc3988de6839b158c2af8e5083972a2c04b41bb8d6e0224157918c83631a6c11f8a57316106be53a8780834f03cc0788ffe82cb0594833906508964ada043c08700150686247844d001505e651f90f1095a43ca011c48b0046002a09dca4f001504e638d8b24826f1004005411d907e3e4a080c5370aee14d2077c5690f2502764439336812b16c45bb4065874e0272019c72f2ebd002e019800b033100ce04a803300ca002c43240df872e02c4aef95870ae23c944284095812a00cc032800b01be1c9cbca81790fe6592469198571a05025601980650016037c5f080650016037cc2d98571cf100ce032800b01be02540d28033177e39ec08d86af2f2a34b4b248e7080670f142d98101009e1cf4b3080650016037c08e811b0d5e27443ed8bdb006603bccb2964911da204469240ef801603bca8b82b1138e331c5a3976319150476032800b01be2edc08e8e692cd2348ca8b82b11cea5d8c6bd411d8202013c39e966132ca592447696172fd600cc4088e72812b002c06f8065012a4d7c08a839d023a00cc152834905de5b74c7096551cf504760809617077a040400580df00ca02543cb80a9073a595409e83331cf62edcc7097912cea1d347348d23023a4fc4417881710ea0bdc17c829b0396330c50781cd173a201c0288eee823b168c2d880072ab214e204ac0650016037c5de8e792f5a046c35789d106aa5e5469580a91cde047474798e127de1d343138c971d021d9c04a411d80ca002c06f97ad06b21abc69589d10152046cbca8e6f023a00cc1aa85b317b6040208ec9f51b06168c221828f1d0e5c7c74795590b91025634b966680cb04741d1804f034a025440f93411056019409b8dd52c5260c4b2b95a90bb2036409a874d0d72373426094df136a3264c618091160651ec1468308826f04740d28823102e207c9a08821020204dcb2b85650eb200ca09bc1010016037c73d8bad177e333408d97dc80cb0474b308671034a208400580df0272545ccb28101027604dc0328d8513b639c209dc11d0272659437596610ce2025400580df1aaa0d944ed8dc8827304740d28095103e20ac09c8b831baa5aac6aa4139823a0404b308671034a208400580df027201947448d8510c62efa09cc11d2cc219c40d2882510ae002c06f9649026e0e5c5008d85177e02c4ac34137823a04040d2882100ca34b208ec11d026e2edc40f882b13624eb46bd41378016037c09b955b020104de0808823102e002c06f8e79177a046c2b497dd1995047608080951042002c06f811d026e5db40328dca826f040404a882100ca374a08ec00b01be10747474095823a208c40b8101027204dc0d28221012a013c392800b01be0e4c436881f1056046419f85d9058a39f40d6865b128633140d78280827320a44a2800b26f2037a09bc00b01be3a042b1813f1385047600580df104621b408e8033020212e408080330016037c3b687250e62013c73c411d85661c9c08093f3012a208c40b881f023a04dc05b8e75067e15a40b7896932e104de00580930e4e040409b86b712fd04de9a095a9078e598402795e70bfa1d1c32982ad2352471437883eb254d047615987271046205c5d68bbf12d2333204ac00b01be0254414894526f2040204ac2b31046205c39380951cf204042b48ccb12d22ef204ac2b30016024c393951732ca1bda032d61700c9002e0cb800a80bb05ac2bb97bb1029002e0058ba500ba16ac0b893ed012a39049d684a915521ec46b587d70faa345c35c853d0b1a0a1204ac05d02e23004005805d27da125c2d581710b16025435c89fd1c720fe4ae940958b1613fc2d98559092e16ac0b8952709ce108c8ba80d9050a58a409f89908103125c37393e52a4e139c075964e80bb065c040800b00ba38ec08e8e41174a35ac71a80951c7e545c68b80b52d560384418880b218e03da08ec00b0f69025600581971c6a1674080805d1c762e940408d6b2d560384416882f284a38dc49d87e90d7215a439787af0ce2002c38286350baa32ca040c19700ba002c71d8ba52b92390471a85a701020ebca9185b70ab215bc08e8033335604f404a411d801638dc1d793a50d321a3408087a5078a) (ReplayFast.packedGroup 6 0xa34110839907d63ffc20883c31fea02240ab864d029e3fda1e1c093294e0f0a208c56d085e563a1e1d44d1fee10ac2e7439987d6069c0ad816102ce0f0c07990a1213e0e6485543c3a17243148a68399a94e15b4a26422182fa06b414780df032e2ad406a828d32165a8411082ad87d20fac0958257216e02240aa82d70c9a238c861425782b605840b390b1217615b44824221851a5a84c85817d035a0a3c06f8197156a03541f483eb02563ffc7fa808902ae0b5c32688e31fed087e146977102fa024410f80e101af0a3464a80d708f610bc775856a843f0a3c0cb80df156a0a3c06a90ae82fb0a3c06f8197156a0354041821f208e037c146828f032e035455a808302fa0ab41cc86ff2cc2095cbb880d7085e15ac11040d781ae563a1ccc28d06c2095e1f5825686c35dc4274847b23f10ab6041828f01be065c55a80d5051a1c0410f90092ee2436212bcfff03ee401210fc09109de400a0bec28d01be065c14780d5156a020c1f5817d1ffe07dc0f490051ff61c0453f417d956a5dc407090a903ee07a485689752149037e06f828d13d20a344ea828d191a05f440f88231056205c2ec8d89138a361c247811b2fba36320bec28f051a33dc05885730f2e363a06fc197208e0a3c14683e907d60f9406f8c5503662fd41e1817d040a020c07096ab0b4a013cb30986f106220bc2db868d0d323144052880b10be205c2ac8a290e8e03dc4ab8257026a5e144ff40df832e411c14780df053a336469c8083072e038407b89df100a15c479240df851e05f42d296610b6e19c42ac80df2d56046c416882f1042205cb288c7d2fba34d206fcd2f2d5652dc06f417d832e0a3c1f583e502fa06cc5fa8c5301c25aac1cc80831062202c42f80f706c2087c4ff417d82fa34dc66b80b101c25fc4b55417d8a2a168415680b12d5620b441095ff02f90ab6bdf879684430a740ff822119b236447568c550106611a110c2211b5a308c6cd8d010d0e41343978daa844308840d98bff18e6038440e808310b21fb407b4221855a33cc1108d52855b1e5c412880b10ae2074be28c8683ff2f2c5b68b3b16fe1e3c5f440d7832e0f941f4828f051a104406a90470b6a15b406b972b0ef207fc003856b1b56366c76b8d6883ff0a3c146804f2cc21a3437f87030c660cd479580a5a7f2029400b40d787d60fa40cb828f051a07fc152886101ae10aa0ffc3e507d60fa414685770ad60ab40ff8dac8aef013cb3085fd2bce170c3a3812d0e365b84c4642ad832e024c147828d082203542b586b7055a42f22b5c56b000d15cecb2828d0ae65944b348d868ae70a3c14689bc8ad717644168821051e0a342bb856b19fe15cc9af456b905a2084b28856a8aef0a340cb85d910662544cb08c208ae7176408d8cf90ad720b441096751b31159e6498bed2cea31d22b0c28f051a28e22aecbc716d21a1c5f2454b8122008a2a3c48f010e3dea29cc5030f310e361c6876b11d914b6162852c8a6f18a4ca5452d89f21bea28ac39b073206ca1e8d3e108510dd638b8a1c838316c409f882b11a657dc29880d9121906060c0849103820604248855d0a6a0ebc1d4851516550706280855d130626b45c94181830216949f98b93243e2cac4049585144e1fec05b85fd07a2300c09e81c1174e1b8c1ba87170f9e19ec17282950a7a152c8e643758dc64fcc1ba85a50fa21cd425f93f9069a1ddc2b695fd09f20b1496541c1ab0a17f41ba85a50dc21f4425f8ae8830316943dd8b192b9e1efc5c08b2b06ce0eb43ea8b5d038200dc9f986e1172606045d341c18b4a1efc1d68b5d06ce1f54ae78b2b16322e043dd81c10cc602ec5c9852d174d14d639287330e5e2e0458c8bb0815700ec6d28ecf18d202ac76645338b3a2bea21ec43d0c8d13de21e84f689fb10f427e44fb887a13ea207c43d081d103621e840c885310f421444f5887a16e2238c43d09e9002e238800a88b7116c005445d88ba002a277c4ef0015144e2b5800a89e713cc005445788ae002a22ac45500151186230800a88a31144005444f889e002a225c44b00151126224800a888f111c0054445888a002a220c441001510fe21f800a88cb1194005446388c6002a22fc45f0015140e321800a89f318f4005429d93720a72000c449000110ae1a4842a86870d0c567412188920482276d1bb11450b0601782c085a307e416844ebab8a2b7226ecafd1f2d135e37e8a7a899f169430d44bf8bba2c6225bc54b0d110dbe1b78c3a89530e2435e412183da048224aca570c11124601b81a5000d114e229800a891f159c00542bd9cbe123c76682bd071e0cac09e83bd137e17b47c88883110a221c2b88ec1105621cc49d8817031e62d42488c69092a11bc1288a612e0e369224ac0d9027a3adc24a8d490d0e00ec7ea8bdf166a002a24ac17101b20ef41d28bdf01c236944b9880689232c1c75b42bd9cbe123c766838f0579123e72f8491092a0ea472f848f016d125672f846f092a3b3c9d682511b49125623783bd1cbe1bb4b9b4491923e3b3a247ca710506369215ec2bd1d9d039608c83bd027a123c2b880e4891f0cfc57b8a310f06224a245c0372b72001a241c1a1004615b420c42c380e20b0a22cc5fb2d8d1136106839f07920e12216c6812b751076809900d03d2403a042c085001510464908ab519ed100e0c380d48803))) (q (ReplayFast.packedGroup 6 0x20ac9a0881716ca05b40b78d31026a04540c5993f0b66585c93696292cae56a46878cf701b21d3435c83cd054a0414130827f296a011c506416996c201f404281692cee254a0b4cb6514b234c207bc3891115028609e8e0280831dfc02092c50a5e4b4a020c5290a55008602080a10dfe598401080f7032e411c147828d035a15b40b441ad81421c0414685b7035a24dcbb881a0835b0a34147804101421bfcb3080f7032e411c010842f02d3025c0abc1ff01ae04fc2ec882d105e208446b8a230d5e2bcc59b40a18042065c1468361014216dc8fc83eb0b0663ec03a96a132165dd4095814d02bd0286146802100820d840b487050c9e19441479047032e03dc0ab966101aa15642b6847f08f2025c27484e3266a028c1f483eb120a44a4050990b0b220094a5385871fbe242c4ac8a65027e2e2a0b4c0f700420a340b485ff08420024051990b08e647e20b4c703051a06b40b491f9065a642c3fa41ad851a13a4bb8802282d30084218847b051a1f64020856d012e1c0c33880f7032e411c14781ad09ce12740b481c50c02285435a41ad804211ec14687d9008215b404b87030ce203dc0cb9047051e642cad2816987d6035c81e8b3f1642276c5a440f78042065c147828d27da125c07b86ff2a4e590c23993ba81ef168c4c7923708e61d2a010c041032e0a3c146802132ca125c1f5817d01ee05a437f9667043e645a0b4c0df29bd03de3818701131e537a010c041032e0a3c06a80f70e06055c0488087035a05a45978b6100422f0408d902908b2410a0b4c087012205a41159077096241f2115c4af096a42320b4c087012205a480184ad200106b69f180f682d30244043900682af598406a8b3d16422d245a980bb209103de1478041032e035407b8b3d16422d2405d81572cc241245a9415780822d240cb8b21051e2cf41468b3f040a19c442140f7851e0a3407b8705012206b4b05884507d605a43ec815700fe569430081f1b216175a0d6c0f70e0a024433888f5051e0a342d283a3009e1a342db816907ca029419a84370add05a60518023001249920abc7d908762abc03f40f781221bfcb3080f700822f241478b6b032e2ce405d80d517a604dc08d8087035903de020815701ee140c5e340f7851e01040cb815701222d8437f80d50dd62f1c07b932d220e425c160821d25f6200c933415781220a3c0cb81690dfe03540f88157010e422c258900483e30a3c020850316d106b680087df1fe905a637f828f032e0354343809102d2140c194910108c6401a0b4c68702af021c84a40f78a064c7206bcb6916c61f6c5b6404182d2055c06b80d9032e01042d1828f051a16dc3a583eb08f603da0b4c15701ae038406c804132ca0a3482384110ad632520abc0d701c2065c0209965051e0a340ab8567208e207c4a18c9482af0fac04880d701b2065c020828f051a03de24b815729be05f4ca4870103e1035e07b80410b4616dc2b6808501ee01042d185b70ada02440cb8497035a3b6c06b4157a9be1bfcb3340f7808265940038197027e57dc418880b02ae053c1f483eb07ca05a4054856101ee3cbc88c8161221a01141158ac882d30a340209965000e04fc0ab814f051e4fb40b4911f214203d48058abb0122000cb4f847b0902121488a911d223604848904169832e06b20abc04132ca001cafb8831101620b4410819702ae0a3c14682ad02d202a4ca480f70856020c12b4169855a0104cb280072bee20bc40b882d104204fc0cb8157051e0fac9f681ad0ab2447c850911901ea05a4805811515760244001864d090a095c0fb9120855b0104cb280072bee20b4410819702ae0a3c146899904420fa41f589052b463c2c156858f0936148c18998ed04ae020c20e42ad80820fac0cb81570b466594147817d09aa21c43818a2f202a193412bcbef18ee59d465142219332652430b421fa1d265240f8d33b207906b602085a30b6e0a3c146856101be263c9dc86ff08e6549a0bec8032af63b74438415787d601042d1815702fa15842db966727721bfca9384730add05f60ab80410b460a3c0cb85b729be1d2c37f923708e607420abc041051e65941468197092e168c2db82b30ada1adc04982b901be537cae986ff2d6d037ebea85c681af3b64ae940798ac628a2020c28f01be065c55a80d5008201e410f904701224ce406b4079808205f414780df032e2ad406a828d00f2055c88284ef01e606b440190a332165a8415641ad87d605e41cc990b2d4204ac12b415780f201040be828f01be065c55a80d5051a1c0c0ab925521fe200cad290f932160e6422e4157956a0354277839932165a84ad282ac80f305f414780df032e2ad406a8ff92006200c2779001095a0fac8038fff0e0656947b1832d001a00247fa856d029a055c7fb4041851e037c0cb8ab501aa020c0d6880300820a341f58fff2002400c25690070e06401401181f10fb23fea020c28f035a200c06f8197156a035414684272c8a48c4020809108164d9403c83eb0e0a1fd444886b90b6a15b40bc832f068e122c6b3858d1a2906b6041817d051e037c0cb8ab501aa3fe410f81ad2b55087e1469770835b05f414780df032e2ad406a80831ff20a3c06a8091000615b4a52917121ad05f6823821f051e037c0cb8ab501aa05f42778085200505f60be81ad051e037c0cb8ab501aa) (q (ReplayFast.packedGroup 6 0x58c214d11101e646021f7c3c11ac905a60b4842883e316945d495171c9e06640f88e5507de08340b883ad0f4a3944b0b8dff079a09cc28741f19752545c72781991ea2390c27883ad0352040c5388dff076235bc09e80e1031e20c440588bd196d038eb338aa9092e4eec3378369134e0204a2481f101c510ee042923c883b035c50b8098880b0eb4a9193a50cf61c5c33943a1858a163a19ec33d185630a21c6c46508be415a195d05b2542118495442fd82ea0bbe0b9801c85cf1184223845320e908b611682e71f72119477942e788c2117c77d422d8ae63bda109c3d30839080610080b70132277449f87e9127220ac0ca821302362f545cc98e106660ef409e874d23d6063c04b80d91696104421d4213840202dc202809884030654100839b208e2e8c4b18bd4840306548238be6832b06542d98201173e1e7c5e84201ac2e5db45cc4195820a02dc010817708862de2091c33f0b41041604c83c50329026604c8ba7020a2f2c0cb8b2f034a2f244e48bc6820b2f1c0828bc90246585c5cb412382462e1404c8ba7032e0bbc597410582462e1404c8ba7032e2cbc5e09617172e110c010856510421abc5b082b1138e2d2204cc3d5045a08045e38123170a05c41a282e71796585c5cb82fd17921e9404c88831f4e0e2c5b0951704e602dc4db8b728133048c5c2834505ce2f2c17e8bc90f4a585c5cb82a52fd6025c2d983a702e220ac9a098312c5255bcad4813501b21d3435c84c90656084c5028ae3042a041404c85f1038e5c44267432b85ce2f2c9a095a90d7216ccab7874d105658a406c9831026a048c5c2834505fa2f24bf5809716e626dc4da85ad016d0bf61db832a85cf048c5c28345074e0edc1738b9713060cac5e4412397822f1c09183a1165e2e9c1db873311aa025c1c68bcb13ae0bf21c6c2e707190e860918ba7178e2f041d0887909722f2c04b838da7e62e5a091c197165e0e345e481a51796048c05b83c5009e1c9408c82b317822c34581859b30ae0ac4361957682472f1c0cb8b2f071a2f24a8b8b611692048c5e0438db0f22f02173c2e717920ecc1ea82e3178e1fec195c80d17810b9eae7872506560b9c04b8809016e2f1c1ef821b110e03643f48411161a13e43cd42e78b620b9a100cb2f04022f020c9c3b715b6064a1a1cb49026e2d2a06bcb6316d205145ae834316d663d406b809724be2514446834524961d341c687ff16d90e369f987d516b60ec45284343828a2d7406b809716d20d0c0d98b6311de5ebc41088850b2a2db49f9813d16b50d0e5b4814516ba035c04b85a51e8a2d8c2b495cf0e4a0ebc0b885a52bca16dc1a180b71e2e2d8404a813725f6140c59e434386862cf217ec569068a0bf427c8552828b065c06b80970baa2dac5b485470bae0e8c0a283ed004202dc0d28b6d2c2e2d6cb3086710b4a0a94408838d238a2d844898f450a59175e0d98b630236639c5ac454781ae025c2ea8b6b03662da40d28b6d2c2e2d6c1918349167a2d641c98f2d0a8e2d8a2eacb6316d2065cbb681b2828b0f1c5ad83cb2c2e2db206bcb69028a2d745b180d7032e06940d9803316d505165b4814515b22daa0a2c5d516b22da41d4814516b6260c99f8b6c828b05145b445d587125b445b445cf877a29da05dcbc9167202ec5b541b78bce06da1e8c06707a1171ea6086b285d353b417445198a32002a10bc2172d32518a2e1c07500450cf619e92348b7b12c401d455f8abe158c5e845b996fa2e845f4887717a5103e01c88fd27464f0c7b5840e8b5f3f5cc42814c89df13cc277803a8b5303843b144b5ad96148a22dc67d1d29113e2d49294883b107497a4445949612d2220c44125de41dc22792e68883110422d8445260511068408441211116ae434856e8b53415c222929a8b43144c2c8c73113e1163e01d84ef016d03de07b8d188b0f04dc97a457f89c2008a235c59908d515de4f383528ae73edc2318fc88ae3159c83992d10896118c96494c725b915ae2b8856b08ae11548364571a57241a422e92ca8ad7419423192ba8acf41cc960845725a115861a3808702d914e69d68d748a57397c68f86811c910f4e1e9843f089641fa1e9d08708ae4bb2141cbeb186103de07b8d3484ab0a0c1e94179947e09540bc414b829606cc34083188a53317408c85159bca046c61844b5a62e4c1ccaf91f689374ca423193188917122c97c931908ae424a245c48b25ea118483f448b88a6116c84743a58a26123c5e8427f84fe4a5c94f845720b102e61d280b888e302140b6443b8a2614e2215c0931645107684784452611100610683cd04e6287a1f8c47b08f240f2146c5a302f6609c36e828d0b6e19040758051131e1c34a93869b0cf20fc21f4c56d27d90f5e2ff89808787418407992a4821f043c3e441bb812606ea1ccc57506f61004a93432f996e32ec3978cbc86271ec40cc42b981aa083433642ad94d22c62147ca6b0d9a256a04fc74b013e1392141ca8d195e1d84678427f84fe1184229905284ff415c22d929484c3230427b41ff83fe10a212bc6f3158908ae30e83d6843f3d942a841ffa84613ea0d6d3fd0317192c2384169a84613da07bcb612c9a220c41580f71a72653c69893ad27e633dc1418d0e81ef34bc1dc8b61068a3c142b4880d03664eac69b8171075e0b6c3d2816901ee3414b268883110e) (ReplayFast.packedGroup 6 0x152a222c497104e549a045c06f287e022ca6f429f853e2a42220d4a7152110fe8fe8455240907660ec91f288031454159811f0a5106560ca8be687fb0e7c144820d048600141e4936b064908ee1f2823a837b60ac44c81bc87b7157c029876323410e86010870e85d70baca98824f0a86652c29b89950b82537ca7b800d0f450bae9f382eb00450e0e44d829686cb659435080d486972204b624321ad8a0c761a38341175d065659b819517c90c6e59b875716750c2e36e990a860f0084386424f8616093c183844b212d0c2e98e930908a2423a183c449049d0b16162844e85df05e407b42e799ae32d466a8ad919a10b16162843f08ae4152162d05308964a4a15ac31f25210a1e3d38b0512b505860b092e0820f041c2674147895e051a083d099020e115c99041079fc60a1c15a82e7058a599c3d9804905de4e5c08342ef8f66125c2d1917505550b9e7e98fa90bf219e2162d2fd132a0ad41438437058a657c3ef93e3234a055490142c5a7c6041e083931a856b0a1c83e90950bf210642fc99332ccd0a1e84c8463050e0b1417389951fc60ad2173c46308ca108c7f1853b05ce3ef41bd42e78fbe10642e08444858b119499542bf8a760dea15acfbd0557599c1bd804929ee17142e08768850f118c979426d8902128a132c043236d093e9878463210d092e2ec8e66848b04f461b41e186a60c841a841db8a1e1eca0ecd1ef087e47f20e9c2c50b0d06de03e896b08c62c420c6c31f06a615aa0b3c07507b50596c7d85b682c7054401e815102bb54cc3a5415188820b9c220815120f210fc84141518882112c22b92e8828f03c404c413182620bbca8641318b4605d49be412fa53212bc8774113a1da4a8c07a905e821301349e4410788c24c9a073c61502d103762858734818f27941bd408baa6600f44d993ba80ef168c35288b880db1d2c137952680a7065c1a4884880971e9435b87a7055e09547f6403f8f561e94c0f40038b4e05c410683ab032e000c025980d007e65bcb608b430a42014c1e682ab070a162c08980c680a753242e0842106c900fe0cb8353007e012ca268037063e04fc8f3404b853e000c0368077032e07641a58a90807f000c0cb83ab0b4e012ccb796c116864d94029808b03b201dc1a5803f0ada106c0b2408b80a6051ca6485c10c4a120a029d4fd00f6051a025c29f02e20eac0cb800300a6169cc068521020e0a2c132820d06a6039c3b2830f03b604bc9e7804b04960374045831f0ada15aa083c3ab041a0c1a073c353041a0e14063c31f1f49014e0018197075605c40068015309214240848107018e53241e680e70616014c2b6808a81cf0d4c18d40c78c5e18c42ab4053a992017c200403fa9b2057a016c42f090d000e016800300a6247401f88df00a600b4001808baea61afc0b3998480a700fc0cb834a80832b840209779207501060b1815d22cd00b6001803f032e0eac106802d064e0d3402096c100a60d342b68244808300fc0cb834d064e00b40018041011615b401b80c129b22f5a060c6b7029e1d8c09f91e2811700fc0cb834d064e00b400183ab041a169c04580cd2d0e1bd4261856681170834029c93d0acd00b601680530f12014c01f828b005a196c2b6814f032e00dc193834b00060eacabf820d049603fc06e95c50c42637c0f54053807e0a2c016865b0ada053c0cb834b00062a42016c197007e0c9c1a5828b000601041d5820d0432093c0168005109608e411b80e732de05e414f98a1009600ec00e8af904da0782016c6b7207a0abc91a907125b649d40168f7702a1000e020803f032e0eac10c85a702e23c9c1a5809130925d04c06856d08f61204242805300d200dcc6086b732de030411b800301161c7c3bc408b849e04c404540c19e4e02440cb856d006e00fcba0834d064e0302045cabf070618440e9884127864d3c0db9195057e4c02020c041007e031c30680912e82022c2b6806f0b021542063c60d032e0d3419383ab006e031c045829f13c265ba063c14f018304fc8e44041831a0304020817105b602540114041818200fc0cb834d064e06341d58a71018e00dc0a787790081031ea8b80c72eb62582063c2db018d03061d585a7056a169c06085b683d72a2c09f91e48183065c060856d075629c401f963508f20d3419381eb24e2095494741eb832e03042b68037007e11e41a68327041a56144b8823d047209ac81e81a70d75030601f8197069a0c9c0c6951705b60304236856a81830eac5a7403f8a360eac01f996f02e2065c2d38b4301820d4c18f93ad041a0f34450918f1f4a49dc1c282ab07420a1cad18a5d0f4641cc9649221229600ac11b923903d6187428292d0850f0f3418e8a910eea23dc14343a1a31e1f948f38a9102b202442b687e0827713bc1d08098818f123409d403f82e208341e683ab11420b8c0cb82190ae6031c025803f009a0ff412593bb0d6e0d4c0f3831f01ba40f41579275246a4afc83892db0c2218b2143c627050d15ce0cb8353079a0eac0b88401288e0df418b43fd96120ff434e883a824713e4091426184c222521cec39d05bd07a691389d903d207d482241dd90061f640ee8023121600249ec41dd83ba48ba2a9cedd2d6a1c3a2a3c5ff0659143e24b81b0899f4264990844b262113263ec912909d10726a6a81c88973021427980fc88a7))))) (q (q (q (ReplayFast.packedGroup 6 0xc5e3d9867111ea168c9dc82330c620874013823b00f6125ca77825913d60dea12ccc27244d08769f690c1274217d43d941f7846618c42d181f7043a17e411a85b6843b07dc11986310f6617d411a93ec83ef009c11d823300f6168c0fa954529de4ee2013c233004e16820fac21d244e07d40fb905a847708cc3ec807b26aa099ca6f421d843a489a119c74b017a549a10ed85f20a107be289847082a3176c6e240759bda01d46e28111868a2c4a03acded027e01d4823853b105e205c03c8ca281a3144c2b04075832e024c20086b7235e11bc2008c31171e37dc6f2859b00ea16a41e09763163e37ec6f693ef31c24fcc35c874d26ae36e203ac7631aba065c6f282590dd6024c20093ad1bf61f6c1e28ded055e275c31f80830122196c812404b8a86053a002c09b032e001406a98d901a251b4bd085dd05620a24024887b03ce012c39c91872bf601d47848f6102aa3cfa03ac051041a0e7c18196b28097135c2bf4005832e0014025807500d22a14a2186e503dd01d602584e1000a133407f802280e712240a8404b800a125c2d181972a4e590c14680510096515400680750bea19e489b80731ec901d62d18005099a549c0cb84972c860a34028804b150a515400684ab065a01cc478819704425e04784407387f244dc16c804f1501012e1e48075046608f49de81ee800b125c0cb87b3131e01240889643032e263c3d980490222510c039807100d21384002821d293a3c1c7ae81551e9900162c5837d0f4e0ddc1c087ab000a0fdc4ce83eb0dd20c5c313861f293a155c81e836f009508760cb898f0f660124088837b06320874390871d04766384a4b81d50e1d0c660248f650ade14f486683a129ee6384a25421d86f6065c4c787b300920444b5085a31e8a1432088c0511f7615d4226811106f507be1e4839f01964fd434b98870ae907560ea93ed092e11fc23c957b01fe138a0eac19701aa3f5cbd085dd073e3e5c15893f510f6461c2fa842509ae1ab439c9335060653f20decdab1ad2366c76b8da280d706940358751012646141f5918f068e0cec6ee406b99ae326c5fa9879199d010e04181d520c606f40ea86eb00d61acc0a98197139a18fc95890ef255e0c6405d923110de02c4021406b812206f40ea86eb03de102c03591d5043a110c1678bf10ada1b6a10ed15330d624c20f7c2193092010c15981972c2a1d448c24043a44e02442358042837b0754375835106a60accba18091043a086423592af0c7e1614913804383de06f49b28043253116167cc8f9704e636340df88f72e1d11aeab4848508fa4a640de85b731f6484c913421d83aa5d0c37586b301ee08740a992b124623f9c877421d81ee1bac359835303aa020c191858502a611ac31f90eb255a02c410e814b244e0b3c4fd446b81ee3924754846b1d29161682d905d0c7e24aa0eac0830dd60fac1a8829705320d4c2f6809103aa12141a983512c5a09cc2c285b68bdb5864784827283ab0d4c15986eb0532086414b8351012258b41398fdd1ee607b40de8f8303aa3eba2f4d90b106d0f9e8fc83612eea5a84c8587a30256057a17fc56d043d066e3c880ed07c60f9c0a78071120a0bfc221830d0cba1adc0cd45e3804240440cb8408885310a480e45e1890a11f4ac745dd832e03540bd97a0811f45dc8be91ab232e464c047919c8baf0cb44ca81a08207566c08186b08bab0cccccc45ad8bce2b4a229c45312f10e361c6905908c64a7a1bac5fd06e916863d98edd277509e64a4874b04f2549a2cac5a51161163e27880b32f665e522b5cc8319de2ff444f8cef19d219fc641428385061d1454b8c2e86bb05ac1ae881a8217042cbf79431008a4eea1b9d7ef06f50dae1b9836a817702ec2b58ab50162314a2b5c0bb156a34da290c5070add13ae284856e8923169c9df4427a2f2488a177c24705dd0e0e4fc803a85df6054177434d80b603d4447433d8b6a21a2147c56d063e612458598c1006e11ec24084850332268ccb786b7070e0eac21381bb051e5dc4aa082670ad60cf2147c6eb027e01820ddc6b7055e4b92007c521208e003cb9c834c81834f5c7a2400f8db21484823831f051e57243eb895b09d60d9c2c78703052208e41c195170d3a003c24880c106c240f40d381bb120665ba2c7c521208e0ad2290d4652b925ce48238351035e14842b685150b1e094c0a79705051e472414882392a2e1c422c7d4650a4215b4b9c874d2e0a0ec4823858f068a0ccc6ff8c971c01163e36c95c906c25ce482383510a4215b424894652e0a0ec41b383710332163c32282ad05b660ba2c7cb152db91486823824c84a704fc129428fad1e19441478521208e06ba290d68f0ca20a3c007814f2b921bac290904706a2477c8ed81990b4e16dc23f848523ae40bc2f5802f095a47242068701052222548f082192ee5003e7a293d7001e4fba290d68f0c9e04d42c7856d1e8a44ec3b3852100424f5a2c7c13f092101868eb90c323b6476403091188b1b16346ba45738c7603c407990088ad73e443c3453bb06237ea29bc0e1191114a64068bd48a431c3c385865112f5146eb15960e8a2b2ac4b9c96a689df4c4c992844b21390ab615693a6899f133c22584631f61133e77e84491de11236006800913c911b6280811b13a2166c41c42ab85562652228d07f08c64bea227c24f2832) (q (ReplayFast.packedGroup 6 0x6e01880010036178403484851eca11f42a8920129ea53bc8b390cb0a2e12bc17b8e94803702440184001a40a00e48ea801b2246051c86580010dd61bcc90386f1047a00d4904401b807200c421f801b08f648141ff98d70b6e48242d386f131b2432c257818b2799006e01c843f07fe006c243403987fe4eec01c843f240a000437586f30de2481c8ea9209047a4fb402b874b000a09d202bc4e108f6448c079903a8073015c01c800080af0ffc9dd403d80d2170a01cd20523aa1bc490486f3240e1bac2f2843f1eba3d8411e8035094200f41bd84f7021622fc8b393a3007100f690286f3240e1bac378920923aa08f401a843f094200f4bf191c104c260aa01ed2050de6481c37586f12412475411e8035098e3d747b095cf0d4a168c1bd819727f209d439a829a800310fc902803d0942000481d802f0359000601e93ed007a1284902843f08f600048f9403d803600c401e843f07fe437c2434031a07600c4865805701e6448ca36801b0081015e00d903b0b6e026425692070062432c0c4823d23a900c607a84af013100a602b801b803600a481d846308ae48149f191ee8053024400dc56d005647bc014848508f648148f9801b000212b42579207219600f48ea823d0a22034c24f84e4803747cc30786eb0de61bc490391d5241254bcb22955d2382471c0f6812100ce0f448ac809705c61d7490686270ef61de400d96a724761f3c0814029805647bc81d802908f22af4218920500621bac37986f1240e475490484e1224603cc04c84af219608f401ac5c701a900c62f2903b006a432c022916704b647542f28035219600c4079808322461384cd192092382182c207843c8063179401a90cb1eba3d8416084fb016e481c46186ff047a240490480d50c16061c21e82cd03e6471a014d03b005647cc011802923aa00c489184e901e61c0405b40318052016ca6b91c70c3a07fc07a808321960f44002946d05c60d4412d40298dd6475409d8029240e00c40158479090a47bc8f9903b095a17ac0178099237e03cc8e394d7224500c601891ef00af55a42fc8421009a0102018c5b70b4e1bac8ea813b0052481c377920907fe12b42f5809900ae11f4aae91f32b1e52948e398d922ce46fc01890ca80af40ec03980f309c2448a014c13b005216dc2c185a509ae1accaa484e3047a08e4a6b847508fa432c8e091c723de016481d40298bea04ec0158479090a3de48f7952f2076015c8e386b1047a08e48658029238100ae240903b08e647cc02d91fd08fe481401584a102d203d486586cb04ae481a0b4c02b08e6120423f84a1207647cc02d81688057120481d818322ce00ac2da847323e6016c23f92050c1e47f42b68f5d1ec2246c8e081f90bce14148b991232412137c2c981f503d24374168800d082a1bac37982190a1a4a2c90341f5a07603d4865977f009209bc21096a13325060e8fe847323e611fc902804d030607a407a80f3219651b48914183809a47f47ae8f6103ea03d48658183098907d6250847323e6016c23f8169a40a183c0b491fc83d3246c21091c10bfe43743799206808b01147ae8f6103060dcc204407b9eba07e40fd81f32382479c8e391d500f608a20f0c0e10a7105d69f98f6527da05d4494841082eb196c09d931481ff2ca41008ba0817b0d1c1998cb0813728dc57a401b8cca0dd200ac22b2965004e07f81e9003607d431286fd017a1b74302972b0fb25b7c0f18013002a00240ba8199053e07d415283a701360b5c21094d105de404418e4175878e065c22183ed073e0e8c04f90110aba0d1c5b340ff83d2006c0fa862509921c2c2fa8f9714ae03fc11a94fd0b6e47e42d382710332148c54940ff8bea13240b284e909c6616407f819902f6259cbfd40ff8bea029c04a97fa819f613c9ec40c78006066204dc2a53046649c1d3812a807300e42064063871a0caa013c5a327da009c0ba817102e623d433895350f66012400e8abd0e9600140cc4027a7da006c013952700c6031c07f809b044e17fc8bc903d15aa133c1bd85210ba2177ca658426818f4fb4031856f004e1d2c00d85a32a6a1ecc4d78005219a45e453c82eb207a2b541a984cf06f614f40f094d9268d018e013874b27da006c2d18063018e54d43d989af08fe2a0a063d3ed004e018ca93801b01fe026c2408a8281371d2c2d193b9135e008a031c0270b4601b4031809b0b42181c7a084d92a69026e03695270e96006c2d1809b052e0014bb8953501fe40f204dd5270e96006c2d186ff0e0254d44d7903c80c70fac14888e1052d009e9f6801b092e168c55e802700c61ecc9dc85a1047a031c21883f107d65424269835106a608fc1e698270f520664131809b0f39031e2d1849700364fb455e802700c61ecc9dc823d0b4215bcb20807f086e06c4a844063a98e11cc55c856f05d645e48ba807f06ee0fac0f04027a7da2af400d84970b46009c067954508e6018c06340cfa7da2af400d85a327721684bd24027a7da006cc24806306f613ac23c8a82803708ec2d18f970b6e08cc03d801b2a8a18c410e802704761f6424b85a308e609648ba8278803708cc2d1807b0c6208749dc80cf0f6619c447a84970036241c8ba894908f6009c11d8308819f53bc196401b8f661aa42fe85c50b464ee411981f700f6009c18b801b001a033c0cb865706a5) (ReplayFast.packedGroup 6 0x1860cb802123f20c1c0b2990b2d421ff4095827f14b21e8c0764055814a0154013806105223e5c09080cf1906324467780e1040a272c3fb8cf12e7232ba090c027092e168c052802b065e048426a811327f208fa090c0270a6e125cbff9643160232fa067c055004e28b40528061092e0a4401580cf13ee323cc4489cb2ffe337a067c2911f2e168c6498c8501c20d1477f8685006e1ae40d8870a80c32d445a98b450cea2d2a02ac19905220294015805506a60e9c0b480cf0e1a1c3ca2294890bfe15dc1fa94d920220182067c291049a01541a983a702d20d440b880a500564e84097870b0d9e048414897a31f32033c1814121a0c64a9c958929908ae12b452c82e680ab093414880a5005604841d3816702d20154097818325225b8c1a54183b2de50ec17798892d8904beb0585f5004a08d4a97405582421c343879445291217fc16e9063254e4abc94c83f529b24514097805482d3154ccb784592d8e180438741678026154c0ee996f08b249c2090c6b7063e4a3482882af01061d8a052c02b2a2e029409082ad02ce0a4415a41678b4a545c15692450c8a00840cb801306ca024c28d8089216904860528eeb0c8a545c2e685c10daa04840108197060e013c1d183ed0c461d1c1b8886101450486a8b8168814b3bac3229517024202942e685c10b96085c0b38169852206643868095ac3202520b3c7a50042013c1d183e31f2e4ffc3a340a5aa2e169415683530042598402783a307c61a340524121aa2e169436786d5142a0d4c0109661009e0e8c1f180a5866a3e5c052402baee20484048802b020e056e01b8147827e0002030ca49013100aebb88091005611ec27486d50d721d2c24085590242041c007984900fa00840cb97492c7a1cac04c809700c20ab4424813f0af1018604b80210dd60654926813f068e456c030857b00a606f459d8ba317aa2fa40e5871280575dc4090802b2ee2563a090d8490122104458541078ada6082081c00d00126412079cb8117662ea42d9848f1e8d039e0248a9e81bb60c467640af8ada3c9a045c569010a13cc27c816f0a321e6a043c5a51e8a021c1ea8219033216942db95cf2b0a17f41d78171003616943d28543292a119c33386b1098e084ca9c996e810f3cb4775801b0ab2150c09a808702e2119c78b80950a95021e59d8c71010a0d14859816c80f716c409f85630236166c58f8355013666343c28a3480df0d14677406799e20d04733405b8f52142c1bd40598b46037455440578d661e941c88592808b04fc0c9403985965ad201ac2cf012500c67768ef308aa3bea017c54d29cd00ae015806f29ea02ba015c02b00de0004a7a86db07d62c5a015c42f003500a62ea8e2b068a380a00dc091002b006c02f80150c6a093c014908f1e0e115483f802b0b6a15bcb4a88690e0a04ea015cf070c6a00bc12740298c6a017c22e846325ea3f14014802a805f017c014c2bf0add00560008029211e425c0178623002a00c2017c01b0ade00a484b865b005e1c0c831402f8052425c017908f003600d48438f0700be0cf400d8029212e00bc022908f0cb600d48438f070e16008401c805709ce09dc548835328f60d442bb82c90805015e02f83f8808b423c01a908727c641fc783805f2012051c1fc9018807317ec32c4035884600c69f183d2805f00a484b801b1e0e423c02f802f07a617e4018402f803600a484b865b1e0e017c01a8038802b18943118621004e413c84384ef05e214bc00a4029803600a498e802f287625aa01ac5a30c4600d40b394de805f084c32d92f51f8a00e40438085068500a600d8001005200bc10986230cb6115c7d6805f010e05540ad91950ace44bc2da924902ce16ac27392ff008a041c0dc827721f5011638192988073188c2d187b3092e1bf42878826805f112c00d805f000217e49f1802f1f6600c6a93837b0cb614842e8402fa7c6055432d85a32876017c7a6803500621c0c01740358cb6168c37e802fa19a54d2014c45708a200a4015c7df036d00a600d856f1fb6093c02f82be8037122c00d802900564c7423090968057119422f908e8053122c00d849b2125006e2db85a327c500068fe800123de006c014802f007200048f7802b1eca00d42a881a123e6480400d8eeb1302001c28a8527241900e600091ef005e00ac01a88d90342481400d85b72b1e0f5c2d3943d007100d6017800123de11dc0159205008200bc00091ef005600d42db801b008a042401cd0cb240e1bcc2de4035805e00048f78477207600ac900801b0dd60104026963b008a01ec90590cb0f1a03d427a88ff118213f42db84b12792481a017c01b000247bc017920508c6112422f903b23e60994900402f8036000401491ee803700048f7801b005e17e401a91f3088e112c9009419207500d60178623000247bc2fc801b282e40ec2308235240100c62d1870b2aa2130c24682fa805f006c00091ef240a118c224903b2ac247ca00dc00123de00ac9f64001805e006c2d1800107fe3d7422b81d92076188c04581db0cb500be00d85a3094200041ff8f5d1ec200c481d802f006a11e48f980392412187c3d9849706f617d4a978025092a1c64906920b0c3217bc88794a3081900e602d801b0942000430a80e7221e03d444e91d521964e8ccbd982b238100d69f6801a8063006c000848527d9))) (q (ReplayFast.packedGroup 6 0x291c04c4021801e1b742748431003215b400a8705157a139c24f830729b2061cc9f80d31dba053401082ad291215dcbbb4021801e1b74183801909d2551c1a98a90802b006400786dd05c2008427484790029008600c800f004200ac07580e905c21bac01c803506424b44839857108fe193c960812f05824b8201cc0212c32003c0cc8019005603ac07486dd06a20d4c1e682a50be20e9c00f803905be17dca4487410e16098c4504035833200d418f81af054a17c41d3801f30863e1a01ac2e131be41cc2b884ab0efa096c2b68998805702540cc4021801e00ac4b3804f00320b8419186dd00421c2c34683a30bea177402883c901b215642da80350cb20094156812d0ada0d3c09c813500aa014c04b816b1442204a02ac021311100d600c800f0dba008438585f521820b843279695058900be06b802f006a2b445cc875917a900d64c28b3a805f2cdc5688bd08057003c36e80210e160064030812e8033003c36e8019060e093200cceeb001e1b741268021032e4fb40bd83c90e1605948fc80611f2e17d4b05865906fe10bc23e80192d71007e2d380648033110c049819a802751e435b400f80aa003c2d184970d4663f491b95352c86004c1d0819880271b54a62847f27d9003e02a80a50056003c36c80190042065c7cb8013003e25b4017806f0ade11fc039808f3112008400386eb01320654926813f068e05e401a809f0392110c3bc814f0396044c8fd409f837e26644248578811f065c2ee8047013d01ce00f80130056029402a8073003200840cb800f0db225b47cb802f00de15bc23f800724c2091c2ee84091fae16bc0f18881027e033c44880530d6e1d8c04740cf8ef2072c8e9406f8ada13b4109402f80420fdc27084db08f215bc2da95d2803f004c02a800f003200847cb807300561c3c203869d0f52007c2b7833d019d007e02a801900421c3c34e8073080e004c2ac800f0db2065c052802b0ada001c01780230d961084004830b03c6404400f402f801e13843ec80a5002615b4003807300aa0064010870f080e156436c81970056220400fcf97073e0654926813f068e488c11889590b7208041df4013801e006401080a5005616dc00981a1065a1c3c27096950d964f24084841120222664003855f250d004e00c8f6500aa003c36c839f032e008403980a5005625b400f86510422045c270842f000e004c35b809304920de41b58723069e0f6c017845312f240b40ac842880270294015805500e60064010800f0db2007c08b842f0ca208447b28443055201bc3bc814f0e4603b400991bd02bd03b6a4580ec822f17a4ac7406f832e008436c84e1085e001c3bc8255249a0f0c2f18453202d007e276827e8033003c36c8055014a00ac12693d72c3206641d5801f022e25b41fb801900de00dc2b68869115a084a00cc117003e093403980a500560064b6f812b002617ec32c856d024104ae3ec91292736077c090ca1b000d006600f802b2f46015400f800f0db2045c0cc83ab2c32093403980a5005617ec10886590ada001c00c812130c608bcb5687c7060a286a090c5fb075665bc89687c6822f007c02a81990756093400786d9014a00ac0908a830255007e02a81990756093400786d9014a00ac380812102560eac08b801f06a608dc167996e825701bc01b856d115a06aa090c05503320eac1268559001e1b6403980a500561f640f180230012246c8da88ad0ada001c03783fb064615dc08a826880330d440d78779029e050c04181ea801f0064007824c809b538cb6e400f8032013400780a50ada001c090806f85020edc8f5882b110664341ef838f00dd0486015807314fa048438680550e0a08e400f4121809a11e427480a300e202942b68147000d0066026800f00e60154052802b0042065c1838f970e16132420380190ada11e400384e90146642c0028071294e04840959889249904ae01097a2824300847cb839f039208c4b5683e31521044e81c91f123da0d34864401980421c2c02a839f060e065c2db816523f207542c1843332164fd41f3824307c607241638018809b01cc02a804d02260084385869d0cb1044e126804d0056044c00ad4730029044e039804d298a00ac109404d809a0226175801a809b0c1c02a802b065a106c026990b2a92044a039c02b0b821b540448073019e10dc2b785d682272d0c0cc40cf8342120c2b740898daa1704015978d12ca60ba039c6210c46138c27480a30b12642c16195670ade01ca02ac0a50056015436a8061052202244228bcf0e1213a4327990b2ace0b12044c0a500aa018414886d50b9a00ac2d195271546188c218856f00c5018636a85cd00420c1c385864f108a22bc2224055814a00ac02a90470042065c0308497004e3e5c0be80cf0d9e044c52b802506f6141c00380892499044e2d1869b107a48da044c027092e168c0cb802114ae00941bd93f90e42042c1ce82af0112044c0028428819f4fb40cb94df2a4e0c1c23c80de80c3015401080a5005601840678307025e1c2a067c02b014a015403080210d9e033c09082c532be006a090c061032e035401090470ada001cc448156819f008441e84190d6a11fc3874061804216dc03080cf0e1e048441e841908ea10841858936824301840cb80d50042411c039827f14b21384003901102ad033ea2286fd0a8d) (q (ReplayFast.packedGroup 6 0x116022801707aa017c0379619007315bc24b85a3024245d4ae985070102083cbb58039288501be022856f00be125c2d1806f02e2525400d406f802e0f54022831301ae02541ad808a808b15b404b80150b62005c1ea80950a02156464b813f008a653c0e080d7105e20cc40f88d712a25ebc298831b08463d44a93978f00dd00562b6801707aa5864090801501e7053c25b917a80ff15b40a48434802f005c03f8027168901fe03f819727e6025c0138143164201ec5a5407f828603cc04b97eb00fd00ce0198b4a812721243b186b70126469a079d3ed0ada017c00d81490a8614fc26e837a80ff003c03f83e901e62fa4b3086a527da196c0ac40f3832e05ca03fc097032e2cec017c07b17a9005e07981310286005c5d1833302be0ef409e83e90a26065c59d8bd5331a01fc1cd802f2c922fa20b9d9211675005e0b983e9002d05ce00780b731c24fbc31385a309f2196c24b93ed0dbe05cc04b96a7029e04fc7ab849482e763842a2801a82d304f403f4143804e2d42098cbaf0262025c5c98ed7175101ce199807282630fa400780f317661fec5d780b709f2144c5d481810a6a2ec42cc81b515322cac33f87b116b903ce0078131092e050c02f85a302d200dc42a8b930f8a02dc079813d28d2483c35c8b6f0332139caf1857482d304c458e414382622e4c1f48ba911b6025a098c7c502be032ca388143085e10e42a4805f0261050ea3895270e962444bef81430a12016c02f9389022d012e24b85a30f4a215406593ed2fbe012c27240cb87d2006a01ac197092e168c42a857500a20dec8ba85072a4e177caac841701962c3c01a4167874e558a0b2c42f05fd057e0e5802082b315bc00d8543089d055e2f9840e82a30e643a541318b4604c20a6c3490969050e2d188d08207104c081405982e6016209cc3fd123104be0fc85ac825b592416d402d8ada00b2095c00f0d8104862d18aa88233169436841178ada519a089c2851839042e1428c6682130a145fc40f9850a318207ac00f19d503b60078bfa81d7003c64040e9801e33a202dc17300b5034e2d28f4a819f003c14c40a7ac920ac2052c00f0cb5027e0078296813716949e24095878a0edc5d9408f87aa0cdc0a8408b97ce2cec1058bd480df2f9c5d98345076e01ba03fc11b31d501ce0778355249501be5f3852917d10196b3c8f9280af0cfc4a68563027e0d541ae40558566024c35b80570802015414191ae80ab0194159805708021adc049805515e22f34159840100c20aba02ad8571046232c1c9809b000e01bc7668055007501be1c9809b000e615c41187e9102e2094455806f1d5215a419f808b0ada4682037c4f123390196159805708023a5c75c8c5d19ba0186041858e80af015c030811905765ba4159873108b62f32030c057072a0acc62d8c4b05063164278867d0f6e25043f594d317ed015e39b811f056610aa02ac569032246842b68136808f001415c400d86521acc33880d50ab215b402384f1001a06cc6a18d3f0b3e11b428089d107fe208c4658054801b19c4359856d008e13c419480d500c2015c00684730bfe27ba02bcc5b0b2e13c41948671097a22ec407885b01f22d5c06c83290d66169406a870707521ee404983e1185d003662d856d06521acc2d287a501aa124c79080570b26003428597ef285a070c85c90c50f72055438388f720050186278856d0b3e59a4421881f104a208c1af882b116e232c25d84bd07fe15f402a91eb1d6101562ac811b0a3e1c9458c80930385011e1948d3518a23a7474a83970136166c3928ad71632013c1af8ddd11e6392201fc4f1094205dc06a910480730024283856d0cde00d4866824e806b15b424b957b004622bc32d402b8e96125c2d18fd508720214279802b29da3bcc77a95d314de21542a480c302160ce2015d4df0e9618a424b85a309aa1344aac87431366295c78385072a1900863bc8019032e007c1228097027a38a4a1b96571296208470e932501e2274200fc13f0031007604d8355128d00660a78000802f053c00ac147012d004e059811b220a10248cf4011805615cc31d80f52031003e00786dd00320044c139527092e03a40758015033205c4550856f11f611cc218801d00261eca00ac1970519004e02d823e8023003c36e80150516004457f89e28023003c00a817b01d203ac00b8199001e08340bd828b2a2e1b742d380a700060d4453185f12e7e004438582d50025005e00780150516550200ac00f0dba00541838199001e008407580e90dba00541838035002e007c18f80392466003c07594f50b4e05c436e870d0e0a0614135826304ce40f40dd8699185a573a01cc00f01d603a400f86dd060e00644d181bb0e1a1c1413381c500fe0a3c81e4017806a169c0b8800f004203a436e8015060e00644d7877d31665ac4023802300720c7c0c68431135e169c0b8800f0dba1c34382818704d6098c133903d0376005c19a4039b27e0dbc16c9928806b05c4007802101d603a436e8015060e0d4c00f85f1074e1df43868705008e098c2bb803f14a9008600786dd002a0c1c00c84e709d2127c55e95470e0a00842b79695086e06340cc82ad003e17c41d394891dba2b2a010c00f0dba00541838021033100ae2b990ae8043003c36e8015060e006427484732a8e2af4273849f0042007c1a9831f034e) (ReplayFast.packedGroup 6 0x54045405b801e00540228033175e00bc05b85bf006e2bb427c805b23764f8c2ad87df0b2a4cbc4fd9428806700540cb802f0f8a01bc0ca97eb012e2bb401787c5002a065c037819500ca00cc2898059001e02dc01780150f8a0654b0b8ba10132167cc18920f10fe20b45be8b8f104224ec4fa841c8117165402d406f80ca00bc3e2806f01162bb40af408b801e0194037804f2cc21e9401780b7078e023404980a716f6483c09f808a8127003c2fe801501aa0ca43588f2b0ba50236032806f005e5fac045caed012d01be007802f002a026405b801b026a60c4907882d105e208440b9669028a029c5bd80d1167d01960078033002a00bc04c80b716722cdcb3097eb0ce2025c032891315da14b2032c02f00bb16cc1e2882b268260c43e5813500a71d3436b801a8067003c00a802f0f8a026405b87ad020a16740ca83c52fd616cc04b8033164e233c49c934108d2048a019c00f016e00bc00a87c50f5a06540829617165202642ce867d0aca24ec3d7872f166100be0198bd5001e005403280990066065c59d859f00ba2e448d8882311960e4c5f3833f00a62fa40178097009e1c942d28a0b2fa22c0caf38135026e15b4202405d80ca00cc5f3805317d2065c59d802f012e005404c859f00ba2f542b4806f068e2d52037c04f0e7a0d2439296610f4a01bc09a86490ee6071c33d866901aa0a7478c852280df046ccc6816b06aa2054bde8f3c80bb00cc032805317d2013c3928be7002a02645d180bd077a04f40cb8b3b0b3e2f542b4811b00ba3cf2029c03300ca2f540cb803317ce5db459d403381160194c70806f0ee2025c0cb81a500662ce403d8bd28067003c032806f0b92022c00a98e10ee2025c0cb93ef034a1e9c029956b09ae18040078015013202dc33e80330c7e23d40a68092806700cc5904053801e022c05b8015013219f4032806f275a023410c98e10ee2025c2b18197265615bc990809d25fa12bc8848fd7081253bc8d6909900a6058204ec01504da246c239812b213249a498882d126590236007801500ca63840378771012e065c0d28099028a2f1435980d5011a1f048848939137620acc77408d801e005406a86b3178a02ec884406f80ca4eb40458015034a065c07f98e10e9a023409e806e811b0ccc59c8bd316fa15a41dd81688117003c00a8065034a2f940cb8b37013202dc4e98bd080df63843a68197034a005407f820100e62cc2032c045176601940228baf03022ea2032c04517622ebc0328b2b2eda2ea2032c065001e011400a80990d6602dc5d8867d275a003c14a92b080cb01145d78065006e2ea4601853527e6003c022801501322ec42ce80b70cfa2ebc5c987fb077a04f40778a990e9a18d427c856d022e1b5c087987c80cb01140b88ba9001e005404c80451762167405b867d0f4e14d4aea8ed70f5e2e045c9893904e620acc778b6e80b304d400d4045808a2f4402c8065008a2f9c2d2806f1e8a025c9d68b7b076a235464b8b8d0e9a12fc3e8406f801e0164032804517ce005404c81370b2a4eb45bd83b507aa0e9497c856f27e61b8c5cf87fb160e2cdcac280c90d2a094450a8b8c80cb003c05b806501ae016402280150132282459b82db130e220c415805b015e653c04b4065801e01641ea80150132019416d806f006e2bb409d858680df003c0328045016e05c402c87a511b6235409f8b9f171a483c1398b7a80cb01140fe8b3680b301941db805880cb01145f24059801e005404c80ad016d01160078015013202dc032800f011600541a280b707aa02643d6806f17aa0ee402c80d70d02282477f9653166200dc022888880b3003c04587ad00de2f5400a8345016e026402c808d16610166007808b0f5a01bc5ea805917321e941a280b702e226dc5ba809584e6000a045c08b001e016400a80b701321eb40378b990352260c06b83af14122cc2045c00f002a02dc04c806580ca025202cc00f013a1eb403783d5011600dc1d98015068a02dc04c80c501ae2824b2980591661031604e83ad0f5a01bc1ea808b006e585c5ea8a7116ea034c12886a70d2a2e1c25f88a6813b003c00a80b70132047404ac06f17a5022e045800f076602dc04a809d00de1d7400a814111ce158c1a28099156628ac1ab81a30542073c1518883110e08243f489a50f3218e439d409d801e00541a280b70a66026204ac00f002a05043ae83b3068a02dc04c88e70a66003c03781410eba158c1d98345016e02541ec8883110e21cc46987e9156628ac08089a506621e64150922b0c721fba04ac3b306ae2acc045c875013901be00780b7002a02641a2950f076e022c1ef88890fd601bc09d81370a5a0fcc5e28b8f0c064bd2037c34507be220c415950f0b4e0f54037408b802a169c16d805b068a0f541ef8883105601beca780639e8a00da02dc00f002a02640e980b680b3222434080458fd602bc296402580b6016401284312a4d005e00b80452c1a4eec18a8162808b003c022865b034101160078eeb0b46196c196822d0996554409081030a0e10dc34b80e2802f003c3d387b32cce43340248017045a068409082ab0102142421c80e7018a0a540314017acce0c54b3387b30092057200ad3ed008a005400b856d159a025a00bc01707aa005404a804517aa2f441898345128657cc5b14015802e1e9c51280150071)))) (q (q (ReplayFast.packedGroup 6 0x28600780a082cb003c13d416382fe00520b0c00f0535057e216801482bb13cc00a4085810a00520a5c00f0295056e007836c82b3003c3834155801e19aa0a6d88900290516007836882871a4400a414192ba005209ec819002904de007921482635c2c00a412dadda0052095c00f033d04a60079448824f003c5474125ad760052091d1b300290476c298014821f003cc08410d801e6062082d7910029040ebca801482035d8c00a40ffad56005207ec00f272903ee472801481f3003ca4b40f1924e0052058c0b1002903860708014816b02d400a40b381660052077c0f1002903a6278801481cf003c71740e3801e398a06bc00f1da1034e0078da681a3003c75d40c9801e2a1a062c0fd002902f600786b08177003c35640b7801e1aca041c083002902ae0078e028147003c727409d801e34f204dc00f1d7102660078d94812f003c62c4095801e3aba049c00f1b3902360078ec48117003c07c4081801e35ca037c00f08dd01ae0078d1c80d3003c6a54065801e3532031c00f052501760078c1e80a7003c636403b801e00ea022c00f1cc100fe0078009007e31a400780451d9e0f5415e819f079e289c766838f076e0f74441882b329e4fcc01b4045808a00ae1ea802a808b220cb3980e8807f5444004c009007e009c074403f802a003c004803b008a00fc634805d1d9e014c6d296ab105a20847e18eb680a700540078045001200fc634803b00ba018c02796610bfa0e8c76780b30792029c1c180d50d62207c7958215296a20ac9a098710bb22f8c18780531d81018e00a800f00120114767803b007e31a476680ab1212097c6a4405d802a003c0d293ad1d9a3694bc880e10782207c41591eb0b9e26840034045833200fe0078009032e397a015c82b00ba176401b401d915a161a006c14f02b5002600780150012065c0158e4909e2003400e8d1f0a5602d49d680151aea00fc07083c10da5007600a8009032e00ac72484f1001a169c00e81a91c0a078409e85cf000220c40a7880b1e8a011200ec0150012065c0158e4909e20034732801d010a4eb46ba80e11e52213c07d85b10d72201401b97211056173c702401d802a00240cb802b1c92399433e859d09e2003400e80a9275a00fe00a87e31ae900760048197005639941d5800d32de00742b6842f007e049c094883700c61b9c2ba8a1280c700540048197005639246ba958f01c2213c030c0690d72028a01fc0031206563a00ec1971c9200dc00e8015006e04fc2d884f11ca24db43a693e51aea0bb465d402b801a00240cb817100560334b609649022a399409087b1277613fc1f483ff1ca20be401b85990a3a0704463402b801e005400481971a3e00340b88121005613cc04080851aea0a5407090572ed64502015c3e90012065c01b800d02e2048427f8e5105f20704015893907620d5451396931cc900ae2d891eb27d60054728813f039a325c298874d08464f94a9386b90b19003600481971cce16cc0068e49005600dc09f85d928d220bc35c88d72a4e108c17c95d11ca100ae00a85b3078a2bb4279843b01b200aa006c015001e00240cb8e672ec635d425084f1007e14ac33e800d1cc900fe00a84f10012065c73397631aea00fc030805f010a006c02d94712806423a030c1971cce0f145768fc7006e394402d8a11192d00fe00a800f007e13c425086b3264100fe007801509e2128400481971cce5d8c6ba85a7075e003468f80b5094a0364383400d8f4a065c02d8e052eca00dc576812d0b0e3942004c0150332003400481a52c92029c021803f18e25d8c6104043802a010c755403f802a598433880a7006600fc0308c90807f046c6cb403389660052004c015001a066401f806300ca614c0048eab0066010ebb18d8c8013005401f806530a64eb46c683c101c24fbcc708627073e01ac66a8083008601bc0458135031e002441694ab06220432004c0092b4601c480c408b8002006cc89816517e101beb6f81d732e61102032c01518a2019463893ad27de29146104065802a003c628976318420f2410682892e9a4edc7cb893930f630bc19289f507fa26a47eb81e70c565ae2031c199001a009c5fe8027007e294c0318065275a33c2032c0271921018e00a8923105603841e0968d031e001c09a80ca807f31bc01f802719dd00fe7548015016600fc76993ad079636a40708124807f005405984f12ec612946d480d90792083414484c1276e1ae4402881f28d203f40aa9794801b00540cc800d00ca018c4e698531a9e1a0401f4063801e018c00a4065801e005463781b30cfe00fc031c0270ad500fe007832901aa1ca2006c015001a00fc19480d518a213c4882403f804e2ff2006c015001a00fc69f8fc31a6a009c641403f801e06946a885b32cc2013c2fe881f104220ac4a193f1065203543588d151e5612742b2809a801b0054b3081a50b4a0e5c058803f001a5eb474a802719b5003600a800f0ce2207c412882b1016215c25c82250b6e15b41af800d23d60bca02dc1710129011604280fa806700546288ea9139a097c755402f802a169c2d2970b015a31ba00ec01511ba20d4b46994f1aea4eb41254015806601145d4804500662ebc02d8a950b4a01940318033008a016c595811b005e2ebc54a80150132165c43c8b8116321c9400e4065808a00cc5d7805b152a) (q (ReplayFast.packedGroup 6 0x4416814f06220c34a55404180062bb402040498006003cc8e8004808f0024007800502ee4eb412f895e800b000c004800f02ee00fc9d680051d5a0106bf58006807f00ec6c783c102023ab4c7080390e9a001c64b8e96801f000c00481770166003c0208043000e15b42178039007e563c0748aed2f4243f42b48ebe8087000c2d8807b013605046cc40418006003c2cf800902ee0a241e48005000e04fc2b1887f00ea0ff41928349008d00161448f97079208341cf842f000a041c13e8f1b061e0e12002c289041a0e7c43d80052a5e23e405d403f95da035a007c00902ee041408e881f104620ac40b803f275a010400389c5008627d4007806e80874eb40bb80e70086173c1fe80d9124a041a020c003027e01e406e403f800620ac01f800700f663bc04c403f905615b44e2842f2b1e036401c80d30782063c09a82fe807315b4217958f27e6244410f4033803e00ca004c00900670244042813b211d00262d2951102ee1b142db856d007259840538671007e01040048da31d4200cc04640098236002401d8093020652dc07f400982ee04040048d8880833ad46c98101012900fe001807b007e20c4405804101c2012474c80d10166048a024d7eb0005010600197eb1b3500fe2ec98ef1b3500e600181f100f600da00fc0392c92168c0bb802727da066400f80a50111007e00198e10e9a3d14003807b0b6204fc00f824100020c3418885c9193a02e466e4039807200fc01380408087000c03780e501cd0106001976d19bd00fe013964919e500e60bb81990072000c8c383232c925fac003894315da032c409803d826a05aa01cc039004e59245298c92807316cc096882d11d60404b24802701e900c60539661009e17f41d181a506c24d9c08c80f90c921d1a017c13f0b62325c1aa8a348047125c2d1856d277600bc587802322ea0214018402fa776125c2d1885502e2030c01e95d28033125c3d995350e96574c0248abd05f9004e0ad9108801303a4009400380120f540cc8003003200241ea802500571e940b8837b092e168cae7958527da17f49fc874702c223b4a1695e30036032c218850d02a25a82012c7a502e20dec24b85a32b9e005c77595850bfa4fe42b78693004a143200cc00907aa006400185a3092e4fb401580cd2d825cc49dd95592cc6107c11384e50ada053401b806d120a051a015c009005e353c769802b15dd00be00483b7000600fc1c7990d1106250c6a88b9b1d79006600483d50006005c01b802719de036c00440178f4e05c41f48039002d000e00480410006386c10d891f01c23aac9d68d8c800700241ea819900120edc030803f015a01040018e310f9a353c10d891f266e03640708ed3110636a49f286e710e60bd415b400380120edc0308041075e000c68a821b123e03846a88a7119f9000e0018019005e573c39e868f274d00660208018805f0ebc01f80e9008200bc71080c11c6500be047803f01d20104004821b123e036475e801d14b25d04083400380120edc01f802f01d201041ea832700060f7c589807f111200dc3f580431b5638cc1288df88087573cac285812bce19c4b4482e48033094c00c404180120edc033803f015a010c1ea961903320e9c0208087110659cc677408780120edc1ea882b10ba653c01b802b1da63facb9085bb010e36a2033c009076e010c1ea80671d520e3cc86888310562174ca780372c3206641d3802b1d563facb9085bb1b1a021e35c820301c20972033c04300120ea44c18eab19aa00ac552404380120f5403380c7001200fc0438ddd07126434442893b00ce010c0d48ea92aae3a52043c009076e019c01f83d501d204c4056809f1bee31bc04780031b5227b419b80e1010e00da04fc00907aa066403381a9007e03a400483d5011e000c04f803700fe37e46d5833701c2021e092807d14b2021203fc009076e00fc0808d5b316e00ac441406780120f5403380f700120edcc03888310560f54ca7802b006e4fcc755406780120edc01f8131015a01840d98d0b1a9e0e241ee888300ce26246a8406780560022030c03f01d200241c598070d0202d4442888910a622cc40587eb0446050c25d80c502c61bec0ce8363040e179422e81f90c165d1c47e815727464f0c4528749025e1cb42544041807e00241ea809f006e0ebc4c187a502ee019c1ef8883111220ac40580152522010409a80613062016c0438d50808301fcae782d3134602a40a981690ada010203fd5cf054a0ebc0b882d30e7e268c18080a912fa01fc0b4406780120f5404f8037075e260c0334061807e03a400483b7011e033c75e8dab003a03842b6818f02aa2a6c217806114b1033e01f80e9020203046cb406780120d0401f80e907aa019c66d80c195da007204fc3af13061e94004803f07aa04fc58985b10682064c0338c830202016c648408f85b600241ea809f006e023c06d8ea8811f00241ea80cf013e26640a78037007e246c1db8b13015a0c8c04791b502cd027e004803f07aa027c060815c813f027c2b680850946423a067c00907aa093400d80010ada2c5a04fca5f001101560b885a70f5612642c94015813e016c067400f801e015400a401380260052008c0110029037600780dc82e7003c0ba407580ea00520b5c1ef002900a6007802882d312e400a413b801e04ea03cc0790029) (ReplayFast.packedGroup 5 0x16440b7874d09fe045c22e40199056028c00c80e315da250c00e803a8033000c0518569002e00ec00e856d003200a4050816d0f3601f431a987c80333fac3b880810dae03841f7400f800600240cb80a30e5e15a42cc87ad02e25fd492f95572f2601ac1c3806f0ce25cc401d8019003a010407190d1003e0a142d8800f0a0220b47d588c9094d007e217856d0ee2153c9cd974f0aa9007609d801c8033000c0cb800901461cbcbc997f500d619c4b98803b0d0619dc92f835506b2032409580a12c2e01cc071874d0eb61d4c9f288c50102243c07086c72b26173a007c003001a2b64bf580e30f4e59f4afb98ef0156036404086e700b6537c03587c1007500360018ad92fd6038c3d38939105659f48f595f731de02ac1af80d901021b9c02d94df00d603c401d4009801a065c00480af006d00360cb8003010a144c0078345001a42cc0b7400d80060214289800f068a0edc08a800d00de62dc443881700b205b2006c00313f602a4042800f068a002401b83df1112221c4058817018a003409d400f8006002401b8045001e038cb0b8aed015602141d785a70056006c09d814905d2423a007c5a7004a3d142ca80a30276161c01d400980061494bf5800b01c60024022400d80060fa401e80ca801704440014009875e260c0064005800a05dc0048199001e05dc00587a731c24fb447480210a821d2a005c00302ee002c00c84f902ba021405290ff161e422a00cc00302ee003c00f800b0b46006400381d12fd619c453980d680334fb400f805f0b460084a6f8019014a04a40114021806a037a00fc05f092e168c9f6801b11d2012ca4a854302921372005c00f004e02c4005815d01d5002e001801f0a26002a00fc00f01524eec0588065010a294c034804f27da5204847400b8006003c05493bb07fe13e400f80850015007e2d180a92a6a19c445489170df5003e0bb80d5000604ec00784f9007602cc882400f814a4c72004c177000a0024007921f002703543d285a52cc2013c1d18f2d0b6e17f409b8159017a1274a978669054e10cc23d814d07ca0e1402895f8801f05dc00486c50b4a009c03b921f2cc2013c796800f078e004c47687470862110c03680628027125c38b93f91f2e58b40318ac73119003e12a80208013487c004800f2cce4eec094952708e64fb2007c00902ee0fa40038221028d002600480b3001e4eb4c7080390e9a001c0178043024e29ca007c009016605dc06a80b70082004a004c03b0082002475680fb1a710026001803b275a00fc07d89ce800b000c00f80090066487c1cf800f000a5db4437804700820124c708039000e361c6eb813f31de))) (q (ReplayFast.packedGroup 4 0xd1c09e400d800e065c2928147289a599403894d90021001e2d38f45050900160048005002e00340018199002601040038563027e00640138bff17ee4eb4c708a3317d9006600c81b3029602dc06a80012642057c8848c5501de4eb448291548033066400089990b5e568c09c801c8027000c0cc8019027e5fac000814f0036004c2d780a700620076482801080371b140138bfe80331b140cc810b0202044c0538013004e042200bc009000a003c57680171e5a006462f8003005a15b4c3e8c730e5e0fa462a813307ae03a433e931e802f000c57680170ad2317c00cd3ad0071005e31a856d263203a400b93ed18a9005e9d68172801f0024006c0a50006057427c931c80130014004800d001e014c5768085000603b404880a5004e140c09d908a801f000c0068199275a63849f9803900ba144c00d80e10a8a24448a8400d800606640458563027e5fac02993ad31c201743a683c12f6a025a004c003032e002400683451432221c40b800f00b205aa007c003068a2864442893b110620ac56c8037076e27dc3d68171008210bc2b680d1002e00ec2ce87c115d60274037800f0256173c06c958e801f007c868400d8006065c00480a30b3215a4397800f127224fc006881711961fa401b801907560e9c035806f02ca24b408f8191017e) (q (ReplayFast.packedGroup 3 0x4fc2b185a72d8200044d1996f13f655649dd966709220d9c00987870d6e03f4a9387d308e612dc8ff400180060034b608197000e002cbf5813f0a4a05c42d3818727da000400895cf002a0514a16805506f60484087837d05be004a00ad3ed092e1ecc239847f09ca138c498826f1209004624b89350f4a1eac0f2810d0f65003600180070a4a00340a3814f032e002cbf5813f02e2169c0088013079e289c35b878701e60a1c9d6932322ae03a40708d6c8027000c72a8dc7023e1ccc02b40118a4a26640a78197074e27ec0548a3d2b4600443d281a9002a0a04041906280230a9402680030ac645ec725828101d2) (ReplayFast.packedGroup 1 0x120014007800d092e001c2928001028e5134219807109c900060018197001a125c003800b2fd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38255 : (runProg 6 (evenMask 217) (s38255,get4 s38255 0) p38255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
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
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h64 h72 h76 h79 h80 h84 h103 h104 h106 h112 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,Z6721,(R u1 Z3 1)⟩,⟨(R Z1015 u24 24),Z4327,(R (R Z7382 u64 64) u128 128),(R Z1015 u24 24)⟩,⟨Z1723,Z5088,Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z5657,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3613,(R Z6848 u104 104),(R u12 Z152 12)⟩,⟨Z1197,Z4529,(R (R Z7622 u64 64) u128 128),Z1197⟩,⟨Z1859,(R Z5323 u84 84),Z1859,Z1859⟩,⟨Z2750,Z5777,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z408 1),Z3799,(R Z7011 u104 104),(R u1 Z408 1)⟩,⟨Z1390,Z4691,(R (R Z7767 u64 64) u128 128),Z1390⟩,⟨(R u45 Z2084 45),Z5430,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2873,Z6016,Z2873,Z2873⟩⟩,⟨⟨(R Z696 u13 13),(R Z4025 u72 72),(R (R Z7230 u24 24) u104 104),(R Z696 u13 13)⟩,⟨(R u93 Z1497 93),(R Z4827 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),(R Z5548 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3054,(R (R Z6446 u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R Z6756 u104 104),(R u65 Z31 65)⟩,⟨(R Z1117 u24 24),Z4378,(R Z7505 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1763 u106 106),(R Z5112 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2603 113),(R (R Z5690 u106 106) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,Z6885,(R u65 Z232 65)⟩,⟨(R u29 Z1267 29),Z4567,(R (R Z7661 u24 24) u104 104),(R u29 Z1267 29)⟩,⟨Z1924,(R (R Z5349 u84 84) u124 124),Z1924,Z1924⟩,⟨Z2775,Z5806,Z2775,Z2775⟩⟩,⟨⟨Z476,Z3843,Z7062,Z476⟩,⟨Z1412,(R (R Z4752 u72 72) u84 84),(R (R (R Z7811 u64 64) u104 104) u128 128),Z1412⟩,⟨Z2160,Z5464,Z2160,Z2160⟩,⟨(R u113 Z2939 113),(R Z6070 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4126 u84 84),Z7275,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),(R Z4847 u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),Z5575,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6524,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,Z6795,(R u65 Z64 65)⟩,⟨Z1140,Z4426,Z7526,Z1140⟩,⟨Z1820,Z5151,Z1820,Z1820⟩,⟨Z2647,Z5716,Z2647,Z2647⟩⟩,⟨⟨Z281,Z3691,Z6918,Z281⟩,⟨Z1330,Z4606,(R (R Z7696 u64 64) u128 128),Z1330⟩,⟨Z1950,(R Z5373 u84 84),Z1950,Z1950⟩,⟨Z2794,(R Z5857 u124 124),Z2794,Z2794⟩⟩,⟨⟨(R u12 Z522 12),Z3877,(R (R Z7110 u24 24) u104 104),(R u12 Z522 12)⟩,⟨(R u12 Z1430 12),(R (R Z4786 u72 72) u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2223,Z5495,Z2223,Z2223⟩,⟨(R (R Z2993 u106 106) u124 124),Z6190,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z927,Z4165,(R (R Z7319 u64 64) u128 128),Z927⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z4869 u72 72) u106 106),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2506 113),Z5604,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3208 u128 128),(R Z6620 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R Z6827 u24 24),(R u1 Z101 1)⟩,⟨Z1175,Z4478,Z7552,Z1175⟩,⟨Z1836,Z5179,Z1836,Z1836⟩,⟨(R u49 Z2694 49),Z5748,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3735,(R (R Z6958 u64 64) u128 128),(R u15 Z308 15)⟩,⟨Z1359,(R Z4666 u106 106),(R (R Z7726 u64 64) u128 128),Z1359⟩,⟨(R u103 Z2022 103),(R Z5404 u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2829 103),Z5974,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z579 12),(R Z3991 u72 72),(R Z7180 u104 104),(R u12 Z579 12)⟩,⟨(R u29 Z1476 29),(R Z4804 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2251 12),Z5522,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3018,(R (R Z6292 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R Z984 u84 84),(R Z4276 u84 84),Z7349,(R Z984 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z4899 u72 72),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R Z5634 u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,Z6680,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3394,(R (R Z6730 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u29 Z1057 29),Z4335,(R (R Z7394 u64 64) u128 128),(R u29 Z1057 29)⟩,⟨Z1733,Z5092,Z1733,Z1733⟩,⟨Z2575,Z5663,Z2575,Z2575⟩⟩,⟨⟨Z164,Z3617,(R Z6856 u104 104),Z164⟩,⟨Z1229,Z4538,(R Z7637 u24 24),Z1229⟩,⟨(R Z1866 u104 104),(R Z5329 u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2755,Z5785,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z440 65),Z3813,(R (R Z7030 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1394,Z4714,(R (R (R Z7775 u64 64) u104 104) u128 128),Z1394⟩,⟨(R u109 Z2122 109),Z5439,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2889 u104 104),(R (R Z6028 u64 64) u128 128),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4034 u72 72),Z7241,(R u80 Z712 80)⟩,⟨(R u29 Z1501 29),(R Z4832 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z5553,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3061,(R (R Z6464 u24 24) u104 104),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R (R Z6763 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1122,(R Z4394 u106 106),Z7512,Z1122⟩,⟨(R Z1788 u39 39),(R Z5120 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2613 113),Z5697,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z3654,Z6890,Z247⟩,⟨(R u93 Z1287 93),(R Z4579 u124 124),(R Z7667 u24 24),(R u93 Z1287 93)⟩,⟨Z1931,(R Z5354 u84 84),Z1931,Z1931⟩,⟨Z2779,(R Z5814 u124 124),Z2779,Z2779⟩⟩,⟨⟨Z502,Z3855,Z7084,Z502⟩,⟨Z1417,(R Z4756 u72 72),(R (R Z7822 u64 64) u128 128),Z1417⟩,⟨Z2198,(R Z5470 u124 124),Z2198,Z2198⟩,⟨Z2952,Z6092,Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4134,(R (R Z7282 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z4852 u72 72) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),(R Z5584 u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6552,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3508,Z6809,(R u65 Z68 65)⟩,⟨Z1145,(R Z4443 u106 106),(R (R Z7530 u64 64) u128 128),Z1145⟩,⟨Z1824,Z5156,Z1824,Z1824⟩,⟨Z2652,(R Z5722 u124 124),Z2652,Z2652⟩⟩,⟨⟨Z291,Z3708,Z6930,Z291⟩,⟨Z1337,(R Z4611 u124 124),(R (R Z7704 u64 64) u128 128),Z1337⟩,⟨Z1967,(R (R Z5379 u84 84) u124 124),Z1967,Z1967⟩,⟨(R Z2810 u39 39),(R Z5861 u124 124),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z558,Z3881,Z7122,Z558⟩,⟨Z1440,(R (R Z4790 u72 72) u84 84),Z1440,Z1440⟩,⟨Z2230,(R Z5503 u124 124),Z2230,Z2230⟩,⟨(R Z2997 u106 106),Z6218,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z933 u84 84),Z4183,(R Z7332 u24 24),(R Z933 u84 84)⟩,⟨(R u93 Z1581 93),(R Z4874 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z5608,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3233 u64 64),Z6630,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,(R Z6831 u104 104),(R u65 Z115 65)⟩,⟨Z1181,Z4498,(R (R Z7560 u64 64) u128 128),Z1181⟩,⟨Z1840,(R Z5187 u124 124),Z1840,Z1840⟩,⟨(R u113 Z2714 113),(R Z5754 u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3741,(R (R Z6974 u24 24) u104 104),(R u103 Z342 103)⟩,⟨Z1369,(R Z4671 u106 106),Z7734,Z1369⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R Z5412 u84 84) u124 124),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2835,Z5986,Z2835,Z2835⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4002 u72 72),Z7202,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z4810 u72 72) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2258 12),Z5531,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3038,Z6360,Z3038,Z3038⟩⟩,⟨⟨Z991,(R (R Z4286 u84 84) u106 106),Z7353,Z991⟩,⟨(R u80 Z1646 80),(R Z4903 u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2527 49),Z5639,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3333,Z6696,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z6736 u24 24),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z4347,Z7490,(R u93 Z1077 93)⟩,⟨Z1750,Z5098,Z1750,Z1750⟩,⟨(R u49 Z2579 49),(R Z5669 u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3632,Z6863,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4546,(R (R (R Z7642 u24 24) u64 64) u128 128),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1870 u104 104),(R (R Z5337 u84 84) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2764,(R Z5796 u106 106),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z452 65),Z3823,(R Z7041 u24 24),(R u65 Z452 65)⟩,⟨Z1402,Z4720,(R (R Z7790 u64 64) u128 128),Z1402⟩,⟨Z2144,Z5448,Z2144,Z2144⟩,⟨(R u49 Z2895 49),Z6046,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z4039 u72 72) u124 124),Z7248,(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 Z1505 29),(R Z4837 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z5558,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3072,(R Z6480 u24 24),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z6770,(R u1 Z40 1)⟩,⟨Z1128,Z4406,Z7517,Z1128⟩,⟨(R u103 Z1797 103),Z5125,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2617 113),(R Z5705 u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z261,Z3671,Z6901,Z261⟩,⟨Z1304,Z4584,(R (R (R Z7681 u24 24) u64 64) u128 128),Z1304⟩,⟨Z1940,(R Z5362 u84 84),Z1940,Z1940⟩,⟨Z2783,(R (R Z5840 u106 106) u124 124),Z2783,Z2783⟩⟩,⟨⟨(R Z510 u106 106),Z3862,Z7089,(R Z510 u106 106)⟩,⟨Z1422,(R (R Z4761 u72 72) u106 106),(R (R Z7842 u64 64) u128 128),Z1422⟩,⟨Z2211,Z5475,Z2211,Z2211⟩,⟨Z2959,Z6120,Z2959,Z2959⟩⟩,⟨⟨Z895,Z4149,Z7307,Z895⟩,⟨Z1553,(R Z4857 u72 72),Z1553,Z1553⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5588,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3180 u64 64),Z6580,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3527,(R Z6818 u24 24),Z87⟩,⟨Z1160,(R Z4458 u124 124),Z7535,Z1160⟩,⟨Z1828,(R Z5162 u124 124),Z1828,Z1828⟩,⟨Z2666,(R (R Z5735 u106 106) u124 124),Z2666,Z2666⟩⟩,⟨⟨(R Z295 u72 72),Z3715,Z6948,(R Z295 u72 72)⟩,⟨Z1348,Z4618,(R (R (R Z7711 u64 64) u104 104) u128 128),Z1348⟩,⟨(R Z1972 u104 104),(R Z5384 u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2817,Z5871,Z2817,Z2817⟩⟩,⟨⟨(R Z562 u76 76),Z3885,(R (R Z7157 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z4796 u72 72) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R Z2237 u111 111),(R Z5507 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3002,(R Z6248 u24 24),Z3002,Z3002⟩⟩,⟨⟨Z958,Z4188,(R Z7340 u24 24),Z958⟩,⟨(R u93 Z1594 93),(R (R (R Z4886 u72 72) u106 106) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),(R Z5614 u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z6652 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3570,Z6836,(R u65 Z125 65)⟩,⟨Z1186,Z4510,(R Z7572 u24 24),Z1186⟩,⟨Z1844,(R Z5191 u124 124),Z1844,Z1844⟩,⟨Z2734,Z5760,Z2734,Z2734⟩⟩,⟨⟨Z357,Z3767,Z6982,Z357⟩,⟨Z1380,Z4680,(R Z7742 u104 104),Z1380⟩,⟨Z2046,(R (R Z5416 u84 84) u124 124),Z2046,Z2046⟩,⟨Z2846,Z5996,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4011 u72 72),Z7208,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R Z4816 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z5536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,(R (R Z6398 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z998,(R (R Z4302 u84 84) u124 124),Z7368,Z998⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5076 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R Z5647 u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3341,(R (R Z6708 u64 64) u128 128),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3436,(R (R Z6747 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1095,Z4362,Z7498,Z1095⟩,⟨(R Z1759 u106 106),Z5105,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2589 49),Z5676,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3639,(R (R Z6877 u64 64) u128 128),(R Z218 u13 13)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4551,(R (R (R Z7651 u24 24) u64 64) u128 128),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z1905 109),(R Z5342 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2771,(R Z5801 u106 106),Z2771,Z2771⟩⟩,⟨⟨(R u12 Z471 12),Z3829,Z7057,(R u12 Z471 12)⟩,⟨Z1408,(R Z4727 u124 124),(R (R (R Z7802 u64 64) u104 104) u128 128),Z1408⟩,⟨Z2156,Z5455,Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z6058,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4044 u72 72),(R Z7265 u104 104),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1509 29),(R (R Z4842 u72 72) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),(R Z5570 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3077 u64 64),(R (R (R Z6492 u24 24) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z6777,(R u1 Z44 1)⟩,⟨Z1134,Z4415,(R (R Z7521 u64 64) u128 128),Z1134⟩,⟨(R u103 Z1809 103),Z5138,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2639,Z5711,Z2639,Z2639⟩⟩,⟨⟨Z266,Z3677,(R Z6909 u104 104),Z266⟩,⟨Z1321,(R Z4595 u106 106),(R Z7689 u104 104),Z1321⟩,⟨Z1946,(R Z5367 u84 84),Z1946,Z1946⟩,⟨Z2787,(R Z5848 u106 106),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z516 12),Z3873,(R (R Z7094 u64 64) u128 128),(R u12 Z516 12)⟩,⟨Z1426,(R Z4766 u72 72),Z1426,Z1426⟩,⟨Z2215,Z5480,Z2215,Z2215⟩,⟨Z2968,(R (R Z6168 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z906,Z4155,Z7314,Z906⟩,⟨(R u29 Z1557 29),(R Z4864 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),Z5596,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3202,(R Z6606 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,(R Z6822 u24 24),(R u1 Z91 1)⟩,⟨(R Z1170 u24 24),Z4470,Z7547,(R Z1170 u24 24)⟩,⟨Z1832,(R Z5174 u106 106),Z1832,Z1832⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z5740 u124 124),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z300,Z3721,Z6953,Z300⟩,⟨Z1355,(R Z4652 u106 106),Z7719,Z1355⟩,⟨(R Z1976 u104 104),(R Z5389 u84 84),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2821 103),Z5958,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z569 12),(R Z3979 u72 72),Z7174,(R u12 Z569 12)⟩,⟨(R u29 Z1470 29),(R Z4800 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2242,Z5517,Z2242,Z2242⟩,⟨Z3006,Z6276,Z3006,Z3006⟩⟩,⟨⟨Z979,(R Z4262 u84 84),Z7344,Z979⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4891 u72 72) u124 124),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z5619,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3317,Z6668,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,Z6841,(R u65 Z129 65)⟩,⟨Z1193,Z4518,(R (R Z7604 u64 64) u128 128),Z1193⟩,⟨Z1852,(R Z5315 u84 84),Z1852,Z1852⟩,⟨Z2743,(R Z5772 u106 106),Z2743,Z2743⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3774,(R Z6993 u104 104),(R (R Z377 u16 16) u24 24)⟩,⟨Z1384,Z4685,(R (R Z7753 u64 64) u128 128),Z1384⟩,⟨(R Z2053 u39 39),(R Z5424 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6004,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4016 u72 72),Z7213,(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),(R Z4822 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z5542,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3048 u124 124),Z6426,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z1005,Z4314,(R Z7374 u104 104),Z1005⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5082 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R Z5651 u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3359,Z6717,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R Z6723 u104 104),(R u1 Z4 1)⟩,⟨Z1042,Z4329,Z7383,Z1042⟩,⟨Z1729,Z5089,Z1729,Z1729⟩,⟨(R u113 Z2556 113),Z5659,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u12 Z158 12),Z3614,Z6849,(R u12 Z158 12)⟩,⟨Z1198,Z4530,(R (R Z7632 u64 64) u128 128),Z1198⟩,⟨Z1860,(R (R Z5324 u84 84) u124 124),Z1860,Z1860⟩,⟨Z2751,Z5778,Z2751,Z2751⟩⟩,⟨⟨(R u1 Z420 1),Z3800,(R Z7013 u104 104),(R u1 Z420 1)⟩,⟨Z1391,(R Z4710 u124 124),(R Z7769 u104 104),Z1391⟩,⟨(R u45 Z2090 45),Z5433,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2879,Z6020,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z708 80),(R Z4026 u72 72),(R Z7231 u24 24),(R u80 Z708 80)⟩,⟨(R u93 Z1498 93),(R Z4828 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),Z5549,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3055,(R (R Z6448 u64 64) u128 128),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,Z6757,(R u65 Z32 65)⟩,⟨(R Z1118 u24 24),Z4379,(R Z7506 u24 24),(R Z1118 u24 24)⟩,⟨Z1765,Z5114,Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z5694,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,Z6887,(R u65 Z233 65)⟩,⟨Z1278,Z4575,(R (R Z7664 u24 24) u104 104),Z1278⟩,⟨Z1925,(R Z5350 u84 84),Z1925,Z1925⟩,⟨Z2776,(R Z5811 u124 124),Z2776,Z2776⟩⟩,⟨⟨Z478,Z3847,(R (R Z7067 u64 64) u128 128),Z478⟩,⟨Z1413,(R Z4753 u72 72),(R (R (R Z7816 u64 64) u104 104) u128 128),Z1413⟩,⟨Z2162,(R Z5466 u106 106),Z2162,Z2162⟩,⟨Z2942,(R Z6072 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4130,(R (R Z7277 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),(R Z4848 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u112 (R u109 Z2357 109) 112),Z5576,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6530 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,(R (R Z6805 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1142,Z4429,Z7527,Z1142⟩,⟨Z1821,Z5153,Z1821,Z1821⟩,⟨Z2648,(R Z5718 u106 106),Z2648,Z2648⟩⟩,⟨⟨Z282,Z3694,Z6921,Z282⟩,⟨Z1332,Z4607,(R Z7697 u104 104),Z1332⟩,⟨Z1956,(R (R Z5375 u84 84) u106 106),Z1956,Z1956⟩,⟨Z2796,Z5858,Z2796,Z2796⟩⟩,⟨⟨(R u15 Z524 15),Z3878,(R Z7111 u24 24),(R u15 Z524 15)⟩,⟨Z1431,(R (R Z4787 u72 72) u84 84),Z1431,Z1431⟩,⟨Z2224,(R Z5496 u124 124),Z2224,Z2224⟩,⟨(R Z2994 u124 124),Z6192,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4167,(R Z7320 u24 24),(R Z930 u84 84)⟩,⟨(R u29 Z1568 29),(R Z4870 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R Z5605 u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3209,(R Z6624 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3559,(R (R (R Z6828 u24 24) u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1177,Z4490,Z7554,Z1177⟩,⟨Z1837,(R Z5180 u124 124),Z1837,Z1837⟩,⟨Z2705,Z5749,Z2705,Z2705⟩⟩,⟨⟨(R u15 Z314 15),Z3737,(R Z6959 u24 24),(R u15 Z314 15)⟩,⟨Z1360,(R Z4667 u106 106),(R (R Z7729 u64 64) u128 128),Z1360⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R Z5405 u84 84) u124 124),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u103 Z2830 103),Z5978,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z580 12),(R Z3992 u72 72),Z7181,(R u12 Z580 12)⟩,⟨(R u29 Z1477 29),(R (R Z4806 u72 72) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2252 12),Z5526,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3023,Z6350,Z3023,Z3023⟩⟩,⟨⟨(R Z985 u84 84),(R Z4277 u84 84),Z7350,(R Z985 u84 84)⟩,⟨(R u80 Z1638 80),(R Z4900 u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2524 49),(R (R Z5635 u106 106) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R (R Z6686 u64 64) u128 128),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z6732,(R u65 Z20 65)⟩,⟨Z1065,(R Z4342 u106 106),(R (R Z7396 u64 64) u128 128),Z1065⟩,⟨Z1734,Z5093,Z1734,Z1734⟩,⟨(R u49 Z2576 49),(R Z5665 u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3618,(R Z6857 u104 104),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1231,Z4539,(R Z7638 u24 24),Z1231⟩,⟨(R Z1867 u104 104),(R Z5330 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2757,(R Z5786 u124 124),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z441 65),Z3818,(R (R Z7036 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1395,Z4715,Z7776,Z1395⟩,⟨(R u109 Z2128 109),(R Z5440 u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2890 u104 104) u128 128),Z6030,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z722,(R Z4035 u72 72),Z7243,Z722⟩,⟨(R u29 Z1502 29),(R Z4834 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z5555,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3062,(R Z6470 u24 24),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,Z6766,(R u1 Z37 1)⟩,⟨Z1124,Z4397,Z7513,Z1124⟩,⟨Z1789,Z5121,Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R Z5702 u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z251,Z3656,Z6894,Z251⟩,⟨(R u93 Z1292 93),(R Z4580 u124 124),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u93 Z1292 93)⟩,⟨Z1935,(R Z5357 u84 84),Z1935,Z1935⟩,⟨Z2780,(R Z5815 u124 124),Z2780,Z2780⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3858,Z7085,(R (R Z507 u76 76) u106 106)⟩,⟨(R u12 Z1419 12),(R Z4757 u72 72),(R (R Z7826 u64 64) u128 128),(R u12 Z1419 12)⟩,⟨Z2199,Z5471,Z2199,Z2199⟩,⟨Z2953,(R (R Z6098 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4135,Z7284,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R Z4853 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),(R Z5585 u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6556,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3510,(R Z6810 u104 104),(R u65 Z69 65)⟩,⟨Z1146,(R Z4444 u106 106),Z7532,Z1146⟩,⟨Z1825,(R Z5158 u106 106),Z1825,Z1825⟩,⟨Z2653,Z5724,Z2653,Z2653⟩⟩,⟨⟨Z292,Z3710,(R (R Z6931 u64 64) u128 128),Z292⟩,⟨Z1344,(R Z4612 u124 124),(R Z7706 u104 104),Z1344⟩,⟨Z1968,(R Z5380 u84 84),Z1968,Z1968⟩,⟨(R Z2812 u39 39),Z5862,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3882,(R (R Z7127 u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z4792 u72 72) u84 84) u106 106),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2231,Z5504,Z2231,Z2231⟩,⟨(R (R Z2998 u106 106) u124 124),Z6224,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z936,Z4184,(R (R Z7335 u24 24) u104 104),Z936⟩,⟨(R u93 Z1583 93),(R Z4875 u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),(R Z5610 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),Z6636,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,Z6832,(R u65 Z116 65)⟩,⟨Z1182,(R Z4502 u124 124),(R (R Z7565 u64 64) u128 128),Z1182⟩,⟨Z1841,Z5188,Z1841,Z1841⟩,⟨(R u113 Z2719 113),Z5757,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3756,(R Z6976 u24 24),(R u103 Z345 103)⟩,⟨Z1370,(R Z4672 u106 106),Z7735,Z1370⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5413 u84 84),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2840,Z5988,Z2840,Z2840⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4006 u72 72),Z7204,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1486 93),(R Z4811 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2262 12),Z5532,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3041,Z6374,Z3041,Z3041⟩⟩,⟨⟨Z992,(R (R Z4287 u84 84) u106 106),(R Z7354 u104 104),Z992⟩,⟨(R u80 Z1649 80),(R Z5073 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2528 49),(R Z5640 u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3335,(R (R Z6700 u64 64) u128 128),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,Z6737,(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z4355,Z7491,(R u93 Z1082 93)⟩,⟨Z1751,(R Z5099 u124 124),Z1751,Z1751⟩,⟨(R u49 Z2586 49),Z5670,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3633,(R (R Z6868 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4547,(R Z7643 u24 24),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1871,(R Z5338 u84 84),Z1871,Z1871⟩,⟨Z2768,(R Z5798 u106 106),Z2768,Z2768⟩⟩,⟨⟨Z455,Z3826,Z7054,Z455⟩,⟨Z1403,(R Z4723 u124 124),(R (R Z7796 u64 64) u128 128),Z1403⟩,⟨Z2145,Z5450,Z2145,Z2145⟩,⟨(R u49 Z2907 49),Z6048,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4040 u72 72) u124 124),Z7254,(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 Z1506 29),(R Z4838 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z5566 u106 106),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3073 u64 64),(R Z6484 u24 24),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R Z6771 u104 104),(R u1 Z41 1)⟩,⟨Z1131,(R Z4410 u124 124),Z7518,Z1131⟩,⟨(R u103 Z1798 103),Z5128,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2626,(R Z5706 u124 124),Z2626,Z2626⟩⟩,⟨⟨Z262,Z3672,Z6903,Z262⟩,⟨Z1307,Z4586,(R (R (R Z7684 u24 24) u64 64) u128 128),Z1307⟩,⟨Z1942,(R Z5363 u84 84),Z1942,Z1942⟩,⟨Z2784,(R Z5841 u106 106),Z2784,Z2784⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3864,Z7091,(R (R Z511 u76 76) u106 106)⟩,⟨(R u12 Z1423 12),(R Z4762 u72 72),(R (R Z7848 u64 64) u128 128),(R u12 Z1423 12)⟩,⟨Z2212,Z5477,Z2212,Z2212⟩,⟨Z2962,(R Z6138 u104 104),Z2962,Z2962⟩⟩,⟨⟨Z901,Z4151,Z7310,Z901⟩,⟨(R u29 Z1554 29),(R Z4858 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5592,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R Z3181 u64 64),(R (R Z6598 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3528,(R Z6819 u24 24),Z88⟩,⟨Z1164,(R Z4459 u124 124),(R (R Z7538 u64 64) u128 128),Z1164⟩,⟨Z1829,Z5163,Z1829,Z1829⟩,⟨(R Z2675 u124 124),(R Z5736 u106 106),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z296 u72 72),Z3716,Z6949,(R Z296 u72 72)⟩,⟨Z1349,Z4619,Z7716,Z1349⟩,⟨(R Z1973 u104 104),(R Z5386 u84 84),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2818,(R Z5872 u124 124),Z2818,Z2818⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3886,(R (R Z7162 u64 64) u128 128),(R (R Z563 u76 76) u79 79)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z4797 u72 72) u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R Z2238 u111 111),Z5508,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3003,Z6250,Z3003,Z3003⟩⟩,⟨⟨Z959,(R Z4253 u84 84),(R Z7341 u24 24),Z959⟩,⟨(R Z1604 u79 79),(R (R Z4887 u72 72) u106 106),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2515 113),Z5615,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3259 u128 128),Z6656,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R (R Z6838 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1187,Z4514,(R (R (R Z7577 u24 24) u64 64) u128 128),Z1187⟩,⟨Z1846,Z5192,Z1846,Z1846⟩,⟨Z2736,(R Z5768 u106 106),Z2736,Z2736⟩⟩,⟨⟨Z360,Z3769,(R Z6984 u104 104),Z360⟩,⟨Z1381,(R Z4682 u124 124),(R Z7743 u104 104),Z1381⟩,⟨Z2049,(R Z5417 u84 84),Z2049,Z2049⟩,⟨Z2852,(R Z5998 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4012 u72 72),Z7209,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),(R Z4817 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z5538,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3045,(R (R Z6400 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z999,(R Z4306 u84 84),(R (R Z7369 u64 64) u128 128),Z999⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5078 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z5648,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,(R (R Z6712 u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3437,Z6748,(R u65 Z28 65)⟩,⟨Z1101,Z4366,(R (R Z7500 u64 64) u128 128),Z1101⟩,⟨(R Z1760 u106 106),Z5106,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2590 49),(R Z5677 u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R (R Z6880 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1254,Z4555,(R (R Z7652 u24 24) u104 104),Z1254⟩,⟨(R u109 Z1906 109),(R Z5343 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2772,Z5803,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z472 12),Z3830,Z7058,(R u12 Z472 12)⟩,⟨Z1409,Z4730,(R Z7803 u104 104),Z1409⟩,⟨Z2157,Z5458,Z2157,Z2157⟩,⟨(R u113 Z2928 113),Z6060,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z830,(R Z4046 u72 72),(R Z7267 u104 104),Z830⟩,⟨(R u29 Z1510 29),(R Z4843 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),(R Z5571 u106 106),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3078 u64 64),Z6506,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R (R Z6778 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1135,Z4418,Z7522,Z1135⟩,⟨Z1815,Z5142,Z1815,Z1815⟩,⟨Z2643,Z5713,Z2643,Z2643⟩⟩,⟨⟨Z267,Z3679,Z6910,Z267⟩,⟨Z1322,(R Z4596 u106 106),Z7691,Z1322⟩,⟨Z1947,(R (R Z5370 u84 84) u124 124),Z1947,Z1947⟩,⟨Z2789,(R Z5849 u106 106),Z2789,Z2789⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3874,(R Z7095 u24 24),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u12 Z1427 12),(R Z4767 u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2217,(R Z5488 u106 106),Z2217,Z2217⟩,⟨Z2971,Z6178,Z2971,Z2971⟩⟩,⟨⟨Z907,Z4156,Z7315,Z907⟩,⟨(R u29 Z1564 29),(R (R Z4865 u72 72) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),Z5598,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3205 u128 128),(R Z6608 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3534,(R Z6823 u24 24),(R u1 Z92 1)⟩,⟨(R Z1171 u24 24),Z4473,Z7548,(R Z1171 u24 24)⟩,⟨Z1833,(R (R Z5175 u106 106) u124 124),Z1833,Z1833⟩,⟨(R (R Z2679 u84 84) u124 124),Z5741,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z302 15),Z3722,Z6955,(R u15 Z302 15)⟩,⟨Z1356,(R Z4659 u106 106),Z7720,Z1356⟩,⟨(R u103 Z2015 103),(R (R (R Z5400 u84 84) u106 106) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2822,Z5960,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z573 12),(R Z3980 u72 72),(R Z7176 u24 24),(R u12 Z573 12)⟩,⟨(R u29 Z1472 29),(R Z4801 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2244,(R Z5518 u124 124),Z2244,Z2244⟩,⟨Z3008,Z6286,Z3008,Z3008⟩⟩,⟨⟨Z980,(R Z4266 u84 84),(R Z7345 u104 104),Z980⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4892 u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z5621,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3318,(R (R Z6670 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,Z6842,(R u65 Z130 65)⟩,⟨Z1194,Z4519,(R Z7606 u104 104),Z1194⟩,⟨Z1853,(R Z5317 u84 84),Z1853,Z1853⟩,⟨Z2746,(R Z5773 u106 106),Z2746,Z2746⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3793,(R (R Z7000 u64 64) u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨Z1385,Z4687,(R (R Z7758 u64 64) u128 128),Z1385⟩,⟨(R (R Z2055 u39 39) u48 48),Z5425,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6006,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4022 u72 72) u106 106),(R (R Z7214 u64 64) u128 128),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z4823 u72 72) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2304 45),(R Z5544 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3049 u124 124),Z6428,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z1009,Z4318,(R Z7375 u104 104),Z1009⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5084 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z5652,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3366,Z6718,Z3366,Z3366⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3392,Z6725,(R u1 Z6 1)⟩,⟨(R u29 Z1044 29),Z4331,(R (R Z7387 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨Z1730,Z5090,Z1730,Z1730⟩,⟨(R u113 Z2557 113),(R Z5660 u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3615,Z6850,(R u12 Z159 12)⟩,⟨Z1199,Z4531,(R (R Z7635 u24 24) u104 104),Z1199⟩,⟨Z1864,(R Z5325 u84 84),Z1864,Z1864⟩,⟨Z2753,(R Z5783 u124 124),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z421 1),Z3801,(R (R (R Z7015 u64 64) u104 104) u128 128),(R u1 Z421 1)⟩,⟨Z1392,(R Z4711 u124 124),(R Z7770 u104 104),Z1392⟩,⟨Z2107,Z5434,Z2107,Z2107⟩,⟨(R (R Z2887 u104 104) u128 128),Z6024,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4027 u72 72),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u80 Z709 80)⟩,⟨(R u93 Z1499 93),(R Z4829 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),Z5550,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3056,(R Z6452 u24 24),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,Z6758,(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),Z4382,(R Z7507 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1786 u39 39),Z5117,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2605 113),(R Z5695 u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3652,Z6888,(R u65 Z239 65)⟩,⟨(R u93 Z1281 93),Z4576,(R (R Z7665 u24 24) u104 104),(R u93 Z1281 93)⟩,⟨Z1927,(R Z5352 u84 84),Z1927,Z1927⟩,⟨Z2777,Z5812,Z2777,Z2777⟩⟩,⟨⟨Z484,Z3852,Z7082,Z484⟩,⟨Z1414,(R Z4754 u72 72),(R (R (R Z7817 u64 64) u104 104) u128 128),Z1414⟩,⟨Z2189,Z5467,Z2189,Z2189⟩,⟨Z2946,Z6080,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4131,Z7278,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R Z4849 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u112 (R u109 Z2358 109) 112),(R Z5581 u124 124),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6532 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R Z6806 u24 24),(R u65 Z66 65)⟩,⟨Z1143,Z4431,Z7528,Z1143⟩,⟨Z1822,(R Z5154 u124 124),Z1822,Z1822⟩,⟨Z2649,Z5719,Z2649,Z2649⟩⟩,⟨⟨Z283,Z3697,(R Z6924 u104 104),Z283⟩,⟨Z1333,Z4608,Z7698,Z1333⟩,⟨Z1957,(R Z5376 u84 84),Z1957,Z1957⟩,⟨Z2802,Z5859,Z2802,Z2802⟩⟩,⟨⟨(R u15 Z531 15),Z3879,(R (R (R Z7117 u24 24) u64 64) u128 128),(R u15 Z531 15)⟩,⟨(R u12 Z1432 12),(R (R Z4788 u72 72) u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2225,Z5497,Z2225,Z2225⟩,⟨(R (R Z2995 u106 106) u124 124),Z6210,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4175,Z7323,(R Z931 u84 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z4872 u72 72),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2508 113),Z5606,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,(R (R (R Z6626 u64 64) u104 104) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3560,Z6829,(R u1 Z103 1)⟩,⟨Z1179,Z4491,Z7555,Z1179⟩,⟨Z1838,Z5181,Z1838,Z1838⟩,⟨(R u113 Z2708 113),(R Z5750 u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3738,Z6961,(R u15 Z317 15)⟩,⟨Z1362,(R Z4668 u106 106),(R (R Z7731 u64 64) u128 128),Z1362⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z5406 u84 84),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u103 Z2832 103),Z5980,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z581 12),(R Z3994 u72 72),Z7183,(R u12 Z581 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4807 u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2256,Z5528,Z2256,Z2256⟩,⟨Z3025,(R Z6356 u24 24),Z3025,Z3025⟩⟩,⟨⟨(R Z986 u84 84),(R Z4278 u84 84),Z7351,(R Z986 u84 84)⟩,⟨(R u80 Z1640 80),(R (R Z4901 u72 72) u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2525 49),(R Z5636 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3325,(R (R Z6688 u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,Z6734,(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R Z4343 u106 106),(R (R Z7397 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1735,(R Z5095 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2577 49),Z5666,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3619,(R Z6858 u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨Z1236,(R Z4542 u124 124),(R Z7640 u24 24),Z1236⟩,⟨Z1868,(R Z5331 u84 84),Z1868,Z1868⟩,⟨Z2762,(R Z5787 u124 124),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z446 65),Z3820,Z7037,(R u65 Z446 65)⟩,⟨Z1396,Z4718,(R (R Z7781 u64 64) u128 128),Z1396⟩,⟨(R Z2133 u106 106),Z5444,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2891 u104 104) u128 128),Z6032,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u15 Z742 15),(R Z4036 u72 72),Z7245,(R u15 Z742 15)⟩,⟨(R u29 Z1503 29),(R (R Z4835 u72 72) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),(R Z5556 u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3066,(R Z6472 u24 24),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R Z6767 u24 24),(R u1 Z38 1)⟩,⟨Z1125,Z4398,Z7515,Z1125⟩,⟨(R Z1791 u39 39),Z5123,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2615 113),Z5703,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z259,Z3658,Z6895,Z259⟩,⟨(R u93 Z1293 93),Z4581,(R Z7673 u24 24),(R u93 Z1293 93)⟩,⟨Z1936,(R Z5359 u84 84),Z1936,Z1936⟩,⟨Z2781,Z5816,Z2781,Z2781⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3860,Z7086,(R (R Z508 u76 76) u106 106)⟩,⟨Z1420,(R Z4758 u72 72),(R (R Z7836 u64 64) u128 128),Z1420⟩,⟨Z2205,Z5472,Z2205,Z2205⟩,⟨Z2956,(R (R Z6100 u64 64) u128 128),Z2956,Z2956⟩⟩,⟨⟨Z883,Z4146,(R (R Z7286 u64 64) u128 128),Z883⟩,⟨(R u93 Z1535 93),(R Z4855 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),Z5586,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3158,(R (R Z6566 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,Z6812,(R u65 Z70 65)⟩,⟨Z1147,Z4453,Z7533,Z1147⟩,⟨Z1826,Z5159,Z1826,Z1826⟩,⟨Z2654,(R Z5732 u106 106),Z2654,Z2654⟩⟩,⟨⟨Z293,Z3712,Z6946,Z293⟩,⟨Z1345,Z4615,(R Z7707 u104 104),Z1345⟩,⟨Z1969,(R Z5381 u84 84),Z1969,Z1969⟩,⟨Z2815,(R Z5869 u124 124),Z2815,Z2815⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3883,(R Z7145 u104 104),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4793 u72 72) u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2235,Z5505,Z2235,Z2235⟩,⟨Z2999,(R (R Z6230 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z941,Z4186,(R Z7336 u24 24),Z941⟩,⟨(R u93 Z1590 93),(R (R Z4883 u72 72) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z5611,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),Z6644,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,Z6833,(R u65 Z117 65)⟩,⟨Z1183,(R Z4503 u124 124),(R Z7567 u24 24),Z1183⟩,⟨Z1842,Z5189,Z1842,Z1842⟩,⟨(R u113 Z2720 113),(R Z5758 u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3763,(R Z6979 u24 24),(R (R Z347 u72 72) u79 79)⟩,⟨Z1374,Z4677,(R (R Z7740 u64 64) u128 128),Z1374⟩,⟨Z2042,(R Z5414 u84 84),Z2042,Z2042⟩,⟨Z2841,Z5990,Z2841,Z2841⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4007 u72 72),Z7205,(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1487 93),(R Z4812 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u112 Z2273 112),Z5533,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3042,Z6378,Z3042,Z3042⟩⟩,⟨⟨Z993,(R (R Z4288 u84 84) u106 106),Z7360,Z993⟩,⟨(R Z1654 u128 128),(R Z5074 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2529 49),Z5641,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3337,Z6704,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,Z6742,(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),(R Z4358 u124 124),Z7492,(R u93 Z1083 93)⟩,⟨Z1754,Z5100,Z1754,Z1754⟩,⟨(R u49 Z2587 49),Z5671,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3635,Z6869,(R u1 Z195 1)⟩,⟨(R Z1251 u72 72),Z4548,(R (R Z7644 u24 24) u104 104),(R Z1251 u72 72)⟩,⟨(R u45 Z1879 45),(R Z5339 u84 84),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2769,(R (R Z5799 u106 106) u124 124),Z2769,Z2769⟩⟩,⟨⟨Z459,Z3827,Z7055,Z459⟩,⟨Z1406,(R Z4724 u124 124),(R Z7797 u104 104),Z1406⟩,⟨Z2150,(R Z5451 u124 124),Z2150,Z2150⟩,⟨(R u49 Z2908 49),Z6052,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z4042 u72 72),(R (R Z7256 u64 64) u128 128),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 Z1507 29),(R Z4839 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,(R Z5568 u106 106),Z2329,Z2329⟩,⟨(R Z3075 u64 64),(R Z6488 u24 24),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z6772,(R u1 Z42 1)⟩,⟨Z1132,(R Z4411 u124 124),Z7519,Z1132⟩,⟨Z1800,Z5129,Z1800,Z1800⟩,⟨Z2628,Z5708,Z2628,Z2628⟩⟩,⟨⟨Z263,Z3674,(R Z6905 u24 24),Z263⟩,⟨Z1309,Z4587,(R (R (R Z7687 u24 24) u64 64) u128 128),Z1309⟩,⟨Z1943,(R Z5364 u84 84),Z1943,Z1943⟩,⟨Z2785,(R Z5842 u106 106),Z2785,Z2785⟩⟩,⟨⟨Z512,Z3866,Z7092,Z512⟩,⟨Z1424,(R Z4764 u72 72),Z1424,Z1424⟩,⟨Z2213,(R Z5478 u124 124),Z2213,Z2213⟩,⟨Z2964,Z6152,Z2964,Z2964⟩⟩,⟨⟨Z902,Z4152,Z7311,Z902⟩,⟨(R u29 Z1555 29),(R Z4859 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u112 (R u80 Z2474 80) 112),Z5594,(R u112 (R u80 Z2474 80) 112),(R u112 (R u80 Z2474 80) 112)⟩,⟨(R Z3182 u64 64),(R (R Z6600 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3530,(R Z6820 u24 24),(R u1 Z89 1)⟩,⟨Z1167,Z4462,(R (R (R Z7545 u64 64) u104 104) u128 128),Z1167⟩,⟨Z1830,Z5164,Z1830,Z1830⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z5737 u106 106),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z297 u72 72),Z3718,Z6950,(R Z297 u72 72)⟩,⟨Z1353,Z4620,(R (R Z7717 u64 64) u128 128),Z1353⟩,⟨(R Z1974 u104 104),(R (R Z5387 u84 84) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2819 103),Z5954,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z567 12),Z3939,(R (R Z7166 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),(R (R Z4798 u72 72) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2240 u111 111),Z5511,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3004,(R Z6263 u104 104),Z3004,Z3004⟩⟩,⟨⟨Z960,(R Z4254 u84 84),(R (R (R Z7342 u24 24) u64 64) u128 128),Z960⟩,⟨Z1606,(R (R Z4888 u72 72) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z5616,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3260 u111 111) u128 128),Z6660,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z6839,(R u65 Z127 65)⟩,⟨Z1190,Z4515,Z7585,Z1190⟩,⟨Z1847,(R Z5313 u84 84),Z1847,Z1847⟩,⟨Z2737,(R Z5770 u106 106),Z2737,Z2737⟩⟩,⟨⟨Z366,Z3771,Z6987,Z366⟩,⟨Z1382,(R Z4683 u124 124),(R (R (R Z7747 u64 64) u104 104) u128 128),Z1382⟩,⟨(R (R Z2051 u39 39) u48 48),Z5421,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6000 u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4014 u72 72),Z7210,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z4819 u72 72) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),(R Z5539 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3046 u124 124),(R Z6404 u24 24),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z1003,(R Z4307 u84 84),(R Z7370 u104 104),Z1003⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5079 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z5649,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,Z6714,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3439,(R Z6752 u24 24),(R u65 Z29 65)⟩,⟨Z1114,Z4370,(R Z7501 u24 24),Z1114⟩,⟨Z1761,Z5109,Z1761,Z1761⟩,⟨(R u49 Z2591 49),(R Z5687 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R (R Z6883 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),Z4556,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u29 Z1255 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5345 u84 84) u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2773,(R Z5804 u124 124),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z474 12),Z3832,Z7059,(R u12 Z474 12)⟩,⟨Z1410,Z4731,(R (R (R Z7807 u64 64) u104 104) u128 128),Z1410⟩,⟨Z2158,Z5460,Z2158,Z2158⟩,⟨(R u113 Z2933 113),Z6062,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4047 u72 72),(R Z7269 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),(R Z4845 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),Z5573,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,Z6510,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,Z6793,(R u65 Z62 65)⟩,⟨Z1137,Z4419,Z7524,Z1137⟩,⟨Z1818,Z5148,Z1818,Z1818⟩,⟨Z2645,(R Z5714 u124 124),Z2645,Z2645⟩⟩,⟨⟨Z269,Z3689,Z6914,Z269⟩,⟨Z1323,Z4597,Z7692,Z1323⟩,⟨Z1948,(R Z5371 u84 84),Z1948,Z1948⟩,⟨Z2791,(R (R Z5851 u106 106) u124 124),Z2791,Z2791⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3875,(R (R Z7106 u64 64) u128 128),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1428,(R (R Z4784 u72 72) u84 84),Z1428,Z1428⟩,⟨Z2218,(R Z5490 u106 106),Z2218,Z2218⟩,⟨Z2979,Z6180,Z2979,Z2979⟩⟩,⟨⟨Z908,(R Z4163 u106 106),Z7317,Z908⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z4866 u72 72),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2499 49),(R Z5601 u106 106),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3206 u128 128),(R Z6612 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R Z6824 u24 24),(R u1 Z99 1)⟩,⟨(R Z1172 u24 24),Z4474,Z7550,(R Z1172 u24 24)⟩,⟨Z1834,(R Z5176 u106 106),Z1834,Z1834⟩,⟨(R (R Z2680 u84 84) u124 124),Z5742,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z303,Z3724,Z6956,Z303⟩,⟨Z1357,(R (R Z4663 u106 106) u124 124),(R (R Z7722 u64 64) u128 128),Z1357⟩,⟨(R u103 Z2016 103),(R (R Z5401 u84 84) u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2823 103),Z5962,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z3986 u72 72) u84 84),Z7177,(R u12 Z574 12)⟩,⟨(R u29 Z1473 29),(R Z4802 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2245,Z5519,Z2245,Z2245⟩,⟨Z3009,(R (R Z6290 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z982,(R Z4270 u84 84),Z7346,Z982⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4893 u72 72),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z5622 u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3319,(R (R Z6672 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3595,Z6843,Z141⟩,⟨Z1195,(R Z4526 u106 106),(R (R (R Z7611 u64 64) u104 104) u128 128),Z1195⟩,⟨Z1854,(R Z5318 u84 84),Z1854,Z1854⟩,⟨Z2748,Z5775,Z2748,Z2748⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3794,(R Z7009 u104 104),(R (R Z379 u16 16) u24 24)⟩,⟨Z1388,Z4688,(R (R Z7762 u64 64) u128 128),Z1388⟩,⟨(R Z2056 u48 48),(R Z5428 u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2867,Z6008,Z2867,Z2867⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4023 u72 72) u106 106),Z7224,(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1495 93),(R Z4824 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z5545,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3050 u124 124),Z6432,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z1010 u24 24),Z4322,(R (R (R Z7376 u64 64) u104 104) u128 128),(R Z1010 u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5085 u84 84) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z5653,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3372,(R Z6719 u24 24),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3393,Z6726,(R u1 Z18 1)⟩,⟨(R u29 Z1051 29),Z4334,(R (R Z7391 u64 64) u128 128),(R u29 Z1051 29)⟩,⟨Z1732,Z5091,Z1732,Z1732⟩,⟨(R u113 Z2558 113),Z5662,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3616,(R (R Z6855 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1200,Z4537,(R Z7636 u24 24),Z1200⟩,⟨(R Z1865 u104 104),(R Z5326 u84 84),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2754,Z5784,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),Z3811,(R (R Z7026 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1393,(R Z4712 u124 124),(R Z7771 u104 104),Z1393⟩,⟨(R u109 Z2121 109),Z5437,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2888 u128 128),(R (R Z6026 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4028 u72 72),(R Z7240 u104 104),(R u80 Z711 80)⟩,⟨Z1500,(R (R Z4831 u72 72) u106 106),Z1500,Z1500⟩,⟨(R u109 Z2317 109),(R Z5552 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3060,(R Z6456 u24 24),Z3060,Z3060⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z6759,Z35⟩,⟨(R Z1121 u24 24),Z4386,(R (R (R Z7511 u24 24) u64 64) u128 128),(R Z1121 u24 24)⟩,⟨(R Z1787 u39 39),Z5118,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2612 113),Z5696,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z3653,(R Z6889 u24 24),Z244⟩,⟨(R u93 Z1286 93),(R Z4577 u124 124),(R (R (R (R Z7666 u24 24) u64 64) u104 104) u128 128),(R u93 Z1286 93)⟩,⟨Z1930,(R Z5353 u84 84),Z1930,Z1930⟩,⟨Z2778,Z5813,Z2778,Z2778⟩⟩,⟨⟨Z491,Z3854,(R Z7083 u24 24),Z491⟩,⟨(R u12 Z1416 12),(R Z4755 u72 72),Z7818,(R u12 Z1416 12)⟩,⟨Z2197,Z5469,Z2197,Z2197⟩,⟨Z2947,Z6084,Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4132,Z7280,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R Z4850 u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u112 (R u109 Z2359 109) 112),Z5583,(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6538 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,Z6807,(R u65 Z67 65)⟩,⟨Z1144,Z4434,Z7529,Z1144⟩,⟨Z1823,Z5155,Z1823,Z1823⟩,⟨Z2651,Z5721,Z2651,Z2651⟩⟩,⟨⟨Z290,Z3707,Z6929,Z290⟩,⟨Z1335,(R Z4610 u124 124),Z7703,Z1335⟩,⟨Z1960,(R Z5378 u84 84),Z1960,Z1960⟩,⟨(R Z2808 u39 39),(R Z5860 u124 124),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z554,Z3880,(R Z7120 u104 104),Z554⟩,⟨(R u12 Z1433 12),(R (R Z4789 u72 72) u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2229,Z5498,Z2229,Z2229⟩,⟨(R (R Z2996 u106 106) u124 124),Z6216,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4179 u124 124),(R (R Z7331 u64 64) u128 128),(R Z932 u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z4873 u72 72) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z5607,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3228,(R (R (R Z6628 u64 64) u104 104) u128 128),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3561,Z6830,(R u1 Z104 1)⟩,⟨Z1180,Z4492,(R (R Z7556 u64 64) u128 128),Z1180⟩,⟨Z1839,Z5182,Z1839,Z1839⟩,⟨(R u113 Z2713 113),(R Z5751 u124 124),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3739,(R Z6971 u24 24),(R Z323 u39 39)⟩,⟨Z1368,(R Z4670 u106 106),(R Z7733 u104 104),Z1368⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z5407 u84 84),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u103 Z2833 103),(R Z5984 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z585 12),(R Z3998 u72 72),(R (R Z7187 u64 64) u128 128),(R u12 Z585 12)⟩,⟨(R u93 Z1484 93),(R Z4809 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2257 12),(R Z5529 u124 124),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3037,Z6358,Z3037,Z3037⟩⟩,⟨⟨Z988,(R Z4280 u84 84),(R (R Z7352 u64 64) u128 128),Z988⟩,⟨(R u80 Z1644 80),(R (R Z4902 u72 72) u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2526 49),(R Z5637 u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3327,Z6692,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,Z6735,(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z4345,(R Z7489 u24 24),(R u93 Z1076 93)⟩,⟨Z1736,Z5096,Z1736,Z1736⟩,⟨(R u49 Z2578 49),Z5668,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3620,(R (R (R Z6862 u64 64) u104 104) u128 128),(R (R Z191 u76 76) u84 84)⟩,⟨Z1242,(R Z4543 u124 124),(R Z7641 u24 24),Z1242⟩,⟨(R Z1869 u104 104),(R (R Z5333 u84 84) u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2763,Z5788,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z447 65),Z3821,Z7039,(R u65 Z447 65)⟩,⟨Z1400,Z4719,(R (R Z7786 u64 64) u128 128),Z1400⟩,⟨Z2138,Z5445,Z2138,Z2138⟩,⟨(R (R Z2892 u104 104) u128 128),Z6038,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z4038 u72 72) u124 124),(R (R Z7247 u64 64) u128 128),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1504 29),(R Z4836 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),Z5557,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3067,(R Z6476 u24 24),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z6768,(R u1 Z39 1)⟩,⟨Z1127,Z4399,Z7516,Z1127⟩,⟨(R u103 Z1796 103),(R Z5124 u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),Z5704,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z260,Z3660,(R (R Z6900 u64 64) u128 128),Z260⟩,⟨(R u93 Z1299 93),Z4583,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u93 Z1299 93)⟩,⟨Z1937,(R (R Z5360 u84 84) u124 124),Z1937,Z1937⟩,⟨Z2782,(R Z5839 u106 106),Z2782,Z2782⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3861,Z7088,(R (R Z509 u76 76) u106 106)⟩,⟨(R u12 Z1421 12),(R Z4759 u72 72),(R (R Z7841 u64 64) u128 128),(R u12 Z1421 12)⟩,⟨Z2209,(R Z5474 u106 106),Z2209,Z2209⟩,⟨Z2958,Z6108,Z2958,Z2958⟩⟩,⟨⟨Z894,Z4147,(R (R Z7291 u64 64) u128 128),Z894⟩,⟨(R u93 Z1536 93),(R (R Z4856 u72 72) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),Z5587,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3179 u64 64),(R (R Z6568 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,(R (R Z6817 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1148,Z4454,Z7534,Z1148⟩,⟨Z1827,Z5161,Z1827,Z1827⟩,⟨Z2660,(R Z5734 u106 106),Z2660,Z2660⟩⟩,⟨⟨(R Z294 u72 72),Z3713,(R Z6947 u24 24),(R Z294 u72 72)⟩,⟨Z1347,Z4616,(R Z7708 u104 104),Z1347⟩,⟨(R Z1971 u104 104),(R (R Z5383 u84 84) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2816 103),(R Z5870 u124 124),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3884,(R (R (R Z7151 u64 64) u104 104) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z4795 u72 72) u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R Z2236 u111 111),(R Z5506 u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3000,(R (R Z6232 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨Z954,Z4187,(R Z7337 u24 24),Z954⟩,⟨(R u93 Z1592 93),(R (R Z4885 u72 72) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z5613,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3255,Z6648,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,Z6834,(R u65 Z118 65)⟩,⟨Z1184,Z4506,(R (R Z7570 u24 24) u104 104),Z1184⟩,⟨Z1843,(R Z5190 u124 124),Z1843,Z1843⟩,⟨Z2731,Z5759,Z2731,Z2731⟩⟩,⟨⟨Z354,Z3765,(R (R (R Z6981 u24 24) u64 64) u128 128),Z354⟩,⟨Z1376,Z4679,(R Z7741 u104 104),Z1376⟩,⟨Z2043,(R (R Z5415 u84 84) u124 124),Z2043,Z2043⟩,⟨Z2843,Z5992,Z2843,Z2843⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4009 u72 72),Z7206,(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1488 93),(R Z4815 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5535 u106 106),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3043,Z6392,Z3043,Z3043⟩⟩,⟨⟨Z997,(R Z4298 u84 84),(R (R Z7361 u64 64) u128 128),Z997⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5075 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z5642,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3339,(R (R Z6706 u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,Z6746,(R u65 Z26 65)⟩,⟨Z1091,(R Z4359 u124 124),Z7494,Z1091⟩,⟨Z1757,Z5101,Z1757,Z1757⟩,⟨(R u49 Z2588 49),Z5674,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3637,(R (R Z6873 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4550,(R Z7645 u24 24),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5341 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2770,(R Z5800 u106 106),Z2770,Z2770⟩⟩,⟨⟨Z465,Z3828,(R Z7056 u24 24),Z465⟩,⟨Z1407,(R Z4726 u124 124),(R Z7798 u104 104),Z1407⟩,⟨Z2151,Z5454,Z2151,Z2151⟩,⟨(R u113 Z2921 113),(R Z6056 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R Z4043 u72 72),Z7262,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u29 Z1508 29),(R Z4840 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),(R (R Z5569 u106 106) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3076,(R (R (R Z6490 u24 24) u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z6774,(R u1 Z43 1)⟩,⟨Z1133,Z4414,Z7520,Z1133⟩,⟨(R u103 Z1808 103),Z5132,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2633,(R Z5710 u106 106),Z2633,Z2633⟩⟩,⟨⟨Z265,Z3675,Z6906,Z265⟩,⟨Z1315,(R Z4594 u106 106),Z7688,Z1315⟩,⟨Z1945,(R (R Z5366 u84 84) u106 106),Z1945,Z1945⟩,⟨Z2786,(R (R Z5847 u106 106) u124 124),Z2786,Z2786⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3868,Z7093,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u12 Z1425 12),(R (R Z4765 u72 72) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2214,Z5479,Z2214,Z2214⟩,⟨Z2965,(R (R Z6166 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z905,Z4154,Z7313,Z905⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z4861 u72 72) u106 106),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R Z5595 u124 124),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128)⟩,⟨Z3183,(R Z6602 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R (R Z6821 u24 24) u104 104),(R u1 Z90 1)⟩,⟨(R Z1169 u24 24),Z4466,Z7546,(R Z1169 u24 24)⟩,⟨Z1831,(R Z5172 u106 106),Z1831,Z1831⟩,⟨(R Z2677 u84 84),Z5739,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z299 u72 72),Z3719,Z6952,(R Z299 u72 72)⟩,⟨Z1354,(R Z4651 u106 106),Z7718,Z1354⟩,⟨Z1975,(R Z5388 u84 84),Z1975,Z1975⟩,⟨Z2820,Z5956,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z568 12),(R Z3978 u72 72),(R (R Z7171 u64 64) u128 128),(R u12 Z568 12)⟩,⟨(R u29 Z1469 29),(R Z4799 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2241 u111 111),Z5515,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3005,Z6270,Z3005,Z3005⟩⟩,⟨⟨Z962,(R Z4258 u84 84),Z7343,Z962⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4890 u72 72),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2517 113),(R Z5618 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6664,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R Z6840 u104 104),(R u65 Z128 65)⟩,⟨Z1192,Z4516,(R (R Z7587 u64 64) u128 128),Z1192⟩,⟨Z1848,(R Z5314 u84 84),Z1848,Z1848⟩,⟨Z2742,(R (R Z5771 u106 106) u124 124),Z2742,Z2742⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3773,(R (R Z6991 u64 64) u128 128),(R (R Z374 u16 16) u24 24)⟩,⟨Z1383,(R Z4684 u124 124),Z7748,Z1383⟩,⟨(R (R Z2052 u39 39) u48 48),Z5422,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6002,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z671,(R Z4015 u72 72),Z7212,Z671⟩,⟨(R u93 Z1492 93),(R Z4820 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2302 45),Z5541,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3047 u124 124),Z6406,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1004,(R Z4310 u84 84),(R Z7372 u104 104),Z1004⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5081 u84 84) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R Z5650 u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3357,Z6715,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3451,Z6753,(R u65 Z30 65)⟩,⟨(R Z1116 u24 24),Z4374,(R Z7503 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1762 u106 106),Z5111,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2602 113),(R Z5689 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,Z6884,(R u65 Z227 65)⟩,⟨(R u29 Z1261 29),(R Z4563 u106 106),(R (R Z7660 u24 24) u104 104),(R u29 Z1261 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5348 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2774,Z5805,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z475 12),Z3842,(R Z7060 u104 104),(R u12 Z475 12)⟩,⟨Z1411,Z4732,(R Z7809 u104 104),Z1411⟩,⟨Z2159,(R Z5461 u124 124),Z2159,Z2159⟩,⟨(R u113 Z2934 113),Z6064,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4048 u72 72),(R (R (R Z7271 u64 64) u104 104) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z4846 u72 72) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),(R Z5574 u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6516,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R Z6794 u24 24),(R u65 Z63 65)⟩,⟨Z1139,Z4422,Z7525,Z1139⟩,⟨Z1819,(R Z5150 u106 106),Z1819,Z1819⟩,⟨Z2646,Z5715,Z2646,Z2646⟩⟩,⟨⟨Z270,Z3690,(R (R Z6916 u64 64) u128 128),Z270⟩,⟨Z1327,Z4599,Z7694,Z1327⟩,⟨Z1949,(R Z5372 u84 84),Z1949,Z1949⟩,⟨Z2792,(R Z5852 u106 106),Z2792,Z2792⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3876,(R Z7107 u24 24),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1429 12),(R (R Z4785 u72 72) u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2219,(R (R Z5491 u106 106) u124 124),Z2219,Z2219⟩,⟨Z2990,(R Z6188 u24 24),Z2990,Z2990⟩⟩,⟨⟨Z926,(R Z4164 u106 106),Z7318,Z926⟩,⟨(R u29 Z1566 29),(R Z4867 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z5602,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3207 u128 128),(R Z6616 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R Z6826 u24 24),(R u1 Z100 1)⟩,⟨(R Z1173 u24 24),Z4475,(R (R Z7551 u64 64) u128 128),(R Z1173 u24 24)⟩,⟨Z1835,(R Z5177 u106 106),Z1835,Z1835⟩,⟨(R u49 Z2682 49),(R Z5747 u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3733,Z6957,(R u15 Z305 15)⟩,⟨Z1358,(R (R Z4664 u106 106) u124 124),Z7723,Z1358⟩,⟨(R u103 Z2019 103),(R (R Z5402 u84 84) u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2827 103),Z5964,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z575 12),(R Z3990 u72 72),Z7178,(R u12 Z575 12)⟩,⟨(R u29 Z1474 29),(R Z4803 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2246 12),Z5520,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3012,(R (R Z6291 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R Z983 u84 84),(R Z4274 u84 84),Z7348,(R Z983 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4898 u72 72) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2522,(R Z5632 u106 106),Z2522,Z2522⟩,⟨Z3320,Z6676,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3596,(R (R Z6847 u64 64) u128 128),(R u12 Z146 12)⟩,⟨Z1196,(R Z4527 u106 106),Z7620,Z1196⟩,⟨Z1858,(R Z5321 u84 84),Z1858,Z1858⟩,⟨Z2749,(R Z5776 u124 124),Z2749,Z2749⟩⟩,⟨⟨Z406,Z3795,(R Z7010 u104 104),Z406⟩,⟨Z1389,Z4690,(R (R Z7765 u64 64) u128 128),Z1389⟩,⟨Z2083,Z5429,Z2083,Z2083⟩,⟨Z2870,Z6012,Z2870,Z2870⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4024 u72 72) u106 106),(R Z7227 u24 24),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1496 93),(R Z4825 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5547,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3051,Z6440,Z3051,Z3051⟩⟩,⟨⟨(R Z1014 u24 24),Z4326,Z7380,(R Z1014 u24 24)⟩,⟨Z1712,(R Z5087 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z5656 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3382,Z6720,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38255 ok38255)
