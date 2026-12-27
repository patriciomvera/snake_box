import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s34007 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 9076626824669780443150) (lf 57349)) (node (lf 88859811120682653817520134) (lf 12080930868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516143) (lf 7527136360068471586846) (lf 516143) (lf 516143)) (node (lf 15101321375) (lf 1130537656418992142) (lf 15101321375) (lf 15101321375))) (node (node (lf 1677795333) (lf 3473751) (lf 17181212708) (lf 1677795333)) (node (lf 15906218155) (lf 15033172003) (lf 15906218155) (lf 15906218155)) (node (lf 57729259986953) (lf 8264925065921484406828) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 1071946881670430756) (lf 7986798663) (lf 7986798663))) (node (node (lf 1225023080049508360) (lf 98960543219736) (lf 8560226090190170095654) (lf 1225023080049508360)) (node (lf 103916265447589) (lf 963869282075574296) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449747531) (lf 7527172400960118521908) (lf 7449747531) (lf 7449747531)) (node (lf 1990771) (lf 140754334613612) (lf 1990771) (lf 1990771))) (node (node (lf 1261021641035644936) (lf 900806791725080606) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288719541) (lf 8264952078723155656732) (lf 106115288719541) (lf 106115288719541)) (node (lf 1540295949585891350) (lf 123159664394326) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9445872513900345000124) (lf 9002947931467330224136) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597579) (lf 3359031) (lf 101165002326036) (lf 1597579)) (node (lf 22542605918217) (lf 900825483422752832) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575609) (lf 117658348077086) (lf 12953575609) (lf 12953575609)) (node (lf 1153045214564942032) (lf 140754333892628) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1006739467) (lf 3539297) (lf 17181376568) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 10469212184) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147913) (lf 7896107278036934131756) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 140754334040102) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29138736029701) (lf 117653515821080) (lf 8781587028970692018232) (lf 29138736029701)) (node (lf 34638441930791) (lf 12885426200) (lf 34638441930791) (lf 34638441930791)) (node (lf 5436448841) (lf 7379562420672666271798) (lf 5436448841) (lf 5436448841)) (node (lf 8389566517) (lf 8781289765007005958152) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914386137229) (lf 900812289283219496) (lf 103914386137229) (lf 103914386137229)) (node (lf 417835) (lf 8265060165114212745244) (lf 417835) (lf 417835)) (node (lf 15101239497) (lf 747682759421771784) (lf 15101239497) (lf 15101239497)) (node (lf 3187075) (lf 8707538819708075819020) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 9002947938064399990804) (lf 10000343173)) (node (lf 15637749927) (lf 963880282359513160) (lf 15637749927) (lf 15637749927)) (node (lf 46734412161093) (lf 7084369471799921393704) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 12349300792) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049483) (lf 3539315) (lf 129756331606096) (lf 95118293049483)) (node (lf 105564794618024) (lf 900812289282998296) (lf 105564794618024) (lf 105564794618024)) (node (lf 1053954476615417994) (lf 8264952088618760306734) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478765) (lf 1130517868833275972) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 954862087049461892) (lf 878297595318222876) (lf 1153035866970128452) (lf 954862087049461892)) (node (lf 135801968418967) (lf 1135030259721961496) (lf 135801968418967) (lf 135801968418967)) (node (lf 14295916691) (lf 138550679928886) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 114358336749576) (lf 974935) (lf 974935))) (node (node (lf 999903581552459918) (lf 963864884028997667) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056347) (lf 7527028273677414498334) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 140747891343368) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 8707691942095406694412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 7674728322658879438870) (lf 2617368583)) (node (lf 15772000427) (lf 1135019264605519939) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 7896125290236420390952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 16375513115) (lf 15638241477) (lf 15638241477))) (node (node (lf 2080497675) (lf 3359103) (lf 17181884534) (lf 2080497675)) (node (lf 31339638579237) (lf 1135001672419213336) (lf 31339638579237) (lf 31339638579237)) (node (lf 112713566560397) (lf 9298077843139431333934) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 140754334302278) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118209782145171) (lf 1008895937198424092) (lf 9003056057440805912656) (lf 118209782145171)) (node (lf 35737953558553) (lf 9297915703657241051164) (lf 35737953558553) (lf 35737953558553)) (node (lf 14295916693) (lf 9298077857433082495048) (lf 14295916693) (lf 14295916693)) (node (lf 206716105818168) (lf 7305739390291907379208) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 88255274414894044026257412) (lf 1135002774548742190) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980123837) (lf 95668115193886) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 1130537656284774412) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 101164599672846) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 8560226076996030562318) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 1135006070465912884) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575583) (lf 105563719991326) (lf 12953575583) (lf 12953575583)) (node (lf 193520556802128) (lf 16845537300) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 4899282953) (lf 3391835) (lf 127554489745446) (lf 4899282953)) (node (lf 12684992653) (lf 16912769148) (lf 12684992653) (lf 12684992653)) (node (lf 57729796874249) (lf 7527082324569524437036) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 828753601303609382) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 107214597963800) (lf 1153035864956862502) (lf 1543675923)) (node (lf 134702591025301) (lf 864791188308672536) (lf 134702591025301) (lf 134702591025301)) (node (lf 7449698375) (lf 109963242962996) (lf 7449698375) (lf 7449698375)) (node (lf 16443662547) (lf 1130538762775740532) (lf 16443662547) (lf 16443662547))) (node (node (lf 237595) (lf 954849988058832926) (lf 237595) (lf 237595)) (node (lf 864792845495992488) (lf 7896026204447548293148) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14430134423) (lf 2056219) (lf 14430134423) (lf 14430134423)) (node (lf 210014640652350) (lf 1153051256106614792) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1089541) (lf 3391803) (lf 129752305074196) (lf 1089541)) (node (lf 57727112241161) (lf 963875879145463872) (lf 57727112241161) (lf 57727112241161)) (node (lf 17248559289) (lf 7379472340983537303592) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 1130494776001740822) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3260771) (lf 129755526299716) (lf 11476787339)) (node (lf 12819226791) (lf 810734797835190296) (lf 12819226791) (lf 12819226791)) (node (lf 15638012101) (lf 112161729380396) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 1130517868027969592) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840614172431630340) (lf 286744) (lf 9003056044246666379320) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 13422362648) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329734856) (lf 8265006136212335362102) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576181) (lf 82472499068936) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 990895282651873428) (lf 963862690173468712) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548459) (lf 8265096193911231774748) (lf 1548459) (lf 1548459)) (node (lf 15034138824) (lf 1130511267736879112) (lf 15034138824) (lf 15034138824)) (node (lf 3293443) (lf 107761535320076) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 91269531746326) (lf 11074117765)) (node (lf 15637749925) (lf 13423108168) (lf 15637749925) (lf 15637749925)) (node (lf 97926681115943860034904130) (lf 7896026211044618059816) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 16845930564) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093893) (lf 3424633) (lf 17181573200) (lf 112710479093893)) (node (lf 12886311080) (lf 11274616856) (lf 12886311080) (lf 12886311080)) (node (lf 59929625501773) (lf 7896026214343152943150) (lf 59929625501773) (lf 59929625501773)) (node (lf 68726792233005) (lf 1130534361507938372) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 17044108140551) (lf 864780749122306076) (lf 1153056757691367492) (lf 17044108140551)) (node (lf 7010591510958326464662) (lf 6641539521041959993372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 112163071557696) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 135249057988616) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 352291) (lf 13087637548) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 9297915704756752678942) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 10403020812) (lf 1728715) (lf 1728715)) (node (lf 3522833) (lf 8560181039900245147660) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 9076734915458884042774) (lf 9597689991)) (node (lf 1417261) (lf 14228414548) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 116559507521576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 16510050422) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206178758790) (lf 3473791) (lf 8560118002699601379364) (lf 783713206178758790)) (node (lf 64325255864357) (lf 900815587817930776) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724033677) (lf 123156980039726) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 1130537660848177232) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118209782145159) (lf 13087506460) (lf 9003083079038570184784) (lf 118209782145159)) (node (lf 3825655833) (lf 8264916049926136627228) (lf 3825655833) (lf 3825655833)) (node (lf 14832803989) (lf 138551887888456) (lf 14832803989) (lf 14832803989)) (node (lf 2056435) (lf 9002839845076273135624) (lf 2056435) (lf 2056435))) (node (node (lf 99517413499013) (lf 864790088998453300) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 7527082316872943042590) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 10403037198) (lf 8389369885) (lf 8389369885)) (node (lf 3522845) (lf 129751902421006) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 1153051256509267982) (lf 1335429)) (node (lf 127005875298439) (lf 963870386754863158) (lf 127005875298439) (lf 127005875298439)) (node (lf 864796144030826654) (lf 109961766567966) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 23623114832) (lf 1130511268542185492) (lf 23623114832) (lf 23623114832))) (node (node (lf 110512261111941) (lf 3539291) (lf 17181229094) (lf 110512261111941)) (node (lf 8707709974640019669132) (lf 774704900767711256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512069) (lf 9297969755648862617644) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 1130512369261789222) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 109962102112280) (lf 8560172056890246201400) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 963870381587218456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1504262754050588686) (lf 112162266251316) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 9224480056519836713138) (lf 76974940848136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 13087522846) (lf 1302683) (lf 1302683)) (node (lf 105565532881064) (lf 7822284264148849655836) (lf 105565532881064) (lf 105565532881064)) (node (lf 16577650887) (lf 698136016694919176) (lf 16577650887) (lf 16577650887)) (node (lf 141304224555201) (lf 78074720927756) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 7674674278363839266836) (lf 4630585349)) (node (lf 57728185999369) (lf 13087801408) (lf 57728185999369) (lf 57728185999369)) (node (lf 581699) (lf 95668786282536) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1130517865746268182) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3211625) (lf 114362497499206) (lf 1155085)) (node (lf 16040452239) (lf 918821190502694936) (lf 16040452239) (lf 16040452239)) (node (lf 14027399305) (lf 8265105209906579554348) (lf 14027399305) (lf 14027399305)) (node (lf 7449976939) (lf 1071957876786708536) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283283) (lf 138549404860440) (lf 1153056756886061112) (lf 117110136283283)) (node (lf 101717107957911) (lf 1008918473160097816) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159329734856) (lf 109963377180726) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135041812513980628) (lf 9002686722688942260232) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1288046537603203086) (lf 1134999476013858856) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1564843) (lf 117658213859356) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 1130517864806744072) (lf 761883) (lf 761883)) (node (lf 3449251) (lf 129751768203276) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 129752439291926) (lf 13221798021)) (node (lf 15637881001) (lf 1135017065582231619) (lf 15637881001) (lf 15637881001)) (node (lf 97926681115943859833552900) (lf 105564391079976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 13959913552) (lf 7852630117) (lf 7852630117))) (node (node (lf 918820095354028164) (lf 3219847) (lf 17181769832) (lf 918820095354028164)) (node (lf 7717953587) (lf 819749693805658136) (lf 7717953587) (lf 7717953587)) (node (lf 100344237589254090412032012) (lf 7822284274044454305838) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639757) (lf 936857584546742342) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832447000599) (lf 918823944650850332) (lf 9076734941847163109446) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 6346436651858344083484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 8265105220901695832128) (lf 64327135043605) (lf 64327135043605)) (node (lf 1112522164304265398) (lf 8560027915313891016712) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1400995) (lf 819750800632234030) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 7895981169550786134046) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 882790748511567884) (lf 1663131) (lf 1663131)) (node (lf 3211543) (lf 8559955861018387841038) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 101166076067876) (lf 10134610055)) (node (lf 59926403915789) (lf 1135023662652096579) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 123156577386536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 747687708499165220) (lf 1892455) (lf 1892455))) (node (node (lf 95668115988614) (lf 89620666875928) (lf 1153030367264423972) (lf 95668115988614)) (node (lf 93091568025198314593337364) (lf 1008901980485435416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130305886822541) (lf 8264961099116549947444) (lf 130305886822541) (lf 130305886822541)) (node (lf 909415) (lf 1130533264412213352) (lf 909415) (lf 909415))) (node (node (lf 963870385950048390) (lf 774708756708950046) (lf 1153055660595642472) (lf 963870385950048390)) (node (lf 31339638497305) (lf 7527055294175667142684) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510330671253) (lf 8265105227498765598796) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711436585662906428) (lf 9002893888271801679880) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 8412490009117514285188) (lf 918833290969448500) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592311) (lf 9297969747952281223198) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 828747553117241358) (lf 15101304989) (lf 15101304989)) (node (lf 3473695) (lf 17181032462) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 82473304375316) (lf 1335431)) (node (lf 8486322021408760414342) (lf 13087719478) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047702584) (lf 112160789856286) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 1130533258775068692) (lf 15101305041) (lf 15101305041))) (node (node (lf 900812293645844612) (lf 3440993) (lf 129754720993336) (lf 900812293645844612)) (node (lf 61026049777679) (lf 918820090991050776) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 8265006130714777223212) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 1130533259983028262) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 112155286855704) (lf 9076689898154307928120) (lf 1220629)) (node (lf 9002857884217955877012) (lf 900825483422728216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 663629) (lf 8265105214304626065460) (lf 663629) (lf 663629)) (node (lf 68727329415221) (lf 78074452492296) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10478020865789331144716) (lf 774711505823563816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499739) (lf 7527172387765978988572) (lf 499739) (lf 499739)) (node (lf 9076798001593970114710) (lf 10402988040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304157438144) (lf 7231790286609372577804) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 8560172037099036901396) (lf 2483200005)) (node (lf 92919941079177) (lf 918844280247222339) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 7527082322370501181480) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 11007123492) (lf 1892515) (lf 1892515))) (node (node (lf 3020136461) (lf 3309933) (lf 134153707094086) (lf 3020136461)) (node (lf 11745468585) (lf 1134993975837704216) (lf 11745468585) (lf 11745468585)) (node (lf 1663051) (lf 7084360467899201519662) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 140754334187576) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283269) (lf 711654507528044572) (lf 8707800059272789360708) (lf 117110136283269)) (node (lf 135802102669479) (lf 14227767320) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704933395) (lf 116560447045686) (lf 5704933395) (lf 5704933395)) (node (lf 1135041811574325428) (lf 91268592222216) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 105014031999119) (lf 864785697394393132) (lf 105014031999119) (lf 105014031999119)) (node (lf 1466523) (lf 6420223629252828135454) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 1071941932593037320) (lf 1810643) (lf 1810643)) (node (lf 3383707) (lf 17181016076) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543577607) (lf 3457353) (lf 7305658333195195957270) (lf 1543577607)) (node (lf 1400875) (lf 1008918479804039244) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 8265042157312772997160) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 15838961772) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3441021) (lf 135255903092846) (lf 1171471)) (node (lf 12282388627) (lf 954857684640038936) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 7527172397661583638574) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 1130533262130511942) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517546408279848181766) (lf 954848888547205148) (lf 1153051260267364422) (lf 84023517546408279848181766)) (node (lf 31339772813353) (lf 7084306414808068325404) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544308434414017740820) (lf 138551351017536) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986913337) (lf 7674593206973476683784) (lf 7986913337) (lf 7986913337))) (node (node (lf 55528894341157) (lf 878307492130979886) (lf 55528894341157) (lf 55528894341157)) (node (lf 8389107741) (lf 7084333437505344225310) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 1130517865075179532) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 8559964868217642598414) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3539285) (lf 127554355527716) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 14362894422) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259987013) (lf 7084333445201925619756) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 891802896575283236) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435940873) (lf 107212987154456) (lf 9002839861568947552294) (lf 5435940873)) (node (lf 134702591025331) (lf 864790088797028376) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898132620) (lf 7822284277342989189172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 1130538761970434152) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759301653) (lf 810734798842003486) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543145) (lf 7084360458003596869660) (lf 4362543145) (lf 4362543145)) (node (lf 1761367) (lf 138552156323916) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 1153030365385375752) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 30239724216359) (lf 963869287243235380) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 8264961087021922041886) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1130531059349127182) (lf 16980353229) (lf 16980353229)) (node (lf 3195173) (lf 7231952417295469838350) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 1153022669206519822) (lf 155653)) (node (lf 88859811120685952352403462) (lf 12080144436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 516127) (lf 7822284265248361283614) (lf 516127) (lf 516127)) (node (lf 14967038111) (lf 1130538755930636302) (lf 14967038111) (lf 14967038111))) (node (node (lf 4899020805) (lf 3490135) (lf 101166210285606) (lf 4899020805)) (node (lf 12684992677) (lf 15033720928) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874309) (lf 95669054717996) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 1130537657895387172) (lf 7986798631) (lf 7986798631))) (node (node (lf 149538950201356) (lf 107214463729688) (lf 8707800042780114944038) (lf 149538950201356)) (node (lf 103916265447573) (lf 1008905279020367896) (lf 103916265447573) (lf 103916265447573)) (node (lf 7449747527) (lf 7822320306140008218676) (lf 7449747527) (lf 7449747527)) (node (lf 7986913395) (lf 1130537662861443182) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261038683667218452) (lf 900827138461597726) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 101717107974313) (lf 98966515908636) (lf 101717107974313) (lf 101717107974313)) (node (lf 1540295949585793046) (lf 138552827412566) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 9445872513899808129212) (lf 9076734907762302648328) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335443) (lf 3424567) (lf 107762072190996) (lf 1335443)) (node (lf 57727112241189) (lf 918839888039215168) (lf 57727112241189) (lf 57727112241189)) (node (lf 17248559295) (lf 123155906297886) (lf 17248559295) (lf 17248559295)) (node (lf 843877) (lf 10066550806) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3162467) (lf 108864805060676) (lf 9597722763)) (node (lf 11745452199) (lf 1134992876326060056) (lf 11745452199) (lf 11745452199)) (node (lf 14027399365) (lf 109962706092076) (lf 14027399365) (lf 14027399365)) (node (lf 128108474212521) (lf 1130511270958104632) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801155093) (lf 117653516083224) (lf 9002947957855609290808) (lf 46732801155093)) (node (lf 31339772698647) (lf 1135012667535654936) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223437) (lf 7527136373262611120182) (lf 6510223437) (lf 6510223437)) (node (lf 7852564533) (lf 1152999579059339272) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506572181645) (lf 900827139132686376) (lf 121506572181645) (lf 121506572181645)) (node (lf 11584834534455200006170) (lf 112160655638556) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123159665344712) (lf 1130494775062216712) (lf 123159665344712) (lf 123159665344712)) (node (lf 3195139) (lf 90169349013516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 1153035863748902932) (lf 11074084997)) (node (lf 101716168335497) (lf 963880277192015939) (lf 101716168335497) (lf 101716168335497)) (node (lf 55531042086981) (lf 7379517376979811090472) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 16845832248) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093899) (lf 3252619) (lf 130855843250256) (lf 112710479093899)) (node (lf 11678351528) (lf 954855485616750616) (lf 11678351528) (lf 11678351528)) (node (lf 1679437) (lf 98967723868206) (lf 1679437) (lf 1679437)) (node (lf 59930564993069) (lf 1044942876092203076) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 954862087519248516) (lf 810737553593761820) (lf 9003056050843736145988) (lf 954862087519248516)) (node (lf 105015642742935) (lf 16912449560) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309215443) (lf 109964048269376) (lf 16309215443) (lf 16309215443)) (node (lf 974903) (lf 127552476479496) (lf 974903) (lf 974903))) (node (node (lf 8191210140077751713934) (lf 963864889196724268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 7895963155152276619294) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 140754333794312) (lf 1827019) (lf 1827019)) (node (lf 3408145) (lf 9076626823570268815372) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617434119) (lf 3359055) (lf 7674737329858134196246) (lf 2617434119)) (node (lf 11745452171) (lf 963886879429279828) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 8265060171711282511912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 16375832692) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154370575) (lf 3383707) (lf 6789149506826970382372) (lf 3154370575)) (node (lf 29140480991253) (lf 810743593928343576) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886871693) (lf 116559910174766) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 1044949473161969744) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615985488007) (lf 10469269532) (lf 1153049061915164752) (lf 100615985488007)) (node (lf 4362543159) (lf 7084324429206577840156) (lf 4362543159) (lf 4362543159)) (node (lf 117112149942421) (lf 116561655005256) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716105719864) (lf 7674674271766769500168) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 99517413531813) (lf 1135014320159031342) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058221) (lf 9297942726354516951070) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1130538755796418572) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 108861181181966) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 8707800029585975410702) (lf 1106053)) (node (lf 100617059360903) (lf 864791194952532022) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 9298023791147809767454) (lf 12819292335) (lf 12819292335)) (node (lf 193520556802128) (lf 1130493676355878932) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 40134926082057) (lf 3440987) (lf 129753513033766) (lf 40134926082057)) (node (lf 15906349229) (lf 16912449603) (lf 15906349229) (lf 15906349229)) (node (lf 12101424440460528091144) (lf 7896017206044386557996) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638257863) (lf 1130504672680280102) (lf 15638257863) (lf 15638257863))) (node (node (lf 82814444134824463330082835) (lf 105564055535640) (lf 1153049059096592422) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 900819985864507416) (lf 103915996881045) (lf 103915996881045)) (node (lf 7449665551) (lf 9298059832039456702516) (lf 7449665551) (lf 7449665551)) (node (lf 16443662515) (lf 140754334679156) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 963857187447791646) (lf 253979) (lf 253979)) (node (lf 105565532897460) (lf 8264961085922410414108) (lf 105565532897460) (lf 105565532897460)) (node (lf 14967038151) (lf 138005084799003) (lf 14967038151) (lf 14967038151)) (node (lf 25636552766) (lf 1153052355618258952) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 872488965) (lf 3506491) (lf 134150351650836) (lf 872488965)) (node (lf 31338833158153) (lf 1008913531800387648) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 9297933724652820332584) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 1130504671606538262) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3309923) (lf 134153572876356) (lf 13624270987)) (node (lf 11745419407) (lf 819741997224149016) (lf 11745419407) (lf 11745419407)) (node (lf 13490495625) (lf 9298077842039919706156) (lf 13490495625) (lf 13490495625)) (node (lf 1049465172316979368) (lf 1044936279022436408) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840616371454885892) (lf 1335320) (lf 1153049060304551992) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855654) (lf 1135017065582231576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027423944) (lf 105565330604086) (lf 14027423944) (lf 14027423944)) (node (lf 139104664461525) (lf 6124994647185017716744) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 990895282651873420) (lf 1008913530189774888) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548443) (lf 116558702215196) (lf 1548443) (lf 1548443)) (node (lf 15034122440) (lf 891797947497889800) (lf 15034122440) (lf 15034122440)) (node (lf 3326211) (lf 108861046964236) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 101165136543766) (lf 13221601413)) (node (lf 128105521160357) (lf 13422362691) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926090784102505085681668) (lf 8264961092519480180776) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 13288128539) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835717) (lf 3449251) (lf 129757942218856) (lf 112711552835717)) (node (lf 1466419) (lf 1134999473395925016) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 8264961095818015064110) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845590604) (lf 1130537660042870852) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 30238650343447) (lf 864776894858919964) (lf 8707800060372300988486) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 7084261378811794538524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135158341) (lf 8265096213702441074752) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805928259798) (lf 17180983304) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 417827) (lf 1135001675037114412) (lf 417827) (lf 417827)) (node (lf 4362575901) (lf 6420241643651337650206) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 16845471756) (lf 2056403) (lf 2056403)) (node (lf 3522835) (lf 1153035863212032012) (lf 3522835) (lf 3522835)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 1153035863883120662) (lf 10134560903)) (node (lf 59926403964965) (lf 14227767363) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575462789314) (lf 9298113868637915480104) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 16846340214) (lf 16443547845) (lf 16443547845))) (node (node (lf 86871016292486) (lf 3506559) (lf 9002839860469435924516) (lf 86871016292486)) (node (lf 64325255864341) (lf 918829986595848216) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306155323533) (lf 9298167915131978907694) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1130538760359821392) (lf 1957999) (lf 1957999))) (node (node (lf 819742003734659206) (lf 1134996726765027356) (lf 9076870055333542608976) (lf 819742003734659206)) (node (lf 35737953542185) (lf 94568469331996) (lf 35737953542185) (lf 35737953542185)) (node (lf 16443416773) (lf 8265096220299510841420) (lf 16443416773) (lf 16443416773)) (node (lf 2056427) (lf 9076626821371245559816) (lf 2056427) (lf 2056427))) (node (node (lf 125906229502117) (lf 878307492533633076) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 7822230222052832739358) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 16845488142) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 130851414065166) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1153052356020912142) (lf 1597573)) (node (lf 6715398561535624495238) (lf 963870381587324982) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1581121) (lf 9298059819944828796958) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 1130512368053829652) (lf 15101321425) (lf 15101321425))) (node (node (lf 92368171745412) (lf 3318163) (lf 108863999754296) (lf 92368171745412)) (node (lf 1433647) (lf 783712100156669976) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 8264961094718503436332) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 936839992360697894) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 109955995164696) (lf 8707746009480191049784) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1008906378532012056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712209) (lf 7896161325630509187124) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 6789032397843495747592) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 1134996726899245086) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 8265006121918684200988) (lf 516157) (lf 516157)) (node (lf 14430036119) (lf 1130481580922486792) (lf 14430036119) (lf 14430036119)) (node (lf 17249042656) (lf 6789041407241773760524) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1153022669609173012) (lf 1409392645)) (node (lf 10920940896786378424328) (lf 1135012670153392192) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 614467) (lf 6715425583125804515368) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1130531059885998102) (lf 1925351) (lf 1925351))) (node (node (lf 1946263563) (lf 3309929) (lf 127556637229126) (lf 1946263563)) (node (lf 96218744414351) (lf 963857187447488536) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035209) (lf 117659287601196) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1130534360702631992) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 138546787147800) (lf 9002902928456405270596) (lf 99516339626117)) (node (lf 105015777091751) (lf 13690830872) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 7896125297933001785398) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 9076473698983914684424) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1288063580369010710) (lf 783720904101576748) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1564827) (lf 123155772080156) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 1044920334828765192) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 130851279847436) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 3375433) (lf 134150485868566) (lf 7231862348606289805445)) (node (lf 15637749897) (lf 954875276826345539) (lf 15637749897) (lf 15637749897)) (node (lf 117111747322053) (lf 7527172394363048755240) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 16846028880) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891447050372) (lf 3375485) (lf 134156257230956) (lf 918828891447050372)) (node (lf 12282405043) (lf 864785690750451736) (lf 12282405043) (lf 12282405043)) (node (lf 100344827885064449117683724) (lf 8265006131814288850990) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639725) (lf 1130517868967493702) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47832447049751) (lf 918820090991370268) (lf 1153035867104346182) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 6420223628153316507676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879364) (lf 117660629778496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135805122822326) (lf 1153011673687425032) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1466531) (lf 864786790262095907) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 8264916051025648255006) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 1130511268005314572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277079) (lf 82472901722126) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 107763145932836) (lf 11208351879)) (node (lf 11068316684945203691532) (lf 1008923977362178134) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1035945575395639430) (lf 138549740404776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 1130494776941264932) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206178758790) (lf 85766403489816) (lf 1153049058962374692) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 11677319192) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898132676) (lf 100067638165556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909359) (lf 1071984265065775208) (lf 909359) (lf 909359))) (node (node (lf 963870386419851398) (lf 783715955963707422) (lf 1153056760107286632) (lf 963870386419851398)) (node (lf 3825639465) (lf 8264925057125391384604) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206549) (lf 117661435084876) (lf 134705007206549) (lf 134705007206549)) (node (lf 1711436585126035516) (lf 1153029265873731592) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 8412526037914533249156) (lf 918841538447507508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592303) (lf 7084369466302363254814) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 1130511268139532302) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 6789140487533087719438) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3522863) (lf 1153003977911222292) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1135007172595253302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223028284) (lf 116558836432926) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821469) (lf 1130534358286712852) (lf 17248821469) (lf 17248821469))) (node (node (lf 109962438189190) (lf 3473761) (lf 130854232637496) (lf 109962438189190)) (node (lf 11142112669538808283150) (lf 954848888546885656) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614601) (lf 105564659515436) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 1130537658029604902) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944596496403) (lf 112163272884248) (lf 1153030368606601272) (lf 15944596496403)) (node (lf 9002857885867424645268) (lf 918839882200645656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223433) (lf 117659824472116) (lf 6510223433) (lf 6510223433)) (node (lf 64329148440629) (lf 6051171642093026263048) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10478164980977407000588) (lf 810740302842593320) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 7822320292945868685340) (lf 516147) (lf 516147)) (node (lf 15101255893) (lf 16845438984) (lf 15101255893) (lf 15101255893)) (node (lf 17248813248) (lf 8559955859918876213260) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 8560181044298291658772) (lf 4630683653)) (node (lf 128104447402149) (lf 918844288233209928) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 7822230227550390878248) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 16845668388) (lf 1990891) (lf 1990891))) (node (node (lf 5167620109) (lf 3285391) (lf 135253218738246) (lf 5167620109)) (node (lf 12953444525) (lf 810740295393411096) (lf 12953444525) (lf 12953444525)) (node (lf 630859) (lf 7379508373079091216430) (lf 630859) (lf 630859)) (node (lf 15772246187) (lf 891820488761327684) (lf 15772246187) (lf 15772246187))) (node (node (lf 810733704834072708) (lf 756694358065217564) (lf 8781587035567761784900) (lf 810733704834072708)) (node (lf 135802102669463) (lf 1008923970718318616) (lf 135802102669463) (lf 135802102669463)) (node (lf 7718232147) (lf 8265105215404137693238) (lf 7718232147) (lf 7718232147)) (node (lf 2023543) (lf 101164197019656) (lf 2023543) (lf 2023543))) (node (node (lf 855771350710796430) (lf 878307491996762156) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056371) (lf 6641584558137745408030) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 1130534357481406472) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 7231952416195958210572) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 7674674279463350894614) (lf 2617319431)) (node (lf 3154485291) (lf 13691543628) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172896167502018) (lf 109962437656616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 16846258284) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154370575) (lf 3473789) (lf 17181818990) (lf 3154370575)) (node (lf 16308953267) (lf 963864884028997656) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323595) (lf 109962840309806) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 1130534361642156102) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84023517546408279781031942) (lf 954870333855924252) (lf 1153052359779008582) (lf 84023517546408279781031942)) (node (lf 31339772813337) (lf 7822176177757792567324) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544308438262509764628) (lf 7822338331533634011208) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986815033) (lf 8560036922513145774088) (lf 7986815033) (lf 7986815033))) (node (node (lf 88255274414894044227608610) (lf 918829992434565166) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559221) (lf 7379481342685233922078) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 1130531059214909452) (lf 8389402717) (lf 8389402717)) (node (lf 3473689) (lf 9076473702282449567758) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 129753378816036) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 1135024764781297750) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 40136939708425) (lf 7379481350381815316524) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1130512369127571492) (lf 7986864231) (lf 7986864231))) (node (node (lf 5435924489) (lf 94568939094040) (lf 1153022670817132582) (lf 5435924489)) (node (lf 99517816152213) (lf 900818886352863256) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854107422429315212) (lf 8265006135112823734324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040935598) (lf 140754334580840) (lf 16040935598) (lf 16040935598))) (node (node (lf 31337759301641) (lf 864780749256523806) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543129) (lf 7379508363183486566428) (lf 4362543129) (lf 4362543129)) (node (lf 65426780905495) (lf 117661971955796) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664527037) (lf 8560226073697495678984) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88858040197222780681601030) (lf 963869282075697204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309023) (lf 100066161770526) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 1130533258372415502) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 7305739393590442262542) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 1153029266276384782) (lf 155655)) (node (lf 100617059377319) (lf 13087703092) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575607) (lf 7896071241543333707806) (lf 12953575607) (lf 12953575607)) (node (lf 123160269340830) (lf 140754333843470) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 2751668233) (lf 3539287) (lf 108862791794726) (lf 2751668233)) (node (lf 11611185293) (lf 15033172035) (lf 11611185293) (lf 11611185293)) (node (lf 44535120437257) (lf 9297942734051098345516) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 140748495478820) (lf 6912794663) (lf 6912794663))) (node (node (lf 149538950201352) (lf 100066497314840) (lf 9002947947960004640806) (lf 149538950201352)) (node (lf 101716973625493) (lf 12080021528) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436399631) (lf 7896107282434980642868) (lf 5436399631) (lf 5436399631)) (node (lf 13651122103080490516530) (lf 1130538762373087342) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1261038683667218440) (lf 918823944785068062) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115288719529) (lf 9297969746852769595420) (lf 106115288719529) (lf 106115288719529)) (node (lf 14430134471) (lf 138553498501216) (lf 14430134471) (lf 14430134471)) (node (lf 9335178535360133824700) (lf 1153035862943596552) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3277113) (lf 114359142055956) (lf 1597587)) (node (lf 31338833174537) (lf 954868679756505152) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953559225) (lf 138549069316126) (lf 12953559225) (lf 12953559225)) (node (lf 876647) (lf 10403102742) (lf 876647) (lf 876647))) (node (node (lf 11476770955) (lf 3195235) (lf 114362363281476) (lf 11476770955)) (node (lf 11745452175) (lf 756691601501437976) (lf 11745452175) (lf 11745452175)) (node (lf 128107132035269) (lf 7896125292435443646508) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 1130512370469748792) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 29139004465157) (lf 117660831105048) (lf 9076734934150581715000) (lf 29139004465157)) (node (lf 65424767508519) (lf 954873077803057176) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223433) (lf 7822284278442500816950) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 81372987424776) (lf 7852433461) (lf 7852433461))) (node (node (lf 846763051944411276) (lf 918826693899681832) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564861) (lf 9298077833243826683932) (lf 1564861) (lf 1564861)) (node (lf 15034138836) (lf 828747552714588168) (lf 15034138836) (lf 15034138836)) (node (lf 3219847) (lf 91268860657676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 1153055654958497812) (lf 13221568645)) (node (lf 12416524453) (lf 963880284506996808) (lf 12416524453) (lf 12416524453)) (node (lf 46734412128261) (lf 7527091329569755938856) (lf 46734412128261) (lf 46734412128261)) (node (lf 8929278100447367282850) (lf 13153894427) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835723) (lf 3375481) (lf 134154378182736) (lf 112711552835723)) (node (lf 12886327468) (lf 963862685005709336) (lf 12886327468) (lf 12886327468)) (node (lf 59928820162629) (lf 7084369475098456277038) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429613) (lf 1130531062973005892) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1237015) (lf 819744752848519196) (lf 1153049061109858372) (lf 1237015)) (node (lf 135802505322663) (lf 6198817663272125448220) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 7822338327135587500096) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 129751499767816) (lf 7986667575) (lf 7986667575))) (node (node (lf 303139) (lf 11544059948) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 8264898036627138740254) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 1130481581190922252) (lf 2056415) (lf 2056415)) (node (lf 3440913) (lf 1153022669072302092) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764917767) (lf 3408207) (lf 9076689879462610255894) (lf 4764917767)) (node (lf 15772016811) (lf 963886874261880899) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 112161460944936) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 16846323828) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911371) (lf 3408255) (lf 8560036937906308562980) (lf 96217938911371)) (node (lf 33538930286629) (lf 819750793317302296) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510062301381) (lf 8265105211006091182126) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930401964) (lf 1130531063778312272) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118208171532423) (lf 10940022812) (lf 9003074071839315427408) (lf 118208171532423)) (node (lf 31339772715033) (lf 7379472334386467536924) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832804037) (lf 117661166649416) (lf 14832804037) (lf 14832804037)) (node (lf 206715971502136) (lf 8560117987306438590472) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 125905692598437) (lf 819754099167117364) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058205) (lf 7084360459103108497438) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 140747891376140) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 114358739402766) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3424553) (lf 8781587005880947834894) (lf 1138821)) (node (lf 127005875364007) (lf 864791188510081078) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 7822320294045380313118) (lf 12819292319) (lf 12819292319)) (node (lf 23623114844) (lf 1130494775867523092) (lf 23623114844) (lf 23623114844))) (node (node (lf 79791760605869319544422404) (lf 3473755) (lf 134151559610406) (lf 79791760605869319544422404)) (node (lf 15906218125) (lf 16913031292) (lf 15906218125) (lf 15906218125)) (node (lf 12101532526851584983048) (lf 8264952087519248678956) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15638257831) (lf 1130511269750145062) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 105557613084696) (lf 7305793459875714990136) (lf 10134659219)) (node (lf 134702859460773) (lf 918834384642424856) (lf 134702859460773) (lf 134702859460773)) (node (lf 1504262754050588742) (lf 7896125296833490157620) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16577880275) (lf 140754334695542) (lf 16577880275) (lf 16577880275))) (node (node (lf 221203) (lf 10940039198) (lf 221203) (lf 221203)) (node (lf 101717040857256) (lf 100066027552796) (lf 101717040857256) (lf 101717040857256)) (node (lf 16577716439) (lf 17181925403) (lf 16577716439) (lf 16577716439)) (node (lf 25636487230) (lf 1153055654153191432) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 135249863294996) (lf 1409359877)) (node (lf 57728185999397) (lf 12886237248) (lf 57728185999397) (lf 57728185999397)) (node (lf 1597507) (lf 7379481348182792060968) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 1130511268676403222) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 3342691) (lf 135253084520516) (lf 13624500363)) (node (lf 16040452263) (lf 864777994168942616) (lf 16040452263) (lf 16040452263)) (node (lf 128106595131529) (lf 7896161321232462676012) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541313192) (lf 1130531062167699512) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 99516339626131) (lf 548888) (lf 1153051259327840312) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 954875276826345496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034097868) (lf 9298023804341949300790) (lf 15034097868) (lf 15034097868)) (node (lf 139104664461493) (lf 7305586267904576503816) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8117414155484147122316) (lf 11275624488) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056381) (lf 9298113862040845713436) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 1130512367248523272) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 114358605185036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 108861718052886) (lf 11074183301)) (node (lf 128104447385737) (lf 13423370312) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681079912863791333380) (lf 100066832859176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 13288824902) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552966797) (lf 3506553) (lf 134155988795496) (lf 112711552966797)) (node (lf 3691421747) (lf 783720896249823256) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 100067235512366) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 1130538759554515012) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 47830836387863) (lf 900805692213452828) (lf 8781587036667273412678) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 7526983236581629083676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 46734814781461) (lf 116561118134336) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805928259766) (lf 6125057697579801018376) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1351843) (lf 1135001672419401772) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 7379472335485979164702) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 1130494775330652172) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 9076842996352382992396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 1153052356557783062) (lf 11208302727)) (node (lf 33538124849165) (lf 14228676692) (lf 33538124849165) (lf 33538124849165)) (node (lf 963880284776317062) (lf 8265105207707556298792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 2097307) (lf 16443547813) (lf 16443547813))) (node (node (lf 95667109314694) (lf 3539327) (lf 1153022670682914852) (lf 95667109314694)) (node (lf 64324987297813) (lf 954858784151683096) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306960629957) (lf 138550143057966) (lf 130306960629957) (lf 130306960629957)) (node (lf 909419) (lf 140751448268880) (lf 909419) (lf 909419))) (node (node (lf 963857191810515078) (lf 1134992876326379548) (lf 1153055658985029712) (lf 963857191810515078)) (node (lf 35737953542169) (lf 6715398554930970476572) (lf 35737953542169) (lf 35737953542169)) (node (lf 14295802005) (lf 116561923440716) (lf 14295802005) (lf 14295802005)) (node (lf 2072701) (lf 1153022668803866632) (lf 2072701) (lf 2072701))) (node (node (lf 6641602578041397330052) (lf 900818892459933748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091037) (lf 8264952079822667284510) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 738675560569667598) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 134149948997646) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 1153055654555844622) (lf 1138823)) (node (lf 8486322024707362447522) (lf 963877534855512118) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047702584) (lf 7822338308443889827870) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821471) (lf 1130517865612050452) (lf 17248821471) (lf 17248821471))) (node (node (lf 109960357789828) (lf 3375457) (lf 114361557975096) (lf 109960357789828)) (node (lf 61026049810471) (lf 864776894657298456) (lf 61026049810471) (lf 61026049810471)) (node (lf 110514274869385) (lf 100067101294636) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 1044926383417786406) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 109964249595928) (lf 1153029269094957112) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 12214255640) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448841) (lf 116560312827956) (lf 5436448841) (lf 5436448841)) (node (lf 8389566579) (lf 8707493781512778776584) (lf 8389566579) (lf 8389566579))) (node (node (lf 1269899) (lf 1134993975838007326) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 105563585773596) (lf 499763) (lf 499763)) (node (lf 16577650839) (lf 1130484879457419272) (lf 16577650839) (lf 16577650839)) (node (lf 17249042624) (lf 81373255860236) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 7305793440084505690132) (lf 2483134469)) (node (lf 11342766245) (lf 1135012667535679552) (lf 11342766245) (lf 11342766245)) (node (lf 680003) (lf 7084360464600666636328) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1130537656955863062) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932939) (lf 3195245) (lf 129755660517446) (lf 42333143932939)) (node (lf 131403384938639) (lf 1008893184392282136) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638012041) (lf 123156845821996) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 1130537659237564472) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 138551552344088) (lf 9076689904751377694788) (lf 117108525670533)) (node (lf 105015777091735) (lf 1135019264605519896) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167571) (lf 8265060179407863906358) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513849524) (lf 1153003977105915912) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1288063580369010702) (lf 810742501865848876) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 2056383) (lf 9298167905236374257692) (lf 2056383) (lf 2056383)) (node (lf 1558296054108602394) (lf 1130531058946473992) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3514795) (lf 134149814779916) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3408201) (lf 135249997512726) (lf 1105927)) (node (lf 128105521160329) (lf 954875284275494988) (lf 128105521160329) (lf 128105521160329)) (node (lf 125907840344261) (lf 7822320299542938452008) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 15570526312) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828892453707914) (lf 3391869) (lf 135255768875116) (lf 918828892453707914)) (node (lf 12148170899) (lf 900814488306286616) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 105564793733166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 1044943975603830854) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84023517546408279848181778) (lf 918841536836894748) (lf 9003056051943247773766) (lf 84023517546408279848181778)) (node (lf 1515577) (lf 6641584557038233780252) (lf 1515577) (lf 1515577)) (node (lf 12544200348022960848916) (lf 123158187999296) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1112522164304265398) (lf 6789149491433807593480) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 29140078370853) (lf 864786796906020910) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094009373) (lf 94568603549726) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1130512367516958732) (lf 1810525) (lf 1810525)) (node (lf 3375385) (lf 6789077437138304417806) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3473749) (lf 108862657576996) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 14362632278) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1646665) (lf 6641611587432091074604) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 828752501791981604) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739465) (lf 107212852920344) (lf 7674674288259443916838) (lf 1006739465)) (node (lf 101716973740197) (lf 1135002771930857496) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117504253868195217548) (lf 7379562419573154644020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040935654) (lf 1130534363923857512) (lf 16040935654) (lf 16040935654))) (node (node (lf 7896026205551422750854) (lf 878297595452440606) (lf 1153052362329145452) (lf 7896026205551422750854)) (node (lf 3825639449) (lf 95667980976156) (lf 3825639449) (lf 3825639449)) (node (lf 134704470204565) (lf 123158993305676) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719085) (lf 7674737322161552801800) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526040113556504708) (lf 954862087988478004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 7822239229252087496734) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 1130512367651176462) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 8560027918612425900046) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 90169885884436) (lf 1204363)) (node (lf 1384489) (lf 1135014320695902262) (lf 1384489) (lf 1384489)) (node (lf 175926223028280) (lf 9298113863140357341214) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345474257) (lf 1130537656821645332) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 109962438189188) (lf 3490145) (lf 134152767569976) (lf 109962438189188)) (node (lf 11142328842320922066958) (lf 963856087935844376) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15638012103) (lf 7527172396562072010796) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 1130538757541249062) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 116559171977240) (lf 8560226100085774745656) (lf 29139004497941)) (node (lf 1499191) (lf 954868679756480536) (lf 1499191) (lf 1499191)) (node (lf 663625) (lf 123157382692916) (lf 663625) (lf 663625)) (node (lf 8389566565) (lf 6789041405042750504968) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478164998020038606868) (lf 864783498371137576) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 109961632350236) (lf 516139) (lf 516139)) (node (lf 14430150857) (lf 738675560167014408) (lf 14430150857) (lf 14430150857)) (node (lf 141304157438144) (lf 6789077436038792790028) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 1153030366190682132) (lf 4630814725)) (node (lf 12416524455) (lf 954873077803057219) (lf 12416524455) (lf 12416524455)) (node (lf 1728707) (lf 98967321215016) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 11141341222) (lf 1925315) (lf 1925315))) (node (node (lf 5167751181) (lf 3482023) (lf 17181491270) (lf 5167751181)) (node (lf 12953444521) (lf 819747494782369816) (lf 12953444521) (lf 12953444521)) (node (lf 15772262603) (lf 7822230230848925761582) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1130512371275055172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954848892909928580) (lf 774708756574732316) (lf 9002947964452679057476) (lf 954848892909928580)) (node (lf 100617327796375) (lf 14362001432) (lf 100617327796375) (lf 100617327796375)) (node (lf 102158438002440724053245970) (lf 117659958689846) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 974963) (lf 107761266884616) (lf 974963) (lf 974963))) (node (node (lf 999886538786652302) (lf 900814488306475052) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1400987) (lf 7084306415907579953182) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 1130537656016338952) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 7305739392490930634764) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 9076626829067826954262) (lf 4764803079)) (node (lf 11745468587) (lf 13690830915) (lf 11745468587) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 9298059825442386935848) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 15973179502) (lf 15906709733) (lf 15906709733))) (node (node (lf 253967) (lf 3506557) (lf 135256305746036) (lf 253967)) (node (lf 8929043885775664726162) (lf 1008900880973791256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082829) (lf 8265060175009817395246) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 1130537660177088582) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985488019) (lf 963859940924637212) (lf 1153055658313941062) (lf 100615985488019)) (node (lf 3825655861) (lf 8264898035527627112476) (lf 3825655861) (lf 3825655861)) (node (lf 14295916741) (lf 7896125307828606435400) (lf 14295916741) (lf 14295916741)) (node (lf 7852597305) (lf 1153012773199069192) (lf 7852597305) (lf 7852597305))) (node (node (lf 88255274378863047984037892) (lf 11678277678) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559213) (lf 7527055295275178770462) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 1130533258238197772) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 90169483231246) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3408215) (lf 134151425392676) (lf 1122313)) (node (lf 11611234469) (lf 1135024762163740739) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874311) (lf 7822203208151649861676) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 1044925283906158628) (lf 7449927751) (lf 7449927751))) (node (node (lf 149534520999944) (lf 95660598911000) (lf 7674728331454972461094) (lf 149534520999944)) (node (lf 134702322573477) (lf 918833285130780696) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898083468) (lf 105565196386356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040902830) (lf 1130534364192292972) (lf 16040902830) (lf 16040902830))) (node (node (lf 31337759285257) (lf 864777994370547742) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825541145) (lf 7527082315773431414812) (lf 3825541145) (lf 3825541145)) (node (lf 1540295949585891398) (lf 123159530176596) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 9445872513900345131228) (lf 8707800026287440527368) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811120685952419553314) (lf 1008905283517022260) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 516151) (lf 9297978755151535980574) (lf 516151) (lf 516151)) (node (lf 16980353181) (lf 1071941932995690510) (lf 16980353181) (lf 16980353181)) (node (lf 3260709) (lf 7674674275065304383502) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286739) (lf 3260711) (lf 1153030365788028942) (lf 286739)) (node (lf 100616656707719) (lf 1135006073083625524) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575599) (lf 8265006123018195828766) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 10403086356) (lf 1843297) (lf 1843297))) (node (node (lf 4899151881) (lf 3359067) (lf 114360350015526) (lf 4899151881)) (node (lf 15906218149) (lf 15033983072) (lf 15906218149) (lf 15906218149)) (node (lf 57729259970569) (lf 7379508371979579588652) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 140754334023716) (lf 16040927463) (lf 16040927463))) (node (node (lf 149538950184968) (lf 100060054863896) (lf 9076734924254977064998) (lf 149538950184968)) (node (lf 134702591025317) (lf 1135006070465789976) (lf 134702591025317) (lf 134702591025317)) (node (lf 7449747471) (lf 8265042163909842763828) (lf 7449747471) (lf 7449747471)) (node (lf 16577896691) (lf 140754334629998) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261038683667202056) (lf 918821190502998046) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 106115288703145) (lf 7084369465202851627036) (lf 106115288703145) (lf 106115288703145)) (node (lf 16577650899) (lf 137997836312584) (lf 16577650899) (lf 16577650899)) (node (lf 25636552814) (lf 1153049057083326472) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 127553281785876) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 954870336271843392) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559293) (lf 6715389554328785485864) (lf 17248559293) (lf 17248559293)) (node (lf 106994141370981130044981282) (lf 16845553686) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3228003) (lf 127556503011396) (lf 13624254603)) (node (lf 16040452267) (lf 783713199668314136) (lf 16040452267) (lf 16040452267)) (node (lf 114912455598217) (lf 8265060173910305767468) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542568) (lf 936849887965347896) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 46732801187861) (lf 123158389325848) (lf 1153035866164822072) (lf 46732801187861)) (node (lf 65424767508503) (lf 963880277192015896) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556937) (lf 7896071254737473241142) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 1153002877594271752) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 990878240020267148) (lf 918841537642201128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548467) (lf 7896161312436369653788) (lf 1548467) (lf 1548467)) (node (lf 14363033800) (lf 1130504670667014152) (lf 14363033800) (lf 14363033800)) (node (lf 3260675) (lf 101164465455116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 90170020102166) (lf 10000375941)) (node (lf 11342749833) (lf 1008916280780783688) (lf 11342749833) (lf 11342749833)) (node (lf 55530505150469) (lf 7822239234749645635624) (lf 55530505150469) (lf 55530505150469)) (node (lf 1876069) (lf 13154607172) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 3408249) (lf 135253889826896) (lf 95118293049477)) (node (lf 12886327464) (lf 1008898681950502936) (lf 12886327464) (lf 12886327464)) (node (lf 44535388872717) (lf 7527091332868290822190) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930162339885) (lf 1130533261996294212) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 17044108140563) (lf 878301993364799516) (lf 1153055658179723332) (lf 17044108140563)) (node (lf 135801968320663) (lf 6346391615862070296604) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 8265060184905422045248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 134149546344456) (lf 7986667575) (lf 7986667575))) (node (node (lf 319523) (lf 11543273516) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 92369580261406) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 1130484879725854732) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 1153029266142167052) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 8560226081394077073430) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 1008922877850550356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839069255) (lf 9298077839840896450600) (lf 5839069255) (lf 5839069255)) (node (lf 15906676933) (lf 16509747227) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911367) (lf 3441023) (lf 1153012775078117412) (lf 96217938911367)) (node (lf 31339638464533) (lf 864786790262095896) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323589) (lf 117659421818926) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 1130533262801600592) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782210711) (lf 10469531676) (lf 1153051260938453072) (lf 118209782210711)) (node (lf 3825655849) (lf 7895981168451274506268) (lf 3825655849) (lf 3825655849)) (node (lf 16443482325) (lf 9298122893429356281928) (lf 16443482325) (lf 16443482325)) (node (lf 2072827) (lf 8781478916191355863048) (lf 2072827) (lf 2072827))) (node (node (lf 99517145063557) (lf 864790095440904244) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091061) (lf 7379508364282998194206) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 140754333827084) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 127552879132686) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 1153035863346249742) (lf 1204357)) (node (lf 127005338427527) (lf 878307492667850806) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819226783) (lf 7896107270340352737310) (lf 12819226783) (lf 12819226783)) (node (lf 193520556802128) (lf 1130504671472320532) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 110512261111943) (lf 3490139) (lf 135251071254566) (lf 110512261111943)) (node (lf 130303739076749) (lf 756690501989793816) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 98967589650476) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 891803996086911014) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 107215269134360) (lf 7674728341350577111096) (lf 12013707411)) (node (lf 134702322458773) (lf 954863182198259736) (lf 134702322458773) (lf 134702322458773)) (node (lf 1504246260973486094) (lf 8265060178308352278580) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16577880243) (lf 5460866824533992112136) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286299) (lf 10603749406) (lf 1286299) (lf 1286299)) (node (lf 105565532897448) (lf 7527136358968959959068) (lf 105565532897448) (lf 105565532897448)) (node (lf 14967038103) (lf 1130480481410842632) (lf 14967038103) (lf 14967038103)) (node (lf 210014640652350) (lf 1153056753664835592) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 17181081620) (lf 2483101701)) (node (lf 57727112224777) (lf 12885450816) (lf 57727112224777) (lf 57727112224777)) (node (lf 565315) (lf 8264925063722461151272) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1130512368188047382) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 17181474884) (lf 7453250302387237781643)) (node (lf 16040583343) (lf 900806791724777496) (lf 16040583343) (lf 16040583343)) (node (lf 15638077641) (lf 116559775957036) (lf 15638077641) (lf 15638077641)) (node (lf 128108407095464) (lf 1130533261190987832) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 117108525670547) (lf 1597464) (lf 1153055657374416952) (lf 117108525670547)) (node (lf 101717107957927) (lf 963882476215304216) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034097864) (lf 7896107283534492270646) (lf 15034097864) (lf 15034097864)) (node (lf 139104664330421) (lf 7674521149379438624776) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 13087604776) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 8265105201110486532124) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 936833943771676680) (lf 761931) (lf 761931)) (node (lf 3416479) (lf 127552744914956) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 127553416003606) (lf 13221666949)) (node (lf 12416524425) (lf 1135017068199903304) (lf 12416524425) (lf 12416524425)) (node (lf 97926681115941660810297348) (lf 8265006128515753967656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 16845946950) (lf 7047258149) (lf 7047258149))) (node (node (lf 774704907278172292) (lf 3187075) (lf 135255500439656) (lf 774704907278172292)) (node (lf 3557187603) (lf 810742494416699416) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114947140) (lf 7527136368864564609070) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824868412175078228012) (lf 140754334285892) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 47830433718279) (lf 900827138327379996) (lf 9002947965552190685254) (lf 47830433718279)) (node (lf 9076626847213796245654) (lf 86871887822876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51132995510293) (lf 9298113881832055013440) (lf 51132995510293) (lf 51132995510293)) (node (lf 135805928128694) (lf 6789140484234552836104) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1368227) (lf 810743601377476654) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 7527046288075924013086) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1130504670935449612) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 81373390077966) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 91270471270436) (lf 13355786375)) (node (lf 59927477723173) (lf 1135023665269669972) (lf 59927477723173) (lf 59927477723173)) (node (lf 1035937878814244998) (lf 117659019165736) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 2097403) (lf 15369543845) (lf 15369543845))) (node (node (lf 95668115988618) (lf 112163272884259) (lf 1153029267752779812) (lf 95668115988618)) (node (lf 93091568025198314593337380) (lf 963865983540641816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121509793800333) (lf 7084369478396991160372) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960495) (lf 140754334384208) (lf 7449960495) (lf 7449960495))) (node (node (lf 963870386419851410) (lf 1135014318951071772) (lf 1153056758496673872) (lf 963870386419851410)) (node (lf 4362543157) (lf 7084333436405832597532) (lf 4362543157) (lf 4362543157)) (node (lf 16443416725) (lf 9298113888429124780108) (lf 16443416725) (lf 16443416725)) (node (lf 1711436585663037500) (lf 7674728314962298044424) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 8412526040113757855906) (lf 900818886352986164) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564735) (lf 98966650126366) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 747682759824424974) (lf 16980386013) (lf 16980386013)) (node (lf 3440927) (lf 135249460641806) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 1153056754067488782) (lf 1204359)) (node (lf 8486285992611741450374) (lf 12215148598) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702584) (lf 7896125284738862252062) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345490641) (lf 1130531059751780372) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 900812293645844612) (lf 3408225) (lf 127555697705016) (lf 900812293645844612)) (node (lf 34637770711055) (lf 900805692213133336) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027399367) (lf 7527136367765052981292) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 1130531060959739942) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 112161125400600) (lf 7674737348549831868472) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1135007169977434136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223437) (lf 9298113875234985246772) (lf 6510223437) (lf 6510223437)) (node (lf 7852679221) (lf 5534662808028219293704) (lf 7852679221) (lf 7852679221))) (node (node (lf 1286173) (lf 1135014319085289502) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 9298023790048298139676) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 1130485978969063432) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304157438144) (lf 6789068428839538032652) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 7674728321559367811092) (lf 4630618117)) (node (lf 101716168335525) (lf 1135014321366990912) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 7379508369780556333096) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1130538756467507222) (lf 1892547) (lf 1892547))) (node (node (lf 3020005381) (lf 3244397) (lf 130855172161606) (lf 3020005381)) (node (lf 8781505959233624260750) (lf 10603446296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560226109437932765320) (lf 138550008840236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1130538758749208632) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136348821) (lf 734173611149213724) (lf 1153030369411907652) (lf 117110136348821)) (node (lf 101717107859607) (lf 963886874261880856) (lf 101717107859607) (lf 101717107859607)) (node (lf 7718215763) (lf 112162400469046) (lf 7718215763) (lf 7718215763)) (node (lf 1103514964915290292) (lf 90169080578056) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551816850382935736334) (lf 819749701120606252) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466539) (lf 138548935098396) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 1130533257969762312) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 135249326424076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 17181098006) (lf 1006706695)) (node (lf 8560118005452542083208) (lf 963882483530252364) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 112713432342661) (lf 7896107275837910876200) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 16846225512) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828892453707908) (lf 3416479) (lf 17181802604) (lf 918828892453707908)) (node (lf 16308936883) (lf 918828887084204056) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114897932) (lf 9298023799943902789678) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 1130531063107223622) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84023517546404981246148614) (lf 954852741669879836) (lf 1153049061244076102) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 6715371533333206204444) (lf 35737953558581) (lf 35737953558581)) (node (lf 12544308438262509879316) (lf 9298167925027583557696) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913385) (lf 7305658325498614562824) (lf 7986913385) (lf 7986913385))) (node (node (lf 29140078338053) (lf 864786790463569966) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389107757) (lf 6715398556030482104350) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 936833944040112140) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 7674521152677973508110) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3490133) (lf 114360215797796) (lf 11208417415)) (node (lf 11068532857727317475340) (lf 14362001475) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535120453701) (lf 6715398563727063498796) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 1130504672546062372) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435940877) (lf 86865915133976) (lf 8560118003799113007142) (lf 5435940877)) (node (lf 101716973740181) (lf 819754091852234776) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707800064226900869260) (lf 7527136372163099492404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 1130537662458789992) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13745439023113) (lf 810737553727979550) (lf 1153056760912593012) (lf 13745439023113)) (node (lf 35737953443865) (lf 9297942725255005323292) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002017000365523092) (lf 9298167931624653324364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224719069) (lf 9002902895471056437256) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1368103) (lf 954862082686738484) (lf 1368103) (lf 1368103)) (node (lf 532543) (lf 7896026205547059920926) (lf 532543) (lf 532543)) (node (lf 14832803997) (lf 1044920335231418382) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 6789149494732342476814) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 91269397528596) (lf 1335435)) (node (lf 31338833174565) (lf 900825489529700416) (lf 31338833174565) (lf 31338833174565)) (node (lf 175926223011896) (lf 8265105202209998159902) (lf 175926223011896) (lf 175926223011896)) (node (lf 17248821457) (lf 1130538756333289492) (lf 17248821457) (lf 17248821457))) (node (node (lf 1138699) (lf 3514795) (lf 135252279214136) (lf 1138699)) (node (lf 11142328850567594852366) (lf 1008892084880637976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13490512009) (lf 7822320301741961707564) (lf 13490512009) (lf 13490512009)) (node (lf 7047028777) (lf 140748629696550) (lf 7047028777) (lf 7047028777))) (node (node (lf 46731190542357) (lf 116553870237720) (lf 8707800052675719594040) (lf 46731190542357)) (node (lf 31339772796967) (lf 1008911876090232856) (lf 31339772796967) (lf 31339772796967)) (node (lf 794705) (lf 138550545711156) (lf 794705) (lf 794705)) (node (lf 8389566549) (lf 8559928836122088685576) (lf 8389566549) (lf 8389566549))) (node (node (lf 10478164998020038606860) (lf 900812295390167080) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516123) (lf 7896125283639350624284) (lf 516123) (lf 516123)) (node (lf 15101255881) (lf 1130493675550572552) (lf 15101255881) (lf 15101255881)) (node (lf 3162371) (lf 8559964867118130970636) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 8560226080294565445652) (lf 9463472261)) (node (lf 11342766217) (lf 954873085252239432) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 9297969753449839362088) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 16845684774) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3424627) (lf 127557308317776) (lf 42334217805837)) (node (lf 12953428137) (lf 864783491727163416) (lf 12953428137) (lf 12953428137)) (node (lf 13758980235) (lf 7896017207143898185774) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 936856485035114564) (lf 1941613) (lf 1941613))) (node (node (lf 954862087519248530) (lf 783715955829489692) (lf 9076734940747651481668) (lf 954862087519248530)) (node (lf 135801968418983) (lf 15033171992) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430150867) (lf 123157516910646) (lf 14430150867) (lf 14430150867)) (node (lf 974951) (lf 108860778528776) (lf 974951) (lf 974951))) (node (node (lf 999903581552459926) (lf 918841537910636588) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056363) (lf 7379454321087469649950) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 1130538755527983112) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 7674674273965792755724) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543626759) (lf 3440973) (lf 1153022669743390742) (lf 1543626759)) (node (lf 11611234443) (lf 13691805772) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 7822338313941447966760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 16846274670) (lf 16443580645) (lf 16443580645))) (node (node (lf 385039) (lf 3539325) (lf 17181868148) (lf 385039)) (node (lf 1482805) (lf 11543085080) (lf 1482805) (lf 1482805)) (node (lf 130305886871749) (lf 112161863598126) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 1130538759688732742) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118208171532435) (lf 963856087936163868) (lf 8781695128555888640080) (lf 118208171532435)) (node (lf 35737953558569) (lf 92369446043676) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443416787) (lf 112163608428616) (lf 16443416787) (lf 16443416787)) (node (lf 206716105818216) (lf 7231952413996934955016) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 88255274414891845003001860) (lf 13087653934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559197) (lf 8264925058224903012382) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 1130534357749841932) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 91268994875406) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1677795335) (lf 3424599) (lf 135250937036836) (lf 1677795335)) (node (lf 11611234445) (lf 1135024766928781398) (lf 11611234445) (lf 11611234445)) (node (lf 44535120453641) (lf 7895990184446622285868) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 1130531060825522212) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225023080049508360) (lf 98966985670680) (lf 7674737338654227218470) (lf 1225023080049508360)) (node (lf 134702322573461) (lf 954862082686615576) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436432455) (lf 9298023803242437673012) (lf 5436432455) (lf 5436432455)) (node (lf 131407344877742) (lf 1130537662727225452) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10330428896601853558792) (lf 878307491057238046) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94298575369917379513745432) (lf 7896017197248293535772) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1540278906820018198) (lf 138552693194836) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 9445872513900345131196) (lf 8781587002582412951560) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88859811084653856798556166) (lf 1008913530995081268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228243487) (lf 7379562407478526738462) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 1130534357884059662) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 8560117990604973473806) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p34007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204a970c7210e4a353a96fc51916654b7633781f48ac7158c2e952db8146033a96cc7070e6507061d583a50c02070296bc40b06914b56086816c974302f45d041dd838a00d413881dca5a704340a052d1826e0c52967c0a301d94b2605180d28ea71d9c3cb474f8e9e18d43a951c5832247142e952c7832216dc963412f825e4b22966c60302e1086e34b821aa59723b4416c3a3107a20b2411c8cb10454b262fb81a8a58f03b40e041ab831e06aa962c0a301a14b0e0ca818f01a14b0605180eaa57f0bdc09d52bd83a2097c01352bb8d0e1bd295cc32504014ade14986f8a56b006432252b3855a1a4c37c52b1881a05c2957c6910de94ab6218806708d14aae15886faa5530b4c1e152a7809e04f2952d1a50f751fe63fc92a391a21ef2950d1a5115d238647088e310dd4a7e00b801d01d54a76244847d1b594a6e75a82e71c394a6638f8e1ca52f154c46c8873919621ca94ac4370956011423052938c8a1da438685d2a52312a4352528f8d0e1a9a946c37b06d234aa690c36906f63482945c3a31062238c4135289838a48040f048d58b421e723d7c8d50f5e232644b860c8f631ec44645287885e11327ccc035007a3e62425c8cf10954a162df85d109e94a0e1928c42a50307140ee527f80d6025293ec6870d491c263b48708a4f710bc3268483089949e614083c28e131c242e9527785ce193c01c81dea4eb097405480e8a4e71cbc3c05271821a04f206bc4bb0bb2134206ac0d5001a035a933d2670c1949be0c583fb029606ca1ffc18b07fe038c0da525587e64952936c7410f0d49ae1eb86c90ee549a630792678836135e44e889f107106fe0c881be89a7134c2d784d68f07160490487ee828717e43c1413f8ece1e043c187070cca191204ec13f001e050a04dc09d0016026a927c06b01354216027845c8f4b007400b860301d51e8e00487a50f45137605384dd01a503c603c80f0a09b183c3c687d9a30e2252239c8cb0fb103c621c85970d2a11ca02bc05900b6017402b805501e23f8c82690850556073c93090b3249e1a5c85d875b212608f419b8212a49f498485981cf24ce086c84983470eb642ea712c64f03b903c602c805b00ae015421c924f1c4a3f4c82482ab0d3203c423992250c0610340df524f81f6016c02b8055249e3f9484382ab0d3249849129267217e0d1c84a875b218d499e0e7823d066e0862932c56f0b49498e2c88470a4c3073c3468241042d490e1a39242a4bf02a415980e8a4bb197c353525b85b60f0a92cc2d30695495e0278140a4ab0f3420d525384d20b12928c10d02e1209645d8824a49f015491fc439247d493621b81cd00a2009a925c4e70a594926273852a9bfb37fc6fe85d2a48f19bc028845e908f224c423524591a21fe2921c7070ea149061ab8abaa47f164c24b846ca47b126491dc68b246148e608783c2a46f01341878140900316443a847ad8f5a2002057c195015d0aa615482a3078548d605d80bd16d548ce21c846ca46310e4237522d887248c23dbc7f50c1e1edc45047eba45a1faa8d0c50f0f661fc2433d1a110cd48c634c846ea45f044c0b5517d8be245f2431c863245b238c44a522b826a04bc0135229887211ca913c4390d3211ca902c18f240948960e786990435488e2f6852709e9488629f8576a407063c90148c391c6218a3e6c8bb0f9922de46188b6974b17bc2f88ba4a43f1c1c398521d9b0a1b7465a521b8bda13d290cc5ef07ce485e3b38782a42b234442052138d320862908c8b71186210a43dc8e310f5483e3f088968f671ecc433480f91ae203a906d191112d482e43d88e311a5220e44f8882a3ef06448fb52098f6221fa903c18f23ed48162fd920387be06aa900c84711261ffa8ffc5f909f545fe2fd917ea3fb207c46587e2a3ef17f48fb51fb9082234445851f98322065407551f787da06aa8fac72107a61dc28f9d1870f1547c634486a48d5f18a43a646ad8d5a18a435751ef8c6a18ec37a51ed8c5218ac37a51eb8f6a23728f4c78b23cf461c46951e591ca478e8c891cf87a2473a8f0c35323bf0edc15b51dd819206aa8edc1d103a60f0a8ecc41923021e32401c803119e20fa8ebc4bf0ba5475610e82c8a3a71d9c1f586dd0f094746111907e8f731ee4410832ca39f17a43908770a39b1ecc3e38102a39720cc3f0c8d70fc147268d98416a38f039c0e051c5822a06fa40ec8d71039470e21d843d0ba5470616682f0a37f14d42ab51bd8a6a16028ddc2d32371463e06e918ea37309741f183c2a36f06242f4819ca36b0dbc39084170ede46ce8c88832a363078c16351af8356069c1f28140a35b17a43b851ab8cbe1a928d4c66b08c1469e3fb91a5919e200a37ec0b102051bee37d86330df903be077801501e1468e47688a3882e20ee3db883a90371edc40d47a18f42228c31351a1917a23a28cfc40f058946763c6829f233723a440cc8bd103146662038794902b238c40a5197821a009a8cac1910381464e0f38256a323235c46a518f83160fd420d81b5231b20c48c5c8e30fd5462647587f3913e1fca8c3c8e311c1461631388af119e228a8c1c41b230323844718830a2ff063c066917d87d206aa8bdc3cb0312106c05c8839033e1ed63da87e68f87062405c819f0206107e3f088d70f8506a60c781a8883b107c1c9841ca2f306242ee83cb0339) (ReplayFast.packedGroup 6 0x20f43f447c9907a1f22414c89f105121de44f889c905f227c43b47dd913e1f723d5c82f0f551f0641787c08f53224c3d4484f9126213a430c8bd10c1216645e88588f8f22f43e3488f9196223a42bc8cb10ad207e465881e901b232c40647cb91ae1f2a1d1c8d70745217646b885c90d7238c435482191c620823d3c8bb0f4d1e7e467879e8e0b2304382488f917e1c12313c8ad0c4d22364558626911722a43134889914e189a2dac8910b69221e44585b490db22342da486b910e16d2414c88f0b691f2e44485b48a7b21b429e47a790d614f21d1c8290745042e3e5810a80131e9c004479f8f3e00223d4c7a900111eae3d58008a62b1dd43329314a6cf063c9b3533380ce4cca1a8c43906a10c6e21c831aa5bb073496e41dd8caa07727ccc0391f31050e3b38142a4ef08b493b5085886e421291fc079247d497e039925ea2fb063c8be4ba58bda2e9208bc193022d1c463b4871084cf07441334217839e085a10ac1cf0429130621d84c0834b063c0d241a7831e069a0d6c18f035907d60e681f483e707340f941ef839a07ba0f8c1cd03e1084e0e7821288bb10dc22e4463886e118a35ec76b0d791e063b387808eff1d9c3bf477d8ece1df2238c43908e10b760e982dc8a8f10f42a341ed839a07b20dec1910379070e0c881c2837706440dd47858ece1e128d6c3d92359117e21b845e88b710dc22d45978d2a165a140c1d105014d660399358a44b01ec9125247886e491a8e9c5f923a54ee6274845ea76f0edc1d8834aa76b009c31b8216a76708fc04b53b1893e48c29d7c24f012520ae2da83a31056223a236c4390af211b29d6c13b2757007406753a980de4e9e3489230a45b127c037922ca74b127c21c859106a14e8e036823f01254d4e3339352a7430b1c8dc82c8a377102c8dd47e78fce0e8c415c89f10554e7e16f8140a68701b41219342901720bc4055363844e4d8a197c32f0785113601b80bd08994e7623a932ca737190c31c874aa73301a49cc52a18d1e1d2a2a7c06b0a9d234695086a09083011425593088a9f05c40078092889f00ec218880510162344417884110a2113422784690a9e153443fc4bb0b6a21fc2c0539981264e5e00680eca72b073c19c8697042908660e78219042e0cbc15446e98bf61ba29a1c1cf26854bc634a92f0a727225c438c8d710e14e4611e9212a71f472c20a41158e12174c08a8546a44f01ec91353178222174a2b8d3170e95158e2b88562a71b071c14c81fea71710bc2274201838e08029b1c1c70cf24d8a140c6b705014e261f383c2a70f08f419b838e843701dc0e783470435484e0e79212a70b16d443fc87f1196222a909c33724254e0e05385d2a6871a5c9a153818d2e1d2a3bbc77701194dfe4058627105e22b2981c079260515862b085d28b2f10e403c859708e14be603192f8a6fb094c354537b8d1611be21c806f08dd22d646888b4a5ef01740bb8109065215ec97b9332a6f3010404c53778ad6169a997c6610ada4cba413c8e3104e0e8a9a2c68b26894dd631986a6a6e7094c04d537186464cca9b7c04101294db621c868b094211ba9b5c1cf24254da6020809288c310dc23053678bee069a9b2c6ab0c5a1d2a3e7c8cf0f9d4d8e1918200a6a710dc0259352a6c30c242b78736a6bf0be415283c285ef0c0c17b83c2a573071c95c535d8d621b329adc10902ad4c0e3458439093a4c0a9acc2ab24c14d5e31b8639004d4d5614980eca63f4c7c427535389e2117a9a8c4ef09c2174a9a2c6612689498e21c8689093a498a140c2a5050202a41334345867e0d141e148a591a2229431348d58eea2354398534f8d121a9a9a6c1cf04314d2e34584930cc21aaa9a4c1c700b64ae634192b8a68f1acc371534589261a929a1c33904314d062178031089d4cfe34386f8a65f10dc997533da6261b7a951c26507851dde95188408ae715cc3bb8730a677071c341832904014ce6383874aa65f013c99753378d1a4cd612086a6a667071c3428200a65710c49958468a66316543a7532f89521182996c24f01354cae2bc874ea653002c00d866b0ad61182993c56d02790a26144827f07854c9690a884ca647002c00b93218ade0c240a0531f9126202298ec5c309e54c6e14684f101a54c663478755262f18ec37f458f8b1e16242e953158dc24c4e31d8730a62301ec916530f8cd615ac94a51a9886e46a2001c05902ae000c04652fb86524bea986c6810af611a295fc047003a029495f83c2a61702343dfc8930f7d4c26035809886a31a540378470869f0d3c1d78350a60f00fc96453058cbe1aaa93bc1c524ed4bee0e392faa607164c2385301801e002c0b552ff801605b297ec1c7044a07fc952808ca5f719e4031820088d710e423552f9838e04240bc832304024bde0ab88070fa722ec3e9425584aa4bd625a809a863701d4237431786360e9c18b52f38316100c3c591890365484e03d9212a5e316442354c91879a0f1c1e48c9082e700fc049801501a505be0b9801702dd4bbe97792f120f208ac84b52f1845e08c483852ef9e863cec1168f36a5db3c947a382ed1e6d4bae0e6804903d90d661b8835906d62c22974c37d06f22be239cc10d02751cd639c862d0e691ba600e80c3235d1b96374862b0dc94b9e2588620a5cb149c2f684fca5c7179405e926b0d9209e446d8813917a)) (q (ReplayFast.packedGroup 6 0x485aa88c5e524d5204640f8810aa1f0e6c178550d8bfe1882a85c4172a1320c4a83d18729c1541610592d6aa071d04a80c3f70f1553fe46f94bea9fb220c2c054fb8e861d82470c5350e82155c470878aa9f3461ca7bc40329c147a6201874123d252faa7ac1e3062153ce1698314a9e3199c23054ef879a47243b854a18bc21d84a508770a9db46cc3b951a3a346529aa75c5ef0f0153a625d84cea9bf0f4ca6f482390461fbaa73c693042953962f881a8a9c71fa443c54e18e821e2aa6fc2f1103e537646c8770a9b7481c2fe828d242d53660f18312a9af1c943b054d58e260c52697c7410e8634baa69c8dd29a321dc30454b98e8652e4a5354cf86d21d0ca53871f297153362f091f4a997100c3c594c9a31206d2384c7090e6d52f6379878c8a1b52f428654c7823a0672433c78d10ce1442056c0ad0d761302a62cd6d2987178438f8770a98312ec26a54bf8e3e46b2a5ec8670f1d52ee09b81a8a9731d84a5bc7b111cd52d68f394a6a96721cc2a954b18de6336a2afc55f0ba552be2338582a95b17c49e254ab8e8e1e2aa54d187294f0ff4a52c7430f15528e1fe874323d247d2434c68d0429206e40d8868a9431ec446c4883910623aaa4fc66d03dd52763f087d6a93715bc39a5499809a07b2a4bc1450e760d32a4ac6f319bd524e33181eea92317c490150598be206aa7abc07924653cb63e387f09e574164796806700ca3caa796d0591eae018c796505980b2016c02e9058a91f198ca46c04303e14ffe086804727fd465e0389196a9171a140ff53898e6e1cc41699388a913043c16e52378ade48daa43c0570119521633c805b09fa080416683f90746205c14f548380ea4e9a9e7c551279d113e18e844f0401520633784a3117d0ad603982b4a8ff0b7c0ef547d8c761cdaa3dc251287513be02584ef08bd51e602481f0a8ef108c1e1545f8cde517aa28c04d28a14e7e32d939ea8eb180c8ca54738e160b72a0ac66f00a25052a38c61f0a5951be026866d061e07caa36c517167d51ae025845ca79712449e554698cde014423146b984fa1ae4133546780620232a32c63b0c561cdaa31c59309223892a30c245060e07caa2fc05108c1517626c84e528b7162c2c285d2a807500c0ef54578852515aa2cc1770119515e11e82c8a8ab15b484254538cc2129445f53af809e4eba45fc04b117d51461258663289f0c140f9544785d2511aa26c0792475512e32d9286a893469437981fe89331a2c24c54478cb2077aa22c4bd0d79510e169834ca88311d43565403a80604a2a1fc67f03fd50f61a78c438646310aa1dc4af0d59126624c831aa8731a2c24e86aaa86f0a0c10c862903e607c417a827d05520f0c199821285070a0c18081eca86b1a6410b543384fa0f0aa18c06d013150be3e787f6a85b4a1c8fd86a0a85701a405191aea85300ec17381dea84f018c1918200a84b187c297542390e6221aa10c66d03e5507e3149230a83b18a40f8541b8cc607c2a0cc8490f5a077aa0bc65b250248049c55415a69a085c0f991bb03e1504e33781f2a82319bc0f8540f850a07c2a06c06b0125502e02181eca81349141ae81dea80f49140ef536d80de4db2a02c4c30a55500e3e687fca80301142568096a7ff15bc0a053d18bf606a2983c03d0c9e1a844589215248a4a1c94084c304d24c1a9cfc03d2716077c2a4939e89fb19e411481fe89ef13dc2dd84fca6ab46948d79333003a4f428d7c68500ce46949aa81fe856b0ad48d753fda66a4b8a9fdc40d06994fe645892150a3249ea2b0c5690ac1490e34b9242a7ef1adc9f553f58c1a1f2c44b53f385a60c429f8c697042d4fbe1328644a7db212c9ea45758aea118a9f5c0a504cd4fa68f6928ea7c71a1c9f152bf9fba41dc28292bea7cf131493d52bfa57e127c83a53e585260b0a9f1c65d0d4d4f868dd838ea7bf10a416353dd88520b229edc5ef0ef94f661988170a6c7018c9b153d7807e024a9eac8af26194f4e2f684f2a7a30c740b841178262045a971c03725c54f3e32b938aa79b054423453cb8ada11829e4c5c30c414f1e34486aaa76701b49d953c587be06a29e1c40903754afe95f8fdca783029c06853658d124d929dfc68926714afe9be92bf20ed4ef611f806d238d4eee3fa85b4a77318040de47a381421e8a9d7c57523514df60379232a6e312fc0574e7b9cf239ec2e951e18816478299ad1fb26194c7e986864d007622c490a938aa61b193435052fda63e4cca971c4c724f54afe2829074a523199c22f527da3da49f28f7d1ef254149ce20691dd8c0246520d3c5f1034d471e15691af8d26085a712c69908e1238e3458470822b470c08a48d58cca235246bc195257d086611e8218919f016c97e48cb831e46ba3e1c3d50f851136217844c8ae31a3c2b848c187ae4b8a45fc437277122f601f93ae917701a49d748ad8d0e4df2455c65d266922a6218930c914f019c9b8489f838a389244ec76724e5035e28b80d691271984948419d831206720dac18b036922462fd91dc83b707140ed41e1838a07820efc1c503bd067e0c4819e833306240cc419b8312066a224c42f0891112e217844a88a310bc22841b7831606da0d9c18b036506c60c581b08407071c10141fb838e07ea234c43108d107fe0e381fe83fb071c0fe483d881e471a085c83d02151fd641e87f48fd3) (q (ReplayFast.packedGroup 6 0xf432d938a9d63187c3c94eab9b9203d46f44ea785da077a273c66709cd3a7e90a8daa9d2b0914ac34e93a65248c2747c2450629234646881fe9d1309a444f4e558cb63952740c65b007a3a02742cebb1da211e475f4e55807a3952740d3cf05da506273ec68500ce469495b4e79807a196ca25938b0986152499e4e75807a196c9404e7180364ad272ad28724024a026fbcdf102fa4c2c3ff4df18cb650a26f6c7f70f9e055a6dcd1a7113d36ce09181de9b5719349434da1891e564a6cec0491d25364621487948b9b38e41108e3c87570144ad8423b9cb2014e2e6821d0ba216fc72a8053075619a4ad882870092014427a8e7d077a569411d43bd9d1236cc6d082271b4908ee72a83ab043a56c400580530b9a471c11d8db91b220ef475382311dc5364675882311de50ef62838df7046237c211dc66904750eae02985cd043a0eac6c88da52b6a0ef46d94d91843a173402983ab1b220ef47554d91843a173402983ab1d2a0ef632e959a875739c46ce8da1043e3692029ce550b9a08742e883b30b7e0ee40c88dab1b2219749a786ad0d4e4f8c25486350c661a346f6828d09ea1b7c0299357075603bc03882bb06a60e3a1d5c21d077a0ecc15b82c708523a146dc4053877a0eac1d985bf0016014c8fc9361056e4f7c3c04ded8cba4f8c353868d0d5a12a41de818f076606540c88e7d05864a1415b80cf00164b026d5c21d0ba20eac2df86692b620a1c024958700a213d49ee87810dc9364610e8e792b4a36448e38db91d0237b42838e8e9b2339e403d8e751b5e36ac2828d909ceb37b473a85051d1f41dc1178ee29d0b3a141108e9e9cfb4dd47474e7b809e4c9a6dccdaf1b22141c6dc4e799cfa56ec6d94ded9bee08bc6f64e759daa08bc73c4e558b9a366410e8e75050e0b2473d821d287639041188e549d1356dcade4e75843a56cca3d84af2b3a39c673a822b044a39c273ace89044239d2ad9ce39045e3952755ceab045e39d274ac2312b6539f6adf8e95044239f2adfc229045e39c2adeceab04523a22addcda104463672adbc231044a3a52adac22d04623672ad9cdb3045639f2761cec31dc55676346959c9d2719a414781f08b9b56cc2e688ab1c7917362e68e41043a087c74955b38b9a08747208e55045a3a4a455c68d1155568624a80969d273a4c71c4ec39d863b52749c0432b613a3e32e86e28b9b173410e809b0016127c2588e4d23f239442828de89cf710a473645cd843a17340494def8326065431e863f004d173610e88bb2b6a01bc03695b70b9a4f8c728806f2b4117362e68e931bde1414ad98e8e9bdf37dc1118dee8b9b171c2e885bf0b9a41dc73d85051bd956e671e82231ca93a4e74982231dc556de10e95b0ab6b0874258809aab673b541118e78ab630a1ca9554618cda5182a01c65905da500aad7c66304921aa23fcc7f924ed56663359598ab5b011c06755ab8ad61cdaad2c2ab2b4956a619b8212ab4f192411486a0ab4b06540c8807301e5568e2f483d90ee5568672685031cb950d603d9434ab0717a4ac14e819d0208bc77953278326063c993559fa94e4624937559d8cba1aa2ac8c68525f1129e3338045094e564275dc47d09063aea99fc6b3267d3b0e23b8ec2ab371a3435355998946566211dc68d047555de0269576847708ec35344e78946139caccc56b08b54ade95b81feab2f017423455958326063c026813cab27199cac8c4e708bd4d5e0c9819526ad5636ac681dc96cb2d9405d8c9ca74f125c9d3558f899a121c943558d8ffe1efca43535b8af20c7402c817726b5562e3468216ab1316441a64dd787ea10626e8cdd7099613146e84dd79bae133475f41b1829a06c244ec5f507ce2272a0ac69900f65052ac3c30703dd561605f819eab0747243b955818bee02ac05185d3075a06aaabfc5dd298d55f690380472a8105960af8165004d55ee0c485dd0f9555e62cc853f0b5555de1879548aaeb10dc21d84f2aae71764a6055718e521cb4322556fa94e1f643065185810a041a363c6c70d864612ab3c25b01be559aab6c40d0c06059c0df556b8c6a18a439b55698bba553aab3c4010de64672ab2c40d02c606eaab1d20f0c19558628f85dd2a9e557e907860eaabb037428f81b50fd61842aadc6112ab3040caabc7c91141555633593af08c2554e06481acaaa306d413dc7eb0c1909de13d839704ed553e1ea80b9033d553623b84851ec146168c286a0aa970fb43c055138bfa544aaa0c5fd2a81552633681f4a4d71764a69926aaa8f14d443554d7840a0d3aa5bc78b296e0dbca6b5545907616d2aa1c741237955061f681a8aa7f0fb490384eb02850a7e379829eaa7b105ca9ad1810f15528e2f494a2aa53096c06d86f32a6920462f795288b671c942d9881104e554ee34b8214aa73101c161553787c2485aa9ac403053e2064474952caa47100c3a39522aa6701cc10955318e421d82a97c5971c4a0d2aa96c4030f1916ce1e781d506e60bca26ac85d10e213542d98556aa5719a40f8481b853e206c28854d582325352a3ec7910f02485c332947d0dc554a63c89216a5974b2c3c5470d8e1a151aa93c3db085554963b094b70f15548e0a9878f231206daa90c0770425547e33481eea3cf479ca61551d87be10aaa8dc6f31ecd54662eb8608aa2f19b43348784aa2b096c13c551387da) (ReplayFast.packedGroup 6 0x574c46f53d98f3258ea264c3cd07ee106c41884c9058e0e0c8c3912da94e34fa264c3cd07ee106c419919103b60f8c16381e309920b4ca0b83110e2604dc3b885e11af913260ed8799058e589c0f183cd07ee106c4199191032e0f8c9ec85ab0bee572c09b95e30a620c5c14691270e2644b43b884c92bd14f660f190ed043a09a423a96a90a9204dc9ec83170ad64452b54c3cd07ee106c4199191261635f2b53d24511621a82b52c40f23715a8e0438186abc717dcaf156a1879a5a7e1fb969988365a5641891872979597e2f284cb0ee546c67a982231f0d2d060438f3a83b71e647368e6f03b646ec1638383168239bc73691bb07ee0f3420d88312316461caef969e83b71e640ed82b92d320e3c85041db87ee5a54418918710661e646c282c703c6420410e919104d20b7cb2f90df0cb2076c92288b123620944127823d21a23d2c84886792d272cfc04386a0a3630f3485091b12d255a7e5788d6b29c22ad4ab68b3a9683577c5a0569d80820c42b4dd69702e15a66b4c837706c2312ab4ccb1306be2b1ab4bc2d5021a0c42b4ac41d08360f2cb49ca9f06c22e2ab48c3cd0ee15a3e3cb90a08ea71d4c737481390261fc2b03d5fd2c0d5a361b1968a86570cac3c4568b883a20c48c394a587ee52928d1c3f706c6468ab44d1f91bd15a1e06e91cca9832174a605685847637245ae80bb18c55a0eb1f9284ad03470c09f567f8f3642820f3c1e7062159f61f182910eea0c5a434d60710d23f7ab3dc3cb250959e61e6967787ee468ab3ad4a71895463e1e6918eace720c4b38d18b2ba959be13183c2acdb56d4b35d1890365525eada9497036559a62dc85c909f5599e1bc841caccb074cb105663899a443ab30c77323d64ada8d8d1910fc246dc8d681190e2646c2b2fc713235a529c5c542618ed609841e1565d80d2025ab0ec0cd2c3947368e687f0acb71474233850e8dfb147437e423381121a7c119432b87420a54195565983260b548dc56578bd20f64b27819ca38b039c8e254a18e3e5282b2accd31a52313ca99965186ca5942b29cfe12a66420ab28c1f92105593e8f591acac9b204c3f2564ba32a028cafd564980ee085ab23c7310629591690886ccac8704b40998026ac831cc418b563fa396106a968c3e525a12f4eb098bd2ac7b46340da563ba14258e61bc837b158d58de2a8931eac6b05940df5633897e57ea8d8d1b1062d58c61db83a90625471607280268e2306fc8e2817085af0b5c388562f86260c54b16c04d03e158ae3ee8838ac53324c1b08adcac4f34fc1b08b3eac4b2a0c5438644ac4713ec25184f8ac430b5401348db8bca1b2405e951111b6587e43094c0ac3b17ec0d6561b9b3a0c62a31c5fb07ca518c44881a9107a1ba4b0cc12d004d585e25e84bf04cd58460d4961103554fbe8ed93ef0785506e024941aac2b012496d560587e65812b09c3f52ba9584602380d2ac1f06ac0d4804725915836ae4960ba3961072b04c1f91fbd581e7ee8fe7045e088c78c95eb1fbd58161f88ccaac070b5c1e14d6b81b606d25d4cba9250a35aab00c62d0c521d42ae1d5c3063157fe7f895fd81be03745ef55fb837e465403880ecabf30f8c17a9432abef012c23155f5803a05c2af9c5fb219213ac0d555f1a34e077aaf7c52d219157b6275852cabd701b410955e99aea03345d955e78152099a72ad0af1caa4202af2c2f50785578e09b81acabc30bd414855bb8bee56eaaefc37b2141530628c94c0abbb02f408155db84c25112aecc1df234e0802aebc8330fc24a12aeac0dd036923061e695111182237c1ce95d39076106aae8c40d0785503e024940eab9f0f94a3155cd90764e7aae5c3e3026e03340d655c98bd2553aae3c377083957161699416ab870edc14855c18522097416353fb85a64feaad3c0b101f956361f281a8a86f02f48c24237846e50daac0c6792b4d55ce0c79580a8e700d4ac653fd89064ff2374c00d0dd13b0e33594729d4f19647534e859d0a3b0aa6dc5172ae553661f594daa98f0f44a6354878056521aa0bc3e329b14f6601e9416a637044c9ec418d80964c6a085c18d02151e9e21a87a68a7b10d429e558587aa5612a55c3fd29554ade1ec92b69d2b19b474a544b807a512aa45c0672915561e3369586a79f00ec9e754bb80d64b52a31c5f72975490e2ca9242a797013c9e54283848a0a0a978c07928c522a621c92f080cb0194454554b881247728dac3cd236922460c78890907b064441e428f8cd20a3a76ac2ff1da915d63358574a8230144a08481187c22042a47c5fd2a950936126948e9c4b01ec71252dd80a24b72ac2c5e72b0956fe2ee83d10c1a483cabf55bd835655f406955bb835206ac051922aab6f04d40d655b588061e2aa6ac3d90bd21f848c8819d29aa46b2ad9c5e1023e0f640ce559d840a4b5aac9c3f70e8254d49cf555587921052a39c45b0bf65552a14c5e32a9d4f7e8c5918703660c9c3c552858bce4a129eec5dd0c194e7e1bd841c8f071e0c0d9537b836a3cb40825375829a06ca9abc60d267b1f643c553278976177c2da530b879a530a95bc5e9033d4ad62fd81aa82871b740a152858176067a900c7531ddd3bce18f829a9dc7010c12395b0851f012414781f489db137c27685d29dab043ca3944fd80b613f2768d215248a4e7a2bac04f0ae93afe256937a9d77)))) (q (q (ReplayFast.packedGroup 6 0x425a0f5c1450305076e0ed862503d61e6ca6c4b3186f6249a54fc5190d9d1cb618495408c4b2ecc39682b90c491cb60ed81eb2bfa1cb40ed83cb153e474c59886248e5b076c39686bf153e474c0f58d470bce02ecae296d91a9657f63cd889cab8b587c3f2472d9766189454f81db23a60f8c3c285f505721cb41e58b3196621f84419841d08360d54ae29604953f076c0f583e30c4a0ae454f8c4f8f36050a54fc72d03b61cbc6748b3f17660fcc1bd83cb271e2cc2396c1eb1aa91b3e06f81028c4b07ac0ed8767189e1b3c31286bf0dba0a34163968527c11b3e1f19541061258e2312cc4f06aa07ac0ed87670eda0f8c13482df2bfa0a4c12e838f063a46ec2df8e590f0a0c24397872d060e381c1488e390caa00e40f087f70ff6469445b8d4b083a20cc3f08a9f09861b3c31286b11cba0ab49478e3d2b7207f254fd2c3166200fc5ae96cd153d352e58f8d4b17255ad61fd9670aa771e6c90b549da93a061a5d7c5e32a752ea6ab68bae96630f2c59885e3175159f6205838eaca7016c1004d4b823e352a627c1eb189e07acb3f4b3187962ea40ce9285023e2cc2b1cc5fd240e0a343c2560787f64deaafec1eb058d56962f183cb2a77047c0ce551ba31a35aa9ecc22321054e566b587f311d652f2108d571004e08440b196d0989f58e4627837d163d07ae15f81ea8eff35f459f8bb306d2178c0c3949d033507ae15d8c7103d60e040ed842108524e549ec95330426566c03b81bb0efe0a1cb03477f83d610841c093d92a66084c03b81bb03b610a49ca959b07c61dfc1839606a7b307ac1c09652a66f047c8df41eb857607aa93ac6370c7a1bd2917d4cb0e8634fa0f5c1eb18e11326204842a83d7076c3b383e303d6064420484c9245e49d416993d907865ae4841827d2d7a3cea93acf171e76021459f522fa866546c03583b727ae024c0f480412cf9132626481ea9e2f0d9c1be8b1283d7076c3b383e3245e108c78b82d303d65ad499b92ef04fa0a141e195a51d573aac6cc41eb85a60f8c1a596d12a3607ac72092751e760a2407a8fa683d75adc0f596b29e2f5b040fb82152a7654cc10995eb0d1a01dc78b522f87c610ac0ed889d075e101491792252a76084caf595fd00ee4bbc14395370b7216dc2cc85a4a72b0f8c39686d90efd4cde9ca9336abfb1a34afe56dd875e10aab6dc40305a60d2cb68966d8e760514b3656d98176066ab38d6710fbd0cde1ec928483b7076c19b8d54ad631d04a6551b787b246da19bc33708420cdc2028d3f057e31c4211836721411e0e29a8782866f0cdcb58566b880659aca9656d7a1220c9485056d58b7a563269dc7411a755b4e23c8f74866f0aec19b56d185a60d22b67c087030959861ec85e92cc15b360428d98ad97037c7f756c9837e01c48ca56c787c604cc06381a4ad5f024c9eb804103495ab62e081beabff4b3c0dd55fd8d4e4e561f195fca4bf1d0ca6541eb83d64d3a434c6f321b11bfe01f8094866f1bfcb56823d286a4e540ed83e32bfe334c627886905a60cdc58f80852d5e3d2479f8d991b363ca42bd83c31aa255b4603925f2d77036c78c56af99a650cc60396bb01b61e5c7f84869847a313c66981f7042654cc03b81bb180e036c6f596af2bf221a2affc23d070210a4109953300ee06ecaff51b1a3623d72b56c6ff2d5a0e0c1c082c6ad5b5ab463886ff2ca60b1ab5dc06901d2003445d565388524244b5d8ce89e373c6c78e822d1e3d57f60f5865f06254f6616993d9069a06ec34b8073042d4f660c882d307c6058ca8d926125de09f41e18d9b1c8608c472b4f179a7e57f478b9653064e3fba917d22f19962fe458980db010a0df47f08f3b00d25b0c049522f86ce4f6484181f915e202140a58f3b209601ac917951aad8b1a243a654ff87b246dc3f494fead87003407453d9a7b22f7ab60cd3f2d822bc45ef808506ca052c8258f3b26025032b60d6bb21060d9459f441fa56e107c07e56bf8fe623acada56bd844241c2b5dc1f91a7d5ae6b5b827d0786366c1128e3ead6f5adc115822520dd5ade79c821f1e6d5aceb598227044a3d0ab59d08904623ce2b4ec40129c14f660fc93d88dff1bfc1f196558f2610aab1dc2fb0785582616a83c2a8674e640dd46ffad5a076c37f94329e2f3c5c7ea82311fb150ce6698c0701b6313c1f18b1f010a50cc0fb96af2c120b4cb5a8d9b2c763c62b04cc4f1a520d94b295433963e0f8ca1982d30692546c6cd8f191b320f0c038825f01d1546e1f1806b2d3a024aa19cc4f19a634a4b2a96089e4308b483746ff8322076cb568c4f19a60f8c58f80852d66546c16982612d6a50cc1a68697042e01cc37f86f301be3c82a19c2d32d6a06441f1816324c2366ca1992eead6b0f8c9d1969d83d25a72a8dcc4f19a634a4a7395eb06ca546ab59c1db2d5a313c58f808519a628ac6c283e308025acc169834b06921cec0b1815d2d6a2e4c3c594d511c95ad60c883e32d6a024c95e8d9b07855ad61f181e902660c42b59c1db2d5a334c6278b1f2ca234a2b58c1db1aa95abead28de89fa701cc03b8fd2ad5b076c15f8d54ad5701ac0b856a986d22c7ab1dd25f078549d67208fe1078601c493a55e9801e05c2ae9c06d27e14f661b39082899310241f1842a83b7104c6c284c905724f6426481db031e0e3c3a991baa7b3132415c93d8ab97) (ReplayFast.packedGroup 6 0x76e0ed813307ce079cb0282f908160b4c3b3818f0786098c95191db0422567410282bd06961e6caa0812d2afa17f41f3948f2aee22d45158b31214122d609f80270d1201ac12b421183b604cc0f3960505f2084416442ffa7b2425a108d54105a617f4b81957707ce102c3b3818f0786098cade812d2546476cabe92070efe0aa4b68821105fe41c484182212e363cea108d6d105a60d2c4d59571004e0844344806b2d665b6c5e241e785f2076c0f3838107060b220f3d605116a0af43cd813307ce581417c82d303b61d9c20581e71f72076cb0288b5057a5d14b3f8ac786f62cfa45ac1db0592076cb0281330ece0f9c17c82d30816079c21588b50bf25c0c3978775158e064c2e884fb28224a9c1884ac785a617e4b81872f0ece0f9c20581e723b64a8c1e182a9054a0d2cb68973f001e002cb9e874902da46542e184f909f6115c29748b582660f9cb0282f90816076c3b382d31742079e45a80cf03ce0654a3c48b58092011c18842f982660be445a813305f25814917840f0efe10a40999605245e0be41f38ac7057a47ccba4477f87ce1cb421542f98efe0be4b02829303b60b7c5fc92cd2a092e860ed8ba12e8d1dfeb13842903b604ccb1383870efd589eb028ac705f2076c7d392cdac4e32d217cd74b17f204cc0ed80d50bf25814917840f03220f9c3b3879b0f0259fc17c83c304c60a9406791950376003c00592ccae975d2c21481db2e960e1c099877f913a1dfaba5d605158e076c15e971d2e93581c79d4ac7857a2b1a69dc7431a7554167d3838f048a08f4128824f043a3e8c7d28faf2a0a3c42ba3c52d2e723eb2ba2cc9901722e4a45acbf92cdd0bfe26183e70ece1db414982ff2aee1dd415483c320e2426484182a5054e19547f0909b00c21ac433f81ff100a22d4365566f8f361cb4850564dac9a20c2a3cd66f28f15d0e7df8f6301ea3ff2747ce8f063157a6b8f95e901a51dfe65a8d3f176602e43bf5741801604f2b81c3e72e061e124d5c92706fa26aab9fd2712e5d5cf61f380132ae25cee18a804d062551e6ad69478a45f48bc61157398a3235d2b8fc0150016034a3bfcbb32c0e35f43bf811f167d48be06e922ead6b008400980ce83cf079c0678195078558a620181b2abe30f9c39793b38bea1e125aec03f27652ad620181b4826736140999605156a076caf883db07020e1c3c98b5d23e6581c7a54b5d996a2d7459f80851e965c74b8f962781722eca8f9c40f2d69312e2f984fb0b9215da099cd8503b65ce4b02962905a62ad4625840f03221e6473782c9040a56741a5815d0e7632d46aa91f307ca04cc8ed83c304c62a1c01351f3ac4e0fdc8f95629ae721e648508bf997f258a2b5ad6af01ce01ac0dd56a9ace610529efd72f00860c4255acd8527be57c455a960508164f7c0ed82c9040a5b6c611568f81ba3fc2b2ac4752895589e1eb87df10625724b728b92a7bf0f6c55a83812c0a102cb2a4ab5956a4f7caf8d6050526076c16f8799059208f4128824f048a087484890d11e964204a82c4fd0c9e00bcaf853df9a7e2ad41c396b507b654125fcd6272d512ad6b9c93df17f2301c55a83612d1d4f7eb9c879921424f7cb14d6271a514f7e0ed962907f60f5c9ef88312dca3552b9cd60507b6101cb2a5505967e581ca8256b583b65ad46115737844e3d72b9ac6c91ae95cce083850701f95cc613180c326e15b361f884148edf09ac3b75607967e0214638550598e2308c1fd814b1eb603743f796072a0a11cc28c80b12d9a5cc46ba56b59a7e32d4b5a8bb2ae6317ec08c81acaa0b03f479681b69e2f11cc3f74c4b82c654123a8c6970ea12b1e78b8c4b06d22b1aa64d52d08065322b97c3112e1207c2b96c6690dc15cae3a3878ea5471dac95156b5ad6a5722b94c65d0d4e5c9e31986e0ae4b058c0ae8026aceb12bc2974f5b87f657525aecb5d2cea3d6cae456038ed2580a0f3c3b704c6033c02381e69e733d0c79c82231e6d5c8e00580ec97432e845b480bb194d5c8600680928e5b1cb4a47571f88523ee2b8ed3d7007e0054067571b80d64f5a5d0c0b917415c66441857cae2f15142e9413387ca04cc0f35629ac523262b8ac3c908355c4e0fb8348a5a31cbc96857118fde586623981828dd3573c1f2818f0bf622443749618ac0b33a4ab39604ac335864ac6570f8e2604648df5479ae1251e4188570da322530aa4bc403292d5c2e46994c2a92f462c8c39496ae130c4433683148f931f240835707881a0d2a40dc40101be1bcc28c84bb1035574616995d0aa37546cb7255dd8a325772b82c5031fd55c0e18986692c5d5c061eb94c2adff02c4902417f8fde11cc0bf56fdac2e0f0ab7dc0db29954fde9fb83c2adf3234cb7bd18b2deb100caea56f39e5a03f2b78c04102795bbe47587f326e959368c395b484f3593413c56ed83ee0d2ab75c1672da15ba640a829eadcf0fcc1e59698adcb0fdc20d416b80e205aab71c37d010a061ab70d18710431004a5e432b87f2461c410832b104d5b7e0348092ad9b0d94042817ead8346cc8d6429f8802037c14f56bd898a512ab5cc409232953fe08f94fead0b0df40c2564f8c06059c0e1561f8d2a1d32b02c1db19693d6e3da88ea9eab593cae44ef38fda1fc41d188191de5107e05c841e9e9b3d547a6822d1eb5352e07d8f1c8c4b5acc79d90830452)) (q (ReplayFast.packedGroup 6 0x3a2598cf1b04622cc27f9cff31ffe08bc78d4ff79fee3fcc1118ffea36b044c38782dca3370d74897432d859a0fec1964c8d81be323214ed19b0539324e1c395269717180cb1a42a187d258720aac1331a3a05549d681550542050c64942a1854235545d98b8b1b091b062fb83e9018e56da150c2a10d82478c5d946c182aa0a840a18d7507a24a1405d87e50f8e0aec0aa8143236a35d2150cd8502aa0f7436082a117660aecb038ce926fe10049ca8c22a6ff10247a596af00d650ca949c3fd2e55478ea6c8154a36b2a7c674512d98e2075465a4ac7a93e547c97592dd2932312a0aac1331a3a1b040aa82c9196a1b045634f5d83aa4202563c13318e2075456380b1017a48146ba4cddaa7210aa0aac6c102a93246115810682ab05540998bb3196a02e40ea8ac79f724bac840417f82fe06ca360c21d19ba2b1c3604a8188260b12360c6c1150253640aa42f1878e0bc2540ccdd08261074418918723160fdc1628a8118462ad4a9695b503660364375873b0e860514a3c8d3e950310744189187225a0fdc20e8831230e5384ab68d808d833374360841d1062461c15c91e28d83337420982c5052610744199191103a20c48c3813319220fdc68e8a81150a361465a91b523ea1b1436085b1294e54049498d3f0e7e4284102937f259a093c12888b122165a4c7ae53d990625c529d6d17f19254dfe36286c125262292966c1c726fe07f2949c2d10e32504c41351e387ee52f467451d98d2a4a4a6b8c73521bd35ae2e19632991b1bcc6464d57a9b20b126a3c4032dde5382694c00d003a0502687c6fb0d3533eeaa0957d028133c6a89948f07da1d9c0c784090992481caa083851daa0af415f93f69033102c10284032b3a59b41a543a3880a0e14215429b8fda1fc41d1881905965bb414d4cdd9aaa0af437d8c8121b5334e6c297351969050e1f5814299830db4b0594c699330fd4b544c938a5a5ce48644c4f87d60f0a5c9c5f309f62e4c27c4c078cd21b7a17cc3d105f22b725f6c01f003203a21d0c3a105965c4c14d4bb5803a005c0764b9388a614ba0aac15518e10b6e16d834a85df0b341774b7387ee476258fc49b0129205e31c863f0de909ce00e80d082ab055415c827286571c9c2f0812329bd05566388155176505661e38c9282ab09cc0aa813302b233045ef83d108060afc669967319250566200939502aa10040998bed07a232646039695192505566b5827302aa2c7c099832b02b2205c1e38b7319960d5cb3b4b73878e5a62195c3eb02662e4c6698cfb1a5206241e882cd06ba0cac3ef9285189e351a0acd68d19e105566b5879b16e500160ac800502a92dce6b5827302662c7c1f58143176a2dcc6608cd319ba0f44aeb8c92976b35ac1398b1f176610041f5814302662ed467d8d0f19d70f2cb414bb588020fac0a183d1176a106c4188833230e1f84942969d2ada35c25dac3d107d6050c6a392850fbe461cb4e956d1aa12c7e6b58133163e2dcc6608cd319d62e2e1e591e2963f2c7c6ab8bb5171649526abd6e7163f04cc5c98cfb1aae473c2f488dd0f6a531c58f522f95ba47aca664ff586da4e3ca634d6b98e2326615f8272991b12ec28c851085f3049c17c4c818de633a25b4c09d023e4082589c2d906990cae3a1832a842317a41084273962609cc6408b6897a73fd44184b69993204cc6468b6907a22f4c672d18b1062324e1fb93ac990332640998c8d1902324c966968a990332641fb8133191a2da41e8836f2ada1064a848cb08fbb1f744754b1384e61e6c5898bb2970314b47d64b138266347405c813316263ee20d8c0dd03612c4e5e2922f205d09ce63882bd04e52bc635f953684e732d45d981331a3a09cc6744a2b8e2e1c8c313429f8d161912139c25b053e100413987ed1ad6308a14fc133053e28ac5b48c8d190232641e883f315e24f6420a4af19062461c1f994bc94570a7c5158b73172604cc5c0836f07e6096caaa96e9106128ae14f956719a604cc660836f07ee04cc66080b907aa5554a82883284e702e413948d7881a593a14fc29f19690b8e383956b0e990a7e5d98a2b05c60a7c40bc40107fa332a14fc0b907c210243b38ce5162610a414f8af1023a3ee446b902e853f02e412d8273102e0a7a672c13319c92c4e05c81332b5a02e4099825b07aa2c4c917c11d167d2c4e0c48199245e1f7c1ba8827059a2c4a171c2e3080233a2ad6caf1023a0dd491742e382660b8c672d56719810b8eab680b907aa0b8c67294e111ca54163f08199023a2bc2171c25b2ada02e413988e50f161d046c0427387aa06243f0880f074606641718272a8f308148f0541384d60bba5d4d6190fc52e2e418918717260fdca5394e117522e2a9ecc36f1931478e1fb91e310664eb61b78418a59b324c1ab8c9891af235cad6522f9f4e40845e2c047275928ae6c28bb3145657243f488df239e2f12515c13316d232342f491f511ba1ed451551fd85464eda7fad18b15692fe62019670854317a41088b3e853b0a841ce829c978b04cc68e4ba18d7e13da598c22b1fe9084610891ce945717a45154add87a2178c093819c9457531cae48adc935718a4399482380a2504a196c153065a208c0d948b58cbe1cca17cd1fd05e1084646e87b5298d079e00780170125076e00f801101a104ce09982f903ce076c1aa83812cdd) (q (ReplayFast.packedGroup 6 0x2004b0f8e9c9003016c40086951df238dc9b1817b10121efc6e68ecd1bc611d4a2f856b2f6937362439466900310e43b58769039a19143368dcd10025ed26e6c76910023be2001c24907760ed41a48247043a1da46e6979f00065eecbdc97930eaa5e5c2bc8e131c5312042438ebc9c27091cbdf8dac80073cac3b480030e9a36fa001ce290006384a714c7690e9a38da001c32302f6000c45393631dad000e3b4880710121f4c3df8003011a15e401887551d99384e3b497a29b9b091c795824907760ed41a4821d0ce2384c74b8da31c523a4474e84811b9a1eec425932a9b9b05ec2409487011a373401682851c1a55dcbcd4e13848e3cac124821d1c261a3c77c8dbf1c6e3b7c240936302f620243df8de3a90e02343ae8de3005a3c2414295771c3d384e1238f2b04920eec1da83490d36384c1918d971c661d3c71784810c5219c43b487670af211a442692150eba38d4398856b0a9238b432693409c2719c41248247043a080440388090fa61efc427874f0af25f0476b8e2f1b5a4be40bd8e13000611d424397bd1d795f06123821d08d211d4bdf84811c665e4c97c945f0ada385abdfc475048e08746da8d9708f24be46d48d952f7b15b4a2f4cc98e823322bddcdbf1dbe11ec76657b99b463a4423d8e8c942b1d0450a56c58ed25b12bdbc56f0e615ecebd98eb72f6b1d7478457b38eb65e52bd8ceeb2f5f1d6c75457ad8eb63a8a9e5c66f27955eae75c875b1e195ea62c98f56af4f5e9c23e84831d795e9e76984791d815e963368730af471d3474e57a18c521d2abcfc76b0ed2073421b866f0c895e763ac8ef6af371d7474d57998eba3bfabcbc6770cf23a42bcac7571d695e4e76b8ec508f636d2bbcc3e12ef15e4603680430472025a0d2c3df0349234633c88d0af1f3ce4117822920dd2ea608f8ba9175d5dce1fb85db2ee55e362eb860ca4d30fd4934555181ba5542bc5c3632d995e263008409037d5e1e01886532715114632d8450af0b0ee41d98348af070c74999578180d20252bbfc24928355df61429410a8370a14a0d52ad8d0a4ab2bbdd0712106088479d41e1807a0782a9ac3f72a6a5c6a944d4d12a0144b68968d1c88a34a242285741802e5d02aafd55f03352e2e2048b8aaef31e443c057778be206b2ae1c3e303c6570aaf0c3e3076e5782bbac5e90c1248348d64ba1912e1f848c892b72b4602c45d04bd397a61072bb9c3cd0c1a4d5c44b88a1232220ecb48875908315dc620c976f89ae1842bb6c6070f355dae345846aaed30f1c1b7950aa88b1b44a22472b8dae1cac3c257678c0e5d963cd8142ab170f440ce4ff380e6562a2c1c7410b052cc65988ff2aec710049ab563987d658e2b6cc5e72db106de1fd81b69d4f00e4753557f87a255fab6ac02f20ed52161149484a8fb17bca3e535580e24d5273cc6651cf154be03c952ea96f0fdca5b4f51831e0c14b6a8f50aec30ff4662575b87965d6abafc313275e0c42baec3d70ee1007600e813c92df176c2ee896ea76b073c9da575ba71e067a4adc95b0e3e25babacc56b062947ae8f59510aeaf0fd49ba575580ee4b52ba9c0150016033aba8c6990c8957de27895f6ae9f0f9c3c254d1a9a223aa99ed33d0c1d5d361d783a506255d2e1fb9268ae931844ba3c4d708395d1600e800f01a55cfe2668facae7b044409e57398bfa1e12b9ac4b7086e1154322572b87ee4132b91c0a907850b5600782d502625cbaaf1c3e52bc5045e2a08116aba30644ae85643ac8606a2b90c3cb033d5c6e1e696e4ae274c348fd8daaaddf491c22d90850cd60c5ab76c5fd240e028cade56e9a43e0c4a989c66526261b9ab73d62f0c6a1cc2b6dc65f0cc60c4ab61c66108c15ace8c69714ad530fdcae55695a41a1dc2417c82f10712e263a18b88ad2717742eb8b5aad070f9cab88784ad030f94b32831506260734b21567f839a073c12b567187e2499a5a3c0bb168d045e16a8116a91b19a4a46566f808a117a2b3d0bf218a1d7484a42ff85fe41c22afc5670abd598eb31911eacdb374472c564f8aea0c4aafbc6672bed591e7f0909501ee3e9a874d0e92bca3eb407a8f40abcb03dc07c8f10a1ef01bc0218096a1d33f947c880fb1e31439613d81b2969b02f405c8b4ca1c7010cb2e4f51860257927a7cabd06c62afa7a6cf5121c63d3c111822f1e99438e7a88231044e3d327a7cf4f0452438a7a8cf5121ca087c1158f4ca1cb43dc1108f649ea343a487282251ea158d62ca81beac6701c403996d0ac4f036c4ea4d618a4a3582b10c3e5031e58768ed9621078558668d9841cac0f18d43148730ab970f34ae59690a3934c2c1e691c8ac0b0fd43f5c60f0fd606d2afac67f25f135be2ed85d90bae35baaa8c3f52aa1575e18a87072b6f5c24b2355ad810e14942455555802a57d2a9cc3d7294106de0a981b6a39756148e59714aa170fdca8555278c8218bc39b4af18b7e2bc411d42f98e4a0be2a84c14d2e224dd2a82d2eb2932069219fc33f055152f60c785fd2d0150ce33687329f8b449c7e280fb1ed937de0188df6a82717dc0d54e7197da39c432253f780d25b0c04a51b580e205b20b5d1b5078503a6074816aa75b0cec1c551b5868246d29cac0692e4203aa962c03f25894dfe0069722a3c7003400580ea9fff010c04940e9803a005c0744f1b843e41da738ce710042) (ReplayFast.packedGroup 6 0x8949a44f519cbe142c6f54f2b8f26370a782c76b0ece1b7a719c8251dc110fe719843e9dbf1d9c3c94eb18006173c2de84f51b3a13ca21fc43f1cad38a67148dad08f236a221fc43f1d62393c2408d9a9dbb4a746d884811da53b5e76792469d6311d4001809a9c6711d400186ac9a1f3b5c76284771dc910fe23a8003087e43dc719443f887e027c23a8d0f1d8a491c7588ecf8006173c2de83ab2efa13e2758cd0f013e1d9c7588efa9a1f10fc244876716165e7c767875b0eae343c3388ee91d623c2a767c5c5087207342de876b0b9e0f0433791d90ece3bac7588f0c96171da47568b0b1d993ab63ad87571d4619c47654e33839a10fc6d4866f0b8a10e42de876b0b9e0f048ec8dbf013e36d423a945f0ad61d5c6de443f887e121c0e68e331c5a11d42418ead1b461dac21c85c50b7a173c1e091d91b7e36c400183b5077648fc6cb835306521a7c6264ead800643da719c43f090e11d402ac66d0cd218a4326842f0636507c02a807900f601bc6cb8da31b6e36f46c986791c2636ec35882990406189e6c38dbe8407071c38183290c4e202c101443f8006027c21f8db508ea43da04fc1cd0cc6027a21fc485085e11d40018ee51d5a19c46c38ef71df2195c381923f1c660164767936b1d2e0ca43418e131dba10fc00183bf0b9e0ed42de88010a5613ec024828525b63d441c64edd9bf23a5c0e38ef50532080c40286ed11493b3e6c383b507764c441a94ead88ea48fc7568003076a0eec719817b1d9e3a5c1a4822506462af2767d36b2b12389275bc05902f63732759ce650eba390a74ecead1d463ad4b1b8e0e9c6f00c49f34e2d8ed61da421c9750800708d40014e218b2a38363b49380800709140014de38ce23a6c6c387571d39361e3b48b0a9a431da4b0f4b198ce236f2585c6950b221d2a447c64d090e4d023bbc75721a91bbe3ab8f048ce31da43b383072865113e3b4874b0e9a15e418e830e8007000c1248e5686ff3484585836316310c3e97e92ac853f16543a5409f8ed61da421c829e8007390c00182471bc60c3c6d1809f1b51042e02482852591027e123809f1b5a164c716876906fd027e33c8247043a11e4986864d08f2019c3ad8dbf085e19e40e38d87028a22c445788b3242a469442581ff040211a4149831d063e15e498c8dbb0a1614243778d93114a01c496791af0a76363c04f80370f524e2c94385df264e221c08593cf111d0c3e6f18e43000608743b48767039a1d6c3ae8e370cda1cc4a198549061e1ddc2278d8d090e4d0441f8849234a1f0470685950e9e1d2c18e86710d2a594c7484e0d9d3a387c02d817d1b9936363b585cf078217142de8ecd1d7a10e48ec47778c9a19244008ec6889f120402e821d0006378c721875b0eba38dc3b4876728660c3c33687310a92113c7068e8d005a05f43bb9340889f120402e875b043a3acc33b81452f563b3c7108d8d0b2a113c3a74eb38a9208743b387930b363acc18e874f1cd53ace9998805242a4d047244e378ed21d9c7848f0b0b2a4a843a58f030d2a3b742818eb11dd138d63b487670e61378e71a8de32f3e19bc72187690ece38dc3478e2f1d663b7c2818eb69dbf1d747814eb789021d747748e1d094605f45944eb38ada517c2518eb30eba3ba2759c75d1d4b140c7814e379c861d6cbda866f0ed21d9c7174e358cde390c3b487671c5e091c3ae8dbc9bc719bc21b82471c861dac2e783c10b8a16f40e68de31b5a4764716c75b1b7d378e6f18e2d10023b62716cde31c8619bc21b876b0b9e0f042e285bd039a47644008e2b8eb643526f1c0031bc60874721979f0ce2000c748805b0eb63b7c71588af234a080418e93309c57560423a875d28be15ac76e4de380f2164c24892329a1f1d9c3ab8eb50ad6581a412c7671d6111b615e86fa86ff1a543a54003848e08743b483b507760d2412480031b4e3a2c7568e2b0cf20dfc75b846d104a3a8c9868d0f2c3e3a92687c67900b622bc45991a510961efc999846902a23732412c2471b4e0924756846d0cf2016c10e876b0b9e0f042e285bd039a10dc337979f23b21a3c7528eb3104a22bc45991a510961efc999846902a2140ca438ea92902373a412c2471b4e0924756846d043a1da43b38d0f1d6a20940f194329a1f19e432586a0904b4b741d68767077655dc2b595d688db121c2408ea31d4a1a54bcf437f848e000c6d38e8b00b638ac1248ead043a0eb41dd92fb10121efc1bf846d08ea121c2408ea31d4a4f2c96e975928bd11b63ab8eb52aee383c016945886ff09240018ead1d16087471592fb100a48541238da7050e0a147578dcf06fe3a8c236847528be15acbca446d8c923a2c71592fb234a22bc33c86a086ff00ac324958e83cb133494340038492091c10e876b0ed20734001873b1bc638b474b8e3300b60c94341934902f6201c40487d30f7e38d47628031011a11d4bc9843906fe0b7c236882503ca343c3224825aa925e72236c00b009a385c23692f886ff4d244038825064a1d9c1bf84130f2a3bea71ac2490ed21d9c33787591dee38be2b587309a1f092410e82850572376ca43847501ea37e468780ef00ea06bc9198579000938b63ad800290031dac3b388009c271dac9574de38492091c3ad8db490030a1cb96400384920eec1da8349048e08743b480031002587c6df48018ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x357c25b8043056a000c3b386fb23da503c0f88505057637143ca876b056a4acc000850525c620fc90a884b116210fc3b48ea1255a15e422592a12f55112e000864d0cee10fc702844b25b9112675884fe856b140c15a8ef50cc6000ca078ddf089203ec6dd44498006198ca078ddf0b9e17142de85cb089203dc6fe4449800612d487142b58002140c6ca8eb109fe3bf42628465087e000c34e8d5f0a0a12dc6ff80691ffd00066ca8eb10ed61d9c0008ec50cc6301c6ca8ec10892000476286631b2a3b04758876b0ed207343438645056a374c2658a5e856b000c000941b1d8900066ca8ec10002000c28185051d9237cc15a8e8d044e08a47518da90897010c45d40018002000c2258dd31b3a3b1c6ca8eb11b9d112e0008003089638440268d951d823ac4ad88ec709963192603c6df1d8d112e6ca80011d621dac3b3844b180e3b1a225cd9500023b04758843f00061d9c2258c5d18a61b242658c29050a374a225c00108963b1433b843f1b2a119425b8c390c5219b46228ecd18be113c7464c5f9d963b1408c93430eba3a72622c00108964bea61cc44b00023b1461c8ead1d9930e60008d951d821dac3b481cd187219143478448987336540008ec11d62000c4d384cb281e374a225c00100061dac3b481cd0cc6112c7668689135e1912225c003087e0004331959b0e861d041878e8c8893140c76440019b2a3ac400184491872112c33184490ca6000401d8d95087e000c6228e350a924e2c338883f10923aa442587c118b236c402184b526124f1c71880651dd5316602e8dbe988b04642de85cb0aee3ba42a88c6888971124000803b02323654758843f000616f42e5844b0cda15dc622867718ae58dc7744c57a7ce47ec74d4c459dca3bdc262855118bd112e2248d951d62000c2258ee518731314632444b8892000401d8d95087e000ca0786530cee1a84458921527ce07946ec44499b2a3ac43b587670892301c7734449800236547588449089630e462284ff1c2e3bc2622c003098e317c2a88eff1d4a4f8c77b4c399b2a3ac4224844b0002000c61c84c718be15444008efe98730004224844b0cee10fcb1b8de088971da43b397a48893000408c8d951d6210fc00185bd0b9615dc224844b0b3a166c629851718b1112e21f8003089630e43a08c570b42145c6364c398e823182225c66d0ed61d9c22582870dcd112e77893bf21a911262a48677263d00066ca8eb1087e000c000854918ce112401b84c718a6269c225859d107e485463091a511621d046228d8b187219dc9fe4d8b8ed61da43b381cd0cc6191434486df21a9311621f8e9b1c3a30e677c8e0d0e9e5e0c74b444998ce000c61c946f000215246ca8eb108ca10fc6c58e1f188a13146298449096e48544588e9b1c32376a74dc677261931160018c45255e0c143349499050a3772622c00328de37846c58e9b1b3a311274dceaf0eba3bc26f0c0031dfe36746f04e1f8c9a195c77b4d8b809a362c70ec663087e000c3b587690ece07342628c53134e16742d0864518c21a243a087931e19319e00180011b2a3ac421f8c671dca198c74d8ee71c3a1334a078dd89c3b1d9c6298e1b8b421e4c7774c67800630e4a378d951dd20004758843f09fe3b9c6338dd91b9f386470d4c67899a314c2d092011dde1d742148ea88003000c61c946f1b2a3ac4232843f0ece00047748dcf1c3e376463384b71c39319e001946f1dd21d9c74d8c671dcd3a6e3318f049c3f000c6ca8d9d1c363b9a70ecc550e3e317270dcd951d62119421f80030ece503c1428663096e317462986c91851373e0008d951d62000c6e78dd91c330a140b94dcf800236547588c3909fe3b9c001946f1dd21d9c633c4cd18ce1c7c62f41e5806e079227fc76b0ece301a000cc39000213142638dcf09fd385e3318003281e37726e7c04d1b17000c331940f000656c46ee44ff898e1314001946f09fe3114001946f1b3a3abcbcc8ef0988b373c6f0875d1bb513fe001946f1b2a119421f8767255e0c143348eff09fe4c9a000cc391b2a3ac4232843f0006314c62f800128a213fe98c84b68003365475880030ece319c38f8c3900063654758876718ce178421f946f0ed6362c6228ef70002301c77f40018c9a19dc35088b1115e485442593e7000213fc2348e158a6a508c8df4c459d6a000c4d3876b0ed20ed41dd81cd0cc61914346868906963a6c7848325188930e66ca8eb10006385470c8e171872317c001876718ce19c494c4e179b2a385470c8eb1087e000c2de85cb0aee19b470e8e1b1c2d386600184c5098e38646ce8dc69c3b314c2ce8c61277e1d0470f4e1b8cee386c9fe8dc69c37000ca074c399b2a3ac470a8c390ed21d9c3988d951c2a119421f80030ed61da41d687670776073470e8315264e07cc00980430c8a12dc28186871c3530e600183ad0b7a1d9c1dd85cb0cd219b4b848e191c3a15dc2628c5f18ce1c9c61c45098a1221aa921c05d005a36fe0be808c9b2f1bcca454d95904a39ba34bc231044e38fc001946f0cda10fc3b587690ece073497c8dbf1b2a490c34b87311c1a365c322859d02f22452995c8251e194b7696e86a0a64f317462a8727186d4c66021830525fb079c0a052fb9d5a3b1297cc4b12f214b766e192db84523a82957c04d289d3c064128f009e173bec3ab8f0aa53b) (ReplayFast.packedGroup 6 0x394c5ad90c8885b16fc2d080b313fe0844493414f881e06fa08dc2d307025352059c8b90bd2183c08d80b30eee10dc44b87e12322291c8db92b7235a568c08c80b10e261afc6258a6c82371ddc08d88970fc2464495b84cd2b45046e45c85e90c1d02ce45c85e90c1e1ddc2df85e9112e22643f09191148e11cc8db92b7235a568c52a803b03ca1c4c35f883f0b3a47d448d8a5713e646dc08d92b701620464477842d2b9202cc4df879f2b86015c0a79685134d1dde45c8a670eee1db43c94a679616299a539c119236d299e21b90a494b318dc320874a917316fc58c8a67117230a452c48b98a3e299c2898c391171299e28f8437187229cc5338bdb9c9242bc7238b5b8c3618548e14a738a3e2f6c2d08b5b11ca29cc31b84390c8210dc3a5874124da140c89a4c398eda18bc32085490e6230e2622c7e310e6155261cc4370e3e42aa5edc59f0b3a2e8649394ff14cd2c662df8b190a262f6c52c851f1171296628985a11742295245cca6714b217cc45c4bdb9632291c44b8c290bd218345ed4c298a262e84a7f891a980f0fdc20c4bdba45e27fa5d0c5ed117127fe09989fe96b70f643f091912cbe4ada5aac51714bd2c6626384c52cc1291e3f09191236e15448d64a3f8e260464b2b45bf87b2065c0098437004216fc51d80d101764a143f087e9112e237c9ee95a3148e28fc30f861b0c2a37446e591c2947f10dc7e38de5098a2d6c7e548d18c3e39b45ad45bf8bd22c6428988d10b7e2d6c523860d2eea2d5444b85f30fc228fc2a891b696b7187c30986191cde470a2dfc5130b7e2d54523861f1cd92d562f48437087a1834bba88970e261f848db81190aa215dc51f48d191a22c662f48437117217b45238ba10c1923464688a471617187c3bb48d18a2610dc3089775112e1c4c3f09191236e4adcad1811901621afc625871f147d22e621d84372aea13d435f80b12cc11dde21b90ae866712cc356432f86660cba377c6290c661b8a34bc123023a2d6a338cc3b16aa047c55d466d80da4de2225c0590895189e8d2884b279a080227fc64f0d41112e017817b04560232016c02d044a4a749528c5888930f7cadd443f808a46a20f2c65303c90f0601e938a875717bcbbc42b58f7e22cc35040039b2a000400187671dae3b3c70d946880ab0f64ac140038006000415a805507820eac76c43c18a2600042488ed6856b0154000979f00060eac15a83c10a063bf21e0ceaf0d0e1a3c7158ef0856b015400080030756144c76b979f00a2518477f84a91de2140c77e868f0eed027e6d685031b75015600085131d9e51a476b85a10002144c02a8ed70ece12ac79540558a260004bcf80030ece0154254809f0d265df476794690b421e4c15a92db1df50ad663284cb1bcd027e00080550922144c76794690b421d9c3c98f070a063b8202ac5131dae000600181cd00aa2f6c04f8001286a1a6403d8e2d0cda471c15592290b220f0415a8f030a0e380215ac2b50a0e1bba15ac7571c05000615a8000878337e42838ef480032f6c04f800100aa144c75880f901f637e40858dda856b0ad45858bda856b015415a8bdb000210fc71b9215116256041e082311bc63a2a1e0c2b500aa13142898eb10006319215ac44900aa0ad476384c71bba00042898eb101f2042c6fd42b580aa144c75882b509fe3b1a15acbdb013e01542898eb108960004018805524f620fc8d28449056a2f6c00083c11d3219e402d8201063a1d0c69090d487832f6c0e68e2d0cda301a15acbdb000201542898eb1046213fc7578671180d000615a8001013e36b412682691d7a198c02a85131d6210fc00181cd09fe503c76c8dd50ca613140f28843116e1dac3b4935d1db61a1c52f8644856b000472780550a263ac415a83c109fe36da224c0550a261122225c4ff1de10ad615a83c180de010c001849f01310ad615a84390ed61da40e68db51b761a44322866d1b7a1d5c31342b580aa000c35882b51b6a36a43248673098a0f046c793fd25c620fc42188b70d96141c6c9844b1b460aaca1a444b9b5210bc0e382270f42369c38a8b18878301542898eb10216141c6c942b587820ad4021800303e20a1400081cd0896010c00181f104d219240378055098a4d7445c884725c64f9c01d8dc7093e4de215ac04300aa1ac421f80031d8a194c26283c103e2503c13482b51bb50f060378629276101561e0869700aa027c72b48018ece364202ac3c100aa1a5e0008e3280ab01541e08e13104a3c1a0e1c22900b6234202ac3c118522f6c0e18673087e000c02a84971c8608c462d40559002192421f8da700aa22c4350875d0eb61a5c6de40559b522004324843f000648540f28d8f00aa503a614cbdb1852361c9954c298ce21a744128f0a97b7000472741c3800230a425880430dd610fc00183bf0b8a0ed4bc8965d012e3a446fa82b700d60a640e180dd17b530a600185ca80ab125c02a4c079dfe1d5c6c390d49003200478045cb893643da225cead1b190f060008ed3013e3b9422580011da6027c77284390ed6173c1e085c50b7a073433691d90ce25ec2225cee90eae361c77542b5ac8a0792000c0011b2a394a000c76b056a4aec000844b098a131c6ca8eb109fe377408585051bf5112e15a844b255614146fc444b9b2a3ac4232843f0006357c25b80432dbe3654232843f1d62)) (q (ReplayFast.packedGroup 6 0x14ba51dc3df031e026431e802108120f0c15e82668c0b00042ce860493e70f7c2fb81a9086e480c27580010f2615bc3c249c987be180c93281a8937f1f64a8c49a39f5641d413890b49323176c3078983adee22524a7c4370a2600045438927129d2556a6991f4929f25a430788970fc255a44e449278bba25a2468d4a7143113ee46e88772f1910de27d843709f602640098021019e36fc0008a8711a2180c4c8891588065572468c001150e147c53c8a590e82431a433d2751bfa37fa27ac3d72e1910ee06c955a886f10ec21b84f51bb613da3aac5db0dcf147c30744fb8c7a18bc37184fb0dce297c86046e780260084069863d0c5e1b8c27d8001150e10dc90386e71bc626fa373c6e72ac22552373c4371bc513ee000851f150d0efe7a88e4e81e7100437980df10cd026637380990b7a1d9c21d8437077e03cc27d96b50b7a480c2758e5a877f10ec21b86e70b7a1afc27d80b1077e026406c85130002556c54346e7813218f43b3862f0dce297c78043bf81320efc21c8e32877f02641df88251c090efe28592751cbd03ce31e862f0dc102663b3863d0c5e16f421b843b01321b842794099a4ea10e43b38001150e18f431786e701e6004c01080d3000610dc28f90771d82253c6ec4001a4ea18f4317843901321e4430d86150c3e000437089f314be39648e180f39db23bf42818ee6800310e404c861f0c2a186c3c8863d0c6e18bc00984370042108c5ed82bf05761b7c35395fb01e62d6c961966d1d0a000451d40f38576006c012801300420afc9da80990c6e18bc35387910c7a186c30f8bdb0dbe10a41ee83bf00060a4406896af000610e421b8f4d1bbe12dc4d14001a4ea18dc320859f0001026604c86190bda17bc3aa809911a203cc2f785eb0c5e1904398863707ba1a9c21584050e9a37ca468c0990bde006c010842111a20aec9638b1891a3026430c85ed0bde1d5631e862f0dce49d421c8a5f22b245d4281916681e749d421c80990c3217c42f685ef003600846ee82bf057a297c0769159161645d204cce010bfe171c4688dfb07560f8452a87670c6e18bc012801b002603cc3aa8381070a05b40f99527043216849828099124e268c48a8983148a5e3c0a6904e8eab18dc320874b142a4382079ce010bfe37ec1f08a550c6e19042158407080a1d5450a801b004203cc93a8439217643642858fee9bbb18f431782bf1bba1b8a700c8d10c4137fe93a843921623f8c28390b69bfb1414b824dfb91a249d431b86410c4217fc30080018e9600026fcc40d037d37d69c291bc924b0fdc1bd975a92135edc188443d887210f448489250c06059c2cc4df39be637d48b98759225537d63ab875d226137ce89791770eb645c26f3d0e121a21d5c86f4ddb8c7a18bc6ed86e2951b25a40598a8c9bcb523c2b7954087e70fcc20d4de3a14a5cfc8604a158e8628526f0c11f2db1377e71497929bbb18f4317843b086e5ad427a84f71bb717e43704dc58bba37126ebd757231a375a493c927087210dc85290b108f242fa47ac935016623d26eac5dd079649a26e9c3cd24d137465d7811f2939373e93295409b8f135c20c4dc58c16483cabf4dbf831e17ec8e14dbb8be615da6dbc381085536b608e81829b531cccae787309b4f1c948df4d93833a1f844198c069b230084ade4d8f95ba538c2ab48a386de1c841e691f529be237c1cd88a2888311048524d8d87da06b262cc3db18b10c561f383149b1710dc21e872f0bea15da6c3c71f29dd319e3cd815498c31d048f295b498bf1d9c0c785fd2385316616983810629312e1698381080a0d2261ccf4b04424242614d6b72ef52f6e31e862f087610dc27984f5051a1b8253fc5230c1d265e08f955e800300044cb8a7f0e82431c86c8507299529562f78767087610f452a4ba1a3f23aaa52ac19114a92c6600d802101d60004b4789969617142c8084a5f951a297c36489c894cf1024a3a4a578ece1e5252ac6010ba5253e138894e92b719fca13494f899a26fa228c03d08a1246e275920691df1e4c86446178e3e434a000c0b3000217c44b4400181661db4477891b0c2e29544a786370c5e009400d80130c8210dc5ad85a10b3e0eec1d680010e621d2c3ca8e651cd6256c0d4814106260e1c1c0934d24a2285471f83291c4d29568648a4d887242f431e86370dea140c86d4a47a18e27fe28190ba93e717b4aba49a78a06397a30bc617129f23bc52646178a4e297c3b680b311de246c293863d0c5e1b7c4a7851314ce18dc21c84cd0d9227244b485f10dea185c7278e5f0a161bcc4ef810305761f1c51888372e35185e31e86370dea10e400d843b087a008430b85d3217a436c300850b01d63fc24a7d0d71cb6185a48dc18f129e063c31786410b42256c3988e6291df10e44d388ef1236393423b85be91df10e4727847911de395a48dcb5b1235185e21d843d0c2e18742e9491b923616fa4d3c43717b502ce0598475087210dc47789a72146429c24089f31e79269e05989a708f223bc23a847b1e8627ce00d80130129269e05988ef08ea10e400d80132166121c04a8f3e924f10e421b8927214611f4853492788ee120c859491b887210dc8578477217923be23a86370c5e1a9245cc4872da51dde16983e329e910b68f59584816702cc3bb842d174115362a6886a8eef22e42dfc8d11ca2) (q (ReplayFast.packedGroup 6 0x1e4c0aa4117a48e12fc26c84e128be208c420924709b21384412945f248e12fc26c84e110465ea408b924d00ea43a2420c841022e4934037806921623eac07b8fe2904b42c47d580fb1e7d20062b685a68d1f08d4a0a45cb848e172a1dfc68527f213fa175c4a32b324ddc27284d90b1d0a7e7378801053e0bac1df88250d1e5ea434783b507760d24690896f1376269c77584831d99269e4d384832f5d269e4dd97ac92df1a3c1da83bb06923484bd9475b8ada495a347c3bb1dba1a744d3930f008a0ed493f83492f661da476f874d0e9e18a42cd9294889f176c9ab860d07265a521dfc2eb053e1a744008e6f00060efc12b8edf140a187c7298e3f1c861d6c73593a51c9e140c227868f1cbd0efe1df8801053e0bac50285c5076a0eec71f8e43232a25bc5df88eb08061fcc0d9814513d525be400829f05d628141df85c5076a38fc721919512de56d45df43bf90020a7c1758a050d3a000c1df825701b217141da8e3f1b36390c4b794cb1cd62efc0df8ac10b2a1d740be85a71cca15bc70443bf80d201f406c8801053e0bac5028003075a16f43b383bb26de0c441df8e3b1c8606a470482e71a162dec67a85e90eba5aa21dfc00307760eb418885bd0ece38ec72181a91c120b9c6858c3716f60afc20f8c8685d70efc40083b50776289c4008a37146239bc14f8a5505d6296471097b294b3000c1dd83ad0622389c57d8d9b02ee382252ac00307760eb418893110d3a1da43b388250e6626ec52a4a37946239bc400829f26221a740018769075a1d9c1dd8a4d146e0c4c9d788250ade1cc452ac66525de000c7278e3b1b3639247298e5b005e315a526c06d047e4de251bc801053e1d9ca4d8eb294630efc7378801053e4c4451888251db928c61da83bb144f01b411f924f14310efe98882ad05560efa50ec04508b928669f8834d042527ce4f98e3a942b00bc02c808c941f000c71d4a058006283c5028e76941f000c11682271ce5281611682231d1527ce72182e91cc922d668f8c8f0d92344214fce5710021ab4120829f116a5b147328e6b0eb2390a175c00313e639dc74182eb1c1527ce94d82e905da383a4f5c3491885278e1c2943493bf088c01784fd113e0a4c92949d9855656a24e4c003045208bc7394801900239ba4ddc7690ece19ac71749a7af4e343a4bfc6f319cd2426344874a853f1da41da83bb06960d24344829e916b000c3b483ad0ece0eec32f8909116925d6020927e92df0ed41dd873b06964a0a4b4c0012afa05924a3c3f507961774b1f819e926b0db46eb419b823e066a493d255231a0ffa13bc1d504ed243e8258f3b02ee408234bc697157e0dbc55d469786ea0dec61a46718d2e19c247cc00f25fd23d6410918907fd219e29286108f0f22542dfd1872a0514261699496887b21cc42f44398a3e1d04010c5350bae182444a918710f61e2c3c3857d073e1422009c0bb170100060008a870026063c21c8b5b124d006e38f85e111c1004e0008a870b7e0004543801b0042144c5468a5501d6219a000c0011462004c4b488f5087a5e34536443d912a462c8c39501294e240c21e96f511f1240eae688a091eb5dcc47a893509af0dec26b48f5928e240c26bd7470167147c30840138002004c9ee88970fc202cc47a890f09ae45e448181191b1523d630380012afe25bcafe89ea8167065c00080b311ea28dc4b7c37b09af177430684d7125d004e2ee8013079600961fb92668027181c0cb8025002604f4000890f144e047c70385a5000202cc51b87670bba55bc30695bf2ac2283c44a89eb137655b48dd918b12fe0ffc4ec4947826e362a4a0c3c706da1062497c3cb180d10e693a84390b7e269c7274927949a16fa481c90300020dec1ba89ea92070004487836f1205234685d90d90fb3140c863462f845637da04cc5bd0b8a1882000c62f0132000454387d922fe2d5429690c90f2617f462f89c92c711f6631792750132008400d80eb00022a1c28f843922fe14b4320cfe52186142c858462fa4ea10e400d80210c8203ac3178de91c9a142c72e4641832218be0008a870c5e0264320876712d224bc2ee97632ade277c8dd8a188c830004543862f013225bcbb182bb0fb118be3178001150e249c320860c886f101421b462f80022a1c4a389410e7610240c8892f129e285431786030ece470c2fc8b5511a1253e1c09258887b1cec3a0843c925f0004543892f12d256fc5024947857602624a0c099004a006c0098021057e4ed248dd08f21b20a647f74641912a462c8c386408fb3250405989e28c83026415d96f5104225d231ed4d1294d18be4b7956f128e02cc50e40998132253a302c6090fb249b22c6c3d5175d10de1c0944281330f7c4f985fd1b220f7c4f985fd12361e14302952718be00040c780990c7a008421b83810c5e099c2d2858d23f910de21b800114b118be3178641080a4e2248dc437123627ca52cc513150e23463088895230e23424f9c605086e0264000862f0c821cc44f98dbf0f2614bc2d284af0b1a379a4f9c0010a5a10da302c6050bee0f7c01096108c6f02149bd460593e6004c302862f2b9e07d431b49afa3620884117910a8c6f0f7c66e801b0026024c0c780990c6e08644d78a459872420251dd31b0785181621b85f72b9e063c04c91c307be009432089f307460b7451d80010c0a) (ReplayFast.packedGroup 6 0xdd44da83db19260c44189857302321c4c0d5893d027a595caf889ca8d8b23ec1bd89b8816f0d5471581cf03a60c7472e834b06923a2c0e68e77016e02c400880190d8a02542cb89a312a209c479b892b010e29224a8c3550c72073c0e6907b21163d149998805248a511c86991ab2cfe432c240899e8d8b074474181d3039a245c36283c2922f38e41388e588d8b11d405c80bd0162073c00c81cd003e389c48b896507ca0f7c4a8845301e2268c4f8827120de3f7483991af1d1a1b1441f844c9d1b24c4503836d146527c60e78019039a007c83d8fe9211642a48d7883f2895254600880230bf6232a48bc951122e0f941ef89f106da288a745ce5d1cee02e431f863100323a0c3708e272d12476a73bc0b901ee03d473b863f0c6207440e98e830786389c37080110032073474682711e6e3a2c83b4e2787ce0fb41f089431c4e0db44a44e8d802200647a290c11d1712c404a4e838c7e18c40e687671c761b841388e5a9cef06440c780dd126d26960588e29256a2692739c405058939762028e5388160b12727c3f52d6606ca726ca070e4a29ba71ac3a5069138c638f89f49c5738c47154e33880a38b61ef91da9c5738ac716821d039e004400c81cd1c6938b605e821d002200640498e2d1c8e10142128e33010a366c6cc91da9c6702c47139205122d38b61c091d49c57087400880191c6638b404988fb010a366c6cc8e491c5626e2724c405084a476a723c21d072138ce10e81cf002200640e68e331c6b024cbbd4e33881a064410e80110032024c47d80851b36476c21282c89c6308740e780110032073404996b69c5f102c15b4e2d843a02c40e780110032073400f82ff2ef6025c25980eb2c8d38ae20991d49c53266405c893a9c4f23c405c88fa9c43081492c4e1f8c0e51b45994e1d802a002c0684a3b88121804b6497892a9606443b383e110221e4421582811475386e2f380bb2eb537762f087ca9a830fd4a8d4c91881e4772132c265288904d609a8d2b1bbe34fc6488bfb2aa2176c70d8d40992332446ee8e1d114220ec09a971b1a5538766ef8d3f19221b9c2ed91f71a81386e64892069c33575428f96869c2f05348724c91826a34ac6488c951bbe34fc28f83f71baf5dbcb8a4c919bae33340588ddf1a7e04d4695917f1a6e14b428f85d90dce0ae4142889b1142313483b87c71076324420e4dd79c2e34dc6ef81351bae34aa70bc293026a384e8bf82c49c1f103c6c74ddf9c1e3504aa08119026a34ac58a837b2b264e7c69e88350b3e11cc6ef4e0f9c1e34e458a81351a56384698595cd11bd383e09a8d2b0b3634f4ae7976919e5382e2aa81192b19381ea668e03a41a5462220c5d704f709ecb7a4135826a17c42fe87931c0d04d62208d3f0a3e04d45fd8b15088234fc1ef81a90232184444a8899231611cc1ff8ccd2dc6380a220cb151c0e04d45fd8d471a7a187c70387911a820f7c0d49203026a2fec2cd8d390b3e178438f8441019a3254b7c975c888334c469c8d37210a14842204e07962a04d41ef8e071a7e17c4a4881a917f6285c06e8ff1258201cc67a806900ea424482b8f4b217a05340438085061d381e28f8611112a462c09a96f517f50416aab81049bbf061c0438d30826b285c21c8d3f026a33346ef8969adc2225221cc3df0be241646fd81a8826b10e409a8d3c887310241ef8a170c06299c0df80e5157625a44488d411a6e236c15d8c94826b0f7c50b8e07026a34fc2f8978920b233d40d44135826a10e469c4e07826a34e4aa584391a7d04d620483df142e17dc0978e0903522c543008119026a34fc6ef88951132461c2398821199a28c49e1814503020214701c2bd1899377e20483df142e5e3469c8e090c06377c7038e030c1138268ca96c91409381ebc68d3907be17dc0d481352406285c0618abb1bbe1832701c5171a6d38061fb837b1bff53848c0892e9bfb5aac007927e9bf75e2467a954a9bef0f34a76841a9bc70fb42fe81352aa5377e2ec8d370bb635042ea85dd171a34f41f686070e821d3caa0920724ca1e1428f84eb218d343e8df8d0f26e937769038d409b270f2c6c94ddb830e58ac20c4dd981ba2f4a672c3c719ca5bd26ebc3f71a7e17642918dbf8de641326c8c3f7078e17a47fa4d8f8c02477400081be9b175c440d94d218bc6049c6c74783829a1e0a687c8730fdd33d605180470001317e8ca83a50355315e034936e98875044a4684f69873582caa74c078bde18041f681a920b255f48ee81bf014600025edc11d06da582c0cc43c1807248549228db307812e2e01c86a1263e22c40919406942b05dc50a4b5b80ea48ca5aad0c71fde03e47a4471b8cae10bc73a81df0e361b1a349c693055a0cbc10a4b198c9a19cc266942c9617012cafb84630cd61e1235ac6b5014e1302000c001232d11260008448957700045c54a8d8002590a543c0012d0129e6000968294db0004b324a5f8002587252cc0012c41295600097248dd300043744a378002518a518c0012389289e00093ee940b0004add4165800205924f5c0012ae126ee000922a934f000495e413f800204fa322c0010c89009e000802692df1214b5e422b8cf2016c115802f12de08044d383690119269e32794090f7925be02d864f045600bc4028809248a1efc0ef83750119210614692c8904b48c431984c0897f)))) (q (q (ReplayFast.packedGroup 6 0x2dc0e9834b0c62190c0ec87671b5107660c786310022074400c81d3003e29641e183ed25b104ae00f8011016e006401a8fb5019e2a1c732877b213a04ac0ec840b17da3fb4136836f2c4e25ea136c97701b6273a0ecc12b003e004400c8a871cca1dec0e6907d213a398c0e781d103a60d241e18145034240ac17389b513ce393c4bb412b803e004400c8a871cca1dec0e6907d213a398c0e881d3081a0f0c0d0902b05ce279c1bd88fe816f015c10e8631039e190c18e838302560764399908d016e55b4128824f219a3d1c33c805b0402469445781cf211a18fc31c8631003248a437090b921a61204ac040b780ae18c4321838303b21ccc095801f063a00d41c280b700320b1420580eb039a41f4008801f019e0744732818f03a60f0c0d0902b00720a4c0e7908d01a608747f6806104a2093c0fd90cd1e8e20143279215248a24ac6d980f9218a094427490cd111e42aa0ecc011003e0c7401a805707060e1405b80cf031e0762095c011003e0c7401a805707060e1405b80cf031e04ac0ecc76707da075e72991da8257015c1c181d90022007c18e8035070a02dc06780d3032e0d5410e82c103ae279c503871f083a27d441a883908e621dc09581192d4609b44f6412b8e3e27d40088019039a09b44f680872d9e025479b8f2500723a9c08487fd0f9a04aa136c5a10eaa27f20ebc38303b21c4c0c7838506aa08740e6831d079e1c843928a3314de09b412883c1082a476c0d081d725da407483c81770eae411c19d907e83af130c0e781d705da3c9480f902700b6021c33c8a4f0402114c4028e9f204510566cd80872a16293c2ce8a7a8783103420589931a822782136c019117902de05b920704d90b064da8721139509b631886430e663ed40ec82c104da02041278f108583073c7d281cd1f460874008802305da3e540a08251049e3ebc788867900b6021c10088050ada3b447d441d991fe1c8449840b7839e3e940e68fa3043a18c400880230c8604ec7ca8039016e09b417681d91f6a23c439b812704a2093c7d78f110cf2016c1008805242a223c2b58fa884db073c7d281cd1f460874128824f1f5e3c44327867900b657620ecc1cf1f4a07347d1821d03b20bb408e81231f6a255c128824f1f5e3c4433c805b010e0804402856b07823ea205bc9b511f6047449e4057806a073c0088019039a007c05b899900ae033c7d18fa50442024c7884057806a02dc13689990022074400c801f00ae0b0420588fb012602147238d9b14b109b64cc8011003e1054067826d1c861dec164426d9332073c00c81cd27ae5ada05bc03503a2074c2b986f51b96372405b899d080a0f0c1f083db04d902de01a80b70dea3e9c6e48dcb0ae618e4318864303a6104c160840b144e254449d893f07ce26c4ae487e110665c6a4a8cdcb0022074400c801f14b224fa37ac573016e18e431881cf0022074400c864303a6073400f80cf031e1bd472190710ef60b042058a27069629640d083ed1336408417692d921391dee0c78e328deb15cc05b8011003e033c37a899d0582074c0e7840b0696063c3bd83e5127f0dbc4cd477b8e76102c8ed87672a6a26c237ac18f0c7218c40e7801103a6073420283df0692476ca068e3b1c7e0a7c6cd847504561a9c72b4573816e00d40e7801103a6073400f8415019e063c164840507be0d248ed940d2d6e390a20ac1cf039a3e8c7d2821f1f4d02de01a80b71b96372472482c884db266c4d886310c861ccc3908fb4816f004400f80cf0592015e0c78631039e00440e880190c86074c0e6840507be0e041e180930ece38ec71f8d9b0e660884732899b0e4226c201ace2b006a02f402b80b71c5226941ef82c0816f015c73980570ae606bc5f68035016e02c40088019082a3f84b2380f501b63cec1368094882b015c1c282c484db09b405c80bd13b624fc293841484db07341e2826d1c7638e48ed4415831e02c49038951082a16f4716457380ae00d405c80bd016e38ac0588019003e1bd4076877b032255b4afd91dd0b6e17148ed83c512a224fc2b980df1fc1254605892072406105620a956713a9105600c801f01da073c0e983f7082a20c48c3878b0e760d2c3cb8ff1049e24de07a8f4a8ef7559c4b946f5874a103449b92b51309015e205863f0c72073c0e88019003e015c07586f5056d015e2058035017a02dc71581912ada015c74191db078a28b4a858a748ae738a44ae838507062524bb4894283fb02e4058920712c9015e15e8e2907be269201ac0b71c56266401a8383070a26d44dc83c700ae32644b84057aada5da44e14035816e00d44d98057081a25c45f680db1fc1015e01a80b71c82390c8ed82c5084e428201ac1cd016e41c401a81cf210639047218e2b133218fc31c86310c86074c18e829308165674513834b00ae201492281dd2502426432c909d0ef61b8202bd33303fa07ec849867900ae165c84b84a11e7502de715863f0c7218c432181d3039a0d5405b89990ae6254420582bd13721b841b78767136a0f9c51383130eea39b24a8c0b706aa073c0e9895112e255b44d1c40d27360d2a4a8c1cd016e26cc06d81af17da3f746f48deb07fe1fb43f08a81137210148ed83e107be0f6c4e5893d136a0b9c8db46c58a063f8a2b9c0b71c56266447d8355016218c400880230c86074c0e686c5080a) (ReplayFast.packedGroup 6 0x25ac20e46a98a3e1b3a208c9652ad2271219dc9492ac226e2160c945017226da0fec33b131906861e8928480af068402b83c103fa103c205890507de104420e41fd8032007c076864300ae07f431c83c1081a1d3431f86f7039e267448d89dc83fb0684495837b131a0cec5e941a183421e4451641a180ae07f41e081a1081e355a0d0c1fd1216015c1e0897b034207f46ab805683fb015c1f683c10ece18fc31c86430ef613cc203874d0dee2fb40fe41a18816567c50540eb87ce5742068c3cb17b5015e02b80d10ece00440e8801903a60b040758791080a0f841e183a301262e82075c019003e03ac40b86a903a2073401a896507d60a4436e81a08d53073c0e88e2e8343006400f80eb0d523e4405d81a114451aa640b81cf12c202ec7d28fb305322772160c6430c721d3440b8019003e015c07581cf03a20b0415b83ef080e28b44b283cb08361046418918b2baa2632160c8170032007c02b80eb0ece0684516879107c207f60e78e6d1fe2438486d909123b60a6421096d713a106861fb89650796106c41891871285015e06885ef0ece07440e981910c0213cc0fe86210582015c1e183ef081e0b1451691d30822259202bc6a909e60fac1f3803500220064011813b02e20e2c02b859b034240820fec1fd09e706443b388fa83fb28b430f8513032217bc3b384f323b647741f580d903f913ce1d283ef081e485c16289650dba10461e5841b10661f84b3d8a5a83fb00d43b391db07ce0f141fb841b106e1f1c08181fd12d65a2c4db42c183221d9c0e881d3039a1dd43bc8291233e0f0a068c12b0c3e04ac008801f01a2033c36e87670bde1e441f591d3134618c40e8864303a613cc2e883c305821cdc4d880110046074c0e6813d0622104415c967c882310441c182c69363205c00881d10032008c0e981cd2ba25a9435482c7027a05c4188859f0b26093c1288a490a3a430c85290bf117252c2160c1d10ece004400f80cf07d6074c06886dd0bde04ac3c891d3134613cc2e883c30c7218c400c80230b4257c42cd86a505824ac435442c18022006404a863924620b044d4c51d134b429445c90be93471854008801f01a213a431880190046190c987856b08c2167c2a3935123f237a46cc80f91ca126763a18dde93371b74148499988461e6a4b9c52314b524ee1ff80db239924c606d8bd2917b073c0e881d31c7a424471f94768cb3004401186590b3604f445e81a10b3624ec31886430e6240aa45ec8bd126225cc32c497787ee4722498c6590b3626641aa88bd12620fdc4bb490586f60d8c48249998c6200440118643039a04f4b204993881a5baa4bbc93f14dd25ce2cd892b29fe29a24b5c36f06c627924b0c9db01b626124aec3831c41250e41089dc91e30c4c51f83108cb322f447886430c721d2c0e7865906aa1bd41a7465987ee19646ff8a7a8cb30fdc32186390e960f2c31881cf0022074c0e685e912ba47244a18d9314c61c4c390811913f20c5c18c8383074a26a41a985a1261219624aec3cb2a1523c645e83f712ba24bc418918711e125761b18a1b1422255e3a0953491e35384a538a10917b25ac1e688f106f622f4a85895c917b255c2cd83f711e20dec45e495792d65dcc4b049518446368a195c3f129dd07660ec839b0655250eb608418927f0f2c9c795a4923b05142bf48bd92ae47244b547fd817206620d0c1a1117a24720d0c1a10ffa27d2488c5fd1b190b0650f891113da0b04520405780ae2794505836d1209038e37980e32a4524f62ae9350927739343908e30926b120ca1648ff94021c8454448fb88120f848ed48bd91fe049c47841db8c7e18c40e881cd03b61b7c14847fd823a255a37ac1cf0032008c0e9816d2e0e05c2354c6010032007c9dc81bf081e03b232cc6a90ae75e3c79c9089044241e220ac9c52a22296a19dc0db13b90b061e38935131909b61fb81d9a99a075e8d989408343047c09189428257004400f80cf0286076a05bc3d11fe9015e02b835b06ae242a02bc8ff06c2279a01ac0110032007c01a8057016e04ac38981a103ae2a1c0678fa704a61d747d741d7816e075c0ec81d3039e0d2c01a81a100fa09b4ab6939a84db25dc12bc0dd2de62ad20ecc1d7034201f40958713016e00d40e6840d08165d344bb826d139e5bcc1ff41d7825602dc01a81cd05be095c16081d7039e004401181d30b3a05040ec83a5069616541a441d7816e008c00c81d7067605b21e0c18f0ece0fb48ed433b83a6073c4d141d7816e04ac0e681cf03a60d2496b840d03ad0b067d182e91f4d095e0d08011003202520ebcbed03ae03740e680b70256073c0e992d717da075c06f897283af3f841748fdc8343073402b81cf016e095c095821d006a006418e81a11f463e947d38f110cb20ba401781df0fee4694999929d1f56498c7db41a180ae02dc09587130022006400f80cf150e28040e68011003e033c0eb871303420b144f9877a83431c840c786390c62190c0e981cd08160af4519836f1c8641c451382ed034240820ebc18f0ece0fb43bd81d68257397409541d98022007c06793d101a504ae09580b700ae087401a8631039e00440e8864303a6073400f831d06960d240ec80cf1b963e8c7d28dc91f4e4e242a4856f0ad63e547d48f990cb637c43fb87ff234a211c999938b1f5611d42cb41d9839e)) (q (ReplayFast.packedGroup 6 0x1ffc3df8117211e0cd47a48a1521c241542149386822f0634867902d022e41fc11183351e92016c348800d0016012c7db82eb21ba3a9c3fb91a503fe03d414980ed1fdd0bae348804b1f6e045c83f818d219e088c27383351e9240b47348e6b0ff603ec50a90c705d641523fdc56b031a433c81680390f7a491444f81dd04d2435498a90e08d230cd47a486911f6e03ec86384a30df350948704691822e41fc0c690cf0446139c327902d0d224374b538ea68d230634867866b0ad6118c23084e90922431c85d858b812e238a273c11720fe07cc247d39d1e9107ce23a818d219e088c0fb805b0902122485d90c703e60034005804b274e3edc13887f7234a07fc14980ed123509c68168ea703ba437427390d483e739a47358da121aa07cc13482711f6e22fc274862928d65c7c26e856528b611c20f9cda121aa06348678223205a00e40fb8e691cd6227c3fb87fb234a22dc0ff829303e6436448d899d091e130c314845e83e71a4437c846b0c56162c4dc4117831a433c7348e6b0cde0914a078fb703e611d4a2f8565056a3d2424090bb022e516c5ad80f51fdd0ad623a809a83e709140c690cf03e608a47a484ab013507ce028866f048a07c473481f312161084a078fb728c243740c690cf205a0ad47a4833589564cb215ac64b066a0ad4a43433582ee0e3c19a9054933f19e4339908f21b201ec11e91c691c714147f747a5a622423a32ac50721b106e607681b92e45123e247831a8c474c4485d44a581f23fba0c6c18d1fde19842528f491d7e12b445689d08a83142c86c44a5831a3fbc03e80f51f6e514c5aa4493a1761414863418d831a01cc847849320fe09240e1c4a90d5906360e1907f031a3d24bbf8fb7094a03ec86344a58492129435641c383864d6484741c38a8242ec24c81c3218d15060c68f49044219847348e6b0386431ca2984a51f6e150486a81dd0fee4694a4582930a5e03b4309800d137115062529248892706347a48221005e1984005807120aa12a4997932908c240b486e854902ee0b9e08494028387025c867818d1e9208840e18251213e0b9c23a847f2176238ca41932f0b2615e486c902d2bea4152173c097219e06347a481c304a2427c2a08221005e016c04687bd0f7649148d2944721ba0b9c81693af092642ec8d7948b01461e92173c097219e070c128909f031a3d24017805b0442150404687bd248a0b9c0ef86230caa233c86a8293268a42ec28189da8a8305f4997902c8387025c86781c30926150485d47a58526140c7db90d928e64cfc86a4541812e433c33084ef8a064a3c86c41c3812e433c0c68f490442070c3308e691cd6267c07d8fb70096028c277846108be009c27085410ba61e9447190bb235e1fdc997856b205a09be75390dc8387198423f94392175063603482532801025e4f38fb7009606347a48069038611d404b41c380d2012c11186790c9e1a84457942b2176125404a418d93ce3edc051818d21aa088c32780d91cce00bc2449581038622c44578293248a469444f81df04de09aca428503217601d496749e793ce03ec7a449e780d212ac0228097812e093c84f89e5a61e27863ae90dc93b74cfc86c430d8ada06a2003c21d13b640b400390dd2b0e527c18682fd213e4f7c094c2311e91001e01d86730c9a10bc38f87150e421d74446909f038e001c8478129242641540bb922d1e91276ea37949921ba0c143ae909e93ab4ef486c909f047e08b483f80431dc6435425584b1215a431c262875d21ba51bca10830d05fa40b49ef803b04d24f9c908899c93a3436428590ba939f03ec3178fb7139733d481649c387da5ce24dcc45f08c226de27284d90aba174a2d1c5d328b6184c2d1400f801e002c0b849b582120c9c0bc81569367010ca1849b18d0e56ba347c0030d1d066e2f1819a934708c475b499d8c924d7245cc4831171253e020940c87830f04603466d880a253a121c2430cd90cce12983328e5717e439541e18cb607824cdc13517191ad627186b493331b54aed449b89364ea24c2c0031b3d25ee0018e7e92e3000c74343f987f23bca388d6c90e2125ae3b394bc87430e6c1d0496187c251f24a4d5552bd125161f28a8c9217000cafc4237800608da482c3ed23a61b7406682a128de570247dc3f52e2a5bdc418481787da57cca8947798c2253e444a46f7aaca0e320bacdc70c19008e3b38c4e8033190c31c874b21c2073c84880190046103c205817520ae0ca43a08a1089e7205c86d842300ae1e5219dc505216d04ae3cd951280af015c09586f685834744847412b85820f041f680570a3e266409542c192ca13cc0e8876711f6241420781d303220f0c1f58035078a1de42ee833b0582558c0cf42c18bba59c4160490592ca242c3bc8905128e2632482c90b0ef207440e680b1017602e44a189051309250e1e583f51baa106c07b963c921713cc516490592e20fac4cd48fb89e6015c47d9765058923ee4b2877909e625cc516877b8bba0f2cba5477980ae1bde31c86430c6218fcb1244f38dee0f0420384f28257481c31f863102565364af986e28def13cc3b382bb057a004400f80cf07c2101c8ed86390c62073c0e68e391b9238a435395b889e713cc4c684f30dee27745f680db08463fc237bc4f317da0f843b391db03fa37a2354c7c70d5104aea89812a8d9f) (q (ReplayFast.packedGroup 6 0x6e484f81fb20fe0944a3d90c703fe4364115943913fd092e14682c2845703d4847867f04420144856865b0062071c217865d0cbe435486e896f098a1ac441f884310921e8445b87ad0d961c640ef41ff8372427c07a908f03f641fca3d90c704a2088402890ad0d0e4f8c94790d50d5a18ac4b7849d107e39f485d41fb8372427c331824b287242ec0dc909f0496198ca3d84ef218d06e607a908f00b6014485680311cce0894115907f03f606e44028809242a1efc427808d02fa05ec8169055021a4c0c91b90bb21ba4ab432b9287268212ec2ef854b1be907ee115907f00a242b423a847b21761a2cad741b981ea423c112805b00a242b401881fb107e212442587c1011a05ec0dc9055260642ec956857926a907ee0ff90bb03f64c0c82a41fb845641fc07a908f044a016c02890ad0646509c0fd867f0526436499f90d503ca5dfc7db41ff845641fc07a908f044a01448568e691cd6229ca45933320aa0a4c18e829710a21f040ff902d009a043491b90dd0cae4d042a4814105f60c2c07481b9845641fc07a908f044a016c03e8b55060612bc4d840e980e206e4074429781ea423c112948b0526229c956829721aa4cfc434429780a242b40188e670ca65e1c94385350bbe21fa115c0f5211e089402d8051215a00c4733865b045618bc81682b50f7a1eec90a9245234a212ca258ebb1cea077ca2385df05c20b9417590c7052e126485d948b26664ab412d83210a6a12ec4154297a1ba197c1348051215a512c2618ebb1096469407a908f0cb6071c2178e671fde0c0c9a390d503ca09ac3618fb72e3e48f485d868529164ab43d082970a6a20b43824303a11e436448d943e85d70144856944b098603ec4b78fb721aa011c42084a4856b03d4847805b00a242b4115862f205a08941aa803100fa112c82a810d260642ec15a90c716aa273c00886f51da215e442692ac856b0144856865b095e090c0ef944705be43748d5856f2ad5090e3ff8847280a512a115c051215a11d424286f9218d03d612080f483ff11ec921418da77a436207ad43b218e03d47f99435031903d607a90c7055a19520f9d0c7031b238c85d40f5a6b23fba028c051031a433a04bc2531e91014607a805109563d22028c051012e4cbc8674097812e423c0f990bb0456431c2828fef00e607fa115c4a301e9025e07a807d045641fc2518096845708ac028866f048a4aba115c0f508ea014484f822b20fe090c7db82852aee2782121c0fb0946431a0ffc1f3217603d40ff90d9055a128c86385051fde03ec9678fb683ff07cc85d80f509461f620f9c49101e9077610e91c681eb01449d790dd0eba014407a97bd20fd03d684f80f503ba08f484741dda13e03d41278f4900b619e412181f300a2013c7348e6b0ada4214a7890d5012e07fc27484d909ca04440868fb70b4641540ee94732176189c3fb424381ea01447348e6b049e3d2424084892176431c2b681ff210a044426c84e50b4503d604d8f4901ea423c12184810c45090e07a908f039e07cc02893af21ba013c2b6908508c253c462a86290c5616ac2f6871f0e4a317453c8c3681eb03d404d8f4900a2013c7348e6b0ada421423086290486120424490bb218e5174238424380a2013c2b694f121aa421404d8f4900b619e40f98e691cd62b0404b81ff09d2136427281111f6e168c0ee90bb0fee189c0869054812f431c04b8b5481eb026c7a48051002e03d485d807516aa07fe027856d0eb6421409e830309d213940d540f5802e016c33c802f03e601449d790dd0c961204560858b218e03d47f7807120aa189c3fb947f0eb503d607a8fb709d214aa0f9c051043a0ad484f81f320fe08bc1118f490486423a0f9c66f255d01460c690cf00a2427c0ff81f3056b0874118822d044e3d2483f89b3211d07ce028909f031a433c4f081ff03e642ec028909f031a433c816930f0ad63d24a2f848124861fe483f41ff83e642ec0ff8051213e0634867902d08ea12ac7a4823124861ef43df9245116649dc3ae907f21ba43842b586a10c924354143931483e7014484f818d219e12440f9907f28be15ac4f04271af5241520f9c051213e063486781f313ca3d220f9c1ff00a2427c0c690cf04e2423c0f9822a84e3124498841ff80a2427c0c690cf205a39a433b86790ce642ec84790d909221a3c9788e25277a0ab483f90550af23d24912927700b205dc084831d1bd901460c690cf00a2045e33b899f217501467348e6b022e423c11e81ff20fe014433782830d1e08dc0f890bb00e609f47f7826f8d2615020ffc117211e08f41388f49031a433c11781ff1f6e09bc8e390d905d60ad424884a3148d0bae0c690cf047a09c47a4822f205a0bac24487d1218e49142748ea72b32437215ac117211e08f41388f4904de471c86c818d219e08bc0ff8fb726a64354358864f205a00e40e289a109fe22c492288a51d4e077c38090dd05be19acad5426f831a433c117902d00e601ec03b8fef217641542408505142a431c3de84a3248a4ca41374271808a12aca1841ff822e423c11e902d03fe43749878f4904e21fec50a80f520aa3fbc7e989d884e30634867902d05d612243e890c7248a09c20ffc117211e08f40c690cf205a3a9c3fb87cf03fe0bac15a8f4885d711d411e848121764e449b58e2526b641520ffd02d1d4e) (ReplayFast.packedGroup 6 0x25c867800708ea11e424184872176431c7a480152622172c1604015812e433c02890ad000e121c7a48483218e11e485d80150b9641fa00ac015213e001c23a8051215a025c8678479217607742438f4900de4c44847936f205a49dc3fb91a5284e09c200ac097219e01448568007090e123a003c051215a025c86780151e9200c402c90c700e6427c00387bd242a36ac71b92e3098643547db90e1051a1b943ba89e0800f025c028801501ea016425b90c71e9203e47f78075000e016c84786990075001e04b80f500a2005402c84b71e9201cc84f90ad219e268c82a85930062001c86380f91fde023407d817d1f6e1bd44e54073812e03d4028801500b212dc86390ad1e9200c400390cf022e01cc45888b3242a1efc6d58e3725c6130c86a8fb702162d52039c09700a2045c8568007261a433a02cc0151e92025c8678e691cd601ec41f8849234a1eb48708059213e0634214908f13be13f483f8293048a0b1a02cc0151e92016485d80070252025c867867700f620fc42595970af203d403985270b4a490c3ae902d0ade43720c6c23d0852515c1c893e1058d01ee04b90cf002a3d2402890ad006201ea094c097219e014400a90ad1e9200c43de921500f736ac2618073a8e2438202cc49701e900ee02c92290b26415200ac00700a242b404b90cf0c9a01cc86a8015218e131403d86a1126a4ff44578029007600f47db91a5205a41fc14282472816253c1829055213e4d8c9d1908e80f7025c86786790ce60634847407381ea01cc25890c680e701cc86c80f5093e42ec28292ab1fdd01ce02890ad1dc641fc0038097219e19cc00a90c727fa3edc98385071fdd005625880f4800f001c86a8073002a3d22039c07b211e087404b90cf1cd239ac118822f213e068c83f4015800e435407a8073002901ee04b807b219d01ce04b90cf00e6423c03dc22904463d24771907e80e7087404b90cf1cd239ac03981a3277a41fc1178f48800f03d404b90cf000e423c1148223044e3d2483f909f0086127c25888bb03e5001e07a8097219e001c83f822f1e924ef400ac49f09622342003c0f500e6087402890ad012e433c3268e69002a471c86c86b1046e01247db81e5099a210c4228847116e1f349ae86cb04d2001c0ff90ba80e7025c867909f13aa04a200ac21d012e433c7348e6b002a002c039806d00f63fbc7a490bb0462427c14181c704fa09ba0e3c28303da07c417a86290c560aa410a8267065d068e33482872b6207bc006800b06020bd410c82a90c66099c1978212821701448568097219e19340fd810b1082373483f8047171640b207ac1a3012e433c07a8f4900a242b40e39215111e1524870861f0b55077604b81dd219d068e0d190e083bb19e43d241a381ea3d2402890ad012e433c01881c7242a36ac86384c71f6e4f9c86a81dd0986223c07c8fef0346042c83f41a3a48a01448568097219e19340ef872521ba1dd40d141dd812e433c10e822f1b3a41fa0e3c0f51e92025c8678e691cd620140e3821d046208a4117909f211e41fc98890bb03fe43640ee81f7002a002ca7382830d720cba0ffce690a163fbc1558073272e08da0fdc05b00b2423c9c89054838f071c87041f7812e433c14982ad09fa423a08bc097022e433a0e3c8b100a242b404b90cf0c9a1a8433b86732176436407a8f4929063fbc07c9425218d068e90a924528963aec73a84c30a9209a498940f580a242b404b90cf01ea423c9de90d903722d747db803716324354bc8907f047e01b49bc902d1d02068c86e41b9843a026a07ac097219e03d411381b881eb03d483f81c71dc643520e3c0f520fe071c85d824721ed071e02890ad012e433c33c864d0d4222c490a81e51f6e22bc8d2948b28565b2a07ac097219e19e402890ad044603d4458930c8347068c0dcd32d213d068e04b90cf00a242b493b90e10ffe1dd44238e7881eb03d485d806f00a242b401e8097219e088c7348e6b242a49146d5889f098609a40dc88af234a071c86a86e50dde11c40fb90c725c63edc01f80d301aa029caa081a328b507de0fb849b06363fbc0308302838f025c867822300a242b4326803d248a077c44f92151d7636ac33c81c700fa10bc9f386c7099a1c6c29b82d10f921c120dcc097219e19e4028930d215903d602890ad007a025c86782230c9a03d4127909f0372213442892451016077c1ae933283734ab42bc8097219e088c02890ad01ea093c84f8679037246949ea41b9812e433c9999363063a37f482a40f580a242b401e8097219e088c03e8e6701ea431c0dc92ad03f62014a4582930586090c74441fb807a193490a92451b563aec44f84bb0bbe14d422687c90b6906e601e8223109a2144922880b113e522c13493e481eb0144856803d012e433c11183be812f06e47a48097013606e47a481fb205a010407a88bb1fde12cc250849281eb07fc83f80f5211e427c10f81b91e9207ec81680410456025c25a9309287a41520fdc0f5211e07fc83f822b012e06e47a48051215a0a5c84f821f1d02437425a865f03f622b419988d0852f06e412a8f4883ff06e47a481ff052e1a1c86c81b91e924db44ff4297812e198c353422ba882025e0dc809683ff0ccc86341fb80a242b401e80f5211e087c0dc8f4900de1a2c9819379260a415481690dd02f204242a894028373)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23944a095b513ee27bc2a985550eae05dc2464515882a1454315c5df14d5145620a8a6b086610d40c5886b10de17c42178e0a882b0fdc210859b0c4e10545218515036b03740da46278896248a311c04500de025221ec4cf087a154a2e5c59b148516d62f883e922fa00440d4444b87ee162a210c4210b3e168422583f70b1629942ac89228b5f1c946904559885e10d42f1811f188a5692225c5590895168e08c81232b1a282208bc74f022d112e21083f70b3e112c2c58a7d1316257c1e0840d0e9e0234509458b886a10c42c54559884210d4218859f0b420fdc2ac8a650b171d04b8c94e08ab311c4210454b8eb254022a0d545099913fe18f887d0afd123e2f4842f086a123a250c5e9085e10d438f8552884313fc2108a8b0a8206241ec84a10a95123e38f848f2b6515462f4842f086a52fc38f92968a9716845354541889615042f0854b0b4226222a5c2370b4225622a0c43508661544435882911a623ac2a083930a9515461cf83990a82234c8c3854b89de112c2cf94e1131515062258541127247d4a6189792b9e26222a0c2370b42530c4ac442189fe10d42188a350b3e16845148a250e8210842f0871f0afa0e6490587708a6f18042f8862089ff28bc279844b131d13ce2cf8a3a89df08dc4b341b5886210cc8d081b489cf248c4af84cd86f624ba252c18b086a10cc6ee84a48937062c21a843309351056bab87ef24121052259ca6b026e280a252c87d0829128621a84330bc221acb85449ba77606ca24cc435086621b43d98493886210cc06e850e891f52cc3f14471885e10d438f85e1252e4c2a181c18b086a10c421987cb0605112e2cf844b0892248a210c5e10841112621a84310e8211242be444d885e0eac38983b3023252b44b3444b8b3e29dc20a8449a412239ca7b44398e3e17842a94421885e10d4219871f2966221a20ac435086205342bf430390fa0c0a208c08506e2061a1fcc3db25510efe8fe82b6876715642d6855a875f037c06e8be0872f0b9457343438c22555c8c2433dabe21cbcb0d4335a2563e1c112910a865f35846bb431585a60c52191c4d9262e495a079c2e50b5e03ca190c2e1241e068218fc433086a1f2a182c5ad06071d042be430187965b9217dc6d1039d0bd61b1836906ba2be2175c5ef0f0909ce023827302790b9e30081f3037d073601e81cc85cb100428f8dbe85c3176453f42d18f3a4322160c3ed2dd90ad61e4974a852f04cc68340af84c602ba14ac02702760504060941285230fa40d54283875e477a138c27105062a5c0938b24850704740918b9a84e32dec57d811f1a0500460088cf484df0044707426b8022363a121c0111bf508f60088e08846f004421c400180220002117c011089108ae0088aba83ff00444a241fd802229e20fdc0112e6907de008896a83e7004452a41ed80221ba20f2c011146d07760088a3083b700445024165802205920e9c01113d5074600889ba827f004409f41cf80221912013c011004d073675d865b2831071e031933a834716dc0df403980720b9a0c6c3c72e9504a6200919c822f1d14003410b87ce1cda07dc21f221503d689590fb044643b204bc9af2362439c11490f2811b1d0c003405786f2361a01ac51f2191007e3a080068033119c79f401180ae2a240088397079a0f641eb8a2d12ca271415d917f13ba206c52d401180ae2a2404b8a83002228b432c85f1003e06a408c801922fe296c2f288a31402573c4958e1114d1006602b809715060044516801f058a00d450b8a2d07e219640c78a890f2a39bc1b191c923b629a42cd8018803f196431f86310c8607341f283e9140223fc39986e1006a2714730907d21a6285c13586cf07e20232008c0570c620044321801f01ea0f6c1ef83dd11fe1ccc4b280cf138a02e47da40f580ae18fc31c86310c8603ec0c883b302160aec73881fd01e9042e0c7863f0c6200440e6801f0dc2033c4e289171b9103ee0e780fb23b6283c71f81171c86042c10f8a17135a0afc01a4117885239ba085c31d039e38fc31c86431c860c943a68e6a81f718fc31c8631039e190c21084050812101c2798a171ce226340fe89dd03160ffc7ef8fe1052a0fe204bc0570c7e18c40e780fb145a042c04b818f07be45fc3708035138a285c45e811723b6108c210840921425b5c4c6832325e5045e1fe8a0f1b1239bc72d826b0852390c192831f2595025e07d8a2d00ae2a242ed81cf03a2074c0e68965022e04a415f82bb135a27740c680b105221afc20088bd0ee607e44698a172316461c20283ff0f16263439d80970695063695b86a90fc904a64b28011003e033c4e280b91b92372c8ed84231f71045e4b2818901f628b402b863f0c62073c00881cd003e10941ed83dd14021b840678035138a104450b80b90fbe0b347d88fa31f4e3e941358321104d042e4b9863100ae18fc36f8a890bb607440e6810b07be22f43078897113646443e3841505760a444ee80b10206100414c904c8217296c5448965085a27141ee81da81f7015c54485db0049025e214809681eb37a46f591da812f073c008819123b617147508971037e0884a068dc2811b0b34945407b9fe224dc7dc40738bf21e12032c1e914d901661a1833d078501460e6802704c6269ca0e82168077131c23b944b264a019200ac10900be1e7a003c051215a) (ReplayFast.packedGroup 6 0x134e248908489a3180c5338409240e5504267c011037d10e621c8988894b10d4219818b27e9126e21884330a1d124e2aa88711191123628f85408897103c0ee81ba882b178428a439f885e10d421985d709350c7e496831f12cd0e6621a84330c1a0e7c44a839910d50c7e2468151029a06d420a8579063e112c0a28a2512fa283420681bb092628d42ed842f086a10c421993f51c8a392c2488b5a89270fb4aa081db00ea124a250c5db09331ebc8fa439f886a10cc0ba839f27e90c7e0a2814d063e4f0c4c7431f886210cc06c851f063e1842249c42f086215b4851448f88120f7c0c7951319e2536414082c30786043c0ee448d836a10c421a857f24122264059448b8e821282231c1d126cd11363cc8154836b06d4542444987be102411e442187da17f45858911009e15d42318667138510562a48579036a16920d1c40903464f1218fc8630a1d0c0ebc6889710e210e20ebc12309cd06d618f848b089a06d41818421129a13fc21989390932552c44080d90f66596a0dac4150bda11340eb84ff036a10842178435046e4f1408c84491302155447b862710e911262268448882b113424581d709fe06d4246848f082a254c11b8987094a246220ac44d091613fc0da842f086a10540c5849310b6217c43d8873093217c49e281190aa9126627f8435086224e448e97888927075c27f842f0866124a20ac44d03ae13fc2178433082a216c249c4d1016252444b3448f89fe10bc2198a6112da524411b80b1132a13440c5841510b5123624581d709fe0eac38988110d7e06d42178435086210cc2a9886f10ea21ec20a88610afe062c26781452f12261a226c1d709fe10c4219844d10de230c28780d92a96124c4c7444d836a178427f844d151511260c5849903af108428e8a4a836b06d453b81d7091e123426984491311134eae784d3086a10c43a0858b0afa100c43d88f712f223141ba953089a75244210842f09a61e444089353215d134e2248994891f123418f81b512be112449c448d863e13bc0ebc31f036a075c21a8431144a28a44a587410afa21ec462848d12fa573c4f4848f07de0f0451a8721121a12861ba8760891f075c0da858b145112360da81d7089228a218fc1d7145e0c7c2458741086a10c42be88850fea263c0d8892c863f122c0c481b52f12051418f85e914762a2a245c1b514ed105621a8414887b1e440a14415886621aa0dac1b50b3610bc20a8551091a10f4529891909162154438843914c214345d283ab12a64f143898119076510f62468551036a166c2178433087a247c245885510ba123c4ac94910162134426985e50d7e2044538448f885e10cc05d85e709a110f62a881b5085e10d421e85df091e21d42aa8119295a18e4250850c8c7310e44b6448f891a15440da842f08662164430848b09a202c405d949111e512362a88415036a166c210842f086628e44898a3d0bbe10f4528848f0872253443a848d292110f62ef81b5085e10d4219881107561afc389843c8aa3108420a851d0a3228e220ac59b14d610542a884150a1a2a2c43c87e9082a06d43c88143125a16344e3450d8bc606d421784350aaa154c08f8713075624ca20ac415036a1084479894d0a1a122c42a8871087211344b64439885e10d421c450d8842105428e894c882b17b40da85ff0a1a105428986210f222a2a20ac50d036a17b49e28119292202c4210842f0c720ecc38983ab14a210544994639836a108443788751186216431c879114a2122c4994639836a08dc2f685ff0c4254fc24989948a1b06d42f693c5023245fc21784350bc2155443988d92e02271a0dac1d70842288428e81d70bfe06d44be956d141a14343a181bf0b971654003450d886210cc1f7840f13ae1d0c379850c89ff075c51741b5880606d2246c861016213420ebc1d707ee162c53b431f886a10c427f41d783ae166c18f4471905e0eca0ebc1d708e20fdc2c58a6b0b3629da0ebc48d03ae45fc54589c707ee55041e481190b960dec49645cb89c624b2273c7250765138e0438dda83af075c52e448d8842075c51c84e7129a45fc4de83c9031e0a7c2f6842f08620fdc2258a430b36244c51e848d06f6481caa08419023220cc43883b30e26270c27184f128b6428a273c1970842112c2e584e68c631cbc8e944e789ce28f2315c29f0ba5189e42c848a8ab34214a3597768a8306d44ca426f87d245f406081a9018e09ba28ac42f086a5334393929689cf25342ac8912891710bc218808709151236528847114790c7e246896683af0c7c28a859b0a82189c0eb840d0c55075e22583f709ce0f04ae78a7d13f617940eb91f489cf10d421984e712be20c40c485e710d5045e18e81168c5f1d3c003462b8e9e001c225874314251506225898a8a2b0c7c4c784210b4e10bc218956d0a82428c2c885148a83130c210845b0c5a18a43a68515800e1d0c246899a8937508c2aa448d925a15645354415810e10bc21881070916215c3e2431f83160fdc217843508661054246831f0be218ac435883110de247c2aa811903520f1420d431f882a0c7c2f385df12b10c7e2468415031610d4219886b063e20c443788e52b6a10bc21a891f11e6154c3ac892e891b062c21a8433091a259c2f38540891b108420a818b07ee10bc21a843108661454315886b063e126c418885310de)) (q (ReplayFast.packedGroup 6 0x168e32686788a9708c4b9b444d8e86332218cc319017a02ec5b34319994a02e45cf426d8f6e0ffa0f2c6fb12fe430a0ecc36920b9012e0258d828237146406e86668207036c1bd8bd281ff026c7a6404b8096113408d96a115de040c1fb80ff165e064430081d915b65c5441988370fc246443e395c9153a079441e8c911602036407294cd166e168423186fd164d076607f8b2f04d245fc54e85e907ee2484b8d8df72b9620c4328918703b103fe07f8103a31e2aca07fc8c115b60fdc2778aef04de2a74b3d8e1b0fbe1fa48c388df0a9646b2025c3190236012c1fb80ff0d725c5207fd71b1062462c354404b889a168c18c804b023603fc081939f10661f84ae48bb0820718040c881e5107a324406c80e52e3620dc3e38413020602c42318d1b04da35ea081c1030a261e5429b40ff898627041fb80ff16ce13344188833230e4644ad191ad0ca207663c695010dda1bc49ae87030d0903fe1fb86010322079441e8c9119160364072836d03b2250465688370b42118c3e38ca10162021c28e80fe8b470c642d1811a8d535bd45e843198236012c35486c722fe2ec420983190f2a39b218cc3f70bd233041e6841b2b9620cc38987e1236e046468d83e323760b4c18c46c782360fdc08d83cd083620c48c394a51a791b0e3b4925a8d53046c35483f7079a106c35cc8312316575461046a9889a012c137811b17620fdc6758d7284df17c413746938d9a1a1645b86848097046cb508ce6802b012c00a42038096080a348c04b25991a3e0258a2a8013012c004468780961eaa342c04b111119e6025888c8ce7012c452466f8096222a326c04b0f51168e6b988c1196515f61698e8e84af0fa42a0411b967a095c08d8d52883f4eac0b6411b889a2ec42be841f184219341ed959f1a7a046c218441f883e1684a7f8d7a883f552c06c80e72f120644203829f1aca193404385a3083e32ca2becbb1089a15f40c886010812552cbc495fb0152555437d897f1cbe0fe43264627823a047c68942578c4e354c2268c210afa524405882bd18de021412b4669956a3cb407f4667a39a2ad232cc61f215d189e22682371aa515d61f28540889b15d4313844c8cab17a4a6346279b065dcc2ba8d528633000c18c45a3acb246ec0b845758aea12fa277c4ef191915d659e85750c4e168c1ef8793057a47cc7a5808518dd076e07381da8ca74814448812f018607cc225464d8422346a2bfd6030e9515d66c1857515de194c6c145758afe147c2ed860f112e46442d295cf0ae915fe28f85db0afe32cc1ee864d0c1e225cab7811b9762046c69e457585ca15d2329c5db05c9193e2918d728c9b176c30788970fc2346cabf8bb08c93147c07946278c4e192459d8d51183e04cc68c864b87ea59cc4a046498c4e360c324851f132119262ed8c050c8b0f3401246439286251a313c627097d18fe21490708c4f2cf42be82bb0afa168c6c182bd196631bc28f86268c73461cada873b231658a40a2834f0416525c16c80c88c4f176c3078897113646443e39511230a5bfc6b945a38576162e659857faac22ec2249c381092515f661088f519cd0a6e201818b07fe036c12d94cb0e760a6a2bad1f5197d15563a18bf68aa7467c1e04551886e5d5433645418be241640d4804705cf103417380a323b91496097844a8a3752d4a61451586f624fa27dc3e303c60b4c47844d386f65d22267c3f707925a62259c4fb2985129628b86f32e55126e450883b02b1124e1ed82d329aa10c2246c2d30706206221cc3cd23450496b148125156910d615c890488671e443bf41578762525a092c04b0e42017c10891cf2cae237408481250f6a055c95b87a30fa110c63f688e52b6a58a4217c73b028a10da0dac5f909f1012e0da804b0bba10d4219957b1191105613181f285af150c16b439f823a0dd48e043998162046448843278812180c2678a66863f0c0c35341a587da154476181a51221032606180c9004d0c0e32f865d13850a86301853f0bee063c0de919518be05941da93828253096c094404b863e259c0da82a10bb60c0c0258327094a23da193c5db0c0655b44838327121a102453384492d92036448f8415120207b448c85230c122254461849a864f0ff421a843108664fd49ab83991c960c9c2c98e2280970c0c2ed8435086612941cf93f50bb6183444b889b10b221c42178431091a012cad689810b3a10e2246c119092610bc2188e451c9615b424895ad14790e7ebb98a2e8607176c181849913f50c0e18195cf14c90a8618f8a77036a259c150839f09a224544c7439f92ce0a840da839f132a100c246439f885e10c430184090096112453381bf023229c4008839f240a39142698e4a854306d44b384b3146a24cc1508a610bb21502150c3f70a2a29c415081371412250441c88770c2214942ce8a5085430a842ce89cd14a2146c6eb45158bf6168c24944b3836a259c28a8a2f0a3e154c2a48611114220ec0ac84b28aa7184408c889710e2154c481891e8aa710bc21a85d70aa9154602793af29e2270a2a0c37b07311456aa089668a1f0f1c1fb841b0a1b20e427fc8770165124e21784350bae124a277c7b311d22082273c53f0bee167439795f1026e578c9a98576834b57dc4e1404b8c0610bc2188a670812069405181bf0456012c2c990a288e30f1c39284710831) (q (ReplayFast.packedGroup 6 0xfa40d445d58da61726a3289c285eb175417a85c88bab0bd42ea45f782d2058401345d586f60dbc57b45c996120dd4677458b86d231022abc5992af21724b11455385a60d4a2a5c6db0daa073a148c291004d143e1fb894089ff152c19a44d5895212bc27b4105820a1842259c71f0aad0e5e001963a86af1e3437994a719890b962009760818f030406342a18c22555c083429589fe23aa148c9a726e1031e0638164847b030438042078db21cda079c0f304f6175414880b1080638620bac3e90b72151414881a9018e05020afc06f163d03ce079917f02be05d4ae786d10c1a228441d97732ade4e7c0c78ab915561d9c8dd8649154d05d60af917f02ea143c5f4852309a505d65588aa90bb21c6a0afd17f031e2ab460085d914fe55bc44c8bf308e6057cb6381750ece550490391bb023204b40608bd92dc6009cbb18bbd02d2081c39d8383069d05d68bf8c010bb255bc5f9818f0c0e1e5c73791bb0c922f620afd17f1802176453f889908e6225c8c88aad0a462f941ba91f51816550408c96a317fe167490380b12a8204645f28c030e4a1352079c0f32ada180c8bf83e9031e14fc2fb95cf025e1b04150823d2ae606a414a8001076a01d42e98599098218ec319874c81e703cc0ba815f2d8e135c8bf956d2ee6180c1729207016203040b281bd01b20d5c28f955886af5e341708b2c85cb35bcab78b1682bf55b4301860707160b940af87972bbe2c1a172c38b0c0e1db41e687972bbe12cc57f417581e655b430382e506ae55f4384817486af0b7c1c5879721420db41ab8b1685cb0b7c3b687970d0903ce079956d22fe181cae786c107161c2428f858b0b3a18e41ba8529212903ceab6917f072e0b94abe87090a3e184444a9187294e348c0798cc4872f55b48bf86070af21db42ed87970b5611d42a996c70e12147c1cb90c9092e128c25784b1217a42bc8688f4b0cee565c04293ec8aa7181c3cb838b0aa5057eaa092072afa33ec1ff80c10e12057a172cd6f2ade34b20bac2df0c0645fc0ba9541240e33ec1ff80c102bf057c37b41759ade0f1c1fb871b05ca0db40ba42e585ca2baa38dc3c70a465d2a387c09524fe01a40de43b187625b244d347098c06103c8ca81bf02be077237bc0ed03791b462eb85d918291a163908d7089ab175c303879b2a32544c44b86bf09a918fe1b494b88c7345fc58d84ef15cd0a8636082a08b1733dc2778cb88aa71cd42a98d231a4a33bc69685231c0d154e2a994a719ee1a1467c4553a5c2466a14ec6b50db21c2214dc6f3053a20820e8c1730896012c0a18bb10aa6227430381d10dbe0a6c59e89971af5112e02582cb0f22360422581730b15112e16582bb00960b2c3c881731b021e445d8844b0bba183c44a918712fe1e342008ce68aa72ec459e95bf1a350a6e5d880bb1ae505ce025957d2a8217f41659203031e0f843b3855302e654dca47866505363374396838d080a37949ff932126c24c8cab5810f0e0e08641a9429b80960b2c0b983e107461c3a0b9c553009655041658791053605cc59d8c6d19620df409994990c7e34620b9c173009655042fe82cb24061e4414d870f0da2101c08c86f703a2308459e8c6f2dc618e43ea463f83aa18fa31cc4290c711bde14d82cb009617f490180b10c22226c3e38b3d230a31ba368c0b118422cf46738c6f010a036a14dc2cb057a0b2c02585530bfa480c0b987670da2030c3878405070a1bdc6598c211a36339c1e7829a8def0e14202818f03fe0fe41038267276e18ec319874a8da305cc165804b0f2217f490180b103a2308449d8ce687ff005c005814081b70ffc06d96f28c9f05dc81944eb89b614b2247c04125f9079610482c283a3193c6c0417380961d9c2fe82cb08124f14abe920307c205cc06186d12b9e07440f28cf10856123c37b41e585961b44ae7804b2afa154c0b983e10e5607d42fe920301864f140e8812f046e112c27581e48897147c6c041e5885242540f281dd08960af4ab2806b00ee1d3c5aa8c29210e0c9462444eb8596012c0b985fd24064f1411b84eb24ca270a368c2cb05e308dc2d241738aa6012c3b385fd05961024901818f07c20b04b0893c3014a252402c83c307f20cc417882bd02e654146148c6e8aa70b2c8bf82bb05e3339c2778d728597354c1658c2101ba1c6c5e942cb9aa61b4402583f7059632cc2a983c9176202e4b469715099e34f4418883719ce10348c387c7167a1e34a808bdb2e661cec68d808512ba31ba165c1910ece0fac8e9917f0e262ec41e5875b0e5e346c1b7815916e620cc4bf881d081e09741e182cb05e2047459e475b9af62cf438cc37b2c165692367c7250ec9154e36886cf009645fc2a946d18d9e012c6a98d730e322ec405d85e707ee2494368439b87360be238cc71b0e3237646104751881a0f02399c40f07811c6e1bd8b3c8e330f04206870f8e9e1b2c003470590260ffa238c36d024611c2381c2d905111c0606380268dfb147c3bd40098fa6002237cc79b102d1bd629686e98f36432236fc5dd0bb22e7a367cc670a3e1b3a368ca9d19d62cba367cd5309a62cf2366c7431a4d1b2e3a18d3c8d8f0b341ae82f88d731d0c62446a9868a1c3c3a8464d8de21bb432646858a4626fa0cfc3d1033d03ce29180f28cf33874960431981aa0c647dc464d8d0a4d72002c7d30009) (ReplayFast.packedGroup 6 0x190c103926b19d9081e321802d1905080e05e8b4683ef2b7ca888b42826304c409c802683a30dd46d641b38a2e17640d9860d112a462c32483af0ded06ce00484d1005a18444b4818d96ea5584641418b87920f346554149809e1c6a0a3c53f040d018e1f3833c80bf018c02f412187a20e7a08bc30b072d042620283f881e715e408b40e1805a074206bc4950c4502d6205895c80bf1a0c101402b87da07da004c51f06ae00ac00482e50da6017c05a83f501e65dcc3688c84816b2f745f1926b01e62f2a02fcaf51ba62a9a004c00909a600aa004c0090056035c1fa818b06ae2bac47e85d9031a183cb02972b25122b8c44a88970cf61cf4273918b10ba21c457681b300be12ec22185390f9500ce2ee85d916e100262bc83570056035c26983f515d623f454985d92512183cb028895112e22848c587e1107606cc8bc9721125e042402f89b5006602d400440d780560d5c17284d3154d00ae1ab8ccf0056335c935844480570d5c57382e517b2100c66785d90c1e22548c581b3028e052444c8473112e4cf4826867b0fd6274c2bc873d094a2dbc2ad8cb906ea21c442e818b0bb212ec07086ed08861f2c29e87a70d0e19bc0908447030e00ac06b455b86ae0b9466784a516de2f6420185d9267a1cf4573860f112e21744388895231606cc0a38149209a19ec3f589d309ce3344221c5d901c21bb422194e901ae1afc05889c312221c4c08c855a894b176430788970fc25614222c0f318f10d5e25284d305ca0d5c2ec88f51801110e22284430b45129632782e511ea129455846d18792182e1bd977085cb0b94305864909a62baa305c2e501e6182c2ec86d109a60b92368c2b51599182e17284a58bb21292172c2e5199e03ccab38c9685cb17643058895230e55b417246c3823e33e2327cae71636190e2ec8357880236fa172c2e506ad155ea538ad083eb07d4026804912210c0e397857685ff10a437a42fd880a36da115c09d205d087e04e902a84370c0c352402d81e60aec01640e99f0a41ac0bb9042805b03a4077802d043d03a607480f30e564e6453340e9805a0bfc10d847501e61cac016822b09860f74303840914ce147c86480e908550b46327905e81d31024301819107ba09a4b258e6f037e55b4a9980e9071a5784485924b148a395210dc51f0c0e14bc10d426d88ae12da115c51f0c0e14b410dc02d219108563ab916c84271014361402d81e60aec01641b5aade34da0b0c725183900b60da802d0e5603cc3038429084608ac0b080ef0c065b24ab682130c8505862968edf08520f7410a87930c8650d40b084b10bf21b7425784a325de09f414291ff0b8617441a2855682c31b7403b81610436498406584572cd247fc2e186d0842b14b421487930dba474c2fc8643042a57ac2ce84af2ad64bbc17e828505a21744b11422b836a181c2968edf01e61cac13680ef26fe1e4c2fc822a8da3174425886d08c8712c42578624864b2a3c56594bf15850c3eab78c46836b00b423a872b01e6181c39680ef0c0610249cc95fb2c9606fcab680ab2a6610a418782251852190c14381b50f250c3e2bc851f212a421c2c985952162001c192830e8e5b1cb407946af8b6e4c72136ca6704da024c8bf86ae84db147c13646af8bb224545e046438a462ccc32196511a6d15a68438f1b2129159631686ae8127177448a8b44805b0a7c39580f30c0e10a421186ad0a5e147c84a874d01de4dfc30196c9037e55b404995331e82421c11585ab0b2616542b285692162001c4d2802d20491d3630380f30a5e1cb628f8a67075e3f92395c2bf01e51c6e94893af0f0913feada8aa6866b037433442ff81de087e1d78ff081f70bfc07d82271e4103ee83c821f211103d607a80fb044e08b48734229866a13fc7b6822921f51c0683b8701045a087c8804701a23a088c87a40fb81f643ca115c4090c0606440df822b0156163a37bcab517c11bd685f9095044e421a374c64917c1089684a8f41044a421a136cbc704da30c2373c19324711b6e2ed85d9166905d629f81748da7176c2ec8ce08da318949779435000609f402c85988c87148c66f42d180060f7413e947681e75db416880f3113a1b4a148c6db21a103cebb686d101e6190c0a1851f0c22225c3f08b951a9a3564ad98b2082c305a40b082908db34c0493846d588a24202369c59d0db11b4637e864301e6181c3cd81432ee62eda321c51f0b73181c37a454d8bf207f2168c2d10b3a153432180f30da21b4c2ee86e7112e1f8456e85b88da72e442208b4a8da3153432186070da6177437388970fc2464456e86d1239e5d946a746d381e6190c28f8b912a3222548c386d28a9b0b442ce864319f2190c28f80f316f21ba467f85dd0c1e225444b87e110ba1534bb38cf68a9b17740c480bb09765b642a680d68c87147c16880f30daa1c0437b85dd0c860f2c37388970fc216745f58baf15511c0638081591062462cb098b4e8e03181c5a495510bb617645c2976516f91bde2ee818c8dd3380ca5f46d58c0e1e6c36a452989422e5a24dc49b0dcd0b4628f860705a21e6c0a1852921911b6e23c90bc8b7309ec60145438a3e1ba2103c3eb0b72150c3c08207242d1b6628f82d18c0e14bc16846d5aada0e2c17a90a08da7529cab68b868da30684ac581271a891a160c9971685230a4406280268c73)))) (q (q (ReplayFast.packedGroup 6 0x20cc41391910edd19ce37686f10ce501e603c816c8d2f043495346898b72220c9494687801604ea342c57b03051a0e1bd950a8c9f100c3a0878286c70d8c3a1864e8cdf0e9c71a464fac9a24ba321c38105a65b6c353959b0d1219b231ec74f1a76001a1cac3950f71185e1f3953a85af1ca416b41d384ca08340e941f587da17f4a8b81f482af0edc0ab45afaad649720e5c5350b5d07260e481cb104d16b6310859f0a55134e06f80dd154d133e3a091bd2416530a259c3a3058512562f787910c41110ea559189036d0ea629a84b286d74a841a5435faada28ea08dd4910162046a131c26306be4902131cabd06d62bda103c3a904c6584205fd1e32f0102f659f8207092a02f415d80bf16662a8457988110d7e110c4328c8c888702ec2f394c084331bec7f540bf817a20441469490817b204435f8b3315be02f4579825b04322a841ea80be84332bcc56f82372a522ada05ecadf166620441d586650dc61adc35986ef0d7e1e441f085ef0ece02f410c8aa10886179cae24219a922063c203842b2e3e583c10c82b6892b081c24a8b2107ee2b7c59984cf23962a82267cadf09a62bcc2678b2089a72c843998ab709a6462c8c39629156a54b4ada814501b21bac39d8743162a51e416444d387ee4f6456f4495892a2bcc2778b32841308240e9449585722b2459083f71666599c67588311542462c1379613156d112654a8b1d024e2be2216c69706e64ba2103c42d040e1e4a216c155040f2ccc10384490dca2d0c56f81f70d9210b44698aa12316461c11b8ab72c5253dca5395b5028a2cf458a873b0b3610dc59c87350c2d112659982bb089110be11e917c840f081c5998b2116862cfc4608adf085e2adc137844989de2bca217cb43231e2c82103cb3316422a840b5c3f719d500861fe8747089216b49ab40138012004c01082070c0e1e6c2694021885e004c0198d491c022e8a009c42f0026081c01984950812147c308889908e6550408c85fd0e8219240108cdf1ada573cb71816b0572319224ac0330929189e2fa872f2e0512565d193dd112a461c24a82bb2d3a337a217c009006635ca009c0130066351c60c40138c4e00cc2178c1917461774009442f8066002436f8c17085e2e7a103c607040d05ae1f68767031e481c1609611000e06ec052816a889352ac0a884488c4f00240b9462391ce48248de460f87b636da217c4032ade56fc9ab90e51a6610bc686460bab0a32ba2dcc1510e8e46f22d1c3832da1156e2968e508a870e049f94319801205cc18c453d810a5a12031c2d3026e578c968838300c514e630385a48a37189c5bf8123174d145e131835689cf0b4c1c181e306225c3ca0b4415882a5742223c2b9187d11163cd82e1913a1692147d2d3162605020f5c6e7028100ce00480330c0e1e6c29190c90b52169424b84a3096212bc23a8549217a42bc7a590d10cee021499a888e83b31d140ec40338012181c22284470bfa148c170889b11321f1c2398033278a481c08c852d0b521694932856d08ea1524ae789c3218a429414790771d7600f442487ad03c209a4a1b82c1288e07ac9e141e19cea10440f0403389ce00240b985d900260b8444a91872d3a2f8415e82e111361f1c291803289cf0b8444a91870bb200240b9969d001205cc00982bb17c1134e6e7948e88931d1ca7e44478a46111a222c5170892134c22285d90c1a226c3e38b6b286e22548c3969d16be0af45ba44458bb21114306431582321cbc18a44d38a460aec22485d90c1222548c384452d3a2dd2222c895230e225c3f08444894b1c4ca79941702325b8c5a9444980120c62222d285065f0e4ca7043198896038418c418b82a21d142c0412baafa4b4caa040258e9e007a009c4031c2d00260098025025600b456b81b516360f241fb841b10661f84ab48a990bfa063c41891872a021cec8c587670012062c2eb8b2d0a7e529c586832f0c06235c0b385d301ca039c2ce88250b310cbe58d96131561062e00981b5004a2c6c0168ad70a3e0ad2095c013036a009458d97731669009630381b5088a0094903812b2bda150a012c449002600b4303818b07ee5dcc3058025065e16746b74105810a0412224c013036a352214ac295294d111626b81b5005a004c64b9561171d081e28f8444836b1124009802d092a081cab681b4892b2e8cab08ca88893004c48a8c18824b473c469918b024909ee1eb851a802709ec009800908921c24ab088db154255f45a14449805a2b7a009c51709a6147c13d84470026112405e82e1112e217413d84d10c0e1e6ca8986bf29b51126268802d1935004e016860701aa004c05e8b80802700b406a84470c0e11240098b62889300b43b3800904f617645b58dc50c7a323c64a82b38322235c0b381090566312a223c607088b1e4caf743978c7a2d5a13dc27b072e2ada221cadf2b0a2a8213dc5d904f50fe63428cfa87eb2f543648c24873f1d5c3ba90c4872f0b841cb85230b710e5e004802d11361f1c4c1852317aa50dc1b8c2bd178d0d5e20592a8867b0e44850830b8d2e0dc497442e5aa821d9c1ef818f080a04243738cfa84f3052c1b48d8a817f561405f8278836706243f3954e80672f1ca1b8bd4801300240d9864905ca00cc103891517b90b960d986492ade331cab6827b17b9081e30184d1089235ba0d9c5170366) (ReplayFast.packedGroup 6 0x24c0984043844a010c2b4833301f5089611296750c4907b6b01826509fd059626a86ac82635bd455240938c22483c049816481cf17742ec8a98806b181c297803480f70b4438d40778af20092032c23906250176afe8796806f181c03b82b5049a07b42a484c305be00b403d82a505560ac407380e500ee01742bc840f03220a4c30385a908ea114c0988e6f215e436c848867f006e09a48dc845100ca420201bc2df059208740e690812c2a091c12281171f723d2c850902f006e05f4467413183da01742bc86070b52114c2f982df005a01ec15280e701ca01dc207819107b639bc215813105660bdcb56857685ff41ac8938179208501ee03d801300ee181c70f95ee80f7093403b805d0af20b7c016829300f60874177853908ea152422990af039a420411a8249048e4244170d0d11e96223c40184fc80f70b7c016840f00f606ea16ac2d307b60aa4625407b80f60b4c03b82df005a103c0c88e6f23764e841ed838119b901ee02e85792aaa003c0f68549098601dc16f854f05de114c857807b019e09a418a42b58a3e57ba126c05d0af21b8a03bc6070f3601dc16f82bd005901de15a82df005a0aac03b86070a5a004c70f879b08520aec56482ff0ad2093411242b580ee01742bc82df005a181c3cd879307b610a415d93c30a5a14e4ae7862705aa035416996ab21d101de303879b0c0e3b7c02e857905be00b4207819107b60ad403b80e501ce0a9452f81bf0b8216dc3c985390272116418142b58c0e3b7c02e857905be00b4207819100ee039407382a505670f6c52f8109001d01de16f802d057a10a49e182df005a0aec0f6860700ee0b4c313879280ef01742bc82df005a0aec1ed81ed05aa05c403b95cf2ea6003cb5586072d72170c3a78b93000e54ac6148743189907b602e819d8af214e202ec60700ba0024025844b05c101760f6860700ba067428f88ee833b017422783db036a038416f802d0c0e144c27580d90a5e167415e819d020a1c420cec611112e46443f0832518d20674ab495b3185506765b083d716a105960ce839680bb113c1ed82df005a1d9c2fc8a6700ba1e04098c3db081e06449af842a80bb064430182df005a113c53380e501ce04c4303805d0b5504c63b381310569017616f802d0c06103c0df80e1089e0f6c0da82df005a1d9c15984b914ce167428f847501ca130c0b285930b2a0af40148457000e0e7c25a80e10c2242947a090b1112e017434087e108d20c3c4269215250e512c323865720ee566c862830704490e7e25b971d0a3e13dc1cf90be89ff153436b81ce897312e4275ca67089d12e630382df005a14bc2898497095e184444a88c301b2144c2fc87670c06103c0c881bf0b1e165425c84bd09b614440fe86eb05561a6a187d693072e2b240cec19d023e0c3a0cec397033a0f54ab78c26889f0b7c01682cb0c0e002438480290986103c227879d0c0606fc3039635000e164c85e8681006a129629784af094611d425890d1215e3d2c6d593252b2d113e30182df005a103c3038009037e06443b385f90c2e181c3cd858f09d600d2197c5db0bba2a8a0fbc1f716650bf61ed82fc83db012c225889d0a7100b6324802c82af17742eb8baa805b330c03181ed005a004c18c8aa71c3e1de2016c02d17c22bccacf8ccd080a0b4c1c09497112a1d54676402d97c2181c0ab832f005a18c42d244459432312a197c74d094a100c44a88972316461c3f0926f0f1658a439d8145086e2db4ab48c7682af573c0c78be10ece0cbc576978d112a461c27f874302ae2b92197c32f2f1a338a0abc38102ae0422197c89517c2462c937832f07023332197d18b24de33342028508862b0a1436a41ed858a00b430382c7043a078c0f6879d05de14e484084750a92073485784530946004c5758523219107b6162802d031b181c22240638c92330c0318649031a004c579418d95e606348bf84a5112a461c44b80e107b607b431883150da20b4c1c094d519d90c56070844f16ed07b644b87e1112a461c5ba94e107262ebc671418d831a0f6c0f684a5112a225c8c387e1065e2dd42ee95690eb631fc169838129c253541c98c85062a0672252d3dd16e90cbe44a8897230e1f845ba956918fa31fc1978bae831b0f6c01683270319018e324806319a9113e2ed860d113211cc1ed80210e822db422782d3070212920f6c1ed0dbe11323add56f18ed1d365499561159900ce58280331a211d1e31a89aa8e8b02ec05c8c888e5b4b4c1ff95fe85a30b440be817b20351cae9bf97808e373cd47b681791e4d0f5e1eb94c317551c465a18aa116721c7c7aa8ade8def2a84ab08ade8d9b1d0436646f586d253ea371d5cf0a7106d619381b48dbf10241c096332ac90c9e2fd93c5064e06aa369c5cf2df91a4e62c87108ca31944349444d8e9e113400346d1a956333215ac5f905691b2e3a7800709db1d0436542b58e5e57c429f84ed2441097e12f937080c7192403183f70da25c5415a8c748da319240318413106220e48c388772a065e341658cbd0b3a219c65d40638c921b4403182b581c2147c3c3861080c71bf4369806309ae2b32031c4d70a3e5a3415a8ae50bae018c57646d18c921b42369c4d715251b46bb984d715e91b262fc86dd0c2d1ace306950711290bbe30385a8859b0b341e788330d66207417746b39062)) (q (ReplayFast.packedGroup 6 0x242ee860d112e1f84abf8021025e1bda004c00900260084031812f012600dc0598bb111ae147c06c8105057a2d7a059c021122a2d3a01bc3e10bea00844b18b6b079e0dd43a080b3112a225c44c81ff230e203c23987b10e261c5c39194e124da1d8c3c28673073a1bc435f88b1044a0bb413a40138042004c01b85dd0c1a225c45087e1107655fc0e98318806f004c01b409380422a8201bc021006e0fdc05988a11076143cb8a8a9080275d9c009809306422cca049c0210026039c24d8a94806f00845ca4009833a002407085dd0c1a225c3f0957f15ba558456c4009804200dc2eb8a9b02ae225c44c887108e61ec40044037833a183444b889910e211cc3d880370013008400484c31756048c2088375049a1c940eb96a3030e1d8433a80812e2500de07080210ded002600485388043008426b803680430bdc0d68037012600840b981b519f900860dd82f7035a00dc049801300c6008418381f50a3e48140588343057a30ca0ddc1bb07ee0b04450883b2e2a00dcae381ad0126323c20981ad006e024c0098063086a5dcc22341bb806e024c17b8063081e004c2fd830707be4f1428f9205112202c4969843b03750c1e01b8093035a33f217bc51f05ee1842182c76707f10bde01b8093035a260c5f742c1835a00dc049978d1a2906b601b81ad054314342874207977e021417b41ad894206b414a8134835b018c1038037002606b40fa8915184a147c1b88611113211cc01b834307321042103c1ad07be018c2038037002617ec04982a1278a22440a092d3278606fc2e282068543245403181ad006e306c091978d113211cc2088370835b12840d6422586ea5a8c20886a083ff1d043b088c5119a461c43d887724da18343088503060906b66ac80370026181c3cd851f102d00de01b81ad2ee62d0a0d6c3150a3e06b20fac3df0ca506b601b81ff16420f7c0fa85fb005a018c3038793060e2b8415e81ad1eba2b2a0ffd17f03eb00dc11292df005a0a8458241d387ee5c54192841a806f147c01b8413064600dc004817307ee00b4bb486b30bb22bf201bc1ff1642074c58a94a711d61fcc7ad8037156d074e0168b0507da17f403181f5156e4f140da92052afa04640b980c303a607cc2928b3883eb018c1938adf005a2c1415e8ac903aa147c0168063064e07d4303877920ee05cc160859d0a5d0b062208b38806f06d401b4207854a1b9a0ffc00902e64b7c1f685fd0ece063c031839708162ccc59087410bb2181415d86eb040e0b040ff8006872f002401b438d8682007a193c2bb08690c961e38ace825f0aec031c32500c619241cb812f0a3e37145ba412f8a3e0e5c009832500c60b7c1cf832707be04bc2fd9203019206d4324844d2aca03641c6439f872e192419280630a3e1844450883b0a1e33521cbc64915e50e36058955a86af2cf4ab68b14864f10242fd83df240a4f14448872c864b245437443238c0e1be218ccad32ac22a5218ac02d16090c3eab08c8e860f176c4aa4283857a0e32101c20305050c0e0a68c3d03623c5c29e42f783aa3cda177c741171106b697594990359096eba986fe8367096c0d942e180d605b2168d009045a3ff215bc449056a1b0a03ad2331eae01d40dd42b5823a048c5c842b38d6e1722150c955168509963798be084bf1d0435c424d86ea1b3a124c3db0c8509162f083a88407383410142398bc64cda0dac3df0369039e00980e684670f7c19342258db602f2062c0c504bd083e272832284070edc3544125a94604920ffc345056d07f60ea8373046507debb482ca83db599c62d41d38a3e175c30493931b4d07362e886d2831b0b4cace415782ae1832098c203169a2f3a03bd21f2c5d01360ca8516806b0094165402d81260b7c01680350c0e013403b82bb0ea646ec70f855a80ef00d403b80e08127004c026c03507c60b7c016825d0c0e01343c982bb01c21d4c03b8e6d06ad013615d86c88087007c0254035806a010c00986db0c1a225c8c881f6808700d4004818d006a002416f802d0c0e0af402182d30702189c2d2404380ee0c6201bc0770e9e02345884035806e010c44e854905be00b4149803505de11d422990af009a102c30782c9043a08140e690912102091c12482e080bb4a7c8da404d80ee012a01ac59d0069010e3038793006e017416f802d057a10a431382d3009a181c3c9872f05be00b402e82bd0b3a14bc28f86ad0acd00de01b86070f36010c29c4037806e14e2026c077089500de01b8043898615e4303851f006a432424b84af094612c485e90d1215e3d2c33b8031094900de16f802d057a00dc3038793085217e402180d905560ac48f182652dbe08e4614851f009a184444b87e1061e5bfcaad40438c0e1e4c2fc842905be00b415e80370086063cb98920503fe02c4098804d012504c620383db055a0a8c10781ec8127024c03e851f0541024e28f86070c22089444a918b178e04d493781308087181c3c985f908520b7c01682bd006e013428f80430126074c15693a304ca08e497788ab0d1a07f211cd5b103e218a40fe41d3880e0f6c11281e7027a5cbc1db82b727d247b40f880fa809b17e415e82d32e06013415681d2809b0b4c20383490b2a19b2021c00b0c0e147c980809300860ab49b5934d0d1a190429784b125de013437b837d121d024e30888952316) (q (ReplayFast.packedGroup 6 0x84a0fcc6292e4d058615f82bd08da07e4676879107c20e8c2268ccd0bde0eac3c8859b0bfe12542cf87430a56336c579800702c20b8a0fccc8303f20644300954b00021024b2595fb01b22dd40558189017217a4ae487c31f66372c3ef85010a3221ac66f85330bda174a0fccbe101de0ebc20196f50fda1fcc3f088eb2b922dd4a4880b11fd6199c28e8cdb0b3e53844bf41a3a0ce44740bc903e82530fd460c4113829a05445fd40638776000c1884001800208cc268823700c60cbc372852d044a4302031c063046e0aec16040638526000453380d9046655b411b86f300c60a6c09484ef03f20c1415f81a28003000408941f3885200b20d1c2ed09de0bda0b1c74106ea1c840094001846e07cc8bf80010582559c181400182c64f0c20481bf0b6e480c05181a3008e0774152800083e7058c11b8409037e0f7c9e185b72c1e08e4901416387be10240b9818f02c65ae42e285b724064f1402381f3014a0e341e1416382c608bc1784113846e0dc2000c40907be063c18796b9037e044c00083c30b7a4f12187c40907be16dc2e286e7278908e606682250a5a0aec37d80092185089628c82a0842f02cc18a41e5895a011423041158ece5d3caf88114836f1d9c1f395d1081a18040c885ef05a618ec31986b70d761d2cba795f10ba604542a3834d0aa6005c1c1821682c30f9c90b876708ea169c2ff816103225e2431084db0b1d062e169840507021d241a5820d03c905860a182fd0c42144ca9f818b18362f545fd8b4f06d205820c5c18b24de1fbc239814b06d25b3a0c5c99b192a02e4043833482c3021c1ea8dd081c70f9c3c0871303a6038c6a68d491aa6177c25d8535017a058443d818b1a56550caa3814d031230242a08b9482c3177c43791bf04720582071c0bd0b4e038c51d81b70312178c08f8225023e178c2018d0f04f20bf469e42259842306425d8e14836f28ec0db8c21169e10cc203840504ca1a245fd41b7947606dc0fac173176106de201814d0e82550c442920905fa1fd4473899b02de1d3c0db878f0a0e142c834849720c9038e51d8c1b1af61d040fa8bab0866101c2028ce301c6266a0facd6d03625bec3f68ce30fc20aec30541d38bfe16b20b0cb950232058200cc30f03a62fbc0c886010032347c3b385ef00ea33f451d97892a960eac40884950b36163c055946509b6130203acb0503ea01d468d41f586f607d420981d317de55b41c58d150032347c187859f1a1208945c1812b2a824ee462b8b40844b065c5b441f5861e07d42cd8d1a83eb2c1403ac30f03a62fbc00c8d1f1c0203cc5c1875119e50066582830f03a62fbc00c8b83046e33f41bd83cd03ea542c68d401987b207d468d81d317de0c3c1128cfd2f12051400c84cf1a2900662f48b0503ea346c00c837d187a01d443e87e12a9e0afc6474075861e074c5f785a11a121d04bc48145295d006618781d317de16846849789028a2c1400c84732d9d006618781d317de1684684954b081217a40fa8d1b160a1f8caa78087191e0aec39580750031089658281f51c02346a0fac30f03ea15241128b050eda0e645c1809d023e1cd438f90448733074c5f7956d0a9208943b6830f046e1cd417a838b0e3e44ba112c76d061e074c5f78225170608dc3ca40c187d209bc8be81a9018e03041ff80ed277108960e98bef061e55b467983fd044a33f4bc483978e86172a112cb05061e0d8449f81f483a708940e940098012320205ec00901790dc6004863c852f002414b4343801244b2197c00919a50c96004921c864700245ef43218012308a18cc0091aa90c560048b02861f002468e430780122cfa182c009194d0c0e0048cb485ef002461742ed8012318a166c00918e10b060048ce8854300246ba429580122eca13ac0091a7d08965828403044a2e0caea87ed0fc209d408f8d15052a00242cd8d1c852b346c3a083032df60af46614275801234748db96d91a3e34443c88143191e09361ea87fc844b00242018b051a3a0374aea87f123161f1c4188225049a569ca4842258012100caea918b106208945828d1d010a30f49cf8cfd295a0f7c1d1811904f233ca126d39f19f9089658282251a8e346a112c1d300123474a4894ad0f22011c0048d1f160a34742cd859f1a2a0ffc39a8d09012a1c7c0438f4683ff1ad418241f58b3634520e9ccfd160a06ee1bd8dd8836b187c25b40e581ca07ca0d6cf4b02ee40ba0cfc7690ed6073a0cec0ab0ac5018e0048063199505862f8958c82af055c5f5871f17e1055e390816082ab055463587211875055638f8725187d04ce00484be825f1e5486b40e787e2039a082c0091b09039e1e9841729de16c416640e18f3a00b2059c0090265024e9dc81bf074a583a031c00909de34d201bc00918cd00ce0048d7c805b00240aa40218de63352009c48b118a231c8c3881d2a1e1e2a004c02d0012004c187812f0042176c004864519f90086009802100120c3a010c12f00260024ab08033191e5d9c68f4013801200845c140098012004c01b85dd09321774031860d112e1f84abf819f01720aec5704037894200840048bb68027004c37e85dd0c1a225c3f0957f232200248fa8b2280270024010801309360a841974013804214a4004c009002600dc2ee860d112a225c8c387e12afe55840978556806f0a544cd40098026) (ReplayFast.packedGroup 6 0xa52081c16b07962e740c783c707921d9c0d782e3017a0c940818d31194601d48dd8cda83db0aa48f0416b82d630446a08cdb11f6584c651918b057220c40f642e3a2fe328c47d8c1082d70fdc01b816b240e55f41738d312f161d0c41891870f121ccca58416b86422e740b582e286432e741fb83730642358c28a8b28864300dc20986311a125da4190437386fe0dca1ccce0105950dfe1fb80370826328cb8a8831230e53841904373973a0fdc6518d630bc645ea19ac74105950c96acf80bc806f104c01b429785be0a5c1fb83cd064a106441891c908260b2cb7b859b18190c962098355006e0dec1bc837f0aea2b041698aaf1032249c574432381c2130c05e859b1a8e3592190c59b05950c662c385a6862335942cd8d62860f32ec61b82b9190d0c0e6808add1ab509c608c94ad04e10bee91a8b7c859b0d9467742c186222d9214ad68d1a6107760ee82a52ba2003a13ad45f2ebd056630081910bde1d9cbc48a3b10221e4431082fb09b6056210cc19704e246dc68541058e9e34bc0034009820a002410c41f385a6101422241c187b6150a0d0c5f1034e06a437f80690381066619a8018820b037406f832281a302e406840e181c209d418381052b3e0c82082c1f3060e038413a83fd006e000414a83d1023a0b0439d878b11ca1f8440e865503420664090810500a202e438983e1064a01ca160c0e1011a09d20f9c0b30031076e055856081c302cc00c80e10642076c672831883b7038419088f5006503860708293006600da070c0b30032038414a83d10582076cb4f831883b70b04059801903e61bec004956721360c0c15f837305990386059801900020c641fb8307128220c48c3839903e602cc000831901c200641e3830706da0fdc4a08831230e20d423983ed081a5504abe956d023205cc5b995010dd61cec342828f2126076c91383be873b0dd400c439990420b020f9c1f3006d0e561498032871b1034ae881bf02ba0ec21b8c7410aa90d4e2b0809c868718b4bd0433b8e8e4ce219ac7210e4a35fa197c19f144d0c5600c8bc703aa2f52188c269246a02e45cc430f8cfe4e3215bc65b03bd0ad615b82b516f108e600c811d04710bee30c858e85ef443c88b847b1ec503fe10e80fe85e31b5c17d42ed87061dda175caf311ea2ada150c33b1fd5097e24f937c83ff0dec2c541d38ada1a5a0c6c26306b22be20bbd0511e8a05dc814417f84be001a0b0d113223e131c7e040578bc2015a0a3c66b05d502b62dd93c880b30164a9040818c525b9a028c081183201446b98d47017902060288d73017a0a840408d49028e1d0451d8d7900022e8cbc4814507b603cc0038d3706820e04a6a88e50fae5a740b0853d18c901460408d49054205fc0e982a10b3e357c2cd8d6d010235240a383db017a35e438f829f031a3064a678d3705a60bf4028861f189610dc39d85912bae56d408c8a4d11ca239c43887b1076622e43af40518b2a16242c982d30b3e166cb7785ff07b60bf430f861b00a2581c8d58e85021202b42e9418d8542166c6b680811a9202f4bc4956d028a063469b41d38542166c6b681470102352405e83811a6e074c6bc818d028a052cbc48c1883a702046a482a102ff17bc3c881d2828f02046a480bd054205fc0a29789183205340a58d731a6e17fc20281ff1af217bc3c883ab2a6e19942cd89610e6e0aec0a387070e1616641a989e3069907fe05e817f0102352415081452f1230640a68d7300320bb45d194ad02320dd40ff8d5f2d461f5c8c8859b299a35b20ffc0bd0102352415081452f1230640a6859f1ae505fe00c80811a9202f415081ff0f2235e41ba82ed17460004a568c190232100cb35817f010a319415e949483ff006405e82a105e2306420182f71af207fc5d1811d07a258a43f687e1175e35b42cd8d73060b0dd4a8441ff8102352415094ad02320bc460c8403003202f41ba81ff2a1235ca0ffc2a101023524a4885ef2a6e17fc2cd81fe85ef0bc460c801905420f4cb1487ed0fe6464447594f71ae6166ca6242f180320a840408d4902b235e40008ba305db084405e41598c021254279852a810302046b9959301790206040859b0541020605e8d6d06f65a3469b83f7239235e404082ed003102061fb837b02460f1c0ac8725296e11c42718ddb106a1cfc04280810f625c4c3b242ed85c62e8c15083ed0a8230644988cdf0ece17c40c7804d809a46ecb0842e385420b8c05e837b07ee24fc17642e385c635ca176c59b1ad90b8e1e583f729c21d04476823310760de4b8a83f318ca32a415c8cde824b3184092429ba306538211cc01902462eaa11bc3e309cd08ce1fb953c846314fc2a2814082d3087420282d307b61d9c2f787912a6e2bc493c82c280a3316421b866d2e760c4c08681690bee000c11a819500a20422117c3bd021106361b4818c842f188ca80418d8e860ff438f86f529420e54462412787060632019c2c1044a08bc166803306e6085a019c1f300660aec0598126845f0b0411281f300660aec05982cd06fa049e1a19070806707cc15d80b32a3e4baca4994992816527c01684272a0a08bc1668303052a006405c8231024e00cc56393b3065d08c67cd8f9704623c3a117c2bb0166502ca49951f059a3d1484c8231219507760c882a52c120772112c2bd02c20b02109c63b27d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4640008b15156e100c0e88ac9020200dc2cf817303aa09640fb8527080a52b4a48804707be0bf404c85a103d50756a4880bd22fe2b7c05894ad023207f417e8b050b420f3c0ea85b3167107f62cf817300022adc20194ad023207de3c88b430036168459c4101817a45fc23a9491016252b40c7851d01ba07dc04d8adf162a2b24356869f011236d478f8101058600443e282d5101a07f458241f7817a45fc0e8cadf2ace08920d8c74505f5031eba180c71a963e4a046c03706160e4404d808c82db01acb55927302d9062e5ba88f5169d05ae34c868d00ad05a6132814d12fd051e265966282434a440a3845e823700dc14890ae820b119c01b40f381e60df41bc8367161103ce0ff8f4e818f03e407b8f12811b0bdcaa68f5f08fe4432045c08b006d01d60b08fbb098a3efa02bc4b7135200da009c3750e82004a01bc03701c202342cd80e1011a17ac063954b2f121804204805700ea2e7408280f3236e046408d83db053e04840ee8d6a824310240c8855f0d25046e00c8075173a015c07991b7023a2ca2082c0e1018e05646b4805700ea2e7419b8d5e811b038404680c681e7038406381591ad1031e07080f30f222ca40638c11024204140a1859b0235041603a8b9d1822038407988110d7e0414651813787aa02e43829514824303840798791018e015c03a8b9d04e25b6412681370605041607080f30f22031c02b8075173a0414138824d024204de0a18c9f15ba321a082cb29018e304403a8b9d020a048408e83231a01048602b8075173a5b641268cd90576327208dc075173a100c1918d011aba0474182410581e603843c88b29018e304402b8075173a050c07e8403020a04746a38d04820b01d45ce824d190e0c1465040f39652015c03a8b9d01e619546b440f3818e01d45ce80570432304407080dd29961d042cd8d04818f031c608805701c203cc3c8810500ea2e7405e8b25028650a456a4105880603841d5872910221e4402b8075173a358c08f858d0336193c13c8d31020a050c178818b19410416070807505820aec15f816918b503ce0638c1100ea2e746b480f3092634c2079c075173a35a41ec959f294e479c59240c79822031c17e8075173a124c07087911656351c2cd8d66818f03f4082405781c2015c5fc81591821015e079811b18222ca406387df23161f8407081b10b36015c682411b81e62ca406387e100ea2e7408d94ff181a015c681411b81e62ca406387e11a16015c60940f381c2180407981210c4217ac08d412181c22ca4bc481450fc611cc03a8b9d024255b42cd8d3106d2358c08f818282431f7c43d80e100965e240a29543024217ac6b1412181c21f7c02587412f12051443d85810a66041400383410686461cb4e815d053e03cc30084092d92552c0c880750ba6046c0558027024235ac25e845905761b8427b82432c2a36ec0e0833a82431024aa580ab0322336c2608427254503ce070861f01c21f7c0638b292f1205143f488df0fc611cc43d918700ea2e7408d859b020a012c079858305fa1d0468580070b0214f41a3853b235a568c936969d21221c74358867d0d21046e070808daf12169cab68595011a34c2063c11b0fc61ec440f847301c201d45ce80c7026e0eac38981d1147634c4697816b06ba04841968b2683a303843f184730236031c09b83ab0e261ec43ef918706be05ac0e894f7164d074608d80e10fc611cc06381370f620eac389835f02d61f7c8c581b11ac905ae557848b181d04de0708075173a2cac6b381d1028a0534bc48c1282371fa446f80e100ea2e7408d8791239e35a208dc2df01fa01d404e80e104e240ba07ec59b01c1031e3f488df00ea473c5ce40c18f22038203acb29018200dc070800107be01d42fd80c70236304c3c8953f0746543407e85a68237031c08d803701c201d42ff80b71ad1031e063813700ea45fc65184032baa358c27a87ec826f03842cd811b9a8e05ca07ec0370002573c5f3807522fe2f3404d8ac7040d031e01b80011821030603a803701c245fc0008d31020a17fc2cd80b701822f345578c13181a1d0c1b49538818334c41fd8075006e038408285ff016e166ca56811922fe09e45928ad504f62caa05bc7912a7e125203ac075006f00dc6a14075800230446af811b01c1015eacf84311a6100de01b9535018100de01b8c11231e030201bc0c100ae01d4b508c7b081e00dc3008413037e1d0c3a08d3102ce0b2a03ac0c107ee5c542098831230e01d44ab82ca80eb55b4a538d3080af030402b8b9d22fe00dc2098057173a0fa405b80bd00ea026c0638c3706ee021407e918f17cd03f62a083891e75031e03a841300ae2e74b8d8831106e461c3e381371a6252ac1658297006e02f4137917d0162031c9dc80d901fa02146298a9f185904de01b8057173a15d44ab829680eb015c5ce83f7043a01d40b58d3105a60e0c1769417026e1c4cae585e10bca356a0b5c0bd06c259e203ac057173a02f41e680751a620d84b3b4075816e09a401b8257060e249c5f3405780ae10e46984057816e01d402b8c5b02070e0c27d4057879a0fdc01b837900ae542c18840b7816e2ca43258c10816f02dc060c1031ad102de20981f705be0fdc01b816b016e2e742f880c0816f17a405b922f164905ae2cd8036820705ac1e58b9d006e0f140818c110a82) (ReplayFast.packedGroup 6 0x593c0e041df9c4a09da052c18f07b61014169810905120294b08409384320b32041c5f10c02024a039c6ad007a1a92033c2d500a1018630f87930f360f84039403d848200f202fc3a92149016e1b68f7e807b198c1d2808320ee0944330865d0cbe1a8c314821d00b6447c89c9165220600f4a2387f7234a017c237831b201647b4030405f874a020c32e805b0cc21a8c12983ac80b747b433183a5010641dc12886610cbe1a8c3148647043a016c237831b289a0d8402f806700c23ff4806895b1fad019e87a910511520ee2030c0611efe448494e88a922d5017e402924503be019c89190f522423ff482d86b10532017c454912480cf0ba4862405b8cc60e9412886610cbe1a8c10e805b100a4914129834680b709441d286610d460874129806700b60c92033c3b31eb1016e0338f75229a016c94e867f04020d74a13831d077a418a033c067114e4ccc95c831d06ba58042ca8f2f04f641821dec5952c010ee63ac9106824b04948a04347a0ee0d841a39447064b443c88b827b1ec5020e041832504824242192c6a32849020e35194250c521a8c192831b24fa197c12886630cc2087404183b906663db47c58f731ea63de401e94470fee46946cb43b984a63e32041c0830772451c13d915c8773016c1dc911521de44dca2387f7234a4ae49999149063a15921dcc05b04f6456c88d90f10cfe511ca2487f6864b1a8c93e865d0cbe094433186610c8e087419983bd064a3e2c7c68f891ee60ee47a943258106437c86d90d7064a42021decf232006401480a827b0eb2401c4549016877300f419243ad875a44e21d9d0fd04f643fa1b6c36d227501ce03985308763187431543ada29609ec7be43a99e8209ec85843a58d4607421cfcf3d052a428a1cbc61f026d0dfe28386c486f33cf415a8f4286ef0de41bb82c1056a3d921bcd10f1ec600dc88e43779ebe096488843739eda4454160912686df0b04853436d84f60b048a640f181e2489c1a5436986d2098c14a8f7286d33de41609136868f0d1c8a78f8104f644f21b2cf4b215e09ec85e410b8c6a18a4377810a86c341dcb6a803d1edd0d1e1a39133052a3dc21a3c2c1068d05860b08b5906ca2e1a0b0c37706c22d5a0a3c2971e8101d60b0814700e90d5e1e583c916d50d061a08f40866f047c0918b48823b2eb408e83239a2e047c5c2430187020f6c16996db0d5a47c4120866c85d742bc864826321790a6e85790d1056a432213bcc4b0b2e19b209bc13704ee429c13190b284ef0ad414890a2830b021c0c24137a162429413890be824b3e1413d915281cf039c58a81252d1a2c82073c137081a049459080e1017a09dc550917f0aea0f0456f801901ce2d0a13bc12516420fdc1e5827705362cf213bc2eb024a2c841fb8137032224a407080bd09860c044188833230e4644a80878d104219ec39e86ed15e6166c13b8b3916862b74a148767003246ec56f4301824a0c0459042eb826e049459087df0fc2461c41995012a06208449796670e762cf457983551592059ca6b4277a35a568cae48650826f04dc56f8ab7024a23ec5904137956e049459096f505d6462c15c88312cce2b22092c0e1024a2cf409b8791168609dc59c861f0b420cda13bc0e1016e2a841ec91e9099e0c8c55b413781c202dc5508357156e0d8cb7a8adf0fda02e43f0880f256e50a45a18b390756204439786bf003204dc13b8af3057a2b2219bc125167a1d0400388a9066d0d5e0928b3d01c202f42f686012f12188491f852703ab041485e412583aa03840928357156d049607080b715421e445a183d91252166c0928b390032530c24988d329522c520eac0fd1672038405b8aa10bc60da455b836315be553c3ef918b03aa2ad21b4c0e106af5e24ab683971629039e1b787212ed2039c1ab41eb84ba102c8dd81ea86c702f48bf814306d20aec7368e6f156e2d0c5908aa112520d8c0928b15237600621b4c0ef09a63fc21afc09b06bd0d9e26c856286b70b4c05a8205082a5cec04893bf23250d660438f4a859b06341668c4106b630d2166c35905990d7e356832c86bb44fc8a8827b1f050d0685f803721490cb61968340868f3ddc1318f8086833cf47a182711e7d0cde0e8810521610cb619690a704f642ca196c297006e428a192c1c50cfe0184358880510161a3ca0340ed81de03b4038978880ef0d0c03b4323828a5e22190c8f92ea6107a188c15101be2f5a187d41127a6367490d4307a0ee4afc79b80f91fb906ce1ea81b2860b0e0cb1843038c76579a17dc56b00ad0bde19a800685db008c16442e7852209c489e42e384062f1a01bc487006d022604480368107020c01b42d58a4200da160c485006d0ad62418036852f120401b429588fe00da148c47d006d09ee23d803684e311e401b426388ee00da12cc489006d080e34f803683e70ee410141b7870207ca059c1b70165093615a844880c301841874245886602ca031c3ad00c5079633081e484330ddc1b6836118650636131818d157d081e2f881a70082232a0ffc0170d0d07f647c873883ef3d0c85f80f91fcd042e90b810b0ef9040606e80df1771021e0438036816f000455b80dd020202dc2218172816f02f48bf8adf020217fc2cd80b7167209ec5a141d581ba2ada0e8c51d006d006e00d82450e3e17841c9887329b9040605e917f295a)) (q (ReplayFast.packedGroup 6 0x10ba008c0230572005c1f48011031e4d3431a94890551008e07082b9057609bc1f4818f07760ed40114017a2fe038401583ff05760ae4008820b00660e2403680bd0b42005a011c39104ba008c1e1879500b60c2c75c405b8f2a0d8a017d4e501c1005e0438f3a802303841f485f100c206ac8bf80bd00b6005c00882bb04d20a4c17a838b1e76021c2d084af05720a14017406181c20ae400b82bb00c21ab42d0802b07fe01d407083e904ba17c452b919903561b9c11e407580220ae415d80330712016c7e280cd005a4252030c0e10576004415c80330712016c1f485f100c21684186837680c30aec00882b900660e2402d801704d20a4c0178823050e0a1427b807500a100be39a8f4d02aa43ac7b4912921f200bc6dc84fc80b703841f485f10572026c2d0848f035100ce049818c805703841f494e4802f005c07082b90136079c2d08cfa802f0aec193801700560ae407080330b42108402d8077063d016e07085a107d217c40c78057036a184ca759513053a06aa019c0e1017a016c2d3808d0c3e3792015c0e1002e004415d838b05ea0c9c05e83e90bfe166c2cf85d508420ae404686ad0c3e00cc0ba812b0056166200bc0e100c2005c2d08077aad658e200bc0e100c216842cf9229002e33ea030c01105760e2c17a832700b601dc10d806080ef016c1c582f50d160186295837680b703841f484210d820482019c0e10be200cc30f81a902920dda019c0e129d63794ab54011802255f40c780110ece0fa401981eb0ade58e2019d541002100b628c8050803726144a88db480230ae48bf82bb017a1e5419e4009814a0024000802d292252b40588119016e006c008804b0066053406d8181044a1f6c04d87c71e52041c08680790186019a019c01b005a02dc0048011295a524402380a507be00040c78033057e0af402d821307460e140e88077274625d41a78c4b0ae21d2c19d826503f2018486140778df6099430f8f7e80b7012c0b7805b02261d3c2768f3280b705bc15e804b008e5e0404a825300de1bec132805b0b4e15b41cb405ba0260c448364033a95a0294000809b0d5a0b8c7c385a70c3e15b40fb8b5b00ad004600d802d014a0004008805b01361ab403b809b016e0294794814b006645fc033852b1e8100ce04d80a51b3652b4a4880470be2063c06f80d3014e00cc09a40df81361ab47a18d9b0bfe030c06f8f410b0a0ad49a88f3c81bf366c26e945a8187026c3568f4306be3cfc27482911e81016e01694910162029411280db057a000437d826521b600b415e801b0df60004132861f03a2430a008c02d003652b4a4880a5002225d406182bf057a0894b5d81d1295a25d4a4885ff008e17c4052818f0b361624969838700b60ed42e78db10762547202dc5930b120f7c000818f0b1e029c26e961126a21bec132805a8187006c01694ad12ea524405283df1b3617c40c7859b0b26163c1af84e10ab101de1718f42803700b42cf80c3005a524403b8285057e02dca568119008e02940048001031e012c2d0811701be1cd40a0848f02ae043c7988dbd0512101400d40df81be00b403b82bf29220a142d081170012012c05b94ad0232011c052800105fa006c3a7816327465b7c25a84b1025a0c1a06fc02d00ee0afca4882850b42045c13f917f016e52b408c80470be200241ef8001031e108c214861f0c2a04cc0b580de8267012c00d874f026505ae2a88201189615fc9d1816a822f45fca569491008e00042da810d02da05bc9698079049208040da82fc818700b4a488077050a0aec05894ad014a00241ef80010186573c2cf80db089a1544169838101c70d0cb7440c3805a02dca488077057e52b405280090b3e011c025814d03e6076203bc02d016e524405894ad014a0024071804b0186045c0a680db044a01dc0f681f38b42123a0f6c04703b33ca42d092d280ef0f7c00095cf0aa20b4c1c0807682ff47bc0f94117831e00041ef8009014a00b4a4894ad0be2038c06181170b4205fc1c084290e6a123c0ab8f8c82ff101466e861501be15441698076822f101415e83a3070a084c2d0861501be154416983430e961cc4319831327d6045a0b1c7411e6504ce0ec8134803705440a68bfd00362fd2096d0490e9e413c111817e8187030c071c59f005902960048133016e021c2cf80a501871d3c0048042814b021c0429491295a011c2f8800907be00040c784050b42167c02580c30856185406f82d3025a15441a1870d243e0c4c0018117050a503c2e980a5057a585a06fc04702820a3c9698111021e0d2470683450ba60aa414486bb27d5030e08c838507021cd40aa92d30186053482940c397762f241e98162806717fca4894ad008e17c40c785d3014a08c2016c13300135504004802d240e038c01980c303da086420382c3044a00041f780b70232065c06f826504f2266a06fc6fb01de037c7f54219aa8217f41ef87811daa15bc3b3818f048a54741e18283043107b6aa085fd07be1e042b792072a2619943b3818f05fa0b9439b93ff09660edc15382810e0e07b2071c009005a550490380332e8a17f41ef8781082615bc0718cfa80675364004c0090f2200cc149800101dd00263c883950f22000400440a38156028c9114193832a064c013403d8d5a00f48f8412586d2049210cc2b304cd0806169838107b6) (q (ReplayFast.packedGroup 6 0x2849f48f4c8143005403a82b1050a031a01fc21d01e60054024803f00763d8201fc21d01e60054014803b810a039a014c0751ec6140c7b3401f87b2356200ac01f043a026c2558015020e005c03080ad0d5e092c06d401f843a026c255803b002a041c061803f0052007a01fc0172ba60b1c16182e5044100ee10e92f480530874046809a802b087404d808d002a05d410e809b096a08740348fff0556065407d4015843a4e5410e81e705c2065404d81070986019c25a84ab00a600fc07380f500da4e8c1518fff27ae4da401492bf038a4e0401d82d1034608b48188fbf20b6443c0508015107e595201dc2010b9e13dc0738407009200ec02581630dae4e24089403b82fe03dc01d822d1fa205e47ec403ba0023fe47ea803b1ff505fe0bf822d1f3a3ef42bd8fc282ff3f347cf857b1f9103d601f82bb043a041c04d84b503ce0b840ca804903d6310c38080f5069e4b5c337817e81eb039c3a7837d1fee03d4282821a83d708740f5403f843a026c25584b5032a081c01f93a30592088611380fa84371d0488c4207843a026c2558107040202b410e8107013612ac10085cf09ee3b8c02984b500ce06540f3820705922354b78854b051603ec18b820d05ba0aa207ac44b01e9044e2768113184203747ed4195843a026c08380170956065415d82e50b86036c0f5c0092e39065610e8107013612ac029838f072206548ea40538ba2014c0fb419584ba0b4c20591b9032a0262083c075013503fe11c80e6809303fc24e80ff093e012407f808d020d006e00d89c912f6088474b4107a44e15ca053c7411ed5012607f821d0922089c16480ff043a124403a8227043612f42e181eb2e5a041c0248009014d089e1438285020d03fe1249311043a03fc87b8625044e03fc214821d21ee039c0458f4a844f03fc12482272622087487b825711525ea41a780f306ee016c1144257af5208741c793111152095a07fc2492622087445497a905ce03fc1c7825784ae0b1a173c24905ce03349888017043a026c07f82e52622016c04b42578816095a173c21d0505089e10e934b044d0b962148060844f0874113806728bd089e988821d044e15ca171d74126dd0a5e7a590d1052e42f20a7c077029d0a4e039868b06c9017e02f824905250b568af91210eba45a2166c3af1fd506761d396dc831b013c0c88155033a0632152c0a9054a03b200fc01f08950b06003874112fd0ace121803d1f1d0a3e02d835901cd06860d0804112ea5e04090426381fa28720a3c28f028d017e131805e852b454c8ab82b5226d0a3e147829504b242ca149c34105260de2153c3d91ba1051e8588147217d09c673d827082970cdc60d4113822634f40a58c20853b01dc6fc4299808a1c3a0dfc1bd037e103c9bf411d86460b7c091811c81c31d9c29f80cd1bc603842fb427b8d5a12a4356807505320afc3568075051a09ea14cc0ad01b50a0e03385a684f309e47a04281855605d2044c2d31c4a54bcb68406781fa024c1408067000e021c04487411589019e0338093013603f41414293868209641b74283a6ca22a419642818126026c0338f3d05023d0c15a834100f3016c7a5406781260a0c02d809b00f202f403380d3810e3d0203cc09300f2021c07340798506024c356805b013601e40e88f7a80f30a0c0618093053e016c04d855d0ada038422c80d301fa024c6cc8f4100f20a448748b5b1e7d01e62ae80790ba624f49e0428381260a0a147cf4305223cfa141c0e701360d6212dc28f04b60a0c14a8f86851f458c8a982971f090a0e148825a8503024c3564263873e098c1608f3e84f71abc00b806084f340940be909484ef11540834271806602dca2a856d09d21364122804f0222232cb9e426fa34e3a9a0bbd02902ee024c8288179265a4262133c4650136094c81f8267008a5e042828fd084d709c41489037261e4cb4820875d2061099e1338291056a40d2133d03b04c640e2069c079031e18e49b3935101a5096e8ab82591ef1095e1c88553071d04fe011813e84a3016c12142498d1601ca121c24322ae44dc01b8f788487090c13882971ee509166ca85d284873e1c13d91448483090412182b504c64552121d1330522450a0edc11703b6118a120d16105ce453a11ec8f924fd08c602582cb02e6086412d4227808a01bcad0419585da1e5206ac2272b21029e06780d5014e07da05ccc9b01722e52070c017032a475a051c0a301c1020e04180e0844b48640704223a7b6038210dc30f01c103b607680e0843310f4070421384ae0382103c20701c1080690d80e083ef4f4c07041a1834203820acc15901c107cea8680e083db15d407040ad815a03820f5c49501c1076613780e0836b1ccc07041ab8cb203820d4c54101c1069e29b80e0831b09ac0704181848603820bacc9101c1026604c80e082db52b4070416baf1203820b1c3ab01c10556aa580e0829320440704141a0b2038209ad49101c104ce8ee80e0825b25840704121a772038208bc1a701c1041e97280e081bf4b9c07040dba4460382066c5ff01c1030e30a80e0816f184c07040938b420382046c59f01c101e62f580e080ef180407040758a4e0382030c62101c1016e30f80e080671864070402b8be20382011c5ef01c1005e2f680e0802303842f883e903520384011801707d20974008840b0dce) (ReplayFast.packedGroup 6 0x29a05bc16b02aa00041ed8381054a57442e7829f00c6074c0c080da815f0264356407980f2017a056c145000900468dd8010814f2d6c7ab81bc814301d42d3405586560154bad88330e261afc05887e114e6570a04fc03d0b2e012204cc2bd0e55025e2ca8004811f0234002405780b6015a045c76701d501f61c1835a80ef008c085405d9b2a026202cc40f03b9011e003818f081a5b2414e813302ba03240ed403b828a0a7200dc03b05be006c08e8735013a1c94815403b9afe006e1088bab0e4e048c16f8735043d001e01d801b019a001c045804b07c205cc22580e70746019c28d822a8077006c066800708960bf4045401b819a1b2a003c0b7019a039c03b803b029a016406180470036001a023c145019a039c03b91ef008e03bc0b482cc808f022c06682fd080a0aec02e819d008e0d2202ec077019a022c1a1838506724d3c5e3831503de0c1c04b857280b30334012403b819a009404580cd00ee171c2e2840500fa023c02e803b1e3243a4004832107ba0afc15d828904fe0a140808059066230a201dc08b019a01dc02e840500a60b841c282d901e20af437d803a812f022c03b80ef23c60af4b6f407d819a022c0738087010a029403e80770186024c17e809d012e19c40be82bf070a243c190805d2c8d025e0668077204a406407c805d1f9d022e04580dd012d022e04b808b2d7e2ad404bc07718120334165950311da20ec03b939f156d023e06190568117033419a407b87b6055415295d080df0f9c3b383052ba101b60b79057000a024c60d814d02a62c3a023c2ad008d014e0f382e0808f0aac913803b8c820dfc15040398e3a1c548c383f70f1a07243264037859655b431f8b86806701dc04b40278122023c0134031811a027a00fc3cb003d006e3a08c20800b0014073400b80ee06fa002c005265a00cc018800b000a006c020815f0235006e00d905680674dcc00240318016001401880bd002e07cc12f9373007500c6002800b20ae0bac14d806f04aa4dbc00dd0a102f240ba005c0050136093c0028045012a01b406b800b0372415c01b801b0af203f40f291a9006600c4133910b2b2244aa018c00520ae0a44135912701aa442200dc037000a011404a806d2f02035c018800b0372415c95f930f0b4e00a42a4803905fe054400d903d0522099a00dc179223644bc00d90fa80730744821803922d900dea2a800b002e07cc4004033a236455c3ae915c80630014123809a80170014253804520ae4c3c05b809b01ae09c411182990016098c05e845d005201ec0bb814d057e04a2005c005261e0a7c1998de71cda136401980b7136e0c641224005800a00c4138800b01cd00c6018829321a100c60028f4b006e06aa005c1ad20ad0016002869d04b6002c0298f85056a3dcc34e825b008e169c2c88f8f24624ca40184053806e09648a088a922de1d5c749916c808f03f4235400b800a1a7412d829f0d2a011c01b825922823bb48b7800b0429011e34e825b0d2a0a7c7c28dc11f1e0ad47b9800b00631d5c7c6400b8c5218d42b5956b0e62169c22d8023044a137ca2d4005800a07447c24005a0ae07448b18005265e410c07480bd0016454c01e916f112618d4346805325ee4422002d057024a1a2c988976b11520c6c884857922de403c1948031017a011c0e3880701ba0012023c21d002a18b43554031824a22a48b7976b01fa4c44884923b228200c482b808b02f603a40e3837307fe2014a2882df248a0adc83b400ba4765dac00580fd2d850076023801d019d027e0d0809f051e069a04fc001034203f402d8795034a017a04bc18f09d2050408b83e506ce083a03dc1d50595012609b804380b6046a01dc057052a02b41008105046100a616581630095006e1379332802b0054024803b0036015c03a82508037006c03a801500b600ec0248296803700ec00a8029012e010c03d801b043a5044411827d070208ba021c053011a4e040148097080a014c0738455002a00ec024826d043a019c02182ab05460aec106820b055a50440fd819f097a1af46f7810909e204d4057809d004e0b6419784251662579413c40438052014c046821d05860864021409780a60234365407b9e9a10a404b40298052014e01d80150092051a01dc21d0d5a00a410e86ad011a242410e86ad00ea070c0338017007616bc0b1805308520b94357827b2e51014e10e8067007616bc356808d002a058c073808500a500ee10e86ad00ea070c01d8015002e01ec21482e50d5e22ac522407b843a1ab404680e7010a0f6c00a805302921b740608cdc80a7012c1be80a6807f0f6c0b5815500e25a6a01dc015043a198c0e186ad0d4e0234bbf8227005205940f8962d03f2039c0b180c102b223e474a807a80530874014838f07220b4c03a8015058e0b24205803f00a64e8401d85cf04020a340fb4053802a005c2e8823b0d7e366427c82850b9900ee10e82c708160b4c9d081c3003500a601d8028807f102c03a82ad055608341058999018a152c0e7827708aa032c02981f7004e173c381402980ea087400a8049007e00a4216809f011a0b4c16382ad055e0daa04fc21d085a0b1c16480a1013e36648dd40a19b6236bc8dd4029802a012403a8f6100523d847b1821d058e0ac4063403f843a03cc16382c9014200fa063c5051e39028610e8015055a)))) (q (q (ReplayFast.packedGroup 6 0x68401987950a56069a019d5cf07da06a417a838b1ec6016c6f24031ab262e5200fc02f0026002c043829f006a007c01b81a10062069c0538033008e1b34159403780fa007e01a800b06f603f4165806f003d00d6005803501fa023a01ac7950026005403f8b94802700446048011002a2d3c005801300320f1c34180fd02e500be049800a8027004400a8b4f2b9e002e008800b0026306c0178e11184900be0088c090027002c009802f006a1e5401881a70b4e01d401d4035805e004c0058735006e00d404188b506ea066484e93ad00620bda01bc02f0026002c3ca80370062069c05086e48077020c1f281ed1292050201bc00b025d00d601780350062169a01ac02f001601d43ca81a6805f004c00a8b6b001600545ca8bab176e0decb0c97008027002c00a8013005e0dec5db8977175500be00a8013172900ae1f1800303d2033a009c00b03b2084c01887950e9e1bec16090da8017004c1f3802b001606a40188034801700446048011001600bc02884ef17c100be005802b031e004c1f387670046013400a802e805700545ca8015175600ac00a8037059602943a0803b042d00deab6802fad1a266a015c01500222d3a009c011002a004c5a7800b031e1d9c01192072a8233ec69497450222175426080bc8027004c0da812b19f62ed4090401380aa0054009400b802a00bc015800b00aa004e5c88b7900261c9401b4055813a0decac982cb2ada0e2c11c9020802700545c88b79049a1d041ba872500260e4ca92402b802200bc00a8b4e80170f9c017876700aa02b4005840d053a022c1c182d3026609d4054809f016a031a005c02f00aa00540158069012a002c0a28b95251a266c1fb81850e861f743c5402b80c200aa056c087002a026c056838f02c23cea056c191081a0b4c9d04055832200bc3b3808d014a103416980552741029600a82ef0c5d0156046819107ce1d9c011840d053a022c02a81331ad6032c05986dd2bcd01be2df87d4805f0fb4037837b083a20d4239959302e600bc046811901bd023eac982ca80df01bc03fc1b51c2501be0088c08805700ac037807d802a2e52037c14300560d5c1bd95932dca0b2c41a8473011d015603e81268073091c7ff402d81b63d2a00fc0ad03090056016801500720dec00f80551afe5834657405586f6178cad287e911be4c2c61c8cb6807300540168d4d29fe356200fc06f002a00b40cb837b003e006407f8d9101be35fc0e5808d0595007e1bd826900de005400f802d0312015403f8d7f0bd2107441888330fc2464494295a300725a4203fd5a5023e1fa4b7188df261631ca02ac37b002a00b438c801f1afe17a40818d3907e20154b66406f802a007c01687d708e61f8441a8baf099a353200ac011005a02940588c091a9a178c08f807f0fae1f846f094c7175e014400c839323a61c4c39488e1002a18fc1658c5100de34aa03fc0b1014a00b46a6811f2dc6314403f88e70572208466a407f802202c40168d4d023e5b8c62880a51812178c439920900fe02e4165806f251a02ea037c1e303220fac20682d302ce168c0378261041102e62dc82371a5501fe0088873103e00b40588d4d023e0294134839d0032061c0c183d105f2072c363872503ae01fc16782f302b650bc0f040b1805a0dec05c80190162065c07f837b1c0213346bd883508e602ee04680de81730294016871906f613341fb88311c36461c02891d30e52005463482b91042338a052c011005a02941e5837b0172006438c8c1b195e30e42f38e010466468c0288d7b0e7634e40b382d727f600541c18c6881730dec0688caf01630e6c28a40a5802200b46048d4d19360f540528ba9028a053c16240a5805a353408f81970172066c3f184732dc631443ef887b102a461c2f18355251a0e7416980a50596550cb4e81452b3a3352052c0111812103464d899311ae059c10280d919aa10041d081b2805b00b407e8398805b004404980fd05963024082802d00b6029c85e402d859604140e8802126fa42c2010c1d101a5004600880e7004200b4030c1d1010e036a016c01101ba00b2010c01101ba0084016d6b1011a112a010c01101ba06bc0e880bf0041005e00b80d6802300440cb81af014a00b403a968f0cf2014405d8fb8805b03740588fe500c200b2058c061035e00440cb802d00a219e405d8fac80c3005c03040a581ce021c06e81af1e9602fc7f8401181ce029400881bb172a02c404681d0816300440d7818b01ba100c15e863716bd02966a381f48043016c7f240118022074406e96b1011a05ca008c0dd2dea497c073918b133620c49cf80a500220374b58817329961ceca6486eb01ce100c0108c9b0c6e31442468205073a02c43ca80e901d64784070812a81d706bc0468087017e036a058d6f50fde11cc06e96b102e6023c073401181ce0374a6481af0162008415c801118a2295c702808523c65b7c6e140b1adea462c418939f01cd029606e80a5026a02c4334402b805654fc03040e9adea1fc43e380dd2bba014206dc05b1e81023e04680db011d037e043818681b705140c240d780ea0182003c007031903560038352819f001c1c640cd800e26da065c0070229032600396c8818f001cafd40c5800e1582061c00701bd02f600385d280c3001c0304069800e01a403581bc8023063c00840a7800e) (q (ReplayFast.packedGroup 5 0x8c018c077002a4ce42a8402f8026005c00f4029857e002a013c00b07b61324009801f02c60afc0499741003a4b5400b80238022003c09881290dca3e8478a817b1f81007e00583db0506169c2b6856f070e00a4264801f007a154400a401f80160f6c14183870992169c2a4804903be01b2009c00b07b6004c18484c9011a4ebc07e800f000a1b642c983010485004e04680fd00160f6c00984c9003e00f4039868d0cda1b64002401f812e37ca009c00b02c6023407e8087001e0d541c386ad1f0e021c1018b5f18e60a9c634400f803e0234008800f005e004c005802302c6009c018815720560044005800f0046004c0138031001200bc0a5403187b615f400a40278016003c0098009005e008ca5d8031013a0f6c01380148063093c009402785a601946254013803e024c008800f1836002c0118163004e05b4009402783ce002c02080090279008e00f808d003e024c00580230e9e1c1c01380312702312a018c00b0046009c3a7800f00d652ec01c81c0804f55ac0194023801e002c0138015080a008c17088f900a60b641c293a30695008e017800b001e009c00a801f086e1cd401180c1018500be049801e804f023400fc00f0016026c15f824f047e094c0178405003e49641a782db047a03f401380310e6a55ac0a482f1025900c6008800b02c6055c2c980430481007e008802f0136091c0058009001e00c407e874918360b8c0e0801f00671cd4a3283e1018204fa018c00b001e026c15e8253047a15c41a1835100920114b378461261e004400781d10016026c15e8265049e08fc017840506920eecbc28253019a0b52017c0110016003c04d82bd27ee005407e82650df600bc06083af202500be008800b0012003c0098c1a804f0044005800901fa003c60d843f003f058c00940158c5e00441b840138022003c5a794ff1849003e00780150135003e005800102b2003c049801a801f002c0b5800f0026026c046854f016e0062009c00b02aa0264005816b001e004c046955502aa0af40764013801605ac0aa956d02ba004c01384ab0145004e00581552f02011405380af0091003e005800f0032019c1c38247002603f401f401382d607040498974801f003c0098015801602640aa4013801e002c0008409019205ac048927100260f6c1c382472d2e4fcc04681708027003c005815500024b1415f800b02b200043728014801f002c0aa8001258a0564b6f80130dca003c00ac8b503623ec2007c00b02aa026c0b5894f2dbe10240648fff038202340074013801a002c0aa82bb01d9002e005801301fa0b2a009c013002a00c2009c01f005e074404380130016) (ReplayFast.packedGroup 4 0x487c96a83131896565411a833f27e1000e1ed83bb0006024c04680150702038c2a840078016002400e800b000e0afc033800d0015001e0058007001b002404e4007800e013c002800f00b6024c02f4007802e2f140ff8007001600040028015080a030409d8193021e024c033829f070a0af421380c5039a008a003c001001600240fe400180160004003800d01260272006c007001605ac0aa8001001a024c9bf9270801b002c0b5810d02aa01c4006817105a60e041ed800501820af407282bb00b20a0409c80810ed21d2c336400d811a001e005816b021a05540388001000a003c003801f24e21a5c00680270026164c02b40138812004a013c00b02e2077c1808048803f001c14f800b02d604340aa807101fa01ec0b84013803e1ab2003c00b08120a7c000809d000e021c0078078800b002c0098017013a00140c881550812017406a80ab00ce007e15e80c6800b004c00b809d0126004c00b801f03fa001200fc013002e007607e809c802f0024005401380160024009801f0126004c00b800b07025d04928816b0029005e009801f002e002c1ed84c90026007c00e80932e824b5401382bb036e0052013c013003e024c139800b07b61324ba092d5004600c40b1401d8026007c049802700160f6c26480132e824b54014801d005e))) (q (ReplayFast.packedGroup 3 0x5ac0aa8159032200041ed838103820b4c031810900b200ac18195b6800b00440048c1b001600040b68005001a0e145a78011000e00040078f25010e02140468bbb03962f0a006c0111836001c0009020800f0044005800102da0cda002c00900161014000800f07b631641c081c105a6018c00396072bae0d343368235000a59240428da50551001e003800a8013002c1aa837d073a0014003c0c105f9001600882d300160f6c00093f3183605b4aeb866d046a2d14a7f8bc880030004001c087001e07440164001811a002c00280c10002001c0018093001600140008007002a15441a182d30702005c1ed80c12e82) (q (ReplayFast.packedGroup 2 0xc046804b00020092002c00f000a001c0468020800f000400a400580020014289800f010e00b2002c08d00290006002800b080a0004007800718b20e0417e805b012603f4180808905f5001e002800b0126019c1c28087001e00641ba8f3a800b001c002800b02b200040b6801b0031001e00580052ada) (ReplayFast.packedGroup 0 0x39c005800502b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34007 : (runProg 6 (evenMask 217) (s34007,get4 s34007 0) p34007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h60 h63 h64 h72 h76 h80 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34007 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7126,(R u1 Z3 1)⟩,⟨Z960,(R (R Z4454 u56 56) u120 120),Z960,Z960⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5259,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2412 109),Z6160,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z152 8),Z3721,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u8 Z152 8)⟩,⟨(R u88 Z1125 88),(R (R Z4693 u56 56) u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1828,Z5426,Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z6386,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z4071 u76 76),Z7606,(R (R u8 Z376 8) u24 24)⟩,⟨Z1344,(R Z4985 u76 76),Z1344,Z1344⟩,⟨(R u39 Z1980 39),Z5608,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2893,(R Z6688 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4215,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1440,Z5122,Z1440,Z1440⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z5853 u56 56) u120 120),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3207,Z6860,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R (R Z7191 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z992,Z4515,Z992,Z992⟩,⟨(R u88 Z1637 88),(R (R Z5299 u56 56) u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2485 u80 80),(R Z6232 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z195 1)⟩,⟨(R Z1173 u24 24),(R (R (R Z4917 u56 56) u76 76) u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1854,Z5467,Z1854,Z1854⟩,⟨(R Z2651 u56 56),(R Z6448 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z473,(R Z4097 u76 76),Z7708,Z473⟩,⟨Z1365,(R (R (R Z5008 u56 56) u76 76) u120 120),Z1365,Z1365⟩,⟨(R u8 Z2043 8),Z5653,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u60 Z2959 60),Z6744,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z714,Z4275,Z714,Z714⟩,⟨(R u29 Z1477 29),Z5160,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2279 108),Z5978,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3318,Z6927,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7269,(R u65 Z63 65)⟩,⟨(R u88 Z1022 88),Z4566,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1723,Z5352,Z1723,Z1723⟩,⟨(R u113 Z2518 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z281,Z3841,(R (R Z7463 u16 16) u80 80),Z281⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z4942 u76 76),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R Z1920 u103 103),Z5516,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2743,Z6540,Z2743,Z2743⟩⟩,⟨⟨(R Z509 u76 76),Z4136,(R Z7747 u64 64),(R Z509 u76 76)⟩,⟨Z1402,(R Z5049 u76 76),Z1402,Z1402⟩,⟨(R u109 Z2116 109),(R (R Z5703 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6785 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z774 u80 80),Z4345,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1498 93),Z5199,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),(R Z6026 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,Z6987,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,Z7354,(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),Z4615,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,Z5384,Z1762,Z1762⟩,⟨(R u113 Z2551 113),(R (R Z6337 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3880,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u39 Z315 39)⟩,⟨Z1309,(R Z4964 u76 76),Z1309,Z1309⟩,⟨Z1957,Z5557,Z1957,Z1957⟩,⟨(R Z2782 u120 120),(R Z6600 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z554,Z4170,Z7805,Z554⟩,⟨Z1419,Z5086,Z1419,Z1419⟩,⟨(R u108 Z2166 108),Z5759,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6830,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z908,Z4414,Z908,Z908⟩,⟨(R u93 Z1530 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),Z6092,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3452,(R (R Z7071 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,Z7146,(R u1 Z18 1)⟩,⟨Z971,Z4463,Z971,Z971⟩,⟨(R u93 Z1582 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z6176 u16 16) u80 80),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u8 Z160 8),Z3735,(R (R Z7417 u16 16) u80 80),(R u8 Z160 8)⟩,⟨(R u88 Z1135 88),(R (R Z4714 u56 56) u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1837,Z5434,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z6406,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4076 u76 76),(R Z7611 u64 64),(R u1 Z408 1)⟩,⟨Z1349,(R Z4991 u76 76),Z1349,Z1349⟩,⟨(R u39 Z1989 39),(R (R Z5613 u56 56) u120 120),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2927 113),Z6704,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4227,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1460 u76 76),Z5132,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u108 Z2219 108),(R (R Z5894 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6877 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R Z7197 u16 16) u80 80),Z35⟩,⟨Z999,Z4531,Z999,Z999⟩,⟨(R u88 Z1650 88),Z5317,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2506 113),Z6244,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,(R (R Z7448 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u88 Z1179 88),(R Z4924 u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u108 Z1858 108),(R (R Z5477 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2677 u120 120),Z6504,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z483,(R (R (R Z4105 u56 56) u76 76) u120 120),Z7720,Z483⟩,⟨Z1380,(R (R (R Z5017 u56 56) u76 76) u120 120),Z1380,Z1380⟩,⟨(R (R Z2078 u72 72) u103 103),Z5658,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2979,(R (R Z6764 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z720 u80 80),Z4290,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),Z5173,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z5992,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3325,(R (R Z6936 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R (R Z7294 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u88 Z1028 88),(R (R Z4574 u56 56) u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1733,Z5357,Z1733,Z1733⟩,⟨(R u49 Z2523 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z291,Z3860,(R (R (R Z7467 u16 16) u64 64) u80 80),Z291⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R (R Z4948 u56 56) u76 76) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1938,Z5526,Z1938,Z1938⟩,⟨Z2754,Z6556,Z2754,Z2754⟩⟩,⟨⟨Z517,Z4146,(R Z7768 u64 64),Z517⟩,⟨Z1407,Z5060,Z1407,Z1407⟩,⟨Z2136,(R (R Z5721 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3045,(R (R Z6791 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4356 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5206,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3399,Z7003,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,Z7375,(R u65 Z115 65)⟩,⟨Z1095,(R (R Z4658 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1789,(R (R Z5399 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3884,Z7516,(R Z347 u72 72)⟩,⟨Z1322,(R Z4969 u76 76),Z1322,Z1322⟩,⟨Z1963,(R (R Z5577 u56 56) u120 120),Z1963,Z1963⟩,⟨(R Z2786 u120 120),Z6620,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z558,(R (R Z4176 u56 56) u120 120),Z7812,Z558⟩,⟨(R u60 Z1423 60),Z5097,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2175 108),(R (R Z5784 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6836,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z926,Z4427,Z926,Z926⟩,⟨(R u93 Z1534 93),Z5238,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3458,(R (R Z7077 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,(R Z7166 u64 64),(R u65 Z22 65)⟩,⟨Z982,Z4490,Z982,Z982⟩,⟨(R Z1604 u127 127),(R (R Z5273 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z6196,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z183,Z3741,(R (R (R Z7422 u16 16) u64 64) u80 80),Z183⟩,⟨Z1146,(R Z4906 u76 76),Z1146,Z1146⟩,⟨(R u108 Z1846 108),Z5441,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2613 113),Z6416,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4082 u76 76),Z7691,(R u65 Z441 65)⟩,⟨Z1354,(R Z4996 u76 76),Z1354,Z1354⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z5621 u56 56) u120 120),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2942,(R (R Z6716 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4240 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5141,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u108 Z2223 108),Z5958,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3306,(R (R Z6886 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7240,(R u1 Z39 1)⟩,⟨Z1009,(R (R Z4540 u56 56) u120 120),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5336 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6264,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3794,(R (R Z7453 u16 16) u80 80),Z247⟩,⟨(R u88 Z1184 88),(R Z4928 u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u108 Z1862 108),Z5494,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2682 49),Z6518,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z495,(R Z4114 u76 76),(R Z7732 u64 64),Z495⟩,⟨Z1389,(R Z5024 u76 76),Z1389,Z1389⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5668 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2993 u124 124),Z6776,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4306,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u93 Z1490 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z6000,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3333,(R (R Z6941 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R (R Z7302 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u88 Z1033 88),Z4583,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1737,(R (R Z5369 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2527 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3868,(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z295 u72 72)⟩,⟨(R u29 Z1261 29),(R Z4954 u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1946,Z5535,Z1946,Z1946⟩,⟨Z2768,Z6570,Z2768,Z2768⟩⟩,⟨⟨Z522,Z4154,Z7774,Z522⟩,⟨Z1411,Z5073,Z1411,Z1411⟩,⟨Z2156,Z5738,Z2156,Z2156⟩,⟨(R Z3049 u124 124),Z6800,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4374,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),Z5216,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6062,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3424,Z7047,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R (R Z7400 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1114,Z4667,Z1114,Z1114⟩,⟨Z1815,(R (R Z5408 u56 56) u120 120),Z1815,Z1815⟩,⟨Z2575,Z6350,Z2575,Z2575⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4050 u76 76),(R Z7538 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨Z1330,(R Z4974 u76 76),Z1330,Z1330⟩,⟨Z1969,Z5593,Z1969,Z1969⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6656,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4194,(R Z7841 u64 64),(R Z562 u76 76)⟩,⟨Z1427,Z5106,Z1427,Z1427⟩,⟨Z2180,Z5802,Z2180,Z2180⟩,⟨(R (R Z3181 u61 61) u64 64),Z6845,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z932,Z4434,Z932,Z932⟩,⟨(R u29 Z1554 29),Z5245,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z6126,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3464,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R (R Z7173 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z986,(R (R Z4500 u56 56) u120 120),Z986,Z986⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5281 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u108 Z2472 108),Z6216,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z191 u76 76),Z3760,(R (R Z7439 u16 16) u80 80),(R Z191 u76 76)⟩,⟨Z1167,(R Z4912 u76 76),Z1167,Z1167⟩,⟨Z1850,Z5459,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6432,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,(R Z4087 u76 76),Z7703,Z459⟩,⟨Z1358,(R Z5002 u76 76),Z1358,Z1358⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5638,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2953,(R (R Z6733 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨(R Z692 u16 16),Z4254,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1471 29),Z5148,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2241,(R (R Z5970 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R Z3314 u120 120) u127 127),Z6907,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,Z7251,(R u1 Z43 1)⟩,⟨Z1018,Z4555,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5343,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3816,(R (R Z7458 u16 16) u80 80),(R u8 Z261 8)⟩,⟨(R u88 Z1228 88),(R Z4935 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1871,Z5510,Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R Z6532 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z505,Z4123,Z7743,Z505⟩,⟨Z1395,(R (R (R Z5038 u56 56) u76 76) u120 120),Z1395,Z1395⟩,⟨(R u45 Z2090 45),(R (R Z5689 u56 56) u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2998 u124 124),(R (R Z6780 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z767,Z4326,Z767,Z767⟩,⟨(R u93 Z1494 93),Z5194,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z6014,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3341,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,Z7323,(R u1 Z90 1)⟩,⟨Z1042,Z4604,Z1042,Z1042⟩,⟨Z1756,Z5377,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3876,(R (R Z7484 u16 16) u80 80),Z300⟩,⟨(R u93 Z1292 93),(R Z4959 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,Z5542,Z1951,Z1951⟩,⟨Z2778,Z6584,Z2778,Z2778⟩⟩,⟨⟨Z537,Z4163,(R Z7790 u64 64),Z537⟩,⟨Z1415,Z5077,Z1415,Z1415⟩,⟨(R Z2160 u44 44),(R (R Z5748 u56 56) u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z3056 60),Z6810,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z901,Z4380,Z901,Z901⟩,⟨(R u29 Z1510 29),Z5224,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z6072,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,Z7062,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3715,(R (R Z7405 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),(R (R Z4680 u56 56) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1821,Z5420,Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z6366,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4056 u76 76),Z7585,(R u8 Z360 8)⟩,⟨Z1337,(R Z4980 u76 76),Z1337,Z1337⟩,⟨Z1974,Z5601,Z1974,Z1974⟩,⟨(R (R Z2836 u103 103) u120 120),Z6668,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z568,Z4203,Z568,Z568⟩,⟨(R u60 Z1431 60),Z5116,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2189,(R (R Z5812 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3197,(R Z6855 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z941,Z4446,Z941,Z941⟩,⟨(R u29 Z1564 29),Z5253,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6148,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3489,Z7118,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R Z7127 u64 64),(R u1 Z5 1)⟩,⟨Z962,(R (R Z4455 u56 56) u120 120),Z962,Z962⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5261,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2421 109),Z6164,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z154 8),Z3722,(R (R Z7412 u16 16) u80 80),(R u8 Z154 8)⟩,⟨(R u88 Z1132 88),(R (R Z4694 u56 56) u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1830,(R (R Z5427 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z6392,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4072 u76 76),Z7607,(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1345,(R Z4986 u76 76),Z1345,Z1345⟩,⟨(R u39 Z1983 39),Z5610,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2895 49),Z6692,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4216,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1441,(R (R Z5123 u56 56) u120 120),Z1441,Z1441⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z5858 u56 56) u120 120),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3208,Z6861,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R (R Z7192 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z993,Z4518,Z993,Z993⟩,⟨(R u88 Z1641 88),(R (R Z5303 u56 56) u120 120),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2490 49),(R (R Z6233 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R (R Z7444 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u88 Z1175 88),(R Z4919 u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u108 Z1855 108),(R (R Z5469 u56 56) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2670,Z6496,Z2670,Z2670⟩⟩,⟨⟨Z475,(R Z4099 u76 76),Z7709,Z475⟩,⟨Z1368,(R Z5010 u76 76),Z1368,Z1368⟩,⟨(R u8 Z2045 8),Z5654,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u60 Z2961 60),(R Z6747 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z715,Z4276,Z715,Z715⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5161 u56 56) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5980,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3319,(R (R Z6932 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7271 u64 64),(R u65 Z64 65)⟩,⟨Z1023,Z4567,Z1023,Z1023⟩,⟨Z1729,Z5353,Z1729,Z1729⟩,⟨(R u113 Z2519 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z282,Z3854,(R (R Z7464 u16 16) u80 80),Z282⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z4945 u76 76),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1924,(R (R Z5517 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2744,Z6546,Z2744,Z2744⟩⟩,⟨⟨(R Z511 u76 76),Z4138,Z7756,(R Z511 u76 76)⟩,⟨Z1403,(R (R (R Z5052 u56 56) u76 76) u120 120),Z1403,Z1403⟩,⟨(R u109 Z2121 109),(R (R Z5713 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6787 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z776,Z4346,Z776,Z776⟩,⟨(R u93 Z1499 93),Z5202,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),(R Z6028 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3393,Z6990,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3680,Z7362,(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z4650,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,Z5385,Z1763,Z1763⟩,⟨(R u113 Z2552 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3881,Z7490,(R u39 Z320 39)⟩,⟨Z1315,(R Z4966 u76 76),Z1315,Z1315⟩,⟨Z1960,(R (R Z5568 u56 56) u120 120),Z1960,Z1960⟩,⟨(R Z2783 u120 120),Z6606,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z555,(R (R Z4173 u56 56) u120 120),(R Z7807 u64 64),Z555⟩,⟨(R u60 Z1420 60),Z5091,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2171,(R (R Z5770 u56 56) u120 120),Z2171,Z2171⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6831,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z920,Z4416,Z920,Z920⟩,⟨(R u93 Z1531 93),Z5233,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6096,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3454,(R (R Z7073 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,Z7147,(R u65 Z19 65)⟩,⟨Z979,Z4470,Z979,Z979⟩,⟨(R u93 Z1590 93),Z5266,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),Z6180,(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩⟩,⟨⟨Z161,Z3737,(R (R Z7418 u16 16) u80 80),Z161⟩,⟨(R u88 Z1136 88),(R (R Z4715 u56 56) u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1840 u44 44),Z5437,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2604 113),Z6408,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z429,(R Z4078 u76 76),(R Z7622 u64 64),Z429⟩,⟨Z1350,(R Z4992 u76 76),Z1350,Z1350⟩,⟨(R u39 Z1996 39),Z5615,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2928 113),(R Z6708 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4231,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5133,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u108 Z2220 108),Z5942,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z6880 u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R (R Z7199 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1003,Z4536,Z1003,Z1003⟩,⟨(R Z1655 u80 80),Z5325,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),Z6252,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R (R Z7450 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u88 Z1180 88),(R Z4925 u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u108 Z1859 108),Z5479,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2678 u124 124),Z6510,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z484,(R (R (R Z4106 u56 56) u76 76) u120 120),(R Z7722 u64 64),Z484⟩,⟨Z1382,(R Z5019 u76 76),Z1382,Z1382⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5659 u56 56) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2989,Z6766,Z2989,Z2989⟩⟩,⟨⟨(R Z721 u80 80),Z4296,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z5994,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3327,(R (R Z6937 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R (R Z7296 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1030,(R (R Z4575 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1734,Z5358,Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z292,Z3861,(R (R Z7474 u16 16) u80 80),Z292⟩,⟨Z1254,(R Z4950 u76 76),Z1254,Z1254⟩,⟨Z1940,Z5527,Z1940,Z1940⟩,⟨(R Z2755 u56 56),Z6560,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z518,Z4147,Z7771,Z518⟩,⟨Z1408,Z5062,Z1408,Z1408⟩,⟨Z2144,Z5733,Z2144,Z2144⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4362,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),Z5208,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3410,(R Z7015 u64 64),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R Z7376 u64 64),(R u65 Z116 65)⟩,⟨Z1102,(R (R Z4659 u56 56) u120 120),Z1102,Z1102⟩,⟨(R Z1812 u103 103),Z5401,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3885,Z7519,(R (R Z348 u72 72) u103 103)⟩,⟨Z1323,(R Z4970 u76 76),Z1323,Z1323⟩,⟨Z1966,Z5579,Z1966,Z1966⟩,⟨Z2787,Z6624,Z2787,Z2787⟩⟩,⟨⟨(R Z559 u76 76),Z4182,Z7813,(R Z559 u76 76)⟩,⟨Z1424,(R (R Z5098 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u108 Z2176 108),Z5797,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6837,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z927,Z4428,Z927,Z927⟩,⟨(R u93 Z1535 93),Z5240,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R (R Z7078 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R Z7169 u64 64),(R u65 Z23 65)⟩,⟨Z983,Z4491,Z983,Z983⟩,⟨Z1606,Z5275,Z1606,Z1606⟩,⟨(R u108 Z2466 108),Z6200,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3756,(R (R Z7435 u16 16) u80 80),(R (R Z188 u72 72) u76 76)⟩,⟨Z1148,(R Z4907 u76 76),Z1148,Z1148⟩,⟨Z1847,Z5449,Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z6418,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4083 u76 76),Z7692,(R u65 Z446 65)⟩,⟨Z1355,(R Z4997 u76 76),Z1355,Z1355⟩,⟨Z2030,Z5632,Z2030,Z2030⟩,⟨Z2946,Z6720,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4246,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z5143,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2224 108),Z5960,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6890,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7247 u64 64),(R u1 Z40 1)⟩,⟨(R Z1015 u24 24),Z4546,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5340,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6272,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3799,(R (R Z7455 u16 16) u80 80),(R u8 Z249 8)⟩,⟨Z1186,(R Z4931 u76 76),Z1186,Z1186⟩,⟨Z1863,(R (R Z5495 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z6520,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,(R Z4115 u76 76),Z7738,Z502⟩,⟨Z1391,(R (R (R Z5025 u56 56) u76 76) u120 120),Z1391,Z1391⟩,⟨Z2083,Z5674,Z2083,Z2083⟩,⟨(R Z2994 u124 124),Z6777,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4314,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1491 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),Z6006,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,(R (R Z6942 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z87,Z3652,(R (R Z7304 u16 16) u80 80),Z87⟩,⟨(R u88 Z1034 88),Z4595,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1749,Z5373,Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3873,(R (R Z7480 u16 16) u80 80),(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),(R Z4955 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1947,Z5537,Z1947,Z1947⟩,⟨Z2769,Z6572,Z2769,Z2769⟩⟩,⟨⟨Z531,Z4155,(R Z7775 u64 64),Z531⟩,⟨Z1412,Z5074,Z1412,Z1412⟩,⟨(R Z2157 u44 44),(R (R Z5739 u56 56) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6805 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4377,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),Z5217,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6064,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3427,(R (R Z7053 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R (R Z7401 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z1116 u24 24),Z4676,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1817 u103 103),(R (R Z5413 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),Z6352,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4051 u76 76),(R Z7556 u64 64),(R Z352 u103 103)⟩,⟨Z1333,(R (R (R Z4975 u56 56) u76 76) u120 120),Z1333,Z1333⟩,⟨Z1971,(R (R Z5594 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6658,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R Z563 u76 76),Z4198,(R Z7842 u64 64),(R Z563 u76 76)⟩,⟨(R u60 Z1428 60),Z5110,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2181,(R (R Z5803 u56 56) u120 120),Z2181,Z2181⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6847 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z933,Z4436,Z933,Z933⟩,⟨(R u29 Z1555 29),Z5247,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6132,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3465,Z7084,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3543,(R Z7187 u64 64),(R u65 Z27 65)⟩,⟨Z988,Z4506,Z988,Z988⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5294 u56 56) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u108 Z2473 108),Z6220,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3761,(R (R Z7440 u16 16) u80 80),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1169 u24 24),(R Z4914 u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1851,(R (R Z5460 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2626,Z6440,Z2626,Z2626⟩⟩,⟨⟨Z460,(R Z4088 u76 76),(R Z7704 u64 64),Z460⟩,⟨Z1359,(R Z5003 u76 76),Z1359,Z1359⟩,⟨(R u39 Z2035 39),(R (R Z5639 u56 56) u120 120),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2956,Z6734,Z2956,Z2956⟩⟩,⟨⟨(R Z693 u16 16),Z4262,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),Z5150,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2269 108),(R (R Z5972 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6911,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7259,(R u1 Z44 1)⟩,⟨Z1019,Z4556,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5345,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3823,(R (R Z7459 u16 16) u80 80),(R u8 Z262 8)⟩,⟨(R u88 Z1229 88),(R Z4939 u76 76),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5511,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2726 113),Z6534,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4126,Z7744,(R Z506 u76 76)⟩,⟨Z1396,(R Z5042 u76 76),Z1396,Z1396⟩,⟨(R u45 Z2095 45),Z5693,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2999,(R (R Z6782 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z771 u80 80),Z4328,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1495 93),Z5195,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6016,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,Z6982,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,Z7345,(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R (R Z4606 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1759,(R (R Z5378 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u49 Z2532 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3877,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u8 Z308 8)⟩,⟨(R u93 Z1293 93),(R Z4960 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1953,(R (R Z5547 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2779,Z6588,Z2779,Z2779⟩⟩,⟨⟨Z538,Z4164,(R Z7793 u64 64),Z538⟩,⟨Z1416,Z5081,Z1416,Z1416⟩,⟨(R Z2162 u44 44),Z5754,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z3061 60),Z6812,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z905,Z4386,Z905,Z905⟩,⟨(R u93 Z1527 93),Z5225,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),Z6080,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3436,Z7066,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R (R Z7406 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),Z4686,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1822,Z5421,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z6368,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4062 u76 76),(R Z7587 u64 64),(R u8 Z366 8)⟩,⟨Z1341,(R Z4981 u76 76),Z1341,Z1341⟩,⟨Z1975,Z5603,Z1975,Z1975⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6672 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z573,Z4210,Z573,Z573⟩,⟨(R u60 Z1432 60),Z5117,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2209,(R (R Z5839 u56 56) u120 120),Z2209,Z2209⟩,⟨Z3202,Z6857,Z3202,Z3202⟩⟩,⟨⟨Z957,Z4447,Z957,Z957⟩,⟨(R u29 Z1565 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),Z6152,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3491,Z7119,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R Z7136 u64 64),(R u1 Z9 1)⟩,⟨Z967,(R (R Z4456 u56 56) u120 120),Z967,Z967⟩,⟨(R u93 Z1580 93),Z5262,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6168 u64 64),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u8 Z158 8),Z3724,(R (R Z7414 u16 16) u80 80),(R u8 Z158 8)⟩,⟨(R u88 Z1133 88),(R (R Z4695 u56 56) u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1831,Z5429,Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R Z6398 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4074 u76 76),Z7609,(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1347,(R (R (R Z4987 u56 56) u76 76) u120 120),Z1347,Z1347⟩,⟨(R u39 Z1984 39),Z5611,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2916 u61 61),Z6696,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4218,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1444,Z5125,Z1444,Z1444⟩,⟨(R u108 Z2217 108),(R (R Z5864 u56 56) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3209,(R Z6862 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R (R Z7194 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z997,Z4527,Z997,Z997⟩,⟨(R u88 Z1643 88),(R (R Z5308 u56 56) u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2495 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R (R Z7445 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u88 Z1177 88),(R Z4921 u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1856,Z5475,Z1856,Z1856⟩,⟨(R (R Z2675 u120 120) u124 124),Z6500,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z476,(R Z4100 u76 76),Z7710,Z476⟩,⟨Z1369,(R Z5014 u76 76),Z1369,Z1369⟩,⟨(R u8 Z2048 8),Z5656,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u60 Z2962 60),(R (R Z6749 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4278,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1484 93),Z5163,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z5986,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3320,(R (R Z6933 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R Z7291 u64 64),(R u65 Z65 65)⟩,⟨(R u88 Z1026 88),Z4568,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1730,Z5354,Z1730,Z1730⟩,⟨(R u113 Z2521 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z283,Z3858,(R (R Z7465 u16 16) u80 80),Z283⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z4946 u76 76),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1936,Z5521,Z1936,Z1936⟩,⟨Z2752,Z6548,Z2752,Z2752⟩⟩,⟨⟨Z512,Z4142,(R Z7758 u64 64),Z512⟩,⟨Z1404,Z5057,Z1404,Z1404⟩,⟨(R u109 Z2122 109),Z5718,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3009 60),(R (R Z6788 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4354 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5203,Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z6032,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3394,(R Z6991 u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3682,Z7368,(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),Z4651,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,(R (R Z5386 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z340,Z3882,Z7495,Z340⟩,⟨Z1318,(R Z4967 u76 76),Z1318,Z1318⟩,⟨Z1961,Z5572,Z1961,Z1961⟩,⟨(R Z2784 u120 120),Z6608,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z556,(R (R Z4174 u56 56) u120 120),Z7809,Z556⟩,⟨Z1421,Z5092,Z1421,Z1421⟩,⟨(R u108 Z2173 108),(R (R Z5775 u56 56) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6833,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z922,Z4422,Z922,Z922⟩,⟨(R u93 Z1532 93),Z5236,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),(R Z6098 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3455,(R (R Z7074 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3510,Z7148,(R u65 Z20 65)⟩,⟨Z980,Z4471,Z980,Z980⟩,⟨(R u93 Z1591 93),Z5270,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z6184,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z165,Z3738,(R (R Z7420 u16 16) u80 80),Z165⟩,⟨(R u88 Z1137 88),(R (R Z4716 u56 56) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1842 u44 44),Z5438,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2605 113),Z6412,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4079 u76 76),Z7688,(R u65 Z434 65)⟩,⟨Z1351,(R Z4993 u76 76),Z1351,Z1351⟩,⟨(R (R u39 Z1998 39) u47 47),Z5619,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2933 113),(R Z6712 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4238 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5134 u56 56) u120 120),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u108 Z2221 108),(R Z5950 u64 64),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z6882 u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R (R Z7200 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1004,(R (R Z4538 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1659,Z5330,Z1659,Z1659⟩,⟨(R u113 Z2508 113),Z6256,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R (R Z7451 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R u88 Z1181 88),(R Z4926 u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1860,Z5488,Z1860,Z1860⟩,⟨(R (R Z2679 u120 120) u124 124),Z6512,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z491,(R (R (R Z4107 u56 56) u76 76) u120 120),(R Z7726 u64 64),Z491⟩,⟨Z1383,(R Z5022 u76 76),Z1383,Z1383⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5661,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2990,Z6770,Z2990,Z2990⟩⟩,⟨⟨Z722,(R (R Z4298 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1488 93),Z5176,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),Z5996,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,(R (R Z6938 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R (R Z7298 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1031,(R (R Z4576 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1735,(R (R Z5359 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z293,Z3863,(R (R Z7476 u16 16) u80 80),Z293⟩,⟨(R u29 Z1255 29),(R Z4952 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,(R (R Z5528 u56 56) u120 120),Z1943,Z1943⟩,⟨(R Z2757 u56 56),Z6564,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z519,Z4151,Z7772,Z519⟩,⟨Z1409,Z5064,Z1409,Z1409⟩,⟨Z2145,(R (R Z5734 u56 56) u120 120),Z2145,Z2145⟩,⟨(R (R Z3047 u124 124) u127 127),Z6793,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4363,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z5212,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z6052,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,Z7025,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,(R Z7394 u64 64),(R u65 Z117 65)⟩,⟨Z1112,(R (R Z4660 u56 56) u120 120),Z1112,Z1112⟩,⟨(R Z1813 u103 103),Z5403,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3886,(R Z7521 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1327,(R Z4972 u76 76),Z1327,Z1327⟩,⟨Z1967,(R (R Z5582 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z6626 u64 64),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R Z560 u76 76),Z4183,(R Z7816 u64 64),(R Z560 u76 76)⟩,⟨Z1425,Z5103,Z1425,Z1425⟩,⟨(R u108 Z2177 108),(R (R Z5798 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3158,(R Z6838 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z930,Z4430,Z930,Z930⟩,⟨(R u93 Z1536 93),Z5242,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z6114,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,(R (R Z7079 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R Z7171 u64 64),(R u65 Z24 65)⟩,⟨Z984,Z4492,Z984,Z984⟩,⟨(R (R Z1627 u16 16) u24 24),Z5278,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u108 Z2467 108),Z6204,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3758,(R (R Z7436 u16 16) u80 80),(R (R Z189 u72 72) u76 76)⟩,⟨Z1161,(R Z4910 u76 76),Z1161,Z1161⟩,⟨Z1848,(R (R Z5450 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2615 113),Z6426,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4084 u76 76),(R Z7696 u64 64),(R u65 Z447 65)⟩,⟨Z1356,(R (R (R Z4998 u56 56) u76 76) u120 120),Z1356,Z1356⟩,⟨(R u39 Z2031 39),(R (R Z5634 u56 56) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u60 Z2947 60),Z6726,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4247,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z5144 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2225 108),Z5964,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z6902 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7248,(R u1 Z41 1)⟩,⟨(R u88 Z1016 88),Z4547,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5341,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6284,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z256,Z3811,(R (R Z7456 u16 16) u80 80),Z256⟩,⟨Z1193,(R Z4932 u76 76),Z1193,Z1193⟩,⟨(R u108 Z1864 108),(R (R Z5499 u56 56) u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2713 113),Z6524,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,(R Z4116 u76 76),Z7739,Z503⟩,⟨Z1392,(R Z5027 u76 76),Z1392,Z1392⟩,⟨(R u45 Z2084 45),Z5675,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2995 u124 124),(R Z6778 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4318,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1492 93),Z5185,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6008,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3337,(R (R Z6943 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3653,(R (R Z7305 u16 16) u80 80),Z88⟩,⟨Z1035,Z4596,Z1035,Z1035⟩,⟨Z1750,Z5375,Z1750,Z1750⟩,⟨(R u49 Z2529 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3874,(R (R Z7481 u16 16) u80 80),(R Z297 u72 72)⟩,⟨(R u93 Z1286 93),(R Z4956 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,(R (R Z5538 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2770,Z6578,Z2770,Z2770⟩⟩,⟨⟨Z535,Z4156,Z7784,Z535⟩,⟨Z1413,Z5075,Z1413,Z1413⟩,⟨(R Z2158 u44 44),(R (R Z5743 u56 56) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3051 u127 127),Z6807,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z894,Z4378,Z894,Z894⟩,⟨(R u29 Z1508 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6068,Z2329,Z2329⟩,⟨Z3432,Z7057,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R (R Z7402 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z1117 u24 24),(R (R Z4678 u56 56) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1818,Z5418,Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z6358,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4052 u76 76),Z7580,(R u8 Z354 8)⟩,⟨Z1335,(R Z4977 u76 76),Z1335,Z1335⟩,⟨Z1972,Z5598,Z1972,Z1972⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6660,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z564,Z4200,(R Z7845 u64 64),Z564⟩,⟨(R u60 Z1429 60),(R (R Z5111 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2182,(R (R Z5807 u56 56) u120 120),Z2182,Z2182⟩,⟨Z3195,Z6848,Z3195,Z3195⟩⟩,⟨⟨Z934,Z4442,Z934,Z934⟩,⟨(R u29 Z1556 29),Z5251,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),Z6136,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3467,Z7089,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R (R Z7188 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z989,Z4508,Z989,Z989⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5296,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2475,Z6224,Z2475,Z2475⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3762,(R (R Z7441 u16 16) u80 80),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1171 u24 24),(R Z4915 u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u108 Z1852 108),Z5464,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2628,Z6444,Z2628,Z2628⟩⟩,⟨⟨Z471,(R Z4094 u76 76),Z7706,Z471⟩,⟨Z1360,(R Z5005 u76 76),Z1360,Z1360⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R Z5643 u56 56) u120 120),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u60 Z2957 60),Z6737,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4270,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2270 108),Z5974,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6921,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7264 u64 64),(R u1 Z45 1)⟩,⟨(R u88 Z1020 88),Z4563,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5348 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3830,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u8 Z263 8)⟩,⟨(R u88 Z1232 88),(R Z4940 u76 76),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u109 Z1905 109),Z5514,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z6536,Z2731,Z2731⟩⟩,⟨⟨(R Z507 u76 76),Z4130,Z7745,(R Z507 u76 76)⟩,⟨Z1400,(R (R (R Z5043 u56 56) u76 76) u120 120),Z1400,Z1400⟩,⟨Z2107,(R (R Z5694 u56 56) u120 120),Z2107,Z2107⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6783 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z772 u80 80),Z4331,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1496 93),Z5197,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z6020,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,Z6983,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,Z7351,(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),(R (R Z4607 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1760,Z5380,Z1760,Z1760⟩,⟨(R u113 Z2549 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3878,(R (R Z7486 u16 16) u80 80),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1304,(R Z4961 u76 76),Z1304,Z1304⟩,⟨Z1954,Z5554,Z1954,Z1954⟩,⟨Z2780,Z6592,Z2780,Z2780⟩⟩,⟨⟨Z550,Z4166,(R Z7795 u64 64),Z550⟩,⟨(R u60 Z1417 60),Z5083,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2164 108),Z5755,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u60 Z3067 60),(R Z6817 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z906,(R (R Z4406 u56 56) u120 120),Z906,Z906⟩,⟨(R u93 Z1528 93),Z5226,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),Z6084,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3437,(R (R Z7068 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3718,(R (R Z7408 u16 16) u80 80),Z141⟩,⟨(R u88 Z1122 88),Z4687,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1824,Z5424,Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z6378,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4065 u76 76),Z7589,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1342,(R Z4982 u76 76),Z1342,Z1342⟩,⟨Z1976,(R (R Z5604 u56 56) u120 120),Z1976,Z1976⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6676,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z579,Z4211,Z579,Z579⟩,⟨(R u60 Z1433 60),Z5118,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z5843 u56 56) u120 120),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3205,Z6858,Z3205,Z3205⟩⟩,⟨⟨Z958,Z4450,Z958,Z958⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5256,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2365 109),Z6154,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3493,Z7120,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3503,(R Z7144 u64 64),(R u1 Z15 1)⟩,⟨Z970,Z4462,Z970,Z970⟩,⟨(R u93 Z1581 93),Z5263,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R (R Z6174 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u8 Z159 8),Z3733,(R (R Z7415 u16 16) u80 80),(R u8 Z159 8)⟩,⟨(R u88 Z1134 88),(R (R Z4696 u56 56) u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1834,Z5433,Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R Z6400 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4075 u76 76),Z7610,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1348,(R Z4989 u76 76),Z1348,Z1348⟩,⟨(R u39 Z1987 39),Z5612,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2921 113),(R Z6700 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4219,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1450,Z5127,Z1450,Z1450⟩,⟨(R u108 Z2218 108),Z5874,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z6873 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R Z7196 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z998,Z4528,Z998,Z998⟩,⟨(R u88 Z1647 88),Z5315,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2505 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R (R Z7447 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u88 Z1178 88),(R Z4923 u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1857,Z5476,Z1857,Z1857⟩,⟨(R (R Z2676 u120 120) u124 124),Z6502,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z478,(R Z4104 u76 76),(R Z7711 u64 64),Z478⟩,⟨Z1370,(R Z5015 u76 76),Z1370,Z1370⟩,⟨Z2067,Z5657,Z2067,Z2067⟩,⟨Z2965,(R Z6763 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z719 u80 80),Z4280,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),Z5172,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z5988,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3323,(R (R Z6935 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R (R Z7293 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u88 Z1027 88),Z4572,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1731,Z5356,Z1731,Z1731⟩,⟨Z2522,(R (R Z6310 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z290,Z3859,(R (R Z7466 u16 16) u80 80),Z290⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R Z4947 u76 76),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z1937,Z5523,Z1937,Z1937⟩,⟨Z2753,Z6552,Z2753,Z2753⟩⟩,⟨⟨Z513,Z4144,(R Z7767 u64 64),Z513⟩,⟨Z1406,Z5058,Z1406,Z1406⟩,⟨Z2133,Z5720,Z2133,Z2133⟩,⟨(R u63 Z3018 63),(R (R Z6790 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4355 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z5204 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6036,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,(R Z7000 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,Z7371,(R u1 Z104 1)⟩,⟨Z1091,Z4656,Z1091,Z1091⟩,⟨(R u39 Z1770 39),Z5388,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2554 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z343,Z3883,(R Z7500 u64 64),Z343⟩,⟨Z1321,(R Z4968 u76 76),Z1321,Z1321⟩,⟨Z1962,(R (R Z5573 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2785,Z6612,Z2785,Z2785⟩⟩,⟨⟨Z557,(R (R Z4175 u56 56) u120 120),(R Z7811 u64 64),Z557⟩,⟨(R u60 Z1422 60),Z5096,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 Z2174 108),Z5777,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6835,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z923,Z4426,Z923,Z923⟩,⟨(R u93 Z1533 93),Z5237,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),(R Z6100 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3456,(R (R Z7076 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R Z7151 u64 64),(R u65 Z21 65)⟩,⟨Z981,Z4472,Z981,Z981⟩,⟨(R u93 Z1593 93),Z5271,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6192,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z177,Z3739,(R (R Z7421 u16 16) u80 80),Z177⟩,⟨Z1140,(R Z4905 u76 76),Z1140,Z1140⟩,⟨Z1845,(R (R Z5439 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2612 113),Z6414,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4080 u76 76),Z7689,(R u65 Z440 65)⟩,⟨Z1353,(R Z4995 u76 76),Z1353,Z1353⟩,⟨(R (R u39 Z1999 39) u47 47),Z5620,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u113 Z2934 113),Z6714,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4239 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5139,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u108 Z2222 108),Z5956,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z6883 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z1005,(R (R Z4539 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5335,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6260,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3793,(R (R (R Z7452 u16 16) u64 64) u80 80),Z244⟩,⟨(R u88 Z1183 88),(R Z4927 u76 76),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u108 Z1861 108),(R (R Z5490 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6516,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z492,(R (R (R Z4108 u56 56) u76 76) u120 120),(R Z7731 u64 64),Z492⟩,⟨Z1388,(R Z5023 u76 76),Z1388,Z1388⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5666,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2991,Z6771,Z2991,Z2991⟩⟩,⟨⟨Z724,(R (R Z4300 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1489 93),Z5178,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),Z5998,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3331,(R (R Z6940 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R (R Z7301 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u88 Z1032 88),Z4582,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1736,Z5368,Z1736,Z1736⟩,⟨(R u49 Z2526 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3866,(R (R Z7477 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R u29 Z1260 29),(R Z4953 u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1945,Z5533,Z1945,Z1945⟩,⟨Z2759,(R Z6568 u64 64),Z2759,Z2759⟩⟩,⟨⟨Z521,Z4152,Z7773,Z521⟩,⟨Z1410,(R (R Z5069 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2154,Z5736,Z2154,Z2154⟩,⟨(R (R Z3048 u124 124) u127 127),Z6795,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4370,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5213,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6060,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,(R (R Z7038 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R (R Z7398 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1113,Z4666,Z1113,Z1113⟩,⟨(R Z1814 u103 103),(R (R Z5404 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3938,(R Z7530 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1329,(R Z4973 u76 76),Z1329,Z1329⟩,⟨Z1968,Z5587,Z1968,Z1968⟩,⟨(R u39 Z2803 39),(R Z6628 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z561 u76 76),Z4184,(R Z7817 u64 64),(R Z561 u76 76)⟩,⟨(R u60 Z1426 60),Z5104,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2178 108),Z5800,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6840,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z931,Z4431,Z931,Z931⟩,⟨Z1553,(R (R Z5243 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6118,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3463,(R (R Z7080 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R Z7172 u64 64),(R u65 Z25 65)⟩,⟨Z985,(R (R Z4498 u56 56) u120 120),Z985,Z985⟩,⟨(R (R Z1628 u24 24) u64 64),Z5279,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2469,Z6212,Z2469,Z2469⟩⟩,⟨⟨(R Z190 u72 72),Z3759,(R (R Z7438 u16 16) u80 80),(R Z190 u72 72)⟩,⟨Z1165,(R Z4911 u76 76),Z1165,Z1165⟩,⟨(R u108 Z1849 108),Z5455,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2616 113),Z6428,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,(R Z4086 u76 76),Z7697,Z455⟩,⟨Z1357,(R Z5000 u76 76),Z1357,Z1357⟩,⟨(R u39 Z2032 39),Z5636,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u60 Z2950 60),Z6732,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z671,Z4248,Z671,Z671⟩,⟨(R u29 Z1470 29),Z5146,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,Z5968,Z2235,Z2235⟩,⟨(R (R Z3313 u124 124) u127 127),Z6906,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,Z7249,(R u1 Z42 1)⟩,⟨Z1017,Z4548,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5342,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6288,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3813,(R (R Z7457 u16 16) u80 80),(R u8 Z259 8)⟩,⟨Z1200,(R (R (R Z4933 u56 56) u76 76) u120 120),Z1200,Z1200⟩,⟨Z1867,(R (R Z5504 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2714 113),Z6528,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z504,Z4122,(R Z7740 u64 64),Z504⟩,⟨Z1394,(R Z5036 u76 76),Z1394,Z1394⟩,⟨(R u45 Z2089 45),(R (R Z5676 u56 56) u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2996 u124 124),(R (R Z6779 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z750 u47 47),Z4322,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1493 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6012,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R Z6944 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z1039,Z4600,Z1039,Z1039⟩,⟨Z1751,Z5376,Z1751,Z1751⟩,⟨(R u49 Z2530 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3875,(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z299 u72 72)⟩,⟨(R u93 Z1287 93),(R Z4957 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1950,Z5540,Z1950,Z1950⟩,⟨Z2777,Z6580,Z2777,Z2777⟩⟩,⟨⟨Z536,Z4162,(R Z7786 u64 64),Z536⟩,⟨Z1414,Z5076,Z1414,Z1414⟩,⟨(R Z2159 u44 44),Z5745,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3054 60),Z6809,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z900,Z4379,Z900,Z900⟩,⟨(R u29 Z1509 29),Z5223,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6070,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,Z7060,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R (R Z7403 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z1118 u24 24),(R (R Z4679 u56 56) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1819,Z5419,Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z6360,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4055 u76 76),Z7582,(R u8 Z357 8)⟩,⟨Z1336,(R Z4979 u76 76),Z1336,Z1336⟩,⟨Z1973,Z5599,Z1973,Z1973⟩,⟨(R (R Z2835 u120 120) u127 127),Z6664,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z567,Z4202,(R Z7852 u64 64),Z567⟩,⟨Z1430,Z5113,Z1430,Z1430⟩,⟨Z2187,Z5809,Z2187,Z2187⟩,⟨Z3196,Z6853,Z3196,Z3196⟩⟩,⟨⟨Z936,Z4443,Z936,Z936⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5252,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2362 109),Z6146,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3488,Z7096,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,(R (R Z7189 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z991,Z4514,Z991,Z991⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5298,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u108 Z2478 108),Z6228,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z194,Z3763,(R (R Z7442 u16 16) u80 80),Z194⟩,⟨(R Z1172 u24 24),(R Z4916 u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1853 108),Z5466,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u60 Z2648 60),(R Z6446 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z472,(R Z4095 u76 76),Z7707,Z472⟩,⟨Z1362,(R Z5007 u76 76),Z1362,Z1362⟩,⟨(R u39 (R u8 Z2039 8) 39),(R (R Z5648 u56 56) u120 120),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u60 Z2958 60),Z6742,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4274,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1475 29),Z5159,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2273 108),Z5976,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3317,Z6926,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z7266,(R u65 Z62 65)⟩,⟨(R u88 Z1021 88),Z4564,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1712,Z5350,Z1712,Z1712⟩,⟨(R u113 Z2517 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3837,(R (R Z7462 u16 16) u80 80),Z267⟩,⟨(R u88 Z1238 88),(R Z4941 u76 76),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 Z1906 109),Z5515,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6538,Z2734,Z2734⟩⟩,⟨⟨(R Z508 u76 76),Z4134,Z7746,(R Z508 u76 76)⟩,⟨Z1401,(R (R (R Z5047 u56 56) u76 76) u120 120),Z1401,Z1401⟩,⟨(R u109 Z2110 109),(R (R Z5698 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6784 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z773 u80 80),Z4336,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1497 93),Z5198,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z6024,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,Z6984,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3674,(R Z7352 u64 64),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),(R (R Z4608 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,Z5383,Z1761,Z1761⟩,⟨(R u113 Z2550 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3879,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1307,(R (R (R Z4962 u56 56) u76 76) u120 120),Z1307,Z1307⟩,⟨Z1956,(R (R Z5555 u56 56) u120 120),Z1956,Z1956⟩,⟨(R Z2781 u120 120),Z6596,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z551,Z4167,Z7804,Z551⟩,⟨Z1418,(R (R Z5084 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u108 Z2165 108),(R (R Z5757 u56 56) u120 120),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6829,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z907,(R (R Z4408 u56 56) u120 120),Z907,Z907⟩,⟨(R u93 Z1529 93),Z5230,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),Z6088,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,(R (R Z7069 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3719,(R (R Z7409 u16 16) u80 80),(R u8 Z146 8)⟩,⟨(R u88 Z1124 88),Z4688,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1825,Z5425,Z1825,Z1825⟩,⟨(R u49 Z2588 49),Z6380,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4070 u76 76),Z7597,(R (R u8 Z375 8) u16 16)⟩,⟨Z1343,(R Z4984 u76 76),Z1343,Z1343⟩,⟨(R u39 Z1978 39),Z5606,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6680,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4212,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1434,Z5121,Z1434,Z1434⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z5848 u56 56) u120 120),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3206,Z6859,Z3206,Z3206⟩⟩,⟨⟨Z959,Z4452,Z959,Z959⟩,⟨(R u29 Z1567 29),Z5258,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6156,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,Z7122,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34007 ok34007)
