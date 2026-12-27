import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 129749620490288) (lf 57349)) (node (lf 57727649128457) (lf 112162266251316) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713566560397) (lf 918844280381472840) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 138003206422598) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13356032135) (lf 1966147) (lf 13356032135) (lf 13356032135)) (node (lf 35737416605737) (lf 6715389554328785485864) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248672278) (lf 698139315498287116) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310192311) (lf 7305577260705321746440) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161191059) (lf 963882483530252364) (lf 14161191059) (lf 14161191059)) (node (lf 2056381) (lf 1135039058768003112) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 1130511268542185492) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 118756651892748) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 7527091322972686172188) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 819754093462863924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 882796796832153638) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 891795196571336726) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 3359103) (lf 1062957271447371844) (lf 1335431)) (node (lf 8633859947400709554314) (lf 138550679928886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197523471) (lf 139654083887182) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986896947) (lf 16845176912) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476770955) (lf 92369916117032) (lf 11476770955) (lf 11476770955)) (node (lf 7852171301) (lf 6715425583125804515368) (lf 7852171301) (lf 7852171301)) (node (lf 123709622509781) (lf 118757658820620) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007731) (lf 972868788104249352) (lf 1007731) (lf 1007731))) (node (node (lf 117110136348821) (lf 1008923977362178134) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 9371756731943835041836) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 1130493676490096662) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 972868788506902542) (lf 3195149) (lf 3195149))) (node (node (lf 125905692565637) (lf 1144000075715428380) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 9298077846437966217268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 1107976778201088038) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 1071946878650023972) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630814725) (lf 918820090991370268) (lf 140750776565830) (lf 4630814725)) (node (lf 846771849111306380) (lf 16107765832) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309215443) (lf 1130485978969063432) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 138005085618292) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95118293049483) (lf 131952939393068) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691307031) (lf 1080963977401778216) (lf 3691307031) (lf 3691307031)) (node (lf 1810587) (lf 1130493675953225742) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 74773770665992) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 117659959222406) (lf 138548935098396) (lf 117659959222406) (lf 117659959222406)) (node (lf 1564735) (lf 9371864818334892130348) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 1062934734277804054) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 7305586274501646270484) (lf 3260709) (lf 3260709))) (node (node (lf 127005338443943) (lf 117659019165736) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259986953) (lf 9298059833138968330294) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639757) (lf 138004682096688) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473755) (lf 1071946878650286116) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4764803079) (lf 12885450816) (lf 135247849914448) (lf 4764803079)) (node (lf 61026049777679) (lf 123159530176596) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307415701) (lf 118757658787848) (lf 119311307415701) (lf 119311307415701)) (node (lf 13798732086116386390070) (lf 1130537662727225452) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 9961593105863866925062) (lf 918834384642424867) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 450613) (lf 8265060171711282511912) (lf 450613) (lf 450613)) (node (lf 16980353237) (lf 1071941932995690510) (lf 16980353237) (lf 16980353237)) (node (lf 141304359002305) (lf 972867688861040652) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1279055281468424204) (lf 7527046286976412385308) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 140750441922748) (lf 7896026214343152943150) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676933) (lf 90168208523300) (lf 15906676933) (lf 15906676933)) (node (lf 3309873) (lf 118757188567060) (lf 3309873) (lf 3309873))) (node (node (lf 22542605918217) (lf 139649520484396) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 9372080996614564446262) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368015970476) (lf 1062957274601717828) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3178857) (lf 972885282792177702) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 548869) (lf 3252619) (lf 1108015258624950320) (lf 548869)) (node (lf 11342758052) (lf 123157382692916) (lf 11342758052) (lf 11342758052)) (node (lf 130305886822541) (lf 131954817744968) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262788374702) (lf 1130533262130511942) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 4899020805) (lf 17046683715) (lf 4899020805) (lf 4899020805)) (node (lf 1369129474381414440) (lf 7822194198753371848744) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 135804250415255) (lf 738675560435449868) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896665) (lf 8707529810309797806088) (lf 16577896665) (lf 16577896665))) (node (node (lf 1220629) (lf 116553870327875) (lf 1220629) (lf 1220629)) (node (lf 2056383) (lf 783720898397323308) (lf 2056383) (lf 2056383)) (node (lf 193520556818512) (lf 137998642053140) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326211) (lf 6051198666989325418510) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414894044227608610) (lf 9371765730346996776988) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 112713432342661) (lf 9371765743541136310324) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 91269867634726) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 747687701318516772) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3473791) (lf 118760409989188) (lf 1597587)) (node (lf 26941055082509) (lf 12885540928) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523156041) (lf 90170356359204) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 138004682096720) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 131954482937896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 810740297138339880) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384969) (lf 1062934733606715404) (lf 14564384969) (lf 14564384969)) (node (lf 2056435) (lf 118756382998536) (lf 2056435) (lf 2056435))) (node (node (lf 954862087049461892) (lf 94568469331996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107741) (lf 8264961094718503436332) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 137998776008726) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326231) (lf 7305793436785970806798) (lf 3326231) (lf 3326231))) (node (node (lf 8412490009117514285188) (lf 9298122869240100470812) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044231) (lf 131953475567668) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941613) (lf 138001863180336) (lf 1941613) (lf 1941613)) (node (lf 3293521) (lf 972885282657959972) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221568645) (lf 1135014318951071772) (lf 1062958370959196230) (lf 13221568645)) (node (lf 1062952877763625100) (lf 116561923440716) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 1130494775062216712) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 129752774836328) (lf 16443547861) (lf 16443547861))) (node (node (lf 11610988677) (lf 107214061289518) (lf 11610988677) (lf 11610988677)) (node (lf 100617327796375) (lf 7527136365566029725736) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 137998239137806) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902398014) (lf 118756383457288) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 188425) (lf 6715371533333206204444) (lf 188425) (lf 188425)) (node (lf 4228309039) (lf 8265096202707324796972) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 1130537656955863062) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 8707538824106122330132) (lf 3211559) (lf 3211559))) (node (node (lf 100617059360903) (lf 139649252048936) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 9298077847537477845046) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823949) (lf 138005219033136) (lf 132507057823949) (lf 132507057823949)) (node (lf 3375457) (lf 118758262505508) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617434119) (lf 13690830915) (lf 130856380121192) (lf 2617434119)) (node (lf 105015105872015) (lf 123159664394326) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470204565) (lf 1062934733338279944) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 140753327317100) (lf 16577880247) (lf 16577880247))) (node (node (lf 95667109314694) (lf 1135014321366990912) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362510377) (lf 963862685006020648) (lf 4362510377) (lf 4362510377)) (node (lf 16980353181) (lf 140747891392526) (lf 16980353181) (lf 16980353181)) (node (lf 141304358904033) (lf 118756651433996) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8117414155484147122316) (lf 9297933718055750565916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 9371765740242601426990) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 137999715991588) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 6125057705276382412822) (lf 3391803) (lf 3391803))) (node (node (lf 57727649128487) (lf 109962840309806) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 131954280874048) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 1098986071620747332) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342697) (lf 1071975469710950438) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 891820485338775620) (lf 77978150488493595035746308)) (node (lf 11342741640) (lf 105565330604086) (lf 11342741640) (lf 11342741640)) (node (lf 1062970472097464460) (lf 9371900864724097204300) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140753663541484) (lf 1107994370387132486) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13490004103) (lf 878296496611885096) (lf 13490004103) (lf 13490004103)) (node (lf 12282405043) (lf 6641611585233067819048) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 85221546786828) (lf 122609976533143) (lf 122609976533143)) (node (lf 17181884660) (lf 972859992011096072) (lf 17181884660) (lf 17181884660))) (node (node (lf 5704491029) (lf 16106766403) (lf 5704491029) (lf 5704491029)) (node (lf 1400987) (lf 6715425585324827770924) (lf 1400987) (lf 1400987)) (node (lf 15101305049) (lf 137998642249748) (lf 15101305049) (lf 15101305049)) (node (lf 3482023) (lf 7231862345302922264590) (lf 3482023) (lf 3482023))) (node (node (lf 99517413531813) (lf 7527172387765978988572) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 1080969475765305396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621353597059760168) (lf 91269867831334) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3342663) (lf 972868789983297572) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 10469531676) (lf 140750642544708) (lf 1409359877)) (node (lf 59926403915789) (lf 16107700288) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513254010252525640) (lf 138004682096667) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 68727329415221) (lf 138005219033168) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42334217805837) (lf 900814494413422636) (lf 42334217805837) (lf 42334217805837)) (node (lf 846776247694688404) (lf 9371756729744811786280) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272265) (lf 1130537656284774412) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675347516) (lf 972885280778911752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5838921751) (lf 105563585773596) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 8265006130714777223212) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 891797948437413910) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 891790796914212878) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 95668786282536) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 9298122882434240004148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792429613) (lf 16844980272) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391829) (lf 891802893152731172) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 140750776762438) (lf 11074183301)) (node (lf 61026184060971) (lf 139651667968076) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327135043605) (lf 882790748243132424) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 134150821412968) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13758734477) (lf 918833285130903604) (lf 13758734477) (lf 13758734477)) (node (lf 135801968320663) (lf 7822320299542938452008) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 1130512367651176462) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 140746616012808) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 237595) (lf 7822176177757792567324) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 9371909854331165917228) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 747687708499165220) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 738671708118220820) (lf 3326247) (lf 3326247))) (node (node (lf 6715398561535624495238) (lf 105564659515436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119310502125705) (lf 8265096208204882935862) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057627309) (lf 1130512371275055172) (lf 132507057627309) (lf 132507057627309)) (node (lf 3490145) (lf 1107975676206317604) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 14227767331) (lf 9076870070726705397868) (lf 10134560903)) (node (lf 1071961176664260774) (lf 16107962464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9002984002601856041108) (lf 1098963530357309448) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781975) (lf 140754334629998) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155209) (lf 109964249645128) (lf 1155209) (lf 1155209)) (node (lf 516157) (lf 1144006672785195048) (lf 516157) (lf 516157)) (node (lf 6510338127) (lf 738675560972320788) (lf 6510338127) (lf 6510338127)) (node (lf 17249050817) (lf 882782499758440460) (lf 17249050817) (lf 17249050817))) (node (node (lf 15033958556) (lf 1080959578549895196) (lf 15033958556) (lf 15033958556)) (node (lf 1663171) (lf 918829986730311726) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1130534359360454692) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 738672807629848598) (lf 3350935) (lf 3350935))) (node (node (lf 3288670245) (lf 117659421818926) (lf 3288670245) (lf 3288670245)) (node (lf 59928820162629) (lf 8265105220901695832128) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438094895) (lf 140750642249755) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342701) (lf 107757508788272) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 9076689904751377694788) (lf 1335429)) (node (lf 15772000427) (lf 116560447045686) (lf 15772000427) (lf 15772000427)) (node (lf 52232238784583) (lf 1008923970718318670) (lf 52232238784583) (lf 52232238784583)) (node (lf 17181843694) (lf 140754334302278) (lf 17181843694) (lf 17181843694))) (node (node (lf 13490266249) (lf 900827139132686376) (lf 13490266249) (lf 13490266249)) (node (lf 16308953267) (lf 783718699374067752) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571222) (lf 891797947766325260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17181868248) (lf 738665111048454152) (lf 17181868248) (lf 17181868248))) (node (node (lf 117108525670547) (lf 139651063988302) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575917) (lf 7896017206044386557996) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 1130537656821645332) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 738668411193950222) (lf 3211529) (lf 3211529))) (node (node (lf 125906229469349) (lf 9371864809538799108124) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 7822338320538517733428) (lf 1630279) (lf 1630279)) (node (lf 1621353596925313064) (lf 1071947981182058534) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3440973) (lf 891802890870849572) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2483134469) (lf 783715955829489692) (lf 1062958370958999622) (lf 2483134469)) (node (lf 130303739125925) (lf 13422411848) (lf 130303739125925) (lf 130303739125925)) (node (lf 102158438002440724053245970) (lf 698136016694919176) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724904574675183108148) (lf 16846094440) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9887797121271134789642) (lf 107213927071788) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 9002857884217955877012) (lf 819747496393097256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 698139315632504846) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 972886380290555912) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100065692762246) (lf 116558702215196) (lf 100065692762246) (lf 100065692762246)) (node (lf 12684992669) (lf 1080973873275011116) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 118757658902550) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 118756786110478) (lf 3522845) (lf 3522845))) (node (node (lf 88859811084653856798556166) (lf 109962437656616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 1135039059573309492) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429720636300764741676) (lf 16845176880) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3490135) (lf 1153030367264423972) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 12080144436) (lf 130856380121168) (lf 1105927)) (node (lf 34637904994319) (lf 1966158) (lf 34637904994319) (lf 34637904994319)) (node (lf 1531287650685190164) (lf 1130512367248523272) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 69826975260759) (lf 17181925480) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7527046286980775231620) (lf 954870335466537012) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107986125593821334) (lf 9298059825442386935848) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305037) (lf 85221681463310) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 6125057699778824273932) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286173) (lf 9297915703657241051164) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 8264952088618760306734) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 882795697320525860) (lf 7852564549) (lf 7852564549)) (node (lf 3457327) (lf 882786896194338836) (lf 3457327) (lf 3457327))) (node (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746303624) (lf 9298122883533751631926) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104127393965) (lf 118760410406980) (lf 139104127393965) (lf 139104127393965)) (node (lf 3195235) (lf 91266444820518) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 17047617662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003847) (lf 140747891343368) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310421687) (lf 140754334695542) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3422724115) (lf 112161125417036) (lf 3422724115) (lf 3422724115)) (node (lf 1564861) (lf 1080981569588084776) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 85222083657748) (lf 8523604047) (lf 8523604047)) (node (lf 17248952545) (lf 118756651696140) (lf 17248952545) (lf 17248952545))) (node (node (lf 417827) (lf 7896017197248293535772) (lf 417827) (lf 417827)) (node (lf 55531042086981) (lf 9298122879135705120814) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 140748495478820) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 7305793441184017317910) (lf 3506497) (lf 3506497))) (node (node (lf 7046766629) (lf 139649654702126) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386436) (lf 9298167925027583557696) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507192090799) (lf 108862053679174) (lf 132507192090799) (lf 132507192090799)) (node (lf 3309935) (lf 108858631045168) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 90117) (lf 3342709) (lf 14496366640) (lf 90117)) (node (lf 7046766601) (lf 12080234548) (lf 7046766601) (lf 7046766601)) (node (lf 130305886871693) (lf 7822338331533634011208) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144046262788374758) (lf 108862053875782) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7305658333200028598407) (lf 1966275) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11215908654132681343016) (lf 7379472340983537303592) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12618104422856248573974) (lf 1130484879725854732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 135805189939383) (lf 666607517010395144) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12013723795) (lf 1008918477656555596) (lf 12013723795) (lf 12013723795)) (node (lf 1564851) (lf 1144046258022760488) (lf 1564851) (lf 1564851)) (node (lf 193520556818512) (lf 891797948303196180) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195139) (lf 1062968268711362572) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 7896026204447548293148) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 7896026217641687826484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1130511269750145062) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 118757322784790) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 3383707) (lf 1071964470836330564) (lf 1597575)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 1144046261109768278) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 129752774836304) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 107213658636328) (lf 13624254603) (lf 13624254603)) (node (lf 7852171285) (lf 7084360464600666636328) (lf 7852171285) (lf 7852171285)) (node (lf 119311441764553) (lf 138003205947404) (lf 119311441764553) (lf 119311441764553)) (node (lf 1007723) (lf 747672311913824264) (lf 1007723) (lf 1007723))) (node (node (lf 810733704834072708) (lf 131956429054048) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107765) (lf 7084369473998944649260) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 747682760361295894) (lf 843843) (lf 843843)) (node (lf 3244301) (lf 1153012773601722382) (lf 3244301) (lf 3244301))) (node (node (lf 125906229436549) (lf 7896161312436369653788) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 9371864822732938641460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 1130538757541249062) (lf 16040943819) (lf 16040943819)) (node (lf 3178833) (lf 140748494602276) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 85767142006812) (lf 118760544206918) (lf 9463472261)) (node (lf 1062952877763674276) (lf 138551887888456) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430134419) (lf 738675560167014408) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 138005219836022) (lf 16980549861) (lf 16980549861))) (node (node (lf 112710479093899) (lf 918829992434565166) (lf 112710479093899) (lf 112710479093899)) (node (lf 7986405415) (lf 9297978760649094119464) (lf 7986405415) (lf 7986405415)) (node (lf 1827027) (lf 747682759824424974) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 1071931485487497224) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 963870385950048390) (lf 139648446742556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 963864884029276204) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 1130533258909286422) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 675621313334919188) (lf 3309861) (lf 3309861))) (node (node (lf 100616656707719) (lf 123156577386536) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874309) (lf 9371846809433940754486) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639725) (lf 134150821412912) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490139) (lf 1098968476817162276) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1543626759) (lf 13087801408) (lf 17180721232) (lf 1543626759)) (node (lf 91277957943850287122169870) (lf 16107864148) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771093) (lf 138003205914632) (lf 134704738771093) (lf 134704738771093)) (node (lf 13798700558169410289718) (lf 1108015258624950299) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1216014783430647814) (lf 918841539252813888) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4362526761) (lf 1080976072029863976) (lf 4362526761) (lf 4362526761)) (node (lf 14832803997) (lf 1130534357884059662) (lf 14832803997) (lf 14832803997)) (node (lf 17249067249) (lf 738667311682322444) (lf 17249067249) (lf 17249067249))) (node (node (lf 10537312397) (lf 774704903049543708) (lf 10537312397) (lf 10537312397)) (node (lf 1597507) (lf 8264961095818015064110) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 118758262923300) (lf 15906676901) (lf 15906676901)) (node (lf 3195187) (lf 81370840432660) (lf 3195187) (lf 3195187))) (node (node (lf 57727112241189) (lf 98967723868206) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 8265060184905422045248) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 1130533261996294212) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3211625) (lf 891803992664358950) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 90119) (lf 3277175) (lf 140753461166128) (lf 90119)) (node (lf 92919873962120) (lf 16107601972) (lf 92919873962120) (lf 92919873962120)) (node (lf 1062970472097464516) (lf 1144024264971239496) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1144046262788341934) (lf 1071965573368102982) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 4899282953) (lf 17047249022) (lf 4899282953) (lf 4899282953)) (node (lf 1466419) (lf 7895981175048344272936) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 1130493675819008012) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001689) (lf 7231799291609604079624) (lf 17249001689) (lf 17249001689))) (node (node (lf 1946329107) (lf 116561319460942) (lf 1946329107) (lf 1946329107)) (node (lf 1466539) (lf 7822203208151649861676) (lf 1466539) (lf 1466539)) (node (lf 23623114832) (lf 118757658886164) (lf 23623114832) (lf 23623114832)) (node (lf 3350935) (lf 6051207674188580175886) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 7896071240443822080028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 864790089736650804) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 137999850012710) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 7231871364596804927524) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 1071975471724216388) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 116561118134336) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412365) (lf 10402881584) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056519836713138) (lf 134150821412944) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 783720904101576748) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 7822230227550390878248) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622493385) (lf 1130533258238197772) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056427) (lf 74773770403848) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957683957892) (lf 95667980976156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953559221) (lf 1080963977670213676) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 882787994900324374) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 882783597659455502) (lf 3375385) (lf 3375385))) (node (node (lf 8412526037914533249156) (lf 9371909845535072895004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575462789314) (lf 1144013269854961716) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792478797) (lf 108862053597232) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162451) (lf 882795693897973796) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10000375941) (lf 1144021518205829148) (lf 1071965570348154950) (lf 10000375941)) (node (lf 1433647) (lf 117661435084876) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 85221278351368) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547829) (lf 138004547862632) (lf 16443547829) (lf 16443547829))) (node (node (lf 13758472325) (lf 954858784151855150) (lf 13758472325) (lf 13758472325)) (node (lf 135801968418983) (lf 8265006128515753967656) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 882790748645785614) (lf 1728715) (lf 1728715)) (node (lf 14093884496544365527102) (lf 1062968268442927112) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 172041) (lf 7379454319987958022172) (lf 172041) (lf 172041)) (node (lf 8523341879) (lf 1080980470344876076) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 1130538756467507222) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 1153003977911222292) (lf 3227943) (lf 3227943))) (node (node (lf 127005875364007) (lf 95669054717996) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101424440460528091144) (lf 9371864823832450269238) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507057823917) (lf 17181925424) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408225) (lf 1062968270321975332) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764917767) (lf 13691805772) (lf 1108015265201700972) (lf 4764917767)) (node (lf 131404458746023) (lf 16107880534) (lf 131404458746023) (lf 131404458746023)) (node (lf 9003002018649834406084) (lf 1130533257969762312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 140754334613612) (lf 17114783975) (lf 17114783975))) (node (node (lf 9597722761) (lf 918844280247222307) (lf 9597722761) (lf 9597722761)) (node (lf 532533) (lf 1008898681950814248) (lf 532533) (lf 532533)) (node (lf 9298167940976408625308) (lf 140754333843470) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358904001) (lf 7305793435686459179020) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1581213) (lf 9371720694350722990108) (lf 1581213) (lf 1581213)) (node (lf 680003) (lf 8265006131814288850990) (lf 680003) (lf 680003)) (node (lf 1099008066820014244) (lf 1062939682415673380) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3473723) (lf 738672805482364950) (lf 3473723) (lf 3473723))) (node (node (lf 2751782921) (lf 112161863598126) (lf 2751782921) (lf 2751782921)) (node (lf 59928551710789) (lf 1135012667535769664) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438324271) (lf 1130537660042870852) (lf 69826438324271) (lf 69826438324271)) (node (lf 3195245) (lf 9076861025044543668262) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 8707755023276515573828) (lf 1106053)) (node (lf 3154485291) (lf 109963377180726) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 9371909871923351961676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753663541484) (lf 1130538759688732742) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11342520453) (lf 783718705078321192) (lf 11342520453) (lf 11342520453)) (node (lf 12148170899) (lf 6715398561528040243240) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 137998104920076) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999134936) (lf 675614717875765256) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 5704687637) (lf 16107724878) (lf 5704687637) (lf 5704687637)) (node (lf 2056363) (lf 7379508371979579588652) (lf 2056363) (lf 2056363)) (node (lf 17248821469) (lf 1062934734143586324) (lf 17248821469) (lf 17248821469)) (node (lf 3514795) (lf 7305649321597894688782) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552453) (lf 7822320292945868685340) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 7527172400960118521908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 137999850209318) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457353) (lf 747687705076613156) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 13087506460) (lf 9076861041537218084932) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 138551351017536) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1513262256791076936) (lf 138005084799003) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 68727329300565) (lf 17181139024) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9887652997285959254020) (lf 918828892922937388) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1098981675319574692) (lf 7084369471799921393704) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008925627905638600) (lf 1107970729880502284) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1711436586065756220) (lf 882780300735184904) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10256777044238822162438) (lf 109961632350236) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685058221) (lf 1080969475228434476) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 1130512368188047382) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 891790798524825614) (lf 3440925) (lf 3440925))) (node (node (lf 30239724199943) (lf 98967321215016) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575395639430) (lf 9371909858729212428340) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792233005) (lf 14496784432) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424597) (lf 8707755005684329529380) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 11543273516) (lf 9076861042636729712710) (lf 13221666949)) (node (lf 34637904994343) (lf 14227767374) (lf 34637904994343) (lf 34637904994343)) (node (lf 1531287650685304900) (lf 1130511267736879112) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 139104664330421) (lf 138005084799080) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 95118293049477) (lf 918841538447507508) (lf 95118293049477) (lf 95118293049477)) (node (lf 855784546461073558) (lf 7896107275837910876200) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 85221681266702) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106302) (lf 9076861008551869251592) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1286299) (lf 7895963154052764991516) (lf 1286299) (lf 1286299)) (node (lf 17114341567) (lf 9298167914032467279916) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 1130494776941264932) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 738671709728833556) (lf 3375405) (lf 3375405))) (node (node (lf 8486322024707362447522) (lf 112161729380396) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119310502109321) (lf 9298113876334496874550) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127590605) (lf 107762542051396) (lf 139104127590605) (lf 139104127590605)) (node (lf 3514795) (lf 140748495061028) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 9076897092324469669996) (lf 11208302727)) (node (lf 1071952929991475342) (lf 138553498501216) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002017000365523092) (lf 1130537656016338952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 1130538762775740532) (lf 16577781943) (lf 16577781943))) (node (node (lf 9530605704) (lf 131954818441288) (lf 9530605704) (lf 9530605704)) (node (lf 499739) (lf 1080980470076440616) (lf 499739) (lf 499739)) (node (lf 8523620447) (lf 1130493676355878932) (lf 8523620447) (lf 8523620447)) (node (lf 141304224686305) (lf 891789697402585100) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 303139) (lf 9297942725255005323292) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 1080976072432517166) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1098968479434702884) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 738672809240461334) (lf 3375425) (lf 3375425))) (node (node (lf 26940786647049) (lf 123156980039726) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 1080981571198697536) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538450182222) (lf 140750642962500) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3162479) (lf 118760409694256) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1153030369411907652) (lf 1597573)) (node (lf 11745452171) (lf 117659958689846) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 131955757334606) (lf 61028331806791) (lf 61028331806791)) (node (lf 17181843692) (lf 14496784464) (lf 17181843692) (lf 17181843692))) (node (node (lf 900812293645844612) (lf 918826688060915747) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308920467) (lf 7895990182247599030312) (lf 16308920467) (lf 16308920467)) (node (lf 9076770979996205891734) (lf 1130512367516958732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056315) (lf 972867688592605192) (lf 2056315) (lf 2056315))) (node (node (lf 117110136283283) (lf 1008922877850550356) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575901) (lf 8264952087519248678956) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 1130538756333289492) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 8707601871202370748430) (lf 3227913) (lf 3227913))) (node (node (lf 125905424130181) (lf 963856087936253980) (lf 125905424130181) (lf 125905424130181)) (node (lf 47834058006599) (lf 7896125296833490157620) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449976939) (lf 1130534359494672422) (lf 7449976939) (lf 7449976939)) (node (lf 3457357) (lf 90165322580004) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 878297595318222876) (lf 1071965570347958342) (lf 4630618117)) (node (lf 103915460010125) (lf 116561655005256) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 1130481580922486792) (lf 14430150867) (lf 14430150867)) (node (lf 16980549875) (lf 138004548747372) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537246859) (lf 954870334929666092) (lf 10537246859) (lf 10537246859)) (node (lf 1098981675319459988) (lf 7822239234749645635624) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810643) (lf 698140415144149006) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 891787499989942280) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117657878806662) (lf 117658213859356) (lf 117657878806662) (lf 117657878806662)) (node (lf 16980091053) (lf 918828887218683948) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 138003206029334) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 1071975468100337678) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120682653817520134) (lf 112161460944936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 8265006136212335362102) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 129752774836272) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359067) (lf 118758262308900) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006706695) (lf 13087703092) (lf 17181638736) (lf 1006706695)) (node (lf 61026184060943) (lf 16912449614) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704470319301) (lf 85221278613512) (lf 134704470319301) (lf 134704470319301)) (node (lf 65428660084791) (lf 1071986464089030764) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1171471) (lf 1008913530995081268) (lf 1171471) (lf 1171471)) (node (lf 1107989974220062870) (lf 9371846801737359360040) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980386013) (lf 137998239596558) (lf 16980386013) (lf 16980386013)) (node (lf 17249067261) (lf 738667307924226060) (lf 17249067261) (lf 17249067261))) (node (node (lf 10478020865789331144716) (lf 9371702679952213475356) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581121) (lf 7084369475098456277038) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 891802896575283236) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 882786897804951572) (lf 3178801) (lf 3178801))) (node (node (lf 1384489) (lf 123156845821996) (lf 1384489) (lf 1384489)) (node (lf 118760746287240) (lf 9371909859828724056118) (lf 118760746287240) (lf 118760746287240)) (node (lf 9298240007368016167116) (lf 138003206406212) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3260771) (lf 1107976775717486630) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365801) (lf 139654889193596) (lf 26941189365801) (lf 26941189365801)) (node (lf 65427317907527) (lf 140754333794312) (lf 65427317907527) (lf 65427317907527)) (node (lf 135805995245751) (lf 972854494452875272) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5570207763) (lf 112163272900684) (lf 5570207763) (lf 5570207763)) (node (lf 1548467) (lf 9298122875837170237480) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 137998641790996) (lf 15101321431) (lf 15101321431)) (node (lf 17248952513) (lf 76972793921548) (lf 17248952513) (lf 17248952513))) (node (node (lf 1351843) (lf 8264952078723155656732) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 9371909855430677545006) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798663) (lf 140754334023716) (lf 7986798663) (lf 7986798663)) (node (lf 3522881) (lf 882787995705966614) (lf 3522881) (lf 3522881))) (node (node (lf 57727112224777) (lf 100067638165556) (lf 57727112224777) (lf 57727112224777)) (node (lf 12248998395249496195084) (lf 1135039060378615872) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203907735783) (lf 138001997496390) (lf 140203907735783) (lf 140203907735783)) (node (lf 3482023) (lf 1062958370958917680) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3162487) (lf 129756868476976) (lf 155653)) (node (lf 92919941079177) (lf 116560312827956) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629957) (lf 1080976074177347656) (lf 130306960629957) (lf 130306960629957)) (node (lf 9372026984762366017710) (lf 138001997692998) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (node (lf 1369121227842879528) (lf 7527046293573482151976) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 135804250415303) (lf 698140415009931276) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372058511608756486326) (lf 972858892499451912) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14161207443) (lf 1008918479804039244) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 9372080988917983051816) (lf 1564843) (lf 1564843)) (node (lf 193520556818512) (lf 1130512368053829652) (lf 193520556818512) (lf 193520556818512)) (node (lf 3219847) (lf 9076861010750892507148) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 8264961085922410414108) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 8264961099116549947444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 891803996086911014) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 82470352060438) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1204363) (lf 3408255) (lf 1107993268392165444) (lf 1204363)) (node (lf 24741897609229) (lf 109964048269376) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 9372081014206750490710) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 138004547862608) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 1008913530189774888) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 7379508369780556333096) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384981) (lf 85221547245580) (lf 14564384981) (lf 14564384981)) (node (lf 2072827) (lf 882780298319101960) (lf 2072827) (lf 2072827))) (node (node (lf 954848892909928580) (lf 131956429316192) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094009373) (lf 7527091331768779194412) (lf 4094009373) (lf 4094009373)) (node (lf 942187) (lf 1130494776001740822) (lf 942187) (lf 942187)) (node (lf 3162383) (lf 118756785651726) (lf 3162383) (lf 3162383))) (node (node (lf 6641602578041397330052) (lf 8265096193911231774748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 963869282075787316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 140754334040102) (lf 16040943787) (lf 16040943787)) (node (lf 3211601) (lf 7305793448880598712356) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 107212853329948) (lf 1071975471858434118) (lf 10000343173)) (node (lf 1062944631225090188) (lf 139651399532616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309182611) (lf 1130493675550572552) (lf 16309182611) (lf 16309182611)) (node (lf 16980549845) (lf 17181638779) (lf 16980549845) (lf 16980549845))) (node (node (lf 112711552835723) (lf 918841538044854318) (lf 112711552835723) (lf 112711552835723)) (node (lf 7986405399) (lf 9371765736944066543656) (lf 7986405399) (lf 7986405399)) (node (lf 1827019) (lf 1130494775464869902) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 1107960283043332104) (lf 2089087) (lf 2089087))) (node (node (lf 1543675913) (lf 6346436651858344083484) (lf 1543675913) (lf 1543675913)) (node (lf 4362592303) (lf 1135001672419491884) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 1071941933532561430) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 972859992816402452) (lf 3326245) (lf 3326245))) (node (node (lf 127005875314855) (lf 16107503656) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 7822338321638029361206) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900154029) (lf 138005084799024) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539291) (lf 1107975676206120996) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617368583) (lf 13422362691) (lf 1108015258624950352) (lf 2617368583)) (node (lf 96218744414351) (lf 138552693194836) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 85221278810120) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783987) (lf 1108015261108060268) (lf 17114783987) (lf 17114783987))) (node (node (lf 11745222795) (lf 107215269249088) (lf 11745222795) (lf 11745222795)) (node (lf 532535) (lf 9298077839840896450600) (lf 532535) (lf 532535)) (node (lf 16980353229) (lf 1107970730014720014) (lf 16980353229) (lf 16980353229)) (node (lf 17249067233) (lf 891789696731316236) (lf 17249067233) (lf 17249067233))) (node (node (lf 12684861581) (lf 7895981168451274506268) (lf 12684861581) (lf 12684861581)) (node (lf 565315) (lf 1080963977804431406) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 138003206144036) (lf 16443547845) (lf 16443547845)) (node (lf 3277107) (lf 1071975468502990868) (lf 3277107) (lf 3277107))) (node (node (lf 3288670247) (lf 100067235512366) (lf 3288670247) (lf 3288670247)) (node (lf 15772246155) (lf 9298077853035035983936) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007367613317292) (lf 1071964473856475204) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3228009) (lf 118758396526630) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548871) (lf 3342711) (lf 891820483728162884) (lf 548871)) (node (lf 92919873962120) (lf 138550545711156) (lf 92919873962120) (lf 92919873962120)) (node (lf 990904631520952460) (lf 1080987069293789256) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1144045712696983726) (lf 1130534361642156102) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9740205152082650513412) (lf 774711497837576227) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3691421747) (lf 8264916056523206393896) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 747682759690207244) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985305) (lf 7305586267904576503816) (lf 17248985305) (lf 17248985305))) (node (node (lf 46731190509587) (lf 117660831105102) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466523) (lf 7895990184446622285868) (lf 1466523) (lf 1466523)) (node (lf 15101321433) (lf 138003206012948) (lf 15101321433) (lf 15101321433)) (node (lf 3416479) (lf 6125057700878335901710) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414891845003001860) (lf 8265006121918684200988) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311429) (lf 7896071253637961613364) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720617126) (lf 118758397141030) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227975) (lf 7305658340891777351716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3539327) (lf 140751985475652) (lf 1089541)) (node (lf 59926672416781) (lf 117660629778496) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412361) (lf 16844980251) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 138005084799056) (lf 2007157) (lf 2007157))) (node (node (lf 24740957888523) (lf 878297596391964716) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702859460773) (lf 8264952085320225423400) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272277) (lf 1071941932861472780) (lf 15101272277) (lf 15101272277)) (node (lf 2072701) (lf 7305793433487435923464) (lf 2072701) (lf 2072701))) (node (node (lf 954862087519248516) (lf 98966515908636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953559213) (lf 864785691690139692) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 882790749182656534) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 972885281181564942) (lf 3424537) (lf 3424537))) (node (node (lf 8412526040113556504708) (lf 9372080982320913285148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 7896161325630509187124) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792478765) (lf 138001997414448) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293523) (lf 891802891542118436) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11074117765) (lf 11274616867) (lf 1098987168515031110) (lf 11074117765)) (node (lf 26941189349415) (lf 16107798604) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734814781461) (lf 137997836484616) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443416757) (lf 130852286480488) (lf 16443416757) (lf 16443416757))) (node (node (lf 11611119757) (lf 900818892459933748) (lf 11611119757) (lf 11611119757)) (node (lf 105015642742935) (lf 7527172394363048755240) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 1130511268139532302) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 1071975467697684488) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 153933104447496) (lf 7527028272577902870556) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523341871) (lf 1080981569856520236) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 140747554906134) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 738671705970737172) (lf 3260711) (lf 3260711))) (node (node (lf 127005338427527) (lf 98967589650476) (lf 127005338427527) (lf 127005338427527)) (node (lf 119310502125765) (lf 963870381587415094) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091597) (lf 891820483057057819) (lf 139104396091597) (lf 139104396091597)) (node (lf 3440993) (lf 1071946878650482724) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4765048839) (lf 639043) (lf 1108015258624950376) (lf 4765048839)) (node (lf 131403384938639) (lf 138552827412566) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117540287063797563540) (lf 1071941932593037320) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783959) (lf 1108016360619688046) (lf 17114783959) (lf 17114783959))) (node (node (lf 1171597) (lf 918844288233209928) (lf 1171597) (lf 1171597)) (node (lf 434217) (lf 131952670261288) (lf 434217) (lf 434217)) (node (lf 1826911) (lf 698140415546802196) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 882782498147827724) (lf 17249050865) (lf 17249050865))) (node (node (lf 1843357) (lf 783712102304301084) (lf 1843357) (lf 1843357)) (node (lf 1614019) (lf 1080969475362652206) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1130533259848810532) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 7231862349700968775702) (lf 3506491) (lf 3506491))) (node (node (lf 7046766631) (lf 11677581358) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 8265096213702441074752) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 1107993270875504708) (lf 69826438291535) (lf 69826438291535)) (node (lf 3244397) (lf 1153052357631524902) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 8781541999571487998020) (lf 1138821)) (node (lf 11745468587) (lf 112162400469046) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097415308) (lf 1135039061183922252) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175186156) (lf 140750777180230) (lf 16175186156) (lf 16175186156))) (node (node (lf 13490004101) (lf 900812289282998307) (lf 13490004101) (lf 13490004101)) (node (lf 16308936883) (lf 7379481348182792060968) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571270) (lf 882790748511567884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16510779608) (lf 8707538817509052563464) (lf 16510779608) (lf 16510779608))) (node (node (lf 46732801187861) (lf 138546787237955) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056347) (lf 7527082324569524437036) (lf 2056347) (lf 2056347)) (node (lf 17248821465) (lf 1130533258775068692) (lf 17248821465) (lf 17248821465)) (node (lf 3547567) (lf 738668409583337486) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 7896125283639350624284) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 7822320306140008218676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 1062940781927301158) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375437) (lf 8781397866791225835556) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 756690501989851164) (lf 118760544010310) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 139650862661696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513262256791060552) (lf 698134917183275016) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727329169461) (lf 17181925456) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887797112474035109892) (lf 918841537910636588) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1098981675319574676) (lf 7379517376979811090472) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 778323) (lf 1130538755796418572) (lf 778323) (lf 778323)) (node (lf 1711436586065690684) (lf 9076680864566774104072) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 118209782145171) (lf 112160655638556) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058205) (lf 9371810775139363586092) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 85222218137622) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 118756785913870) (lf 3473693) (lf 3473693))) (node (node (lf 88858040197222780681601030) (lf 100066832859176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 1080987067951611956) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845590604) (lf 16846094384) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3359063) (lf 9002902910864219226148) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 13087637548) (lf 14496366672) (lf 13221798021)) (node (lf 26941189316623) (lf 14362001486) (lf 26941189316623) (lf 26941189316623)) (node (lf 1531270608053633044) (lf 891787497707888648) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9298262528114529304756) (lf 135250333057128) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 112710479093893) (lf 107214463942708) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989974220161190) (lf 8265042157312772997160) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956932425629850) (lf 137998239399950) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 6051171644292049518604) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269907) (lf 8264898035527627112476) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 810743595673223214) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 90170355744804) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 118757188304916) (lf 3391789) (lf 3391789))) (node (node (lf 8486285992611741450374) (lf 11543363628) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118760746303684) (lf 8265105215404137693238) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104127590573) (lf 138001863278660) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539297) (lf 9076861023945032040484) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260750) (lf 139653010145376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834291348) (lf 1107970729612066824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577650871) (lf 140753864188020) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 131954817695811) (lf 1204243) (lf 1204243)) (node (lf 516123) (lf 9298113868637915480104) (lf 516123) (lf 516123)) (node (lf 6376054863) (lf 747682760227078164) (lf 6376054863) (lf 6376054863)) (node (lf 141304224686273) (lf 891789699013197836) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 319523) (lf 7379508363183486566428) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 131953072914478) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1130537657895387172) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 747680004737122326) (lf 3408193) (lf 3408193))) (node (node (lf 57727649128485) (lf 16107552814) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162573) (lf 9371909865326282195008) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503516619794991923246) (lf 140750642700356) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3244399) (lf 107759119401008) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 118760409792580) (lf 1138823)) (node (lf 15772016811) (lf 123157516910646) (lf 15772016811) (lf 15772016811)) (node (lf 44535523106831) (lf 1144031961552699470) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986913395) (lf 16846094416) (lf 7986913395) (lf 7986913395))) (node (node (lf 1006739467) (lf 918841537642201128) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 1080959579355201576) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 85221547048972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 738665112659066888) (lf 1024123) (lf 1024123))) (node (node (lf 99516339626117) (lf 131955623100483) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389140541) (lf 1080962878158569516) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 140754333892628) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 9002749776382260445198) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499013) (lf 131951864954908) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630151012359) (lf 8265060178308352278580) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040960235) (lf 1098969578946330662) (lf 16040960235) (lf 16040960235)) (node (lf 3359055) (lf 118758262046756) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483200005) (lf 878300893853155356) (lf 1098987168514834502) (lf 2483200005)) (node (lf 130304812884133) (lf 117661166649416) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309199059) (lf 698139315229851656) (lf 16309199059) (lf 16309199059)) (node (lf 16443662549) (lf 130856380489838) (lf 16443662549) (lf 16443662549))) (node (node (lf 11610988683) (lf 1008900885470511148) (lf 11610988683) (lf 11610988683)) (node (lf 1499191) (lf 7896026211044618059816) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 1130485979371716622) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 1153030365385375752) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 117659959222418) (lf 123155772080156) (lf 117659959222418) (lf 117659959222418)) (node (lf 16980091037) (lf 1080976072298299436) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 85222218334230) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 9076861011850404134926) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952352403462) (lf 11274928168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 1080969475899523126) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057873101) (lf 138004547862576) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391835) (lf 90166933454884) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543577607) (lf 12214362166) (lf 129749620686928) (lf 1543577607)) (node (lf 25841409253391) (lf 17046683726) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112149942421) (lf 137997836746760) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975162455) (lf 1130534364192292972) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1215997189164187654) (lf 131953475477556) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9076653868811560468630) (lf 7822338313941447966760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1062934733740933134) (lf 15101304989) (lf 15101304989)) (node (lf 141304359002353) (lf 7305649320498383061004) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1279038238836817932) (lf 6420241642551826022428) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047702576) (lf 7379517380278345973806) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 1130512369127571492) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 891794095449096212) (lf 3211569) (lf 3211569))) (node (node (lf 26940786663461) (lf 16107536428) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1080987068085829686) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167084) (lf 107762542248004) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309923) (lf 140748628820006) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622125) (lf 6420241649148895789096) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426780905495) (lf 698136016963354636) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323415) (lf 630578721601978376) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10134659219) (lf 954875276826345539) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 1080987067146305576) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 882786895388696596) (lf 17114603743) (lf 17114603743)) (node (lf 9482770506746634698944) (lf 1062926485121794060) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1368227) (lf 9371756723147742019612) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 7084369478396991160372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798631) (lf 91269867372582) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 882787997316579350) (lf 3547567) (lf 3547567))) (node (node (lf 3288670217) (lf 105565196386356) (lf 3288670217) (lf 3288670217)) (node (lf 12249124497688531386380) (lf 1144046259633373248) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507192058031) (lf 118760543928347) (lf 132507192058031) (lf 132507192058031)) (node (lf 3178869) (lf 14496170032) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 286725) (lf 3211639) (lf 130856380121136) (lf 286725)) (node (lf 92919873962120) (lf 117659824472116) (lf 92919873962120) (lf 92919873962120)) (node (lf 121509793800333) (lf 9298077857433082495048) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317913796782) (lf 1062958374113345606) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 4899020807) (lf 16913031292) (lf 4899020807) (lf 4899020807)) (node (lf 1369129474381430824) (lf 774711500119310376) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 119311441649815) (lf 1130485979237498892) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001717) (lf 666607518621007880) (lf 17249001717) (lf 17249001717))) (node (node (lf 7748434236364146507923) (lf 131955087138892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564827) (lf 7527055302971760164908) (lf 1564827) (lf 1564827)) (node (lf 23623114846) (lf 85222083919892) (lf 23623114846) (lf 23623114846)) (node (lf 3293443) (lf 5534689832924518449166) (lf 3293443) (lf 3293443))) (node (node (lf 88253503491431971867082756) (lf 9297978754052024352796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747322053) (lf 1080963978207084596) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 1130512369261789222) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 9076861016248450646038) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 3441023) (lf 140750642348100) (lf 1597579)) (node (lf 59926403964941) (lf 112163071557696) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644899552838074382) (lf 137998641618964) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 130852286480464) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 131952669949987) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 7527082322370501181480) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 137998105378828) (lf 15101272279) (lf 15101272279)) (node (lf 2089211) (lf 891787497708060680) (lf 2089211) (lf 2089211))) (node (node (lf 954862087519248530) (lf 92369446043676) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107757) (lf 7896026213243641315372) (lf 8389107757) (lf 8389107757)) (node (lf 942147) (lf 85222217875478) (lf 942147) (lf 942147)) (node (lf 3244303) (lf 140747018207246) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113757855906) (lf 1080980469271134236) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023060679) (lf 1008905279020580916) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 107762541953072) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244369) (lf 882795692287361060) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 131951864864796) (lf 140751985492038) (lf 11074084997)) (node (lf 1062952877763674252) (lf 13690847308) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929188018558074372242) (lf 747682759421771784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549813) (lf 17181925592) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537246853) (lf 95668451000366) (lf 10537246853) (lf 10537246853)) (node (lf 65424633159703) (lf 7379562412976084877352) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 85221681004558) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529118) (lf 140746615816200) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 188437) (lf 6641584557038233780252) (lf 188437) (lf 188437)) (node (lf 8523358271) (lf 1144008871808450604) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 1130534358420930582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 675621314945531924) (lf 3162407) (lf 3162407))) (node (node (lf 127004935774343) (lf 138549740404776) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091621) (lf 135250333057072) (lf 139104396091621) (lf 139104396091621)) (node (lf 3318163) (lf 140748494864420) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 13423370312) (lf 129756868477032) (lf 4764852231)) (node (lf 131403384971431) (lf 139652204838996) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330671253) (lf 137997836943368) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 1108015258960576620) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 1008913531800387648) (lf 11745222791) (lf 11745222791)) (node (lf 450601) (lf 9371864816135868874792) (lf 450601) (lf 450601)) (node (lf 14832738461) (lf 1130538755930636302) (lf 14832738461) (lf 14832738461)) (node (lf 17249067201) (lf 76971183046668) (lf 17249067201) (lf 17249067201))) (node (node (lf 14832345229) (lf 1080958479038251036) (lf 14832345229) (lf 14832345229)) (node (lf 581699) (lf 9297978763947629002798) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 90170356203556) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 9076861015148939018260) (lf 3359035) (lf 3359035))) (node (node (lf 26940786663433) (lf 105564793733166) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053954476615417994) (lf 963875879145553984) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 1130534361507938372) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 118758396723238) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 972886384317087812) (lf 548883)) (node (lf 11342758024) (lf 139650057355316) (lf 11342758024) (lf 11342758024)) (node (lf 1062962225558880396) (lf 131955086180428) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419363565) (lf 1130537660177088582) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11342520455) (lf 774711505823563816) (lf 11342520455) (lf 11342520455)) (node (lf 92487031301390908245950482) (lf 9371720700947792756776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804653068487) (lf 1130494775330652172) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753999134936) (lf 675614716265152520) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 3557007381) (lf 123158389325902) (lf 3557007381) (lf 3557007381)) (node (lf 2056371) (lf 9297942734051098345516) (lf 2056371) (lf 2056371)) (node (lf 17248821471) (lf 85222084116500) (lf 17248821471) (lf 17248821471)) (node (lf 3449251) (lf 738668407435853838) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044026257412) (lf 9298023790048298139676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 8265006135112823734324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621353597059760200) (lf 138003206160422) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3293511) (lf 747687703466000420) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 116561319460899) (lf 1107993268392362052) (lf 872488965)) (node (lf 33538124849165) (lf 123158187999296) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750395977) (lf 129752774959212) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329415253) (lf 135250333057104) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 42333143932939) (lf 810742501865848876) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702322458773) (lf 1080962877890134056) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368585) (lf 1130534357749841932) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065756268) (lf 882780299124572168) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 7896071249239915102252) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 1130511268676403222) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 882783599270068238) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 94569274638376) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 8265096207105371308084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792429645) (lf 10402529328) (lf 68726792429645) (lf 68726792429645)) (node (lf 3342675) (lf 972886382169604132) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221601413) (lf 11275624488) (lf 1107994367903989830) (lf 13221601413)) (node (lf 26941189349391) (lf 138552156323916) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135158293) (lf 882780298318929928) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 138004682096744) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13758603405) (lf 918833285130780707) (lf 13758603405) (lf 13758603405)) (node (lf 135802505322663) (lf 900812289685913640) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 891797947900542990) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 1107960283043528712) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1269787) (lf 756690504540028956) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 9298122878036193493036) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 140754333909014) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 7305649324896429572116) (lf 3309863) (lf 3309863))) (node (node (lf 127005875298439) (lf 100067101294636) (lf 127005875298439) (lf 127005875298439)) (node (lf 110514274869385) (lf 1008906378532208694) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091565) (lf 891820488761327684) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473761) (lf 1098968476817358884) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597689991) (lf 1597518) (lf 140753461166184) (lf 9597689991)) (node (lf 855780147877691534) (lf 139652339056726) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406036) (lf 1130534357481406472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 1130538762373087342) (lf 17114783927) (lf 17114783927))) (node (node (lf 1171593) (lf 109962102161480) (lf 1171593) (lf 1171593)) (node (lf 532521) (lf 1134999473396236328) (lf 532521) (lf 532521)) (node (lf 6510338135) (lf 1130485979774369812) (lf 6510338135) (lf 6510338135)) (node (lf 17249050849) (lf 972885281047347212) (lf 17249050849) (lf 17249050849))) (node (node (lf 1843393) (lf 7895990175650529263644) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 900815588220796974) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1071946881670430756) (lf 7449944167) (lf 7449944167)) (node (lf 3522875) (lf 7305649325995941199894) (lf 3522875) (lf 3522875))) (node (node (lf 57727112241161) (lf 116559910174766) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 1080980471687053376) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291503) (lf 1130538759554515012) (lf 69826438291503) (lf 69826438291503)) (node (lf 3309933) (lf 891820483057057840) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 9002902928456405270596) (lf 1204357)) (node (lf 11611234443) (lf 12214452278) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139655) (lf 131955623100494) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541484) (lf 140750776918086) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 110512261111941) (lf 900812295390167080) (lf 110512261111941) (lf 110512261111941)) (node (lf 12282388627) (lf 7527055300772736909352) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 1130511268005314572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17181884632) (lf 738665108900970504) (lf 17181884632) (lf 17181884632))) (node (node (lf 99516339626131) (lf 138551552344142) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227824150015983770) (lf 810742496161595436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942040) (lf 1071941933398343700) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178761) (lf 972867688995258382) (lf 3178761) (lf 3178761))) (node (node (lf 99517145063557) (lf 9298077833243826683932) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 1080973873811882036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621353597059530792) (lf 1130533259983028262) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3391821) (lf 882795691481890852) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 878296495806578716) (lf 108858631127110) (lf 1409392645)) (node (lf 95119232770189) (lf 112163608428616) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1130480481410842632) (lf 5839167571) (lf 5839167571)) (node (lf 13724936101522781798452) (lf 14496784488) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9887797121270128132100) (lf 94563234840611) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1098977826827436180) (lf 7527091329569755938856) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696389844098957338) (lf 140754333827084) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 141304224719085) (lf 891787498379329544) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118209782145159) (lf 10469621788) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091061) (lf 7527172396562072010796) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 137998776270870) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 78072305549326) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120685952419553314) (lf 105564391079976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120453701) (lf 9298167918430513791028) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429788191944845590572) (lf 10402725936) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424599) (lf 9076689887159191650340) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7231862348606289805445) (lf 11677491246) (lf 129756868477008) (lf 7231862348606289805445)) (node (lf 61026184060967) (lf 15033172046) (lf 61026184060967) (lf 61026184060967)) (node (lf 1531287650685304852) (lf 891797947497889800) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2023543) (lf 138005219033192) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 954862082686738484) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220161174) (lf 1080973873006575656) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305045) (lf 118757658837006) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099197104318) (lf 6051207673089068548108) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269899) (lf 1080956280014962716) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 7896017207143898185774) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 137999715532836) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 7305793440084505690132) (lf 3457325) (lf 3457325))) (node (node (lf 8486322021408760414342) (lf 116559775957036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514207752328) (lf 1080981570527608886) (lf 110514207752328) (lf 110514207752328)) (node (lf 130307497500845) (lf 118760409694235) (lf 130307497500845) (lf 130307497500845)) (node (lf 3162467) (lf 118758396264486) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 16913399932) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 1130538755527983112) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 140754334679156) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1543675923) (lf 131954818703432) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558540946620442) (lf 8265105207707556298792) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 1130494775867523092) (lf 8523604055) (lf 8523604055)) (node (lf 141304224555201) (lf 8707754992490189996044) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 352291) (lf 7527082315773431414812) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 1080981569990737966) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 1130538757407031332) (lf 7449927751) (lf 7449927751)) (node (lf 3473729) (lf 1107967979624464406) (lf 3473729) (lf 3473729))) (node (node (lf 2751766537) (lf 138550143057966) (lf 2751766537) (lf 2751766537)) (node (lf 59928551661581) (lf 1080987068756918336) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735787) (lf 140754334285892) (lf 140203907735787) (lf 140203907735787)) (node (lf 3285391) (lf 108857020432432) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 107759119499332) (lf 1204359)) (node (lf 15771984011) (lf 16107618358) (lf 15771984011) (lf 15771984011)) (node (lf 61028331806735) (lf 138554572243022) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852679251) (lf 10402725968) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 92364211552291) (lf 9597722763) (lf 9597722763)) (node (lf 3557072917) (lf 9371729708147047514152) (lf 3557072917) (lf 3557072917)) (node (lf 9076798001593970114710) (lf 137998105182220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 747672308155727880) (lf 1040507) (lf 1040507))) (node (node (lf 117108525670533) (lf 131955624009812) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 9297969755648862617644) (lf 4094074925) (lf 4094074925)) (node (lf 827459) (lf 738675561106538518) (lf 827459) (lf 827459)) (node (lf 3326217) (lf 9076536752677232869390) (lf 3326217) (lf 3326217))) (node (node (lf 125906229502117) (lf 1134992876326469660) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848834) (lf 1080976072835170356) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 1130537658029604902) (lf 15906726091) (lf 15906726091)) (node (lf 3408207) (lf 90166933192740) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630683653) (lf 878307490923020316) (lf 1107994367903793222) (lf 4630683653)) (node (lf 130303739076749) (lf 123158724870216) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 698140414741495816) (lf 14295916691) (lf 14295916691)) (node (lf 16443662517) (lf 138004682965102) (lf 16443662517) (lf 16443662517))) (node (node (lf 13758472331) (lf 1008913530458210348) (lf 13758472331) (lf 13758472331)) (node (lf 7986405427) (lf 8264961092519480180776) (lf 7986405427) (lf 7986405427)) (node (lf 2056413) (lf 738675560569667598) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 118756383260680) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 963870385950048390) (lf 16107405340) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9298023808193998979228) (lf 9298077842039919706156) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925315) (lf 137998776467478) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 1153052356020912142) (lf 3227941) (lf 3227941))) (node (node (lf 100617059377319) (lf 116559507521576) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 900819986267308086) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873069) (lf 130852286480432) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440987) (lf 1062939679261327396) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617319431) (lf 13087719478) (lf 130849266532432) (lf 2617319431)) (node (lf 34637770711055) (lf 117661971955796) (lf 34637770711055) (lf 34637770711055)) (node (lf 134704738771141) (lf 118756382826504) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975031351) (lf 1099008061853302892) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1216014781350232070) (lf 1135014320561684532) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 4362526773) (lf 7896125290236420390952) (lf 4362526773) (lf 4362526773)) (node (lf 14832804045) (lf 1130533258372415502) (lf 14832804045) (lf 14832804045)) (node (lf 141304359002337) (lf 738667310071709708) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1279055281468424212) (lf 6641602571436743295004) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 17248559293) (lf 819750794927980590) (lf 17248559293) (lf 17248559293)) (node (lf 16443613413) (lf 90165322481691) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 891794097059708948) (lf 3244337) (lf 3244337))) (node (node (lf 2751782949) (lf 138550008840236) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 1135039059707527222) (lf 5302231115) (lf 5302231115)) (node (lf 8855504637150434525356) (lf 138001863475268) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342691) (lf 7305793449980110340134) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355901063) (lf 1966115) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 6641602578033813061672) (lf 35737416622121) (lf 35737416622121)) (node (lf 12617996332616565440534) (lf 1130481581190922252) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310323383) (lf 7231790284410349322248) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12013707411) (lf 954875284275494988) (lf 12013707411) (lf 12013707411)) (node (lf 1548443) (lf 9298167911833444024360) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 882790749048438804) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 140746884251660) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 7084369465202851627036) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 7527091336166825705524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 137999849750566) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 891795194960723990) (lf 3178821) (lf 3178821))) (node (node (lf 7046832169) (lf 109963242962996) (lf 7046832169) (lf 7046832169)) (node (lf 130305886871749) (lf 9372081002112122585152) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735727) (lf 118760544624710) (lf 140203907735727) (lf 140203907735727)) (node (lf 3195253) (lf 6979977264) (lf 3195253) (lf 3195253)))))))
set_option maxRecDepth 524288 in
private def p32522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd2900c22d0aaa0fdc8ed51ff87d202d28fec75b050947ee074824b050947e601280e8a3ef011404d48038ea218e43b88802a39f01b48e751f5845a47d23b3c8230ece0bda8fac0f11dbd47ce8e6912f1f4d46de0ba81e7236d47c6046857f06ce1c7c38e87710f8e1e443a783a5026246ea394c7710e5147be2bb842122a547b616091baa17705f485d44758cea0b62238c471097611d28f5c675093547a61b68394a39f46ec8ac82bd239e3f128f3d15323cb0384393878ca3c70c2c13751e181de3c523adc75b0e8d477e17e826ea3bb0b040dd51d386da013c8e951cd88c2118c8e68fa6a2b305d48ac51db8b3616e28ecc48722dd475e29c853b005547561b382c7231a46ec8d4d1a90f1d474e2048392a3a3101c20084d48917122c26a51cf891204fa8e6c5591f85472e332854685970b2c16783168fb3204c3ec852883af05f40eb51c98cc61ff48e3c81110091fe63c785f50f8e1fe28e2c17500be45662be9158a3870d9401a8382a38311dc15e813ea37f124426a51bd843a0c5a8a3d1470f0146ee0ba857f037546e640c87cb0a0946de12a81b8a36b092c07451b382c6012c88a5191a3221d428d8c0130046159422f8394a35f118409251ada17a1e2a8d5c1491ee146a63e3874ea34f160434291a58a7a18328d1d19d0b2946862ca919fa2a6467689287e0902f095c0dc449d86de0f3c40b449b8936130c24e519b810218928ccc43b0931465e31185650a8d46562b2845f225d1dee1b6877aa3270b1c8bd51918ee21fa42c8518f806600bc76f518d8af611f41d2518b8f8e1c728c4c07101350b6e2c3807507610b6616c830305b544660b99118a2f705d48bd518782ea0b0c0f681bb227a165a8c2c6070c1a1b8c36a518382ea09540dc80dd23031d2c393c8090e4d45fe00b8013027145f6009813aa2f715d403481ba87570dbc1d542bb80f60eba15bc2bb05f60ada85dc0812175050625f84b906ae1b5209ec141003e04f287bc66f21ed45e60bd804d0349179607e81228bc3179429685e08eaf1fec3ab51778ae616528bac569035945ce168820888bb117426a517186aa0b4a8b7c0fd027545b63b887e8a15b1584856418b82e600e4118818aa2d703f4094516982420ad28b3c17d03b316240ec516586a2432a8b1c36d09ae13641cb476f85ee1df43b75161887a18aa8afc7e322bb204c3ff515b82fe085c015513980c244e28acc2c30375455e0108546a2ab15fc8a9c367074545461b3806d074920063fb8800a29f0a4418b514d80a604928a5c17d0b0a151a8a4c60b0e2d1cf6046873d228f204c38c51458fca450e404875ea283164c89fc1b9227b182c3f047a98f8e1ea23adc8110eb544ee89287a2a2730d9c1d1808d0f12204438b513787920ef462c5135842a09ba899c29f1a3144c6229881b0f67203c3d9512f86da0f4c40bc0490729189e2a386a90c4e1352386c8170e1a44b63e58506a2570d941c0512986ce0e7a893c73b224b20443c451238982134c206512185862ad288fc17303151ac634e86b0a23b0d942a783c30701446e391873ea2330a7c2a8803d0319445e32986bea22b03f4092511387be0fea886d10d0a0d444635384ff0d021b52876c34521d9443e19385b30d6944361ae910b8fa21f4c3bc51098d4a138432286c2a20f0d4c36b46c189ca1b02096c6a50d7e1b04311855f0a8d049e093801702591c1602983908e0700443828702876701fc1d951058d4e199436a84c30c55440e28486cb220342043e450ff901e1cb21d9c36f0926161c1d950fd86b21b6287dc56f0b2d43e62a8818aa1ef0d5c369445b88b6119426a50f585320c5a879c64d0d2943c614882d4a1df014c09450ed863a0d72875c8110fc1436e0a990daa1d303f409f46d98d4e1b62873c36d02f6015401550e5887613523f9c8110fe533866718ce109a9438e86f87e2a1c315a402a83928f0b1f1c3c250df90261cf286ec0ff062d1d1607e8051055e04a2385c70b0e8902a60ab80a8a1b713541808168a1b30dbc1d650d586de0eba312c36f21a90aa615485670c4a195286bc02502851abe34e86aea1ab162c1d750d382fa0762868c1030271433e07e8138a19b047c08c802aa197085413a50c989be11b2863c36f076543161b7858b0765430e0be858b03b143063c1872390121c8a3cec8230f391fb640487eca17f1a9436050bd90261e0285dc58b03ad42e600680010aaa16e41c087ed10121e0a3dac8230f691e8639887ca8e231c443d0475590321d5285bd0830f951ee63e987b88e1f1c3c3db50b58f0a1f1c3a150b3865a4272369c6a70da542c600680010a9e0e042ca90af8f02204c3f150ad8b3a1772855c5810c0542a610a8270a14f14dc29e8602a14b14ac2968602a1471c4c40e50a1815616a484e509f82fe060418b509d842a091a84dc3e309a94266352833b0bb21b0a359c69d0d65425e3ba873190321cc284ac19106660902849c37106e61352848c4370901423e084862d08dd4236148908b842a0ccc18b508982a2057a3ebd0830ee91dee2b283948c1720443a346098c1214d430547158e2a1dea380c7010fae14a23acc7fb0eb1421e07e802aa10b10ec23750839032205a840c823104141fe0558246a0fb0bec16a507b866a0aca83cc333048541de1ae882110461dca389c7130e6d41d60a8831b02bd) (ReplayFast.packedGroup 6 0x5440ad415d82a205721bec36506f90dfe1b2837e870b0d941c241bd82ea06f20dac17503690e961b383a4837305d40dc41b782ea06da366c69f0d991b2634f86c88d8f1a7c36343a186ce0e8235ac69d0d691b2e34f86ca8e731df439c47ab8fa61eaa3b8c7d30fa11c263b887088e3f1dc438f47698f8e1da2383c7c70e0d1e3e3e3878e8f371fec3cd47938ff61e4a3b6c8190ed91bfe40c86fe8f2f20643cb47ad90461eb2147c7f7051d1f063fb880a8f4f20243d3472190261c823b5c8110ed5004640880108a531f7c29447bf8fba14a23dec7db0a5112de3e284b68f771efc25b47af8f8212da3d6c7bb096d1eae3e184b68edb1ef425b44398f5e10e23b5c7ab08711da63d6843885ef1db417b47658ed60bda37fc76905ed0a3e3b2828e80231bfc00847078e0e0042384c70900213e3e2bf806d1ee310748a94f518b060eaa78ac06723dd3b7e03691ba85b70dbc16d42bb86de0aea6b0c17b22e9357e35491608317155c0c54b6b80da4552360c6a50d8120860fc91188e0b0db4382480f8d4e441a083c155020d18ae354862a844305fc11046d18d4e1b4236ac6a70da91b5e35386d683ab05f40ea41d382fa074a1f3c37107cd05a60a98168835b05ec0d641ab82f606aa0d3c17b034d06a60bd81a883a305f40e8439186da0e421cbc36d072d169e35585a68d7f1a9435f46bd8d4a1af235dc6a50d750ec61b783b0888f0dcc22341a582f60692361c6a50d85201619486b287270db41c9438f86da0e3a3ffc587240d1fae1ab91108f030204861475f86da43823a3c4e521310ece033806d1e190926185830505a900161248fad000a019c3af439f8ae60d9c8d1839e849309243f4874707a23eea1d6c61d0c7109261d68f8f1f7a1fa41e78fa70a9e0ed42ba824907663f14911806523c10eb61b787e9049201c41d684871f751d7e3c08f148e57164428d85f4837715d40ba9221037509263f48f710ebe01cc12480ef1e2a018c312800484933dc47dd87e9076a0f44395806b1f59091612282fd04911e2633a86948ec70f3c86a475f9ee23e3c034875f076a1fa47c78069000a01d40a38f51041247da3afc72b1f751d1e2c587e90e6f01d486a472b8fd200147de92250cc23f142b887371f821cac7c78f9b090307a4240473787a201d4396c58321a91cae1e880750c4919861e8836f090a0b6a1d1c59d0bb50e568d6915284b315cc3a390eb22ed00160028fba849f15848e940b986aa4232002d225000a06bc7de8fad0ae6082405c83b923e63e9a05ccfbd000a07b49128fad0ae61fa46b08d5f227e488c8bb8f51028e3dc41c0844d1f4d00167de8fad0ae61fa47c7807307460ed41dc8fbb1f4e4894024919501363f0c0ed8f9b000a3d4415180f101de3b7c78a809d1f8e1a2c7e2861d0172204c0afc7e30b2102e601b836d0e421ffc31c8449022247fc1c840058fd2012404d81db06da48947de8d611abe04242308395072215841f48fbf0b221f8c3f28813101203c407787eb0e421d8c3af8edf1e2a473c04e822d04b2093c05c8289016e16e418d82eb05ca001c002852502be0a3c39b82f70fa61db21d1cf8f24063eec7cd92171f8a3f1c7d683671ea243f47de81ff22ee1f844088789231a3dc42b983a508ee1fa403980fd027e0b2415e8805008a1a347e1861d0cc20e8c8fb84af222a41ec09443a39f7a3eb42b983671ea243f40ff91770fc220443c483a508ee1fa40398f7101fa04fc0df86c51f7a3eb42b9836707460e9427a87e9010a35840778515029a3c54395872d23de208c4078fc110421f3430486cb0a161bec1a3834d16d5480e7c781471ee23eec90182d1091204f2912c7e91f7a15342a78fc3232a3e9a901cf9b1f8a3ef40ff8fc71f763ef47d6857306ce1fa434685151f86153415192150c3a1f8c3f0881310221ffc3c492030c720e947d3844908ee0f4c25947518ee21d428e0c1ff0b253a660f68e988e8f05d41b387470f1206ec8e083a4a3eb11dc09f51f39f7a3e3c0f687e90412164422687e11ee220443a38e98a39f1fa48fa8284a2830f8c208513fa1fa1fa47de857303da16543f088110e8e3a647b8807101fa473a87ec7e91f7a15242a791f28f6f07a40ba90fb04ae44fa3c0c0ef0fd112060ba82572281113602483d323110e0e27f90fc870300fc1b387e30fc2204c40887810f120e041c183a50746113427a83df096e1edc240522383da4564910d13d0b29487e1ed90d482cb059406c521d8f961ec640c87b088bb119c22e47e98fd23e6a8eec365070546ae0ba81ba9d3305d42ba91dc83b301f40be82d103b1205e0ba88168fd31fa47dd8e9923561fa474c814902963dc47a8807f22dd486e25b87b78f6e203c3df52198aea46da8d5c4872355484603d90c6a39b153c8c7c56f0b251fa674c814b1f763a647d681491ee201847de83c104023d448e691b3231e023438f87710fd248547e1868d1f8d47360308fbd0782080423091cd1f4e48448bb51b9a3721ec290bc68b1f8d48562a69176a42716743678602a42300d47de8201241f1f9c38ec7c70e3a0232906c0812189482e8579176a2db1c7c8b68592891f45b438f448b891e122a904c7510a521dc43ef43af86de0eba903c36f00fe124c1d843af876a0eba881c4f32205481640987eaa407156422886388e4b204439247f59012)) (q (ReplayFast.packedGroup 6 0x3e562aa809d007608b405b90c12255037e00280dd01be3e527e6c0f11db93e561da8f9481bf0ed41e780f100ea3f34408825500ca037c7d58ee3013a0fcc07087250f4610c27e6cf9f1f2e3b6c2ba8f9f1f7f2e9c85e87e30a9e163a7dcc50102e13e9623581289f2b44f47ca481183d220427cacf9910223ec27b9c3f122392eae7b983d117553dce7d783cf1f513d4e85386849e9f136c35d4f1b8a96163a785c0691d313c2626b846c9daf01947df4bab87a63e925d4d113220d20467dc91068743058c0934395883e431c2c18f9485b716743ee40df883e431c2c18fcc81bb001406f82db102201cc06e8f0b072a026c0228ba8872b076c78c85990fc61f9485e87a71e2e03c476a8ba71e2201240a38f0908c212cc1c8850107d210d206ec81100e6204c16d80df000a3b5c03183a1013600b40248043008a037420e8acf072a03da44ad13b08610e560ff81471ea503de7cf8f97072a3b6a06ec0631f623e9476e8f4f06ca2e9c1f9809d01ee1dfc3c1872500221c8c44a80b701ba09ec7cc43a1800a037c16d88111dae01cc40981db1756107404980f11fa2051c20e80631e363b8c7a98f7307421e343d38433086214041f984b308c23eaa7b9c47d1ee53f4678d8fc88237046c0834f739fa21a2c7e94f6f8a9a16525d5c1db1f622eac0228faf01e23b7487585990fc61f9485e87a7086a140425984611f4a2e9e01d8ba69daf01cc4098f6f013601240218ed69edf01cc4098f6f00ce10740ed8f729f9f15648ee4a3d947a04c4509481185b6037c4088f0b1e1a3c6403485751e1e07a41048ad3026246ac7dcc60b232d3ede857837c9f6b46ac8d483a49ed304c41d24f1f88c247a2408c2db000a460c10480f11e3e10747d88f8d1f323b7489e8575013a204278fcf9b159d3c76218859307d246725c0cf6f083a3da240cc25503710b6e002881905b63c3403988131f6d0b6e06f88191e16001416d8b809753051c78442db9f6e3c645d4807505b615d402491951e3e026c78e82c703b615348c8917a9757051c7a74819975601cc4098b8101be00145aa915f0092026c0ed8819077a3ed425985151fa53ed65aa8461230120660028b55232a3ee47da8b550a2a1a2c259908d08c20a8c40c4baba3062e0406f800516aa3f3c8ca8fb51f36457c16091a300c646ac30587e101e241ec5d5809d1f8e10747d8854d0b21468e2ba857f1f613f3e7c683bd1f253ed67e783bd1f6946060a38818a0f73b8c1de8edc9f8f09547dd4b81800a3f1c5c08f169f8f01cc7e34b81800a41ec7ce91811f5e10747c8857f170141ee8d1804900ea41ec04d519d8a920e4a7b9cf7321fb15cc8a9919d0b313da67b480651ede3dcc7b581e921f946ee2288c02a35b14648954f6d807615cc5d391ad07490e5601d8ba70ae60e5276bced71ee63dbc7b68573083a019c01d8395174d46de3d38782a3473ea41e18fc8a32f1f842ccc5990a32165a8c6c0f7006e0274381518788d21dea8c1c07521b146067ce917583ca3e428b9c3e3015145866ad8d5d09a9457e7b983bd1edd1c1e383874ea2ab0fcc895513fa25614648a940df81be005c038813aa27b3ec47c681e91f31446676c83f31f15445e8579098a22744f484c4b5596aa3ec41e18fa4a22342642a7803f0fc642f48ee510f8ae6454a883c06504aa15d40dc50998a9e164a83ec58307613ede78c83bd1e252eae7cc83bd1f3d2ea678c83c31e212e962b99153227610ca5c0c06504aa06e48c080e281bf037c002447ba0fa0d8206fc071013601c48b780df22e604f206fc07121b211ec5c08ba501e2076c06f841d1e323b547848f1f0ae600dc2cb87e3217a45745d38f11232a3c742a682a30c3a18e422484b30a2a1a425d3c3f322392e9607881db1e9e3b748758037174a1a2c7dc4ba59f623edc2b885970fc642f488e8fa5232a3ed4151908c970311ec0ed807121b22e047d7841d1e2d2e2e34c86230d2d2e0686c90991f5d11ee0ed807121b208248b7847b221e0ef420e8f1896ab0ef41db8faa88f701c486c82091f5a076c88883bd076e3e7c78c8f531f56465415b8fcf05462e9488383bd1fa211ec3488515174e2ea437186fb17562e2c32f83471702141c0df87c916aa420412d86caa22301c486c910f9f5a3ec47a783c31f4a46547da82a3211a441e168813ca11b3ec47da854d0d223edc28a85710c3a12cc2c88449211943f62bf82551f4f3e9c5b540df9e363c647e88ee300ce15ec04e91530f1a1c9c06f4f1b8ae6165c3f087e5224a1e9c8a9843100ce0fa476a83f307ea3c448708f1aa1f315342cc50eb87d20fcc1fa8fa51f6643862b08392a18700dc38150999f9215cc2cb87e1224a454c0338f16a11b457c31c507b84123f1e4098fac9f8b3e640ff8fb09f8707fc7ce4fc1817600aa7dfcf8f0afe09547d34fbd857a1a127ddc0e1230206e27d6cfaf077a3f227d3c7910ea206e27cdcf9b1f3e07947c94f9b83da07fc7c448238b0a075240ccf53077a3d3a409c58b076120460329182901715d48c344818aea1202404c54b23811ede2ba87b68ff715d491147f780b648623efc05f236d1f761b691968fb701b48ea47d386ce46323e8c06d23d91f1e0b990f88f8b1a7488747c38d4a445a3bec42b222506260b98188831f05cc0c7418782e6061a0c6c173031905860a8816082b7) (ReplayFast.packedGroup 6 0x964769802d006600c47ea8f670ad241ac78fc3cd1e3d3c4e12c8ed32012080479e906b24663c4c819523384b23b4c1e0900904023cf402d80352463153c917c08d23161f9c8bb4f1384b23b4c02d92191faa15cc1e0922f07d2419420e8f12a45f0964769922908c241947b3841d006244e2916c491218d48ae2a88624a45315a402a8396a44f0234875d18b21d5488e8a18284a43315cc1e0803322db15448b65203a33a3e1a838c5510ade43f43124597805e016c046451b8b2e48647c392030a363c14838906d0ade3eac12c8ed32446016402f80611fd6414c8328bab206641ac912c487079a204a911d20304b23b4c28d8f05005e3eac0465219a4060964769851b1e0a00bc7d5805d011a165e901907120da15bc7d5918b0fce165a90bc05523d1482e017920ea40f00bc2b7916da2da0232901d06d04b247bc769451ba0da0964769851b23df0f24832479b87d244aa2facfab04b20234769451b8f363eac12c8ed301da3cf402d808d01da3cf4838906d0ade3eac38b918b0fe61f9c80485930a3647bc2fa479ba0e241943cd841f01da3cf23cdd06d005a096476980331faa00d481980311ece480c839854d0f36414c838856f1f56164c3f287a708620fa43af83cd20d5480e2b491ff88d20abc1cb80d103591e6e838906d0ade3eac12c8ed3073201843cd915322721e340168033006a00c43d38fd520663d9c2b49065234210c4788854d07d20f648398463072d46862b7841b23411ebe02991868f37106c83243fda3ba44ac21b83fd0f361eba40bc579102d47ce23b90c6a3db0a848f651ef883e41928f6c55b031945562ae9154a34715dc01791a2a3cb0f842d351e185220b5a8ead1dd23a71e1c38f808ca39f052c7b351c1811a46de8a481b8a35315dc8d1c41b2271467612c81491da5444e2c581d4a1870efc8324fab84b23b4c0fe90089e2f0ef42c94625807208a488f425984b241b21c0c069058246aa12cd0090c4a3fac0f2906b0aea0964829807507a23c5c2c887e10c160e040348f871ee3121c8c14f17a0d6153c2a69033232a41ca1c0c5750372095c7d54259a35241ac12c9033232a41cc2a686251fd615d480481e52226165212cc6251fd601b42ba900903ca398c733854f077245dc0dd82c11f0e0e04038825901fa3d9a312d06b201241b40ff862507a20f4c82990330a9e3c5a3ddc7b30f75189631282051faa3dc483582a120e64654819900920da07fc83283c30b321f8c85e8ba721853dc68368625040a3f542a88073234518967b8807323ee3d9c31282a3053e41cc7ea80471f4f159c0d5462580e6402483681ff0136012402390330c4a3f527b8d06d20d646748ca9033053a01cc80481ff0a9e18947ea8047040a3dc2312c54f00e6438c7d38624a33b0a74039900920e646747ea81f10ab641b47d391a3a34618963129052a3473f5480481f120da468c8d4c3bd20c9468e2b991770fc61f8486f9125031a000401c91531e0a03ac79e841d20c9438e02083b9031a438c8bb4fa7a0d60ed41e883d320a640cc8bb80411f4e1f8a8ced07300e641ac8048047040a41b40ff854d1ee34674829809b1e2f15cc83583b507a645dc83290330fc23c5c8928f0501d63cf40338f70a33b0814023807307a2162c85d918903aa465e148835505ad451614291450b31460625c8498a2f714ac86a515f808e026a89fc333213944f6068840ea2271f843059107222544ee8048ed720c94466039809aa22f19346af511381de3cf287ed0df0fc6164a875c7e70b3143160788410974b10745d250c381e23c12860c7870e160632846c1d703aa06ac05c81a8a0f715a40d54fd38ad206a27e6c04703493eae39690709f4f437c0c64ba98aea2ea220ac57503de06e2207c40f097a105278ec57f00da095c20d8fa69e33174430a4f178a9e482c5d34f118ae60ef48a9878d224a1e9c3f08f1c9dc709b42c290d29dab09b44114baba22e2e9a314c4450c52041a06fc29d024d037606f8f1701be03741e98f111e3200141da80f11daa2e9c78790bd03fe03de3f1859881bf001406e83b501be2eac1e980f71f56019c20e8fc301e23b8a7e2c34f06c13f0e01d83f31db13ebe283876d0f953b6621887a50f4642f4892913e81ef019c20e857322a644943f08ed901ed2eae5d58fc89f27019c78a825b23c92eae06f8bab01b93b660ff85989757019c002841d076a3b621cac58903a90a1e172828681bf037406f83d1072a2eac1da80051f8a16643f190bd174e3f327c8c2991abd037e06f8fae9f1b08742a34f8b8c1e15aa789c89522a517d612d85f49e1b11a41cb4ed99f8643f47e44e998ae6153c8d04b818a6a176a06fc0df00e643123c5c5a50e4f028411043959f620f447e440e383ca1f4206fc0df1e1a001406e83951e2615fc78783b51e2e0f4c78c80e31e210e5678783b5079e3c64788857501c707a484c87e3217a2e9c0788ed481bf03741da800501be107403380e31f220f4c7c9857322a61e343d380f1223210c2071c0dd076a037c0028f8f0f1a1c9c033841d072a095407140f781e203da1cac0dd076a037c0028f8f0f221d447cf806707320e5474c8b80872b3e3c3c5817500ce0d9c03880f11db602748b7813b1e9a03d486140df81ba0ed400280df1f1a01d41e783951f2603c47c591191db210c47e8d1b7174d))) (q (q (ReplayFast.packedGroup 6 0x32a411484d309820dd420992a51165109617f8311048e4a846ca8ca90bce055c1b6836f1bc2381c01d857f00da10946b582290aba077488f879f0e75109629881a9084a39223cfc60b103206e48da8cdc884b076c6ca836f1c0e01b42bf836d1bc200ec6178311029e054c18383b90a9e4a9c3c2878f23ba44ac5d39153074a0fb421b84f50eda1e7c21280db04aa09bc41d80b111594a9e2bf87e71e2e388a950c4d302aa13040ab817d00560db41b7853108264a846548de11c0e00ec9538d6b0352076c1028c691c920f1c954c06124614a9e1b68de1045222d4952c3f31c454a8e030808ca5431304269836d08264a7c26084d306da104c11588b5254232541f88c9ca5430db4950529f8a620dbc1b6929f045a22d4950c3f707ea374a94fc15502a6325464c8c890aaa06a40ed8205186a329401a83c70ae6164c3f190bd23ba11240a5812519014a766568ca90a960bfc1888247192205541838157191a09c412b929b045632240bd90e7005632541b78c9900da0ee4240529b82aa055c45688ab00554a661158c888e3b05f40aa81570e3a076c1008c35008e00ac29881a88e3b055c0aa90e7192a15bc0be929700560dbc2988c9903520ee41028593186a1f9c01a80610e394a5e0238051186a052c64047c389c20cdc3e1508d8b160204846529581620582949c20b02f600ac0cd8546a52317f486a45bd8b7a17242a352638dda498a947c6ed067a13a493e90bf0c761942946c6ab0b461352945c17f02fa09ba944c4f30d3e05443b65287855e49da942c21b04e94a0e1b68371081519462e385bb0a8d190632086510a8d2fd627784f317e94a061d383d481ab03540b4527f8996131424c503789e628d2760d01f1d820eec81b527d867a1afa93dc43708ad49e62749262846b0c6413e8234a4ef159c0d642778cda13fc36a427384ee0c141395187a30e1f1211ac213046949d62e6840aa4e706fc16c526f8bfe49ba938c355037e0924138526f86b21b5a0e9c58903a5496e22181069037496c40d526d89fe203a935c563035147be08491ee834f158c0d352698cde1b52933c1bf04e149962b385630d85498e19e90bea4c31b8c2ff90f6a4bf1bbc92ec6470d7d496e3d98456a4b307248b852578b9616fc2a35255868e1b22929c3230c6a1aca8cec33b233902f606480bd005549460c88206a49f0a4415a524d898a1042925c21501d149262b091e8a48f1f5c35a524589961042921c33b0dde136c35f519d89b64672920c565072548fe2c281d2a47b4204365523b8392039c137519d8de6467291cc2412467158c0d55203865216a435a51ff83220aca8fcc43b092d47be31682b4a39f01e4015519d8b9e42fa8c3c81d22771dc428150c38ba2421e06882469ea716047a95073869a27a2836c587075541ae2f886caa0cb043c84450538616090a819c7ab105540261a8827489070e6c2414feb8cbe1b2218fc31f016204540ad47b98f7220aa7eac5870e6d3f3e32b86c89f6b159c0d34fab87ce13527c3c2410432176a7b3c05321c13cf60df826e9e0b01fc86c4ed38aba18922fac1f10c490a3603b908684bf15fc0dc42598e7a189206fc4771ccd02d612c8ed3016a018406f40b5816a037e1469052816b096476985f5005a00d4018802f20663d9c78280df20da15cc12c8ed3078217d40168035206600c47b3802f1e0a097c1d287e10c1602d206fc2591da641b41e0857301bd097e12c8ed320da0f042b9878f0fce037e12f8fd50ad241b47d58f6f01bd17d612c8ed320da0f042b985f50e2e182c89280b507493b8e03c8ee29ccf01dc8fc81428ecb01dc09d4759867204aa05ac47704b23b4c05a919d1f0e052c8b78f66816b3eac05a807900ee3fac7c381311dbd146e019873d2455097e12c81830422097a146c0b500f6399c28d42638aea017c20a91ab051a0d2413187590ec93b562ba85510b251d4e03d872c84bf146c12c8ed304be1d4c1da872d2186414a3a9c25f0a361d4c8298e678b06431c919906a8ea709647698753239d398e2288fce8ea7146c12f80b504ba3fac90180fd0afe0964769805f1f5604ec8678477057a3ed21d7c71d0e9d097e05a80772405097603c8ed4816b41cc12e82591da63cf402d80b5206600d40468719217a48e4901825f0a324774895844923663c141f9906484bf097412c8ed31e7a016c05a9033006a023438b860b075e3fac40c900884bb096476980b520660f1483240b5875e3fac12c8ed31e7a016c7318e67016a41cc836913b1faa00cc12e91ef011909762a880330aea016c38c871721be182c3e3818d0fee10548d5828d063e097412f87670ea608d289dc3af1fd648e4029907320d6118479e85691e3e47a482983b5227541ce1d78feb04b207ac76940dfa3fe41ca05ad06b20da48e4029923d230e41cc2a683af1fd615d412c8ed303de3cf404e846123d20e442b483e91faa02d43a4923a816b0964769802f0e42437c05a818d02b2037a91ec3b5075e3fac12c8ed31e7a41b42ba81ef0b2e1c5c305923b8fbe402291cc259239e3b4a91bc29f030d485e2b49216a46b121c86343af875e41b2846c56900aa4232789c0510ace0abc0d543af84b20ebc28d85851e26414c04090c721aa0f6c919c48724050ebe789905304b23b4c79e900900b6146c2c28081075e09647698201244e) (ReplayFast.packedGroup 6 0x4ac495690df21aa1f8c1da8598a56308042c1802d02aa055c8738c95078e152c64e8f73217a1f8c2c98571218e32842428cb2a55f4a5c212802d245e3292956d299223e3222917c0610a9608041e0922ea5570fdc1e3912aa53b37746c0820125394a5e1168085084a4a5c1fa85451c3e0154100800524561cfc8a192a3850a092c95080f2a52f134c260841105fe0c441239296a53b017c2ba8c2ea52f08b44e95223876a0f243a98e02a3a7474c89550b982ae3e5613680e89683021407947f187ee3e5238ec71d03fa1fc23f7c7ef0f0a44aa3f8c71d084a1fc41ba81f116811fc63f88c35045a0bfc188824709a613042098c5107ee274a3f8c311060e1fc4583c0ef04e91c7618887f10496109417f82470e3a00b45839223186a01240238c95253232242aa90b8a44708b4142875d240a437c900818b16832d0402a804918852d0662880471ab12c1e26984c1195a31b4116804908262c1c6f2471d8fe2092c212802d0e3a4a645a085572173447c6dfd2230e7d1c7618883070fe209c413a842505fe091c028815702aa439c125802d21724a5c38e929d045a0a143ae9205240236fa94ecc9507764a8a38ec15702aa439c046871b22860a141168c950aaa1c746525297849632b46f2822d1c9a0f1c8a250b982ae0554873929700ba01840ab815521ce345c85c813b253a4a9e0a58d02a53b017485c84870296342a85cc59b190a34b411683f721714a5e03083b525464a7494b8e0aa5470ed494b8c98a53b08b4142875d240a48046e792978b160aea5a0d299191235bc142875d240a48046ac883b80a6052c67847f190761fc45a0929d05fe0c441239297253208440ab8a7d04b603a465f529d988608046b34b418fe22d040f981f518c92d065a082ff0622091c41d92970b364a642ab818b0e7e1fb42dc83f522864a740ab80e919a52d063f882ff0622091c212883b252e4a640168c89186a155c0f9911f0e76182c5a08c8d00be205a5a0cc890aae00b40f9911f21be1f8c652856f0b260f1c1e08c951932328402992251902051464247f185fe0c44123842510764a5c94c87f119122d0494fc1f519492d062ab80490b3600b494f911e8fe3130426984250092104c17f8311048e20ec94b859b25321fc45a0855703164a7e39f87ed0a8a16e294ec25b05092d060248d59160f0fdc0498a848fe301240ed87f11ab20fdc5838257168235423f8c04903ea1fc41fb8ddc8fe307742ab81db008a166c016815312c216e43f8870b1682063c0878cf4a52f4a6465684d309824a5a68bc14b1a2d4a5e2088e27240f0fd44e9483b884a0bfc188824709a605540a984c102ae439c0238051082620ec6f28cad18da345c1fb822d12c2481c0cb9293821e2c52903ca850402393241dc4c109a6055c0aa90e70826109402382ff0622091c41d929702ae08b490383f7160e2d0407492a296832c1c264830703aa162436c8b410be22cea903c22d18a24a4c6c081d50b16373c6ee80610782152c1009206a527095c0f38a7c90770144023815702aa439c0168197252e20ec6288dbf829633fa3adc2570af2017c142875b037122ce24282d6907708b40a983f70aaa48044b08b150fde1e148958385022a30f41e38d0e884b0bfc188824709a605542608157084a22cc0bd818321ce1504949802b082636fc41d822d253e4a74652483b86de130426984130622054c1838ca91cb6378470392a704e2365412b88c5016220ea953c5770076076c1028c691c920eec03092a5811a123c84c4dbf85fe0c4412388b302ae055426084d321ce104c3cf92a505fe0c4412384c109a6055c0aa88b321ce104c0bd802b2526060c2128307253e09c495348b3884a0bfc188824702aa0c1c0ab8dbf11664a643cf92ab04e205f4015836d0a8a0db4952cca9254a3782955d299254f4a6c0ab80e902aa055c951817d10aa00aa94cd2a7253232a2459cdbf084a0bfc188824709a6055418384c102ae104c1b6802b02fa09c495092a325364a9c4598ca8a54f08a41168d6aa5474a8c12d82551b314a8e26984c90982133c661825719c14a860ab80e89b7f109417f8311048e134c0aa83070982055c6dd8c911b7e3554950823108260db4015817d04e235f494d826101d2331a212c2ff0622091c26984c1084a36ec648929308224a866aa82310f3e0fd46d75293992236ec17f8311048e134c0aa84c102ae05ec87385410056104c6d381db06de0fdc2aa803b1b564a4c476912b01321e1c625871f25454a4e1dc8db6a383360412a8cca9167323463e8c8904aa08ac94d454182aa055c4594425884a0bfc188824709a6055426081570a8208ac1168c8902f6439c0158413192a0dbc2988c990352151464e83b711da46d604c83d6985f055c074824b238122ce0d4817b0a6200aa2a0c2ff0622091c21285410982134c20985450f3f05540ab88b3116a00aa2a2c54507ea0fc464a4545993a0fdc6e9454185fe0c4412392a102aa055c1b690e700561e7c456888f0132223c2a0853b0a8a05540ab9292915b22b40fa81e91aa122b66b381dd1b211e7e0ab815506da00ac29984d3098230ba212c2ff0622091c95084d302aa13040ab8ca91b2a1094015817b0a6635ac11481dd111e1e7c6f088ad185f10441c948ad8a8214ec2a2815502ae0264949479f85fe0c44123817b1ad6)) (q (ReplayFast.packedGroup 6 0x65c0c983b50a36316c1de8e2f18ad146e0c98197076a0f241e08e2f1bf1065e0c9815502ae065c873838987120f1c1e48dd28713316c1e18c50832f064c1128153032e30d4621822903ea48ac39f8c6122860a241ad81710a2a31e20cbc15502ae08041e383c90782374c70d8c9d1c4e00146fc836d045248ac39f9143050a095c6c4817d244a00ac69a8053028a341a0afd0df02bd064e112838904024a5c11283890a36065c26984c102ae055428d90e7081a063c2b1817b07120894601820106de00ac41d859d0bbe088c0c988f30b2e1c6c8a192a3044934b612592a091e70f6c56b483b89a613040ab81550a36439c20682250712300c41d88f31bb20f6c1f98c0491e708941c48d2d0a3520ee0ab815521ce386c6e38dd28a3708941c4851b1c5620ec9528d78907708941c4851b1c560dbc601820102aa055c6b180051c7a35bc2b78bab1ab20f34479883b005538f611280051ac60e2428d8e2b0402165c38c90bd174e35641e68e2f8ea603ca28dc02f0402055c2b980612272146c00291a31c5d300e11283890402055c94c802f1806065c715857300c2486489c8005083638be20e8d6f197e30bc074826d1aa138ae10084d30992130426791610a3641c402f805b1c163614667821104b9347e6e792191ab1065e017820109a60554260815721ce10341eb81971b9e374c2b99139234610746f28ccb1f2a4a720cbc02f032e4aa46fc419782f605540a9815707e62eac4768acd132215cc015819700a22e4c0878d0298070e24112929909a605540a984c1099e055c1b78d1f1c3635e46b1817b21ce00ac6ec840d07b601441f9846d1a1626440888c029af3080428d907100be016c71e8d8d2172335a68fc22507124a649528d790a66052468f4d79831e08941c492991af234b61b7815502ae05ec873802b00a2371c67f8533028a34b26e3c36f0402371c3f190bd255a2e9c0a285331a69371e8e690990ada15c46e38e6c9af34a941b7802f040205540ab859d0c1e160c2cb8719231642f43f38d7902f6158c87392ad0a8e37cc5d390991cc615c471586231c5d4ab60aa815702f6439c01580511a0e2e9c67f4597805e165c046805f00ba14cc69190b919754a9610082292456146c39f805b00ba450c142824b0a664a8465d529984024a5e6509297254a3224019929923161f9c1008598a533023402e9298a54b080494b836f02aa055c0bd802b00a232040a292998a66321294bc15502ae3264948857300c2439c64a803525494a466448c992433018490c51d783fe2eaa7c9c09d08423e4a1c4c22503fe0e246288c61186a316c8eb8baaa42711dc09d52078c1e160490951d78ada15c42b98c7518ae371e24290c69b8707d49154389986a08940c7831102aa0bfc0ab90e70482310c11481f520e231b42ce83891183183c63c43898ac20db40aa81570bbe2ce44608389005533e630785dc998f331c2c285811b41331e73685891b31324603083a484c716748a5422f8ae21652112cdb7044a098c1018c4b008e08ba131cdb7044a098c6488c4b079236ba648c0491b4e0f0c6d7453382aa121c09d42639b6e0894663802d1922134c0a984c104c6012402380451b4e355467c8daf081a2e9c1f987870e160634087894d012e2642131cdb7044a00b46d98c911896098c299808c998f153c2a88da700aa3552615c19d048114ce38c90df217a14cc6d38ba71b5d14ce02a80531aaa208467c426382aa018402f805d1b5635f46939225090e050c1688da71b5e371c1f98571216108be0fc8d54844b36cc6db8c2b1922063c0aa814f02ae36bc663802b02f605f42998d551afa00e42a8857503c6475c90385930fc61f843f390df0c16462c88f818d045e08946e19249225e0f346258dab2346165c1314dc388c2117c67c82a51b85481e2998961076a0ef48f48dab094a0ec28ebcdaf1922369c72dc3c31755331e6d78db71922134c260836d06de369c2068dab07860fcc47683d7174e1e0c3d383f3078603bc218841d198d25860aa815723ad151629a85e2884b0b0c550418f884a15140c78da700aa01246aa8c4b03ee10942a28dbb1922063c6d380551aaa08c40248c4b005a062c39f87430e46462c6db8daf07ea0f2405b800b0119063e2a28c911b7610940c7823112c235520c7c545084a063c4b0c04700a2312c0a58cf8831f13042698375082615146488dbb07ee155421282ff0622091c0c78c4b1aaa0fdc0fb82111509063e6aa815312c200b40228cf9021e054c0c787430f0a481c1c245458a8a109472d8c69008e35ac9488de1195200b494c92971c920f0c711529983ea392294bced30e861e1494b4e5b8a8a10949488de1005a32a472d8d6b00a2344a72dce4903e63b4c3a1918b078e165c046907119ba017c72d92a104da365294bd1551c454a46024805318d2344e0a58d12a40f04444b0471d813a02da2a2c2ff0622091c212871d252e4a6426984c10a8a104462d822d240d151694c84d30982012420992910092011467f822d0a8a4a4a948c4c109a601242098045008e08b41fb929319e2341c59e8093012a2a1459b81dd076e33d4681858525220752949c15312c2011402382ff061a0ac49495299805a30d40248047192a4a646448ca503ea1f1c3a187851ee6327294bc71d084a00b494b92af1932160c652854b0402) (q (ReplayFast.packedGroup 6 0x3204022812a812f089405683b302fa22c40c981db040a057c17f83110482134c260840d012e15043cf871b0a760f0c455479f89a6089405683b3098205f4458840d03260bfc18882050482076c0af818f01261e7a2a0ce031ace39346ee841b04520fcc59d409782fa05540ab836f0b1600ac04b90d482bf32746e98e271c3e0014769856f0a9e057a0c9c0ad076605f4112815502ae15040c98c9d1c3e224c1b791130056092c023800503ea23166df8dc29127064c70f8e27015a0ecc0be88b11ba632741128df907723e4c4754193815a0ecc18883070326011c4b088928327089405683b30a82134c260817d116210340c7831105fe09043cf81930b16230e04a90d48327134c260840d03262cec54388af07e64a7c64448af9bba07d46ac4193832622bc1f98095166e0edc1e18e02915f373c20d8de48f3f05540ab802b0f3e14c429f85e30bbe22e430c842b0de622fa2a0c2230a8222bc3c24541808e1502457c17d11621c6c45783c3194a08a46b348af82fa22c438d815502ae22bc29d836f005600b402288c30452359c6b7856f23ad230e0a98c89194a32b4640855d03ea15bc88891cd0fc6328486f83d1031a04544a548af91621c6c0aa8157073222ac6448ca5032607d44518acf115b025401548ab84520fcc6b38d6f1fa20432449cb0703a91e1664e822900091c6e4648c94816f0fcc05b43b397260eca2cbc3cf0ea514ee26984c90982133c64c822922c10ece1d982ff062238f41208597015a08940c788930a7622b438d8039045220e46e1873f0e861c8c3c288ab174e4702455c5610092224404c839307d21c74667804912c21d8a41cccd904aa364238dcd5104aa32fa29dc22511260c1c188826f07660bfc71e8241015a054c38d853b115620e411480b11ab6230c3b191228e37165c1128893060e0c4413783b305fe38f412080ad09a60554260815711621034457871b005622b446282291ab20f0c6b348c5812629f2458c15502ae0db4024802a915f165c1128307062209bc1d98e3d015a134c0aa84c102ae103438d802b115a02540498a9491270c1c188826f076638f42cb80ad044a32646468c7d1912077412a889291431b6c35f489386de05540ab88a112c200ac86a80991125228626984c10092103404a809315322a542148a96876738f42cb80ad044a0c440aa830702ae23145c9826f0766323463e8c8903ba107412a8a99118e223e049802a87670c1c1888b9304de134c46282ff1c7a09042cb80ad044a063c26088af111e10347ca83f311420ecc1148095166d0ece6a883b3197e15fc20e809d04aa479a450c15502ae00ac3cf8fc711f1223e183831104de22bc0aa8157009200ac456888f013222c47e388ee911f223c4508fc78452107465f48af82aa055c1db8f95009222bc0154f959ab2332c6c08229083a09545844e2f876e3772457c2ff061a0ed41de92491ace38dc22f84610452394468782b9054a22ba63cc311060e31e2462cb93118923261148d58918b0c4471e84d309820db42068597044a0c1c1378e2f118a22b44648d911b0239b62b983bd175538f62cb80ad044a134c1888155060e13040ab817b21ce011c206802b0e362e4c1378e2f118a23246c88cc31b020ef420e80671f8523262bf825519960edc66c81e91755231646288c907e610746654e2f991a31f4696c41d04aa23225c9c0ef01591c6e1b780ad044a32646e783f301de0dbc6c28311060e09bc66782551189165e056815502ae165c6fc836f0e3626460bd804700551c6e6c48c9d015a089418882ff060e0904002822903ba03bc1378cd304aa29f4049929a8b2f362405682250b2e079438d48eb81de334a38dcc9d015a089438d818e912305540ab888f112200aa38dc57f00da055c0748cd3013a20647e387490842437c713859d0e06181c4b08e1f008e48ac00247038c1e38ca2cbc311060e0dfe077826e83270dfc64c40ad844a064c2cb80ac816f0edc01d84311f861e940058721016d0dfe20d8cac84b33794665825d1b01043620d8430815b134c0aa81530982055c6528c651c3e380c01783bf06ce018438d82590452359c0bd90e7081a0f5c6ee899111d623b4056802b00a2343c086871903fa0232086d0bd0e0604341bf4259994a319470f8e030e360efc269815502a613040ab82591ace05ec873840d07ae264459b88ed005601440ce8d0f021e2e4a12cc71b00c20efc017815703e6468c04682591c9a1c6428c87210e3a336461780e904da364238dc061077e00bc0aa815707e637748738d6703e608a404682590e3614648a19139083a47ec66c4597832634b4632859702ae05541b7817d0056014c68781451a7a489471b4597844a064c6328d2d1bba055c0aa836f02fa00ac0168ca51c3e165c6b380511ac7052c6874597878a358c2cb4e2b8c7618aa6e3c08d2292205a6bcc14b1a0d358e85a91549a5b0e640c9822502aa055c6528c651c3e364401781e700be358c7268d2d1bba439c6b380f32446096428c8c2e9a5b017c0f3802f07e60f1404687190e2e42f4305912b0a321f7c0dc8d2d19b1358e02f81e7005e05540ab8257102e1d2c3a7914323160a140468229078a359c8738ddc98f309c49504c03805e00d464a48f386c205c241dd11b016d165e0f98ed28a37182c3ef8cd8832f315c1dc8c508327) (ReplayFast.packedGroup 6 0x2a1c0414b71840607f46db4a8783b62dc459d8a8701c62e4c0fe81491a4d2e4e54381db16e22cec071809500fa07ac0fe8d7c9677013459d4b71950e2dc462581f118852dc60fb81fd1aa92dbe02987849147228c70f4b3b8ac608fc0d44b37812217d2543cb37150e36dc0f28d90966f2a1c0ff81ed1af92a1e03985f4932303ac04a48a39c5e380a303c013008602522fac0f1012907ce2c086068107020c711418f8776454a041c083031e03c465440838bea3374634805b010635ac0198dbb03e62a1c046871921be47b472f88a31c0e107489c857b1cca1a1c73448a3810635ac63480331b7607cc2fa8cdd00b62a1c04687170c16063c65488a3009e0db44b08d95220e39224b0c15502ae05f4040802a9147020c6b58de10982134c20585f519ba063c654815302ae258463483c500b6228c39e822301b2012c689496186220bfc0a981570086090c06c48a3810607dc6b5473d8aba010439e911e8107063c654815502ae05ec02688a31b2a264404190e7005637841b78e0700da15fc6dd896101d631a401a81e7185d25860c78ca902ae01340aa80831b7605ec015836f1c0e228c6ca8311060e33741378d2c8107020c6a08b371b75020e4b08e071322228c6ca812f0bea33740418dba966f258470389911146365403b807119ba31a40f38ed681070c4418380db083a0954041826f01222dba4b0c07f00ea25824c8c991150e31a24c8c99100ea381c1de8e489323063c654804d02f605540ab90e7167600aa451c15502ae228c59b8c6900e626448738b3b86de37841db8e06966f228c0aa8157077e0f147038de10102439a451c8a300e601f44b0cd41029231a2451c18f195201340bd815502ae439c015836f1c0e17d466e841d11e2228c10283d69147055c0aa817b031e32a4026802b06de381c66e841d1b76228c07881fd18d117d60c780ed1951063e4b08c69166e3374055818f00ee17d24b0cb3719ba02ac4b0499182aa055c4c84b3781562cdc6348b3b083a381c03a818e96772cec6ca80db09a61304055841106220bfc0a98307048e36ec137825512da2dc40588b0896772cdc63480ab00e6063a59bc0db01562d02543c3c91c9115e61308579083e3eea0f0c1e1079215d48b64a7d81ce02524b0c06f031d23e603d92a091e70efc91148eb8b0e0ec2464c54b03de164a463c07901d1230e19486b4915f36bc20d8daa915b33641de8cce9157224420f841d1c15224e04091128eef1d5c3bb489189a6132426084cf19a6338420d8cce911f107454c479f877a2e923c2c15502a646ba38dd29119491c0e1df91a28beb05246a043b384ae47f440b40e3812a0ecc61c807b18ae01e4623857f00ee30fc61a8c4b004231940f485f504ae31b462d83bd0fb62eac63a8c510b021c0c2ce87dd18e2153478b87e10c16038a381c095076630e46328c5b189601e462381e9186a134c18882ff0982091c6348411045a0fd41078a848beb30e403c8c47189631940f4807b18ae15fc03b8059004206e43a4874b0c1642f48a187e10a8231a407385f50e06316c0f4857f1e2e3c745d3854d18da3144638859d0b021f72381cc57077a316a2facc3f188e315c2648307061a133c63a82dd093e11f41638b608a8308b414243b381b603ca112c461056a06b2095c66d092902b6020855d0a823b4a04bc499230502560958e1f015a0ecc0be822502aa055c2fa8095008e00ac0ff8850812b04ac11283b3012e17d4056817d1162374c0c7859d09a61304206831105fe133c1208785000a07d44488a85008a0254541870306ee177c544855f08e517d605683b302fa22c40958dd30a9e3274112815502ae076c10280050bea437c3f1809300560dbc6fc81938772057e2b99098825702b41d9817d116208940aa81570256057c0ed820503260dbc4474193832637746b38e0307e600ec114855d223e0edc2a0d0b52255064e26984c90982133c12c8193174e2eac3c385730e16370c8b041939b9e35642b98dc30aa243f20afc0ad076605f4458815f0a82064c12cc3bd0786373a0c9c54102be0ecc04b858503aa092c09585e7015a05f445881af0326373c12c857300ce027420e91e68327055c0aa83b302fa064c015815f012e04ac26984c1015a22c4206818f05fe054c18383f3174e241c3c1860f0f4e10d428088f283271504112815f076602b40be88b1012e0974095831105fe011c120819307e62e9c3c187870f4e1c2c2188dc3197e10746ad4541876602b40be80970b0a05540ab836f118600aa0c9c0470e3622bc04a8a8282bf0ecc26984c1015a05f4458840d012e0974112812b0622055417f81571bba0fcc0af836f0056011c02282411ace343c114929282bf33644588ddd02aa055c70183b7083a23ec4568c008257329411283b3012e04ac12e8c7d015a05f40aa815702be011c015836f193210740ff88a282bf05f44588c95078631f40aa8157191207d40af802b06de326420e88a282bf32240fa80451902322417f830d05620a7c04a8aa4825702b41d9817d116232540ed8205194a322404980410a9e0f0c0aa815302ae00ac1b78c990ae63c5c3f190bd21be47740c6882108920a740958c80812f02b41d9817d116208940aa81530326076c102815f012e32246528cad192a01042a883c3239a1f8c85e90df23ba06344108449053a))))) (q (q (q (ReplayFast.packedGroup 6 0xfa48d643af86de0064010815502ae0ebc6b3853382f6013401543af80420b6c00c8d911b6e2a1c02f814f1bba00d4046871921be42f42ae81e123ba063402581131a1d0b6e00c80211b6e0ebc1b782db12c10ebe0a78ddd006a2a1c041815302ae380c03083af1ace08fc02680d907d2023470f8719217a44ac076851919b2107489c43af80c2078416dc04b1ac507860a78ddd0aba00d4543815302ae023439e8719044642f43cd80d8829f2a1c041815502a6055c1b68561009e1024127839701b2088c11f8d670066053c6c8817d12c200ac701805900f201f40468cd91a7a1c6438b90df224a447c78a87d30ab6393472a8cc705b5053e019808500be023438c871721be182c88f85190ab61f7c0dc8e5119b2092c22f88f907b1006601080850106054c0ab8019029e00b401a803312961a820a7c019029e2a1c0f0853300b201ec6d783af1b1114ce0f080191b12017c6d78a870aea30bc1d7ccd3075e1fda20ac05f09010786010814f06de25840258d790033053c0108a870d461054009804f0096013400c81e121721f1c29991cd1a2d14ce00987e72316023402e814b19da14cc68547c79ab233fc2a88de50ade164c3c2c7e321be20820f0c04f009a012c1b78a8701061e146ac8cff1996154402d808d0e32462c86f87e7031a164c15285710ade37a46f681e11bc91e16026804b150e1e143c390bd0e3e1f8c046909900b601742b88cbb19ca0b448bf4785950e03dc2a791dd150e437c3c287e72316023402d8cbf07fa32e23c2ca870b3107862ce86230abe452a00cc41500261a8c0a78a870032023402f805d1a4614cc6c6401980421054026804b009e0064351814f150e462c3f387850f8e017c0f047c7a3161f9c38c90bd06de2a1c0418d81174a33d42ce85831cc642646ce85710abe368431185468f0b35646a8854f0e8715d42c944158d46053c1b78021150e020c0aa815712c210541f484090e861e1404687190e2e42f43058b93223a35646c0817b0fee00ac03d88f28f0b05540ab805900be00ac0bd8d508e8700843518415029e0dbc4b08a870f0a020c20483e9150e1c648c590bd0fce447476a8d80882b053c1b789610d460084543815302ae036411184150f8e1d0c8c58785811a017c02d80ed19851056041815702a6036411f836f12c22a1c6aa8d5100be15d404687172316182c3f387f7082a42643c246a3829e0dbc0108085150e020c0a98157005a00d401988af12c21a8c20480d9044608fc6a88811228a1e16479824b11f11a8e0f98d58829f00840428a870106053c000802d006a00cc01887850ae61a8c3f484091a3e33fc11f92871bd203b46658f6f083a467a3f4c15302ae036411f8d5919e21584127839708c20f62351ca7d01051a8606c823f0fd1053e35186a101562a1c041815302ae37e4030808d0e3242f486f8bab01b2088c11f87c7029e29f25d5c3e9186a252a351c6a1150e1a8c38c808d00c2016c0768cce8d4702ac543808309a6054c26484c1099e055c85e90df17561a8c88e83e901b2088c11f87c7029e45825d5c085150e020c26981530992130426781570ac21024127839701b20f6422f8223047e1f1c8b08d7300c215cc2a6808d091e3c5a351ca870106347c6e781830ae644e4076841d11e51a86026804b009e02ac54386a10e32023403092a68d432a1c68f90df217a2a1c2a791dd029e340c6ad83fd822606320a7c54f06ca2a1c0a780610ae6023489c8717231644943f383a507fa1a843518c2902e61c025c9c3e9081236bc88e8da6915f054c0ab88ae96831f1c893915287fb13d42b9854f1e2e44ac1ef83fc94fb252c0a9815701b208fc002494b8812374a3c2c4d302a6132426084cf02ae45843c28dce91e7054c0ab8ccb0f0a32fa457c02d006a00cc6d38d550f0b102411f80d88e37017c009802d185d07ce1078b3a80432a1c04a8b93168201e40108bab03e632346c28d99234636220f9ca87012a2d0403c802117262eac0f9807718d215d404a8059150e023438b860b082a1c6c12b8dab115e44e238dc09500ee05246a241f3812a01646db8ca51b2239340178dc680430084041859d012a2d0403b807917262a1c38d8a7d0f0a380c6c88d3d0fb607cc72a478597262d0438d809500b2004c54388f30e9e462c0468c03005e00c46408785194123ce5438b931682008453e80830b3a025403b807903e623cc6c28d3123263842479c095168201dc03c805918011c6e4798e1f078237e2010c0830b3a02545a0807700f22e4c02c8c850042039c63e4021812a2d0403c8b930042008c0428a870106054c2de85470ac2158c2e583d71756082c38d894b150602c45664c85950e16046008e03193236146988df91c2200bc1e483af232530065438c85005e32546008d911a7a1f6c72a4c958782489a642cca5190a323465983c10fb531f604a8b4100ee31f4634c02f18d131f6543809500b22e4c5a0807900ee020c3078e1518fa30046c891f11a79322630591251ed23b7a63ec5370106183c2ce809500b22a1c2648307078215cc046918b0fce18342c986d50a9a188c73a4c6982923212302cce50b0218146744c358a9e44aa302c59d0d9e183c30242db85b639425d5cbab078230061df8e1e9757380c1e48df8972702540428b92974b36446cc91cd1b012e4e03d80f2950f) (ReplayFast.packedGroup 6 0x36062e786ed0f8d35f614880b906aa1aac6544d798b021a126b9c0ab1adf06441224d6b8ba20912360c5cd0d81359e27c906a99d306fc16a4181830233a26b1c1cb2151358635a90a31871356e841873118721ad46acc0ab0b5244fa6aac4b9249935463558219062d3516199819f1a83192c1594d398bce185233fc0d70cfd34d637190f69a6306441044d2d82aa0a4c845473586521cd48444757823a035239ad0a3100908d611a87570e69348e03e81d49a3f045c08e802a829f0d5c14886e319da43dc3378ce50fd617dc2fd82d505ae053c8a580290275345e25c81689a27425c1ae4cc389be330a687c387081d342e19a916899eb0ccc18582a70481337618582fd06223372678c30b05fa0aca492c2950c5522fe15982b500a206a245ec8bd117e151a491c923124a151a676c2950c7e44121c1c66d070533a6149802a99cb192c3484cb389be0e1c659846a8cff139c0b446798cfe19e266ed09f1f1a0c5a66cc295062d335e1b6836f07a9334e0cf8244999f1f848928f149997013c1cb4cc780e60742661c38708151ff63fe8638997f04840b446798cf2151a238c805021218b42384cbb8672035c1234cb38996102a656c3330242035c0b44ca98a8e32740e582d4994b0a446214ca18c5e1f6264ec6690ce6151a64cc19104213256199819f191b08541214c858bf217f42a34c7d876e3f0a63cc69f22052d062718b4087fb0ef41fe457980ca15e2464c575119131d61de91a098e315748714c6d8ae63c5a634c3bd1ed9315e1dc8e98950f19345434c5189de4242451c56f1e3508be2a6822e84b30964451418f80c2063a623c32120c9310e19991fe807b00f491b4c3f83ea41c20fdc1fb2431206603288188ed30dac3b4476b86d61daa21cc36b08710a3e0bc828e987b0c9494a48f3869623ca3e3c3370f8d30e6194816084bf01b412f4c2f89d2498a614c03f1cc5300e2c1922c9803014c78f4bab83d2441a3e9c06b0fa517d62b185f48a671594299496186de25825d4c0551fa52e96274927c902702044094b9380aa35825a0cb3b0ac606ac59bc11f02d12a1e148916894fb0ca43989083211247bc40249918222252e194908891f306fc8b848f389ee3faa478c40b081e23be26580ab08e604240ad48c18cd219cc2de48af89fa0d5c36a48ad89b2145a447c4f30a0d20e60e085fd2151204627785068fef328c65084d48fd3141c88086c88fbf0d5479e44b787be12da3e3c6470d791e6e18582fb0322090a3c2c27104ea027c8e7473d8666064482991fe8e370c1417c85d1048d1a8e2ec86c08d430d642ff86d28c0f19ac8e54605819a0ce40c8909504220c2c04780930562045c8ad45f5809a08fc0d6440587fe101426a453b8abe098a299c0531e19146e03890e889a705540ab853287fb01b48d043af8cb21f621c4c01321a9089691081b8832f0b040dd402d8c8a1afa00cc019005a31840cb806f1321065e1838311005a17d4039826f011e01d45438dff1b66335c6c68255111e386a071cdff1bb20edc70d402d805a065c03a85f4810703442ed402d80322a1c11283b5032e0f346288c6506de0e244b080e3009630f40268c43005a31b43c291cc805b0064071819706de2a1c112838912c2032c0aa808102fa02f404183b5079a3144632854f005a012c61e804d18861a8c638855f0b3a23042ef4389879a31446328c4b076a311c2ba8ba9213230e43f0807b0c160e242c188f9218e092c24381b900d230fa1c4c07b18f1089600c8c650032038c041824f0712006463280190106038c1278c511896065c1b78a87044a258462380ed175230e2112c54f00260ff43f191cd0b2631b42b8907d090a31d20cbc22500320ebc350808301c6093c0cb8c510a9e315c2b98a8718b63c5c3f187e1224a134c1fed0df217a153c016804b009a477461e83fd1885134e00c80e309a6016428d915289a7134c28dc41d0a35089611285f489a705540ab88ef11e200aa12cc2591bf20ee46e942258c0e1a841d78a8701060bfc186807300de1cf42698d851bf2333c88382550e961c6c8a18259050a15848ca912f049e088c112853a89a72a1c1d786a10e7a0c1c039831100de09bc26484d300e2020c26084cf0f36334c6618cbb077a3c743ed860519c11e6e54383af0d421cf4039807100b21c6c1b38a8701060ee41de8dd31b1234d42b0912f049e05d48838461193a1d248c68d068e7b36ac6d783bd0e37023c4dc46a19c0600646328db7150e0c441838e1f0bea01cc03786a1115a09bc41c841d011e2a621d7cb37075d1a86039806f1b223b5c66c43af876a006454380e31896315c62d83af0d42311a351ce63054a4302350ced70a3703b461c43af98ca315c2b9817d076a2a1c041815502a6055c1eb8c5b06da1584027840900560e5c06c805900f21184111823f187230f4621841d007a2d0216dc0410aba447a0f9c4211bf107860a48d38829f008c8ab402181da025200cc0850106008400c83b5049e0e2400c802101060ed41278ddd078a387a00cc021150e00646db814f1bba00d416d8d91075e380c0f0857f00be023438d851b0e2d078600c82db1b22017c0108db7010a020c0f081f31acd0ebe00c82db1b22017c0108db7029e377401a8a870106054c0ab83af002601ec0f08cd9011a359c38c8717047e42f430580d91032)) (q (ReplayFast.packedGroup 6 0x4b7e1778aaea27713cc89d9254a5bb13ec8fc52db8986145a912d22517694b66078840ea5af01cc0ea5053803e414a96ac0d104894b4e19592ad06c146e627791b924f54b463778ba48def1bdc35f508589ae128484250b78a0642dc40250b98f961cc48418c39118602ac85c52cf89e60c7428487c90f96420484192550d66195c3168694a55f191c95752cd8b9a440a95ac3310dea1b028f7c6f123dd1b4e1ac86d2a2071bb4881523d895e0f528ffc5c123c9193e2e9864f0d85206e929863510353fd61a687e89f1b3fd41e383c11fdd201e40386628f3f019c3cf4d67867647fa60cc4f31831300e1a68d66950f0cd4543431180fe300a17fc311003216a417f82468f0b3e343c24ed9876e3b628b4c07722dd1cae2b7872aa00f05548b44fe989e648f42834f3b890e4ad2758ceb107863b22792c2b30f5e0ac2790cfe91e423cec12b8f249fd33fa48038fd6a5970c9c3594e9d83fe07f40f88e9ca5930be416b52c7942223cc51a52c5803a004c06c52c389e613bc53752c18e62264295fc565072d4af622f82b4a577428c3e252b980fa45ba95bc731187202ac1998247061629f283fca7d18720c2c83f52b580fe0ec2959c58b0a8d332e2048ccaa50f080c0fe8ff59fea0eec7fc4ea7a50e3b240f48ea09d4b3aac75283b91d4d4ac629583b0a55f0cdc361513ba27620aa91ed23d0f914ab618182f905654a9e02f880aa54b19342394101820204920bfc17b02fd4a8e27486c2a54312bc1ec4dd9868e31e26e7cdd91b9d4a7e3c0820e997f0cd465f411b887e046a94ec43f0285445e14a9116a5370f1c80e4dd983fa376294cc68d05693a8e53e87ca9d3f3a8c74f5297863605820bfc17f04854a563e289f69c5f0c7471752938ac6178a948d217081d3bf611582291df94a1e0f382011fcd49f61a783510f01190619b86410d851fa627987e89d4707fc0fe81e51d4549a619a8181056a0acc0bd8d1ea4c7139c205524d93a230f449840cb819600aa08dc293023515162958544a46f0be436c522da06a41541e08ebe9fb315841c74ccb8ac2332a4b4c31b06320c744b44e9fa45a3f641018e9ea45b07ac0f68eaa9bbb01dc03c8ddc9fd3096c12a8fe8a00f098480347d7863a1f5c6c64ee99dd208c47ce4f55868a43b473489de8c933aa40a58f548c7b18f4324510389c2440a915c34714e945e65d481a722f2103a912c2ed15f9488e8b782d89f773eec50e5221837e09243ef52198ac606b28ffc5d50c861af233fc3390cfd2cde271833901a62cda8fec07d21a147ee0b48f1304813da61a58f68934b043c4d251f186620d3c8aa51ef866200b27eec2611fb9479e0288240a3af05d490481b696b32d6416f8b62a39f0c7435a51cb8cae1a3a8dec66723794706333867124ad46f633885bca35f122434246278b0e189a8d6c11324f532ee2e88cbaa34b14ac2b18e48a34714dc8d246938cea129434946a386761a8a8d0c33b0c761afa8cfc33b062d464e0ca8244a31b158c2ed517f86a61b9c1b0517185320b528b6c1bf06aa42a28b4c6a905360c5a60cc4f709f230627b4c4f71ed144068448805021244024d2c11313490c8619090a324a5455e0bd817d041100b6270802ca2ab1bc41b051498df60d8289cc5cd0d75448e2729122a1fb082487e820ea24f179c13c51238ba6444e32186baa20f0bec16b51038c8a1aea880c62d1c4511ee1a786e70cde11ea87ec04724ed43a62578698a183158c86050e7839209ba872c2c904dd438e14b8316a1930a6431e8d5ea183011c0d550b98b52103a190c321022a422285ac3290e62420c61c90a10d6941ee02a907aa12f0d441b0507d900a41c640e8713188d19263248546a0d7013402582b084670c6411950658aa20632829c01302493fae19b8e4d0d853f4e15981990bbd3f4619b865309c21b0a7e3c4df0826132c2394fc38092103a7b6cf6d008e0ac26c8cd9117760b9c56540c38436030c8b94fbb826229a27cac4a308760e1c86441a38abe177208ec11d03460ada7c6c17f02fa09c27b6c2b11cbe06a27b4c65f0d993cf6148864b0c7e32a278fc6ab23793c5e21d84a309be0e1c2354f0d89be388a66cc6a919b1075e13a826f0b0a075a450c3370c8e228276ac4df21c93b4e32386db17491d5e27383350ead3a6622184d49ceb0b140a64e6986320d72732c62d021249ea481c903120a00aa685c64d1a15394632684e31ca1398e1ab92689cbf0ac42b382b49cab01fc09f4e518242388a726c2b30ac622fa724c209042201cc8694e3d89ca17343614e2f868e0d72711c4a52109387e33782d68faf1f5c1ae4e1186a61bac1b04e0b83f23f62703c5fb0da5380e2c486909bff0c6c6fcc111211137b6037807304dd37a61cb9229009e09026d0c333033a36826f2c6f50b9e184a632c62d0565249622086670c7e2492625cb7118ca07fc6254de187723ada6adc3291ab5377614882d29ac30ca46b04dd99b9e07fc6334dcf989a080c6dc4cad89c632b26e3c58900f207526ddc2a7062d36de40e8713132136ce148866f05a9074e91f81d30da536be03981d69b570844104807322cd369e1ba8454992b172c64a4da181a609026cec0d71add32fe2718cbe9b330fd435a4d7d8522351405c86a91af936560c881bf0411364617782e5157d363618e86b29b13191c6c2c6ed1749) (ReplayFast.packedGroup 6 0x390c71f82c304ae06dc5b28b6716d21d2c30591490d2e43cc3fa87e116b61be45ac872b085a4b3a143c1b5036608140ed8b5d076a146c5e0921709121184143451b86120c3c3ed82d50a362d741438bc197820ef41e18dd0978337ec1dc8dd4850f4c141da804706260c041878569242e0e4c8ca8449056a06b48618bc1077a38c412682871b16342471682c30c3a46ac151880297830c0418782b506120b546c38e131a0a383c16182a3170d1f6e3ed8b5c977f38041dc8dda96bb3804414c3bd1c391f6e3ed88198d1638623edc3bd0b2d1c463458df68b2f1a2c71a424d8a9a38b20dac1b3040a364c0da824d05864c5228ec41b1c4109367028309061e093416a867326120ec66ef83b71c4109367028db91b260c4c1848e2101de09bc66d8255083a2d7a0dacdb9040a364c0d983b5036a093412b82551c9e1d4c66d424d81de364c69f82c1061e0c24169831304de09341bfc6ab0d4e094a0dac2051b2606cc1da86ab06260c24353830f0ffe395c16a82c3036a03bc1378253049b388466d8e4f083e2d7a0dacdb9040a364c12b82551c9e093466d41b3840a076c184830f0fb6182c0d98d931b7206d469f83b11c0a0dfc33083d11cae0b549868f3a876306cc0ed87db0c1608146c98db9224a1a9c036857f04be3b7c8a888171032092c15e882908ee469c727437f836638e20dac6ab0d4e01a41c082c1102e15b40da930f1c9d06ce3ed91250c1608140ed8309061e475c0d982d306fe15d41d883811a750ec65d58575076232f428e8d4b05863b7c0db8d3304ae0f443a98d468a3b1a9c3308d3300da097c8a88817049611dc8d38d46876315d41c0437f840a0c3c18481b305a61f6c89286a90d4e34941bf93051b0e01ac3e983a522a6368c23b86850b02366c20d8d8a86ff06cc1028d25061e0c2416981db0fb6475c8e3831306fe161c2c18da304e2366c1628d8f07a22d7412d859686ff0dfc03a836f0d561aa40bd85470ace367c28e8da3058a1874331847707620f446c7437f8ae214746d141b383b608142cc87e3217a06cc2b685750e224c120d9c1db040a1f6c8eb860b0d521a9c0d9837f175646ac15e8829177e161c2498684977f44940ed860b102e46ac15e8bab09a21aa426384bf0d4e13345df86850b0203bc6704bbf88ee0e940778cd09053076c3ed860b22b203bc673437f8366076c10287db23ae4494184830f1052361c1d28477177e0dfc16a813c86ff1aac18983090d4e16041bf860c977f4c0c2cb4829840a3dc46c74711861e0c24102851d05aa0dbc02386ab0d5212fc266817b2612151c6c185670332367c6148cf70a3603f42438fa48a3b19846c741b38366147404c87fe8a3b076c10287db23ae182c38880ef0a391c461028d8700ce165e0778cc48367076c10287db23ae182c0d980ef0a3a361c0338cc48a3b2eac0368cd0884f3034604842b18090a1e6c5806d1bf506ce07781b2849b02643a941b3849a076c10287db23ae16643f2914306260c2413781b303b60a1a0d9c1b30a3909361878309040a0b5400081db0fb6475c30586ab06261a9c126826f084e14745d5825704a6338a28ec6ab0d4e331412d82531b3509361b7830f0612081416a81db0fb616643f190bd0c161aac18986a902f609340db842704e2160c2cb85471b06158c6c58f731b2d109e04c8b5c849b076c10287db23ae1aac353824b049a368c12b8e6f04a7160c306424d861e0c2410282d50d4e093404c875317864c5c6cd424d8132076c10287db23ae09341298257061e0c2416a8f7101b60e642cc87e3240a471c34d86a50d4e1d4c5e08bc318621a543168bbf1e0a13e46018477104a20a433190830e22149428e8621084e1bfc1ef83270b721aba8ebc60b1afe3c2c69491d71b920b0c76f8dad1b6a3dc61e88f70a62f17c45df51d78c163c2c6948db5224a182c3538661091236b412f8edf16d6092c15e91a71b82106c6d847db83b61f843ed85991b711f6e3f0820503b60c2418785991b26475c702806d262e195c3ed915905aa34fc3a7878f22a211dc09e531999b61074710531783b61f842cc93159cae38e4989c68b1cb14c462c0860ca6131aac354817b06da15a42a351d7a3ae395c8f9c6611c71475e10293091bbe0d941b78d9303b61aac35483090d4e0c3c0bd86570afa0b0c16a930d0a8e15242b185671c96394c30e91d71c9e47cc987c24b0c1947ce6c982c30afa01d40ed81b70e9a1f048f98662a3af095c2cd91d6a61b364c16183130612160c1388e4f04ae2d74985c3d11c714c261b78d930d560c4c26886a9062a131c18484bf061e05ec2b483cf0c4e151c72b82d50b060b0c1388e4f04ae2d7287cc36f0d561aa40bd90f90a8e15b42c1909921f6379a87cc5630ace4c1c2ba90f91b3d4c1e4048f6f1cc14c162b985751b0d4c0e892860b1756366c78a8d86a60338146ef83bb18cd4bfe2a7854d1bd51bde19886f6a5fb08ac88f52fb80ca07a412a82249dc308ac77052f98aca421297bc6fb212d4bd61db83f10aaa454c000912a844b15d411250e58616439292fc33709b6497a979c7710a0d4bc6088894b25df1e8440852ed80e247da975c8190e3a1c8c3a552e9a08e40b41db905aa5cf033c207520180be079c04651518afe45423f7c3f700761fbc90052e5904a420c46152e39a2641d2970c0750135))) (q (q (ReplayFast.packedGroup 6 0x44ac85e80f68af7200c06f817b00ba159c2da80690d56134435484bf0b5215ec20583d71ba20fc44768c05229618522bdc1951006037c0bd805d0ace16d428cc1491a66052c7008d0508be1d1202ec195100601a40ed817b0a3215ec31b858b0b6a4c242a487a700ba164c3f190bd0f1a0524697405d9bbe34fc01a83f100ba474a3d3c0810b1648d42c58081243d1e4625f84cd01fa48d47d246378af616a428c819501be076c7028dad260e1f8c85e81491a66052c7008d050c6e37443c6c0351ee518de26884bf08c248a48d984108af7065406f880302f615ec2b493090b6a07140e381491a66052c8678d048af715ec28c819503b618dc2b1819b0332378c6de8e61260e1f8c85e8b67185205242248d1522d6350a31bc57b0a32065406f880303b61aac352817b0b6a383c6e88f6f006a396c3f18c9b217a44741f48b5b1c1116d635586a906de4aca2bdc0df10061aac354817b1c0a392c1b7858b0b6914660ca80df10061aac354817b0ada4c2428c857b1c0a392c1b785b58ac6151a2bdc80301be06542b6930900d205ec28c86ab0d5215c42b785770ac6151c1b783d71c1a23dc3078e188aef02d40a48e3b0e2e350a28cc1db0a32377c6e885711bde05246978493178514662b68519006a0fc489590bd0fc616647028081029238e491a8d3e832b037c401806903b61aac26886a9097e05ec6338c5906de162c984854718a615242b18567032a06641b28c6b18e616643f190bd22ba318c62e840b1ee60fc4003837d0aee04342b8857a8aef0c0418486a50a4a15dc31b8c1522920bac5f245778c6a16b458a410da40a32842da40df80d2043406f8c530aee317238bc489178515ee63b868b18f515de4018069021a319c2a785770ae6076c6368e5b0fc61f8461b90bd224a1c5c637878d25ea15ec2b18c6a8f1b161435586a7083a18341368c3a8af715cc35586a5221e4bd40008c6b0af630d238bc069021a319c2a781db18da1f8489287e3217a15cc72d8c370aee1aac352841b18ea4bd40008c6b16ca30d22bdc23f1801037e2bb880300d20434633857303b61aac354836d0ad24c248a581c1038a16246378c770b321f848928f150fa630ec6208c5d0836037c894457780d204346338399226e317228ec461257904365c1810d036b0efc710410d90062e0c03083990d561aa428e836d0ad2452c72785770f1a1e443d3871f036a00c46888e3908c2388491483e9021915de5c188030a3a4c242c48e570d561aa41b685692296393c0e281c10ada324478a87d308ee336c7338d3e8a3b200c5c180610732377c01a81b50e2e449469b857b1c9e15dc28e91528af7018461391530af6338269bcb831c7133869898e56984f1aac35385850c1a09b498c4c0187d2178a5c1c1db078216644018b83261216240e381c503821aac354856906da452c0ed83c10ae61f848928c9108ee1f9c8c58c01078215cc03087e1224a454c6488477083610740a48ce31cce351a600c061011a00c4600813f01fa3422600cd370fa638c25c1cb83078215cc03081db0d36300401a8c271866052c69d4c2783b633841578035078215cc030869b0296309c69dc19318ae1f8c3f090bd224a2d9c61a8c91086e115c1ef84f50f7533862b386a90d4a19542248cbd832630368578b6698032e0c6f5814b0292376c6808d2f08c61d125e1c6a90d4e1624168868497070f042b9880303b62e0c7b787e1224a324423b814b0292340495c8d2e9707076c1e08061006a483c90a4b678a9e0f1c8e14b6587d2158c5adc23f0bc5205e6d88bab102e38a46fd875319a9123e2c9848f24012d666c98db90d560c4c18486a704de336c3068ed70b063812414c6ab06260c2435385830ea609bc3064819a612160c727822300be0ecc6dc480380d2083a3fac6fd0d2106d603481db011a0ed4980814b242e06d471c47db805e00c464147d1a32247123a6c02f0a964aaa3a5c3f722551c460a48d428e0f017c3fd43bb829234fa143c4850d09094e1e083c71ba106d62308d10836737dc1dd8c7a812f197c6d182c11a9501a60ed820503660ed40da828700d23f5404b41079bb60f0c70e409796ba0ed433080972612485c230810704a634ca083c661012e46541de824d0b024c1434585910fc2182c6d2806d0fa234a440b8d46812f20641dc871080d30a1c0da81b3076a08140ed8069012e2f0426384cd093e485c8ca844908c2041c6a581471a35041e180830f056a0c241699305020e34946c38cf71b3e0b1423e82a31705041e16181071a9233bc699854d054618744018ede820f3c2c3a687c1020e11f4129c1471a09041e16186a5028e2f645c186630c62346204bc3b5177e20a490b8d33028e3414234869480d30a1c0d983b5098e133404b8287036a06cc10281db00ea0dbc02386ab0626134418486a7061e13340bd80f101de09bc054802b01ea041c28d806904a61d2a034c365078634dc6c58c9f19aa01a4785817500760274383474b9b06325c6ea8ccd1bce02742bc451b8ad23002143c1b3076a0a1c28d872b890e3c1228dc51b03660ed414387ff06de06d410286ab0d5205ec34a85670a8e15b42c181db1b1e36d47218e3f1bb60b0c12b854f232206da28dc30f061208140d983b5050e1ffc16a81b503b60c4c18086a50d4e15a4984849d0ada160c1388d8f1b6a) (ReplayFast.packedGroup 6 0x3dc02e8ad722220f5422887ba8fdb064c2aa85a9017600fc07b87ed0ae6164c88887e308a242f430d8f731c3a1a3471647ed832615542d480bb007e066c1cc80f700ba1aac18986a9060238841f88acd113a44ac1eb8783008e1fb40d4822323b6393c8a5824701d62d620c9c0bb01ee064c71085732222114470e87bb9c5a15ee3468e348327064c71c805d09a2131c25f84cd1cda0dee71d8b3b0fed064e05d819b06f6064c2bd8e4b0f4f01743a5cb3b194d15ee084805d060212fc05583f302d22b74088894c832702ec3a580f71cda064c2bd88288e971a3472c8e6d1cd6017459d8cb686f7066c07b805d1012017407b874b08560dea3a5c4af095a2b521bdc4af159d02ee0cd80f700ba12fc26687a71e2602ec235837b0e960fcc404474b86f601743d38f13099a12fc05d846b033603dc40b805d1e2620a440c84490e9612bc3dd474b8e9631ac65e8e4a8e9703dc02e8b3b186e1d2c653482980ba398459d8cb09033153c2ac8e52902f0fc4404c4af15990dee02e87a71e2602ec224819b01ee38b42ac8db106f63174030803523a91d2e6069214817703dc05d874b18ba018401a92311c411d2e05d87a71b62066c1bdc37b00ba3c4c07b874b1c41200e07882468e97389471685590ae64c1c3f190bd074a03c464f43a580761d2a1bdc05d0d561a9459d85630bb6327c6d8837b1c52183c71a437b81ee3e4c0778cd481771e9c05d83a486f33c7472e40bb87e60fc402e80f701762b441bc837b0f76200c65392a9186d200e02e8b3b18d605248d98d428f77017407b92ed01e2329c4018c8681770fc41f9805d1e2601441cc80f707ae1eec05d911501e232c46538c870ab2200e035819718ea200c647825d195d200e6538c7f083a315a05dc3f300ba3c4c02880bb0a6206a40b680cd114a03bc6538c7f0856019c62b47bb80a201740d58563083303c465543a58336017456e87a71006066c02e86a515ca03dc5668f1300a20e641d28635154e12a42588adf15c24bc44a683d7113a02ee18984d1012249a405d80ef01510e963d3805d01ee3c4c34d8c331ca615cc1d28e611676396c65843a58a9e15cc2c987e30fc242f48928f7325ea000420c8417074a10dc3dd927a900701740cd80f7159a0e641ea47a78f4e34242248d110ae6200c72d8c829007153c07b805d1676345467d83f11f6e20223d3c19b1a121e9c68688030d1a3472401c39901ee017418086a5061e346415a85290356011c1eb47a780ba0c0425f86a5061e13342b185671cbe345468c847307e22b745728635154d1d460eb8cc68e9b2c0c3a2c5e9114e32845794637a24a182c35586a90d4e226456d85470b1216046c18de716d617c412f452995b22b4431a8aa48a33373c56b440b9b060ec603687fa83d707ac8e2419b80ba134425f840d1676102a07bc3b1033603dc0dacc67036a3812129c25318b20ee462943b181ee066c143d13718ba0f046fd419b81ee066c5e08e0501ee066c5e083b083370a1c07b83b500ba2ea43af822306120c4c037807304de0c0435390c30c12066c6fd8cd11b0e36b4706841f0a31066e184831304de1a9c304819b0741146612a8b7487430c24189826f1b721a9c30483a11b1633146cd841d04b62dd21d0c6a70c120e8466a8ce304ae106c5ba43a18d4e182472782550842079454c419b877a36c466a8d8b033638a2163c3b11c090a1e1da82868333376c70083b71c3903de1da80f7032a06620dec2571539065602e819481ef03dc0de8ddf049b05ec2b485b51b2601745d48db903ce20620dec0f7076a0f240de824d040207bc163919b1b050b1e0bd856904f316d46bf424d82f637542b485b51b164c242b6859100be1f843058399102d06f607b83b5037a376c97f868d1bed06f602e907b242e1934126419981ee0ed402e8c6718a641ec90b81990a9a1934639419982f603dc62985690b6a3124263836f097e1aac26883150c4e31dc63383b5242e1124984856d00ba41ec14e8c6308be31cc30e863922ba1f8c2c881e9189903de1b786ab062613443548315098e0c2425f86a7061e05ec1b280f70a9e0f1c0cc85b50c4e151c2b685830742016403f807b00ea0ea462082dd04f230ec6248c7718de0b1c130817516c22d7c5b481bd0bd2196490443a181ee0f1c1da83c3050e317206fcc6f18920c4c1848271189a07a406f428780ba457a0cdc1e900ca0eca0ccc0f7078e0ed42b385630a56153c1b28309061e0aec8bd805900fe020403a8c411892318c6358c73187615d44148c6f0b3609840cc8c7705a601a20ccc1750c3a0b1c2948751037903de02e80f718ce0ed40cac07522bd03de1e28e2081bf095c54940698d521a9c2c3828680bb200c02e83b52336017406f806918b238141e48dfa80bb037c07b805d1bf503de0bd88030b6a06640cd85670ac602042c5851901ee01740ca81db0c6e0e840ed8803032a01740bd85b50ace03dc28c858b0102066c0cc863707750e8638883a1029235221d0c5990fc642f45b38c290e9a05242248cef0742321a31bce211c5a1e4468485990af742bc614451981ee01746ea40f780ba037c401817b0ad216d46fd405d832a037c401817b00ba159c2da80f70a32374207bc17b100601742b385b501be15ec7048e05032a076c35586a501ee0fa41f985e3047e326a07bc54f006a)) (q (ReplayFast.packedGroup 6 0x31cc0af8f1b0fc61f8485e91c71ee60df4003800118c6043429281ed189231340f4822504960dfa0f6c5832176020415e90c708ee12143318c7682bf319c2b88c771b9e2b34571815f07b5064e01f819318a60fc42f385a90336017430a8dcf15c5064e01f85e70b52066c07b805d03da152c1cf8615074a0fc43f78c0507a2064c0758ca283272b8c2f38313061209d44498b7304b6064a1d2c54b0bce0c4c18483a501d609d4666889325f6360a1d2c5a906260c041238c9707ea08b459e439f81ee00fc0cd85e70b5236a430a83f1180a0f446da41ed807e16a46ef83f10bce066c07b8615261630120d0c1ef00be08920bac58b0b0e366c3838e6e8177451c90040b783ce017c8db9200807f000c07b805d0d560c4c26886a9062a131c18484bf0d4a1a9c0bd819b1bf637541b78e21007e02dc71285630bb6495c2da86271b6215b42c18d8b04e238c471481e904ae473454f8a950fc20e9c3058a9b0cbe06da05bc03f044637540018dfb1c42153c1b2836f01ee017435584d1062a131c25f817b0b5202ec71680b71c52166c2b788a30fc61f8490285b71b6218540ff88a70e0218743188e31155e067c31340b7807e05ec35486ab000637ec1b785830a8e06840cf8e21016e02ec11180f700ba16643f187e11b6205d42ba8d8b1126092c8a241759c5a375485e8c291a1205d42cb8e1c82eb38847168dd50a9e0d943528e310c3a07b485d8d8b02ea1fec1618701216216ac56141ed86120c3c16a82d701021e4205dc0031bf638841b78dd501ee017435584d10d520c5426384bf02f6159c2da86270a8e15b47188d8b0a9e0c2418782d503da0b0c3e88ab518ba0f4470e403f9baa000c6fd8e210a9e066c07b805d06020c3c0bd80bb193e06a471283a5217a1f8c01f8e2d0ace3c4c7da85b51eda362c4648c5c807f37542a783f706ca0e7c05b803f1c390e7e3528ae5180e387410183d118b906a635586a5252502ee0018dfb1c42017402681a90ace38b459d8e251baa153c1b28c2d033603dc34d86a50d4e02dc70e803f15b22c1457283d1096212bc1f584a918ba2bfc57a8afb09e60524225921b08fd00fe71a803f0d1638c201fc22f0c3a15c43f0803f150a22342d58700807f16b42d9889b0e01000e001803f1c4202de0ff8db0800702ec02e800307e20fcc05b874b1c9502de05b80bb00060fc41f9839f00ba10c459d860f196d10c605d800307e217ca1cfc19b0816392c3dd80e18d560c4c18486a70c0618242c2826e800702dc07b805d0cb6000c59d8ca7073e1eec63f40038cb602dc05d803f01ee01743f68e4b1b72329c0018cdb04ba364c0f380eb18cd000e2aa8067083a10c476c87a50f46000c90290bd224a1c9497a80e10a4209ec2dc47ed816e196c01f80f70f760e7c0ff8cc88f7700fc02e825d0f761fb46bf820101d631223f6c03f03de07a40758c4c8f77324c0f48c8e873f107444a839e8cb702dc05d803f0cb61eea3e9c5850c191eee31b805d1b72332412e87a783da35fa32dc0bb016e00fc07b805d0c6e196c66d825d03ca364a32dc5731f7d18de033841d18f9064e66d8cc903d2331205bc0b71c9e02dc01f81ff1b8102de0cd80bb083602dc0c9840b1c96066c20585f3807e07fc6de440b8d561a948c640b78c2a02ec20d805d1676066c35586a50ac6178c11180b7007e102c1f985f2881702ec20d805d1676066c35586a50ac6178c11180b70a9e00fc07b8637225642f420540b7816e329a31bc05d167600ec3d385f383fe324a205c41b01ee1e94218419387e2303a05dcddf007e07fc6d4403f81ee017401f8dd5032634047898ddf0ae64bfc05d8c970b261f84892839f01da33321cfc067083a443a05dc03f1b5202ac02e803f03263404789805101ee02ec111822d24d6378a05dcdeb06260c046ef857325fe3dbc3f091251bee0e7c56b80bb1506183c123439f9bbe0e641ea83d70d1612a46f7840b0fa601cc8b78d2e832700fc0cd839901ee017435586a50326378c59d85630bb6325c6d485f307ae0e7c6f38f9301de33322f9c0bb073f183c6fb40bb817637520c9c109007e066c07b805d0d561aa435286a702f616a46ef85730a96164c3f0819311322b645668ad70b662a0c30a839f0c6e452c6f783af1b050e7e07b805d097e1a942668567033e11cc2948dea832700fc6ef854b0ae603dc2c987e10c1604241cc86a90d4e0f540c9852b073e37bc2f98d831dbe12a47de45f38e2e051c697439f807e159c6f58ddf0a9615cc07b8dd50b261f84084819b00ba0c0435286a7061e0ebc1cf8d8304ba333472f841d05462aa20c9c39907ae011c1ea803f1bbe152c2b980f70b261f842d4819b00ba1aac35483010d4a1a9c18781ab032637bc1cf83af1b06452c45492990c350ebe892860b06ce05d476f91510cb6197c3808b050b562b9a1cfc54b0ae637542c987e10fe61f8c1b38de70836166c2f9839f113e0eba0c9c03f1bbe152c6ea86ab0d5205ec0c985470b1216046c183fd1bcd064e1cc83d50b520174454815f8d16186a05dcde708362b3a01fc193017600fc084819b01ee017425f84cd0f76159c23987ed0ae6057c71684512221057e7b990af02bd1fb67108e5307e2114456e47bb8326066c02e87ed0f76202471047bb8fda064c0cd805d0f7620261f88ae28f7715cc3f680bb0732) (q (ReplayFast.packedGroup 6 0x3dc02e8dcf0352068472e8b3b195e482c2cc41a18352000407b805d083606848d48aed1e26117c3ed8ccb0c2906a6001805d1c96393c59d8703194d068603080030e0631d42a68828816b0e64355800106da1aa42b480072296000c02e907b17520c041878c6b18de106c0f285d10ebe48a428e83d8800f001c6dc80f700024c240038c670732000c2b6805d17521a9c05a85811c96364c59d81a1016e092c30485d10ebe4a8491440b5816a07f40d440b581ee079c78e8e4e800f03dc05a8007189a312463781e91e39001e001805d01ee018400381a921d6023401781bd16760de46de41bd99263c7465741a9800601746cb8d9b16761c0c64740b580060004984805d01ee16040d48061000e02d46cb8b3b0342489a05ac001000e01849848581000603dc05a81bd101637220dec0f7037a480205ac0f700ba068459d880b016906f607b90ea834303dc01781a083530004984858101ee312463b80bb80da202a001c001261215a402e817b0b52000c0d481bd017631620decc4d18ce0c4c18485b50b06312430a8c6f04e207a40de40bb80ba00045d485a906260c0412380f72612000c0d48c670a9631342b686a50d4e0e640f68c49017607a42c0859318ee1f8406883ae83db000c0d4805d000216a42b4836d0d561aa48a5861518de106c0f2cdcf15d906a602e8001175216a41898301100505d60ba8ba88337107420d8ce2817731646268c6f1892166c20d82570ff22daa001c5a90006066c05d41a1994e323c9538cb483370004984819b0b0618520cdc05d00022ea41898301048e02141ec817581a21d7a05dc003010a00040ba824d07b202ea0bac003010a017400093090ad203dc0bd854b01760f642da858306260c24353800704e22c0c5768a9d0be205d205dc0f700ba1462003c0851b9d000e00080070b5201745d484d1097e12bc0019228807f118415a40078b52000402e8ba909a212fc3af800381a21042000c003000e017485d80810b1600040428309061e466c86383db090e22ca003c0070006000401f80f70176152c0cd8da91b06017c0d0848104960dfc6f3419b807e001c07b8001000602ec3c690bd0fc623246bf820121f102ee6ef8db91b2600d42aa83f1017644aa003c00101ee066c6f18e4b006a153c0038d971b7a07bc2ba848e800f066c0bd86a90d56000c1b781a91cba160c2a385671cc200046f180351c9603dc02e825d000e337c02d808d23161f9c11785768353066c6f180031c96153c1b280f700ba1a94353817b0bce15bc0d48d970b6a159c7308e3b000e185484c8ad716062c043f1920d15da128c3a241a98336378c725854f000203dc02f84811b79066e0f6800306de000401f819b01ee0174354817b1676158c20581a924ae16d42c181e507e6329c6578c93191e153c20a41e582f6000c2b185b5000203dc6ef81e51b52360c02f87b683db000c0cd805d06260c240bd81ed1bc607942b185e70b6a36a400382711b06095c54b41ed80060dbc000819b01ee1aa40bd803503da392c2b1840b0352495c2da8db90ada160c6c98e4f04ae02da0f6c001006a0214001803f03da0f6c07b854f223a42f43f18007044a463c1bd42258a9e001c07b82250e86365a112c0070006000407b817b0b6a159c730822f016a1c5c38841ed833603dc02e8acd000f001c001800102f636e46de81ef0ac609e2003c00306de00040cd86a902f608040f38e4b1b26102c0d4858b24ad000e0008085007e066c00180f700ba374470283d7000e382459d8c9b1b5a0fcc1008acc800f000c6e88e05007e000404283d7033603dc02e83f1159a08046d64001800600040038c5882bf107c66840078006017407b803f1ba238140af8e091b5a001c0c9c0f11935001e2a787ef0fe2001c706825d19a1057e0018dd1007e066c07b805d167606a464d8dad044600ec1f98ba70f0642f439187e30e3a3344003825d1c1a07fc8e640079b0e4c140f64001807e01740bd8001000e057c6358c531676158c1bd8c370b6a31342b781ed1891057e0c981e506f610640c981e502be0dec2a7803f174e42f43f1807501ee163c2ba82251b2d0dee1b7803f00ba1aac354817b1676158c2da85470ada160c6578dc11b3607b60f48e5a83cb0dbc35586a902f6378c6f385630b06151a0c9c19b01ee05ec0c98de30ac606a42da8da90446360c0f482572289064e2b7803f01ee153c0af858f0fc642f45d3805d09a2131c25f84cd06f5057e03a804700ba057a003c00106de00fc0cd805d0d560c4c354830902f6392c6ef8b3b0ac6329c2da85471b720fcc6c985831c9e09c412b81e5152d000607b8193000e00046ef80ef19b603c46dc87f1194d00060008de70a9603dc0f68d830aea163c3f291431b52152c97d81e9199a0dfc075824b0a82325a0f6c05d1126092c6d480f703fe451411680f1192d0006023805d03da000403a822582f616d42b3805d2176162c3c490c6800300fc1f880470b520dbc0cd80f700ba1aac354817b06fa160c2a385670002363c6cf8075097e13341e891f719ee11cc8dd400180ea00040f4815f1b6900062ba85830a961aac35385930fc642f47b98001261e08921becd9b1b8218540f48ae283db01d40afc3d10135001e0c985a906de00fc0cd80f700ba1aac354817b18ce31bc629854b0b060d941f885470ace) (ReplayFast.packedGroup 6 0x3adc1dc8ec087670dbc1d983b707863aea1d9c36f06da3ab41de8eb2876302bc1b7836d07660ec43e5850b078a0efc1e49010876302bc1b6873121060ec461c88c3015616a4207808b11390ece057808b11490ec6057836f06da09e41b1900d07823b021d7c3330322425418582b0845f08bc4a543a18df60bac473439fa57630f218ac32d22fd0a2684188c30b524ada138c7cb0a1505de1b680af0a161f2c13887312106230c40285531296042c62387cf0f261f240a8869d09e205dc144417989e2142c3e4869d02f10a26252890102f30f7c3d6861f0ed61ff20bbc39b02960f2a095c17702f21bfa07dc32b25ed02be144812b01f60c54057891b02b200a400d812502223d82057c0fb02560c5448d811102560c5407d891b015e219c0a8869d06de0db44a5872f0e7212a440f8921118610dc1cf85a90f5a0fac1eb92d912090c561448315073b145428685111c6638d4849431585120e7470e8e1b062a416a1cec2890a26416a1c2cdb711850c562879092844b0a4453e412b8512219c0958315044a0db485c4315815e0c543e583638e62420c61c83f711850c56144886702571424276812a844b0a2428580af10ce0db43e58225075e23fa0f7d2c10f9502be433832906de0db4057838507a902be144836d10ce03ec05781ef097204ac85c850882570dbc1b984ef09e213cc486812b123103ee433836f06da48f2057c36f05120db48068dd31baa409c1d0815902a21ab434e836309d6424c27685090f921f2c3989083129630e440288c3006e154c18a80af0b560fbc3d680fb0c3e0ec422787690872242c41787bf073a1c221d8c479204a1a2c80e43af895e09c2095c4a902550e961b7836d23690e861b690271baa374c1bc437b8a2a409a144c8670652335c1bd8289070b12a425884af12420e1448d439f89ea243a1c2c4371bf204441bec7330f661152144ccd706fa09e4144437d99ae0df4144c7cb09520a221bec36d0e6230e40559083118616a42078cd713220e7a1bdc86719ae09341be837b06fe0e143e5908311860db43988c39015616a4207839f895e23fa1c2c507051213c4251890a86f7335c255837b11fd0dfe48d890509be07ba1bec24d10ce335c194836f06da08943e5837d09520a244828df90e72207c46185a9081e03c41eb42898512141a1bec4b119ad0dee26c81ee86f3143c2899092862b264447f428989e213bc486427986521cc48418d99187109c6398908308e2252a126c3f307e23582117d0a31185089639890831296114440241fd8c5a042439a41ef86e20db4941840d03db16a40558d6083cf11441c241e58792153c01a912b228e016a0dec59d0b4209d20d4c52b0a6a177a0d0c113021e25420cacaab0222251a02dc05b0792023207bcf8d1d49037e114803907ea062c88d871c815b0fcc05640bb8c2a091459c40b7845a0eca059c46d248211ba02ec1f903e23ffa01fc55103ea31b2005c04123b9001e26d86f6800701540008961211900060018e1d0006388400180071c5a15340004007800615ea000c00300024c242b6805d20f615a45d480f706021a94353830f0c5a0ad428d84611bf648a4897836718ba373c03085950fc61f848929153000e38a42c285811b160ec471840078bce3c643a68b008007000402e907b06020c3c00380b30006465401f40038016000498480b70b1202d400080b30006017483d80f7098e12fc35286a7061e02ec06f81a11a1606545778af11572253c97288f2832b02cc02e800120f602dc0d0864d0d324c242c0858700062ea407b81950352102c37d86f91b2210ac56482e5156d06a61c38f1915ad068605b80010ce64c220cace090836397206fcad315d20e1c56f842b15f22bdc37c8516817700049848671016f02cc000805d21e641ea05ac1ff0f4d02ce005800700ba00045d482230ad20db407b86ab0d521a9c914912f0166452c78c80b516062bb46da8e3f0be2451205ac00b000215a4003912f03fe36d2059c001245215a4003849d00164c2402e8ba906260c2405982710b1a3c6405a80b70f4d02d632b8671016902de0ff800a816b1a6c3538af316062bb454e8af909f217c41a684371c1a30c43668417206502ce0008569000e44bc24e800b261203dc2c08e011b1e02ec721400b800e000400583d31c71002e003800b000201745d480550ebe38141898301013601bc03990c30741002e00083cf0329001e0038001261215a41b6805d0d56134418a84c7061212fc187817b001631642da86270b06319c624802f85aa31dc16180de8017001c001805d00022ea411193090ad20db407b86ab0d5202d42c5914b1b9e38247028dad1c1a2cec64d90fb005e1f8c3f287e70e42450c8c58289011a0d6c0058e191c0202cc28a815902e102d60038001016a093470240b5800e000c00093090ada03dc02e8dcf016a2cec0d08c9b1b5a361c01780b700be202c12b8e130b0238320d0c001261201745d482230ad20db407b86ab09a20c5426384bf02f6189c2c181a11afe366c8a2825b198a05240a58d2519ee363c24391688343017c4058dc9076639ba05ac05d00022ea411193091c1236f46cb858300be0ecc72e4007873200042b4836d0d561aa4003914b016a0f646e7805d00022ea43af8f1901ee2b5a05ac0b500c2000400386ab06da1aa42b4914b0006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62c01d84b110cd00de01b805d0bce163c0b583ef006e01742f3858f11061bd4198803700ba179c63c834106c1163e6ec8862806f00dc437842b10d50176441805d111515f61958fc48a370d2c63c4417882e311a01bc88306e20db41d9803724c60fba01bc037110617442d483b300ba146c4258849106e13cc193857b8e1a1ad201bc8830766221c280803682d303340b445778002090a2b3c109015605722aac33724b9094e12993008a830c9411681608a731b84198855489d7052c7a2444b9da605c221cc6e707ef0d4c2ac43a586a619bc16b82fb06e71b9c7e2432f8672150209fc3c11d5d017602e813f03330d6c7dc413f8a360dcc09f8339067a0cbc435886f110e10c442a413f8a36054c37186a70052008c1d28e63212610e409f84e3065e21ac43c886f110e217c43a83df0d3a10dc0cc8d4d1f5d0e9643784ed0a361b8c02e836d074a18b45d2886b110e10ac18e8505230e1f2c42a9083019a0fdc35a43a589da146c4358879085614143e59083074a363444343a59b1200b442d856710e906ae22587ac82b30a04734413b88561422020c8450082245a057c12109d50176431817710c61bac014802306a609dc09d83a502b202bc298801b0356214402e800482b31bac29c81590c3217fc72443ef87de20ca2b3c1132371155e2e69278865f13c443740af8052008c057832f0dd61fac09d83a586ae19bc8838fc4865f0e941d9851b065d02be05782e110bd0cbe41f88e50aae23a2057c0af074a146c41f83530dd60cbc1b040af874a159c472842d076602bc4744567a56a05dc46a88df0aaf10b4057455586a60d821f7c041110d0e961f7855511f610b447683a50aae22722acc32b06c1155e0bb82ed11a5150e1a986eb0a851556215886e8a870cb41b043ef87de238a2a0c0cd213914962e78c2e8a431734617451d8676173c35e43b389ca0eca1b9c36f0052008c1b986e30fd613fc3368139093d146e1b8836d09ce033c2064519819e32fa238c29108e1144e198836089eb0c0c1b044eb86da0dcc27192a4891f139c0678168890b0cf40b444818656493a23cc4e5114111c63238451866e0ad2227c29106ae387a21cc6a502a613a484943f7a04e0fdc77f44318856461a20cc191056d105e3d0850a882b0d347f4440b868e1fa2197c32f065620f21f8c3571b650fbe21588e487d71ce425b43b386e20db493a43b189b613f436f851683170dbc1b683d50316219a1d7c4fb09290e8632a869883bb07d40ee8fe6873b13ec24b43859ff63e641188ee486ff0d4489a43638aae4bf20c5c36d03160d8a1bcc0ef1e690d8e1b7836d201e410c1e19034862b08a4781418b862a062c80e4315877a0edc814424da40a1d720f3d21d08a90666098887882ef0cac70841598a62006c18a917f065606b2071c34b0fd101060578037007700ec1b7837106e601041ce85150a1a14441db8e151c321352020c36f06da0564071804082b30dbc1b6819880830dbc1b6837925d100ee1b7837106da0dcc01d92e90a26143c0cc80e309a900ee1b685150a1a14446fb8df3212500de1d880af0d5a0dbc0ac8037078a09341db83c302ee3aec1e183b703b614fc298836f01e203bc1bf8041040a3ccc77a90511fc602742bc803b2096079c111822d19f241220f3c36f25d615f4345904e80830edc1e1837f01de03c40ed836f06c601042ae81e686ff0dbc7fc436386de3ec20f3cf331dea0274114883b0c4905de0ac80af006e0f0c1db836f208500de0ac83b1006e05da0c5c3b920a905de057836f06da05dc0788ec102f30f1c6f04177815e00a4011801b06da009c0bb83771206103c2d4838482ef02bc1b7837f02ee1ce440f88c307ee3bcc1dc8efa82ef0dfc1d8853f0a7214c42a1894b187a042445e8c47075e236a01bc1db015e0dbc1b6850b0f961cc48418363129630e440288c3006e02ac2ac85a9081e079c3c3870b0316001462388d3032222d41168ff707723ffa0acc36d02b20dbc80680af02ee03c40bc417786da05641b7900d015e05dc0bcceaf0782407a0bbc36d02b2409c1b7900d01de3cac0bc81770b52183c4619023103a10843b8850b121d05de0bc836d02b23fc477690270762408411683a10a161f2c3989083100a18b41b68eed1fe2408411683b10652311c6fc817711761cf446c417786da3bb4810822d081e0ec40bb88b91ade23521d0c3a107e105e60ac853f0a7214c42a181790e621f2c1f5417992960db40ac83b3204202bc7f883ef100a154c776822d081e0dbc80683b1065205446fc8c4702160fc44898907073605e21f8c53f0a7214c42a188bd1ade236a1f7c53f0a7214c42a1881d0ee20fae285892287670ca4356853f0a6216a42ed88c307d2207438987710a1637e41bf4159876202bc19486ad0a7e14c41b7837106da056480d901107923ab407880ef1dd60ecc2d488c3103a1c4c1f585db1bf2103426f891e87d70dbc1b683eb0c1e40521d9c36f06da3bac0579013081e0fd41d988fa87d70db41b78f29013a3fbc80883c91d5a076c2f3841f0af2243c7ef842f040a23ec5aa8f19045222e20acc0af077a0efc0ac802900360dc41b68eb301e203bc797841d121e10bc47d840d09be242c09281111eb50ece01480230036009c214842d12050ec605783b50046006c04d80af07620dbc1b683b31d5e) (ReplayFast.packedGroup 6 0x2b4710405f806600046b48db903e206d46ef805f04c22a94150829f1ca6344402282c7013509860da8ddf00be00cc0008301061e0acc1588045013601cc1b641b5800235a46dc81f106020c3c1298f250369094e0008d6905420a7c72987af1a21017e02f837503f5017e01980011ad201d4129805f053e47dc688425380ea0004180830f23ee0ac202fc033000235a46dc81f1233647cc6c98309061e395c16a8424806700046b48db903e20c041878c67042200cc1b882b31ca60a848f68aa50e76182c02f81b52336094a0dacdb9000235a40cb8a7f045608a4130405f98ce00046b481f11b26017c8ac8e5706de06d21b6c0011ad236e40f88d9306da1a1c72b43718d1a38e21b7c7ff07750b1e022801f0252118c71c4261994e093c725425f80e60c4c1848750841700042a8854d1ae9080663183c91c3907ee5e082c6836b0a1c0da41f79b7236c41de8dac83d7329c64f83bd193506ee1158e3a80ef000403b4031832e000435586a50062158412785dd0c1e018403bc0051ad231146ae8c8b1ae2080438140618452329c61b81fb193500c600081b3037600c46b68e4b03f63822018c01b037606340278001045635a46ae83c90402152c636857300c248bc3f08c751e2200c403b841d19e6330404f81eb0416354c44b8c89051a34820f5c6ab0d4e1614136860c83770004622822b18d506ce2bb8e24831b00040d9818d1ad906ce11582291955065e0008313060209041278420831b08b46454077800235c41158e5c80d301248c44059832e31ec72c805900d238643ff81ba80d300046bd855103ee00cc1e091770fc6391c86f818c80b300046bd8e590aa201a402c819718f607dc73c857100ee466c70c83c122ee05240a587e11a9e347489280fd23ea324203bce790d2239640008d7b032e31ec0fb8da5041a07ac1b68749078e437c6fb88210f5e3472034c06906e239640cb8c7b00ee06ea0c6c3fd031901de2b980011af615440cb8c7b078201640fb917702961f8468e912501fa484c6484069857a00046bd819718f607dc0198309061e369416a82d30ffe06ca02cc0011af6065c63d81f700660c241878059057a01a403b8da505a601fc0d9ce191dbe1d2486f8e4707fa419472c407780b200046bd819718f607dc0e180811c3239641e089b880d30c2418782d500fa0b5a02cc19718f6016403e81ba80b3016473c80771c3201a472340779b4a15fc02c8e79000235ec0cb8c7b03ee00cc35486a71c8e1a2473b91ed0e76182c12f83811a9e01dc2448ceb0d0a09842c08e7080b3369402c80011af6065c63d81f7006645643a4874f21be1e3c8f68e7706de01dc03f8ceb1c3206cc7c78e3486df065c63d81bb8292353a0d9c1b32362391a0cbc0011af60c4c2638309061e13346e581f1032e01bc039807500e233ac1378da51c32353c1698255058206ec73c849f08fa2d820cbc01b1c8e00046bd8dcb03e21aa418086a7061e39641b786611c320ff41d9868918e20acc71a8df7077a065c0248b97119a3694701861b0d0a46f487043fd800235ec15086891ced0ece00d8e591c8e0dbc3308e19000235ec6e581f106020c3c3448c71056638d46fb83bd00922e5c466861b118243821b7ce591c8e00046bd8dcb03e20c041848361061e39e434891951bee0dbc1d982d707fa31c470c858b1e750ff60008d7b053a0a7c68e804508c645aa1d9d1951bee00046bd8dcb03e20c4c35483010d4a0ff468e804508c60ecc14e86550252157c07e8e6b0486353c11582c505d62c8a1d9c001076635ea1fec0011af6372c0f8829f076731c41b8d19b1c310dbe73c80011af6372c0f8830106120c3c6d2820905aa0b0c8fb8d1d05620a7c55041bb800236ac5494197800235ec2a886a90d4e198470c806d07fa39c42c081bb032e0af48d78d4e86db0c24187865705aa44820aec11102b907d600d8355042a0a4405c8d2d02ae0bfc835802b1bba439a0f9c30b05fa0ac20d0c1f5045223120cacb550009032e00d80bf0195031e00d80c71f81062e0d0819482bf006c2b18262815f005c8be405d885e10ac60440418dda1a4201dc7b30f3100de32b8c508037062c00d803710fa12ac01d8866806f006c32d88630a0205c405782eb10b5006e00d886e80531bb430c401b803621f4020802909e2141c3e59083110e220c01b831d0d6a16a430a40418cb6218c00d865b02e2220c1758d8910b500a632d8862804f0d34011c5f11fd1006e44180370a7e14c41b8836d031605b428a85110a1a006c84986a50082008c076861700ba10342f14023806e057a00dc029003605b4092888306de008c1b68027004207cc4228041121604441d9919d1972340c67f8d0701b218dc640470784b63fa2380c4fd0da1196e32d88828def0d3c8f046df9e4e3f7480546bd86a242a234dc0cd0481196e37d80370c3118c6370880e8c4f1bc43e346259f3e07dc755461f9f3607c40ef8e0a8c231bec34b45f3866245522efc731225916e61928df88b6f1bd430845978df6185a2cac231045240022c9c22b1b69163e0008d648aef0004002822b1b611086189857683370ef41e48eac82bf057c0cd8e29084233520afc03706de38340af8dfa83e700dc1b788ab112207cc71343ef886e044c40d405d831614440768023012a424c18083130002090201bc03710fa)) (q (ReplayFast.packedGroup 6 0x41878301056600fe00082c31b9235dc7398ce7054209545484033806200041048011006202d40058059007e1a9c0088031016a2b6c3528ad900160164000830106120c3c27985070f921f2c84090830066195c16a8ab511e62b4c34684a5056601a2019c6a7002200c405a8adb09e6141c3e4908100660c4c1848ff50d8e449c54a40338d4e004401880b5000200cc1068adb0d4a2b64005805906260c0407682411506011419385a9007a00fe28a8ad4807b13cc2bd4033802200c405a800b00b20004180830f00de08248fb82b1154a1a3402f4031800200c41088dcf007a26e2018c073007a00c4008800b23360c2418780610066076c03180f1000200fc6ab8dc11b5a36c403b8d28807f00040358e0d1ae232bc71480bb007d01ae000806b000a30fc64f406b8002134426384bf099a01ac8b08c8b1f2603bc660406b8aa230fc64d806b190d01de2a8806b80d631d2031c03100c50186031919b00c2076c077800100ee02b47068d710aa203c48bb8caf01771f8c86f8dc2815b00042cc87e3015a437c6ae8dc3032502b600087e30fc2437c8928f151982370c0788c7e80ef00046ab8dc11b5a33242a88ccf22ed018603981d52312113402183130602000412084d1097e1a942068545008a02ea01ec05900161454000830f0602002c02c868d05661a2c030919b0d560c4c26386a5099a00f437d80f1048207ec03b805f139a01142b085dc807b000418783010016016434682b30d16466c26384cd007a017c03b81fa807b0184039803100b20044005919b06120c3c0fd803d03b61134019403da3361a9435386fd0d1a1a2c0fd804903ee082c00080f101de07ac0318615007a49242c884a50fc6037486f82290311018e35586a70fa50186008919b050d00c600d80ad00160164346868b2336000435586a906120c3c030914b04ba00c412f82d701c211347c5403180160164000830f06021a3415980111b9e00c41438aa48063373c34680630062038203bc46121de12cc07e849e8063000418983010c1e090c2b5828700622a0a030c00b00b202b4000830f06021a34159801123360c4c184827501de373c0768287048226cc541806300c201da056c00106260c241088b0700361aa4355817d0382151c0df80591dc602b430780e0815b179c00082110016016434683010d4e15ac64690a50df20124000830f06020acc00584d1097e1a9c0788411008a0e44230805f16262c8458b8b11163610b428d409780920e4201ec5710ade39ba019c39505ae0742005c00b007a004400084d1098e12fc2668d650aa207e404b8e0122ee1f8c86f88211a1a1ebc72080ad23da062401c87f7049e037a005c03d006600446ed919b000235940fc85510d521a947008c7122ee0a7405687e3217a437c00582db089219542af80df8b2638ea04bd19b006501a6552925315a100f6008803323362d72019c0110066080400880010066083405a8301061e00f41598aa51c820a846b2403d802202d40008033041a0164184830f0d0e0b5455a80690df600f2034c011000200cc10680b515ad00f61728ac6806700040088209016a0c041878069006601c497682b101360124083803d158d00ce03480010022082405a805906020c3c0198097158e1a1c159803d85d62a92019c03300b201a437c8309061e0b4c0008011041202d402c83010d4e041c6c781970aea00f432b86870566082c2c887e10c16037c07a80ad1562038c55640f580020b0469040df80020c3c18082b315422a0455981b704fa018a01ec10700020c0418786950f5e0ac472182c3007a2a82034c0330df60162019c011000202d410480df15ae0124184830f00d20b4c0008209016a131c266803301ea4b8424b40f5861e01240cb830905a61aac35486a50d4e1a1429583930bba134425f90c480671a5426684c70932065c00086ab06021a9418787af03460ac48c1803303ee06cc0dd8fac80671a9c5408a8f151629fc32f803281bf016400880690002082405a80df0d0e041c04bc6a715b60c2418782d3156a131c2668499012e2b4a06fc309061e004403482d30002082405a8301097e1a9426682b308d6037c55a85291b3e0b046a440df820e0042034c001041202d4180830f25da0ac403480f500be2a945df87ff01bd03d697684cd097e01a42368001061e0c04158831309a21aa426386a50caa157c12191890086011420990db14fe2a245428a83128a0ddc08a8d0081bf0c3c00083010566163c187830905aa363c72181df084902b61508e4080c700046ab82a11b89017e000805f1aea0a8c679405f854244ca022c001031a355c64982311b7900f6686829f1ac900ce0008d77053e346a008c05900020c04187803300be08240568011056203c468880011ad236e40f8831309a20c0426384bf0d4a1a9c2668ca70482436c114803d163e2c844af8741028e04444008e391a7e145438b8b1b1cae13cc28387cb210620142ad83ac802302b4019800100be082403991571ad236e40f8801b008a00046b481730626134407780f119b602a46538e2101be027401580390452392c07a80fd030e34fc39d873f00c61c8c008871d06ca0fa47b38dde815b00cc000805f0412455c6b48db903e20a841298e531bbe02b407780f119b6329c71081fb01be16d42af8e4a815b00046b480f1194e) (ReplayFast.packedGroup 6 0x122630c859d0c350a8e37c82a2890b1bbc7a7446d841e011c104446b859a0b2418b436386c608ac6df44578c8a1bb43474427867a4a8a212c23b046e0b2a210c047223110769778c46860341ec20742ff86aa1aa435390cb0d56085413780590602172c85242c386aa085413781c90d4a0cec161806302aa438a161c33b0d4a0d5410a82ff21ea0b0a209c4ff0cda1b6c1ac86d4881b033465f44038b2a3b9a06bc0d70cfe17643a38f130489080637c82008473000411c43fd8a96476a0bcc3c302f10f2e18190e48347135c0d140f58dba03d207bc4e101ed020e1ac808283a3005c0e843bb869e43c21d9c4e50c9d0636182818c84c31b9413041df8806077a180c30108410eb626f88f086270ce48fd419386aa064a0c6c31303190c2627f83090da90dfe1988353061d0db614c862a861f1b841b68630861b1b6c01642fd86a61b9c13b42a7842a32ea14fc33b0bb2421a146c0d11ad505fe0bf8f3f04aa3fb2141c6a5233d09661ac831683ff0ce434d4039807220ec88f41f586364b8a0f0c4d70a2d075e15981fd056106f637c88ac834713ec2508516833b13a42424189853e0a320bdc17b0c3d05fe2f386df04b6095c7914175a2ae213a096d071118503de3228e2281eb16ec07a86d70972131485f82fd0b4d03d617c8305217e12f42d340838bfe1b6203cc1bf21e100860aa815700560084945404b81060d4419583610496088c10a804b00f2133c18684c905fe0ac415a817b032203d40fa8ded02fe1a1c625816f01a203b4137807d093e060407b8ae11f762bac2148d27228a34f207bc9bb085626f203cc07901a2020c1a8832b213e08540ba9079033e336403c8d2d009a04b405a80f7031229642158a4c83130854041807906a20cac84f8d2d009603c4076806304de01f40c0c1811d1e052c7a14181828e0524741417580f20d4410a832b19b2012c11f82b70abe03b40afc27501c609ba07bc35106560d84378821502be41e40cf807901060d44696832b213e03dc06880f100c605fc1eb92a11bd103de10a815f20f201e4041835121161e6c0ba807901da0d4410a80830172422c0af879b02de09bc0eb8073010228fc4e1928701ee07fc7608ebb076e3aca0afc07901a2012c03c823f056e157c0af83510bb603b40de415f80f20d4410a832b19b2020c84f8c95016a03b48b24079810602e41a8908b042a0cac84a8241033a01e40c080e503ad01e6195821506a2336403c80e702bd01e68b280790d79012e10a808306560d440258cf505fe0c5a025c0d1009505fe03d808104dd012e1a88215031241e41958083054e0c5c07a8ded03220abc26084cf02fe07d40258d2d02c603b40b7826f024a01f40d1846b21760cac97b84af04b226e45b8842718b5068e5b781e118c10626025808306a234b410a812d065616a42ce801919b206242b080ed0345062610a835106560c3c076826f0a56152404185a9003202e40258d2d025a0d84307823f04460a74125818901e232620c4c35b1b5e42ec1eb81f906fe0a0c3ae90df0312065456b437f81ee2b5a0fcce9d0c4a07e41018e96861f0d4404185a9003208541958cd9009634b4096859d00b203b41bf41f184a60f52041c32b061e0004159864d0105068e02c826e81070d44195836102d60eb4187800105661aac18986a525ee1a3434381a30842020c12041a3861e000415882b30d560c4c35281a303e2011483591b301e203b409291e10422007c0eb41f180160ed412580011b6a359471c81f122890eb618780011a810e56148925887031a743b64371843a47fa0e6c1cd04e50dbe2d982d286db00fc36a41d1804a007c0e843098cfa19dc01942db87360f2a169c31d248e0d7206ac33d09d2047c06a42c7a43a115a0afc21502bd0b0e10a90cb02bf09bc84e815f04810b06398908322010a8e27d851685431cc4841894b211e1aca11cc239047a0c5a14fc2c505823f6a146cf7705863dd2143c6bf0972130436a909f022902ee29a82910a6e14ac05d4263867646846b390bf0b8600ca01fc581217e167401f42618cde22ba12fc07b21b1094e2ce85830065082e2078b9300090806258868e83f710dc277847e83ef013c665839703d7159436141df8b3e075605183e68037006c14641d1803649a20ddc01b0c81060600d8180836f006c68f41b5803618f20d9c01b2379065e00d91c08327006c79e418d803633720c3c01b1af905ce00d8678825b006c3c241158036181a083c01b118103d600d84d281c7006c13140e1803614ea06fc01b0c0902f600d92568177006c65440b580363212056c01b193901de00d928e80df006c328406b803616f2034c01b2199018e00d80bc80c3006c8ad40598036452a01fc01b025900ce00d85468057006c0154031a1aa14d41f3402f89fe19b4368401180ea1d8a005c00b00221a2c02c4011807e00cc008803100c203bc2ba80b500020a1c3a9802f0792001471885510fa100be0008209061e0c2401740619b160f240778c48807f004401880b500160164000831306120c3c345868d05aa0824137806100c600041878301056600fc55082eb1565018e189830904de0004187830105661a9c6a98d7f1b3e3314150851515462ac45488aad068e1c1a030c313061209bc0008209061e0c0415982d5016a1bec56080611aa6367c1508aae80c3))) (q (q (ReplayFast.packedGroup 6 0xdac1b383691f5e12747228e17079a0bf4259400f85460c3c28587cb0f6221cc0078008861f13b4187854910d10d9622b8888839b13841b286e1039a37d422f8e4488af0a8c004836b06d21a7c0a884f31f5d114e3268480801f04440074423885a14121e7c1b50d2105063378e6309860f3c0a090f70bf617dc037911300650f3e14c8e2a850f1a9445087c7066e191c25d84b90b8e16ec1438115060618ac36885fb00dd0dc622b85c70b760bd633886670065079e08480f6839b0cc437086be82d317dc07a40838d02020a099c33902d1030e34b81b30c350236371802e801b13c44364009879e20c425582a3001205ac006886106d60d9427985070f961ec4229862d03ce04242bd82e510b215ac42e400d90c20dac1b4869f09e63ebc17985070f96420c35982f50fd2149c291851f05d60b948e4863880130f3c43b883102d6221425582a309e620c41e7848702122184004800d03ce0234290891c811b0cf41b284631c7a3c5c488842d11e9003600684730aa1003628581090f961ec4007834705d6235c27987c921021b2c2f3879d09d20d9c1b48909001a108c601891d01b6232c2e68371039a06ea007c36506d61152006c7c90f3a4204279836706d2242417584231806235c06d88cb018606da004c10909e61a7c1b2836b06d2002400685030f921f2c3d6879707f216a493c84270a661a346eb4009821213cc004800d83ce23f423982eb11a1002621784f30a4e003c00680090a46141c20587cd05ca0bbc87f8663101a1c7c394808d02660532243c831067a123c25582a3106213cc34f836506d60d9c1b480f703ee3ebc6eb8dcd19fa121c0a38d2a83cf0d941b581e70a0d11ce21d84e30946194c7e88121197e093c23944a389d210ec3298121094611ba2a5c4f1086112ae1e78889095621dc17e8860895721dc2a583570955152e13b86e3110112862fd802e879f0f3c418449d86ca0dac1b48df51be23eba1e7c3cf093a05ac098887310c221741758a8710b1118e231846925ce1adc816449d854613bc1b3836b08fe1c3c3e6850686ff13841bf41f7867a13a40fb819d00a614cc1cb8561084d0f3e15184a109ee112423b81e106ca0d9c2a583cf1bae373425983d10aae313a1e7c4a10a9613dc224847703c20d9c1e784b31bfa12742ab8c5e879f12842a584f706ce0f3c2abc50706ca0dac1b387c90f961ed43d8847f028a11521e7c3cf1bfa0f4c62a43cf879a0f3c62f449d80ea4ac424e454b89ee1a7c1b583691f5d15260f0887b085621b2250c8310942221444481e106d60d9c43d84ef0af6204442c87c90f6a11fc0978131089e2172250c2a3111213bc1b2836b0db62e9431684530f621f2c282886d085622042ab8868854721ec0f0c1e10a91080627d84a083c305b415181e10a6208020f0c1e109ae136447e854b10810a8e2568576840322240f0886902da08041b38577106212b40a882a310ee220437c90470ab6466c8368f0505b22172151c4d9054622022b2c6170a2f18ec05a43fb8dde1a8a0f0c16d07f61b940f044dd875643642958013072507860f084d707f613f42b8851683c315bc0f0857707f615c427e86e909ba145a0f0c3fb09fa1ba42b881e087f70fec377857f0aca0fec37987c30aa115fe2b283fb0f860bac46e43fb911208041fd88648a7f051c83a43fb8b1e205439783fb085224540b6831d1b3230e442143fb8a7e163c3ca872f06ca0da41fc83fb0b5202ac0b6857f0d3e0dac1b487ab105620c44368c3d05d6300c4298859227e215a2c7c69f06d60da443684f902da1eb42bfc15110610aee2c382ba8af70d941b592530c6a44c22bbc54d106115be2b788468ae312b42b2c8730a9615922b7c54b123915ae19a924e80770fe401d84528acb05b4418455b8d3e0dac1b484f7206623ca255c2e510b90806100888109fa1ba4255887302da20c42a58548840321b42ad88811112221427c85490d3e0dac1b4816d106205443b687ab104a207492a82011009156e2a4925f0aa30bac42c454d90e6152e1b2836b06fb04441be8dfe8a9305bc43045478c5a1ad42d48cb28a7f13e4436453b8dde145a100c6570c5a080229ac099193114c627e86e50a2d14a6195914e8a37161c008451182c6479c09441dd83ba45d2151c4a705451146148845089a7173c36e927889a30cb48a444b5a4a6206c40e84b525e5100e77e840282c3344c0b044cf8ba242ca187c3530662139418744cb843602a225ec4bd021e044c4c944bd92ea04445ca44218c56357c25d84cb082248a2102c205084105d60ba84bc858705d4161430f82ea0c3a1bfc17506fd0c260ba830884a705d412941f182ea07c201fc175007d098e0ba8262817705d405d40c782ea031a065c1750195006e0ba801a837705d40dd41b782ea06da0dac175036906ce0ba81b2832f05d40cb419382ea064a0c3c175030d05ce0ba8172822b05d408a410782ea041a05ec175017902d60ba80b4815b05d405644cd82ea22c203bc17500ed01be0ba806e80d705d4035406982ea01a2031c17500c505f60ba87dc806705d4019402b82ea00aa0bdc5a91a7105d60be817b02e913162729138898313ec8634235816208d461e4039813a00e20dec4fb094e06f2255c4d70956145a25fc2310009128621d84a1093112f60da84e300d2388a24fc4e50d85) (ReplayFast.packedGroup 6 0x2942011c9eb0046294207bc10d011a03dc381437189520dc2381c4a9085627b452d8a59068a0dc40bd8a5c86e319b4371869681ef12a4046842b14b20dc407b8fb88c5f0b945bf45ef85ca2f122b2c2e5179107de18e831b132d04360468a27085628a207bc07703ee4a02046c08d021a159407b85ef13d627e44fb84f30a12461c3e589cb210603348e782eb0b52278c1778d6f136117be4f589f913ee24ac279918705d614244e589e30e3a1f2a07bc565021a02344f589f909e614243e5873105d6278c07b892b1b1227d207bc2eb13c603dc17282ef13ca148c4d8456593ce043638185650e1613cc6ec85090be217ac2f787d50e2a1aa417782eb140613cc28487cb210644ec23b871f1ca2043406f89d4821b26ec4e389bf109a473c6c682e50c5e16bc086471f89e614243e589d5126e1c7619987311bfe41d4172810909c22884927864d14c91c2e2b28703011a1c2a38bc9ad12b625ac4c4897d1b1a0644148833318c91c2e53d8a5106de27847dc870b0e230bac507470b81be1c2617789c88acb1c0c04685648e0f256c4b58523131115962b284f31bb214242f887cb0faa1cc438a86a905d629641b88707140a27346ff852512591c1e6c08d8913ae37fc49445658d5a29e41b88a670a161f2c3ea87310e2a37fc35489430aca278213bc7c9210209da22cc37114560ddc38389fd0dae044c6c2862d08b11c1e6c08d8924991c0e04690370a121f248408a3504ef300c514408d811a09dc52686e30fd61b7e1728a1484ef023413b89f50dc61fac369c2e513c909de04682770dbe1b8c3f5850b0faa1c5417786d30dee1c0618e87cb2106473c35982eb05ca16a431689fb0e7a26d237bc2e514411bce06f8a0c86df0d141b746df868a1b7c53b836f13b91b7e3798a770dbe442c87646f384fe29dc4e2831d0dbe1f2c84191cf0d660bac2d4862d0e7a282a36fc5090dab13c452c4277811a09dc2e1860709e204ec3ea87150da71aa417289ce84ef023428086d504ed181e1728a1684ef0bbc17586db04ee0c0c4e28a0b0c8e310a046c6d30d8e13fc3538a271466461c4e88a31011a17ec2fb866d0c0e46142de8305124a02f4019819f20f11b4e2e186d28daf24c462389fc8dab134c0b846d394223ee427488a10da30b844fe46c789e228a21b7c27d06dd1b0e25290f28d7b0b945c346b785ca287a355c5cf0c351aa61a286a881ef30f483a8dff021203dc58546a984fa39a2351c2e513111a6e1758b9e8d1f1934252866d0d291a362d4861a86e312941b891028c970bd43484051a55a24943258032809b06b4028804d0339138684184e08d1701241cb44e1a40613821d3c3a70ce21632184c5f7061105fe0bf86de86130d4c1844687869e1272341c44108091a065828a7d12b519f6123861504324c4233dc68305b119e610b80a88cef01c403a91f88ccf19ec019449783b2125a0f1c3d1253d07760ee8f9d1fae078c80146638d320f561ea83d900924afa330c215065a48e4859465b8a562e0232ac15521b919467c382448c9f0644678909489371e048b3849a8c831864244860c87432e2c1d041459ec23afc0a28f828483091c2b182408c7b401c2bf4475839204dc23a463787be1df485083f88c0f06d43034635a50202f20f7c1ef0a0d18c602483d88c4b016412446178876125403f91988c0f129433686e30d1d1816316873c8baf044460841bb89ca06ea2eacf1703fa3e522e1c4ff0db6398a041c4ff010516f64fe8a2b096a28ca2dac04921c115be0aa8e98818b15bc062802a84b31a9c10a82588b4f466c7f24061848e091402880608b3304dc09a802a8b2b064483c4593868e05ee18e817a8b1f12ec8c0457f8bae1714019456f8ade00aa2bdc6470e8d15de0008dba827f3b040bc813f201915c617282eb171112d608984b4806300c426a456f80c245ca069c02508863eaa060c0c101a515ae4e38d9513ed159653d852514f1156e2ff83828aaf064484a82450d6e33c2094c01f002604a22a8c153042a144407f82828a9b0cec016451da0ee300a25cc6ed0b9e14746b3856481eb17fc07a926f09721a8433586650a9a01bc8894161863605822a6c1150da5034e069802a8a930a5c01545478db6098a29fc1051ca9149e2ea85c30065148e3238ca48a3f0d5493345038b121a12276c6eb24dd1386398907e89a313c452a44ab85ca2c9a251c5530c722004239449d8d5243d2086c6630f8211ca004c0090219121e00487be88ff00243ec447380121ef2231c2e517ad117e258869888af0cb400643bb821e04445d6437f86a213421b5c6fb0ab10da62a386b286cf1bdc95c83ba86cb19ac380400f866e16a435b800e83af0ccc0c8829103ad0c3e1a38319180609f483b417b807a05ec7f442b9885617c46ec42a385223a8a0f3c6470de24b4a0f0c6fb0c22186c5c586190b0202f20e6c72f102a1504461400f8572060c119400d8df63f12004c009054605441b58369001e21dc00688850d3a0732007c009001e2184151836b06ce13bc40887c90f961ed4398853f08fd003615181e103ce003428341e78012003c43087cb0e62079c83a41e1801e21842a68008801f0a8c004836b06d2003c442869d02a207360068fae801f0024151815106d60da41b2800f039a0dfc2768fae801f0d9400783650dc20024151815103c2)) (q (ReplayFast.packedGroup 6 0xaa43484635842a03341d3862785d60bbc1728b7f212a2ada303c05d00ee289a2fcc7cb0e6237fc2f7455585ca2f2a284c05d1f710cbe378855480bb017403b8a4c84e316e4524405d82d6008c138807714a2008c28486fb00ba03ec1a88077148e0cbc2f98a4e865f10b427989350a6a28dc50a81ef0e5e12a430c874d06962924840832e80bb142403b8a47085a017451b450982d6008c03b80fb04e2294427985090bbf1f2c3988535926a311c500432f8bce17e436681b523950afe15f86fe85e7177c61e408386aa453a03bc02300ee020c17985350ab60cba29ac6070a690bce041807705e61ada2edc339019a427431385da8c630bbc0c889c68c4f0ce410a80cd048107fe10a81fe85e7020c03b874700460bcc303c42b0c0d0bce2ad841705d60bcc2928d890a970b944fd452585ca273c8c38a2085e71f2c84187970672085429280cd213a09042d491cf141a296c72889251b4218dc532839706ee290c25486348357273c510854b142d020e3138a310106189c011855b0e89020e03b86270e8e008c5188a11010628cc6c486d08107156c51a90370d3e1f2c84187c513a20ce4066909d0b521ad435782f3064627f47288a2b145210ac3e587970f920f7c0d5863680ef008c03b8083065f1b543184083810614d4215888f14b9061e4d78079065d01de03b87cb21061d1c0118675030e13a4141874f05d6282c32382910ec701e47f541878cea061c3e282eb141a1c7e177855180f2271a0c3c67502a615444ee81870ea21c7a2a8c3a705d62734177845980f226ba1d3c35502a60ce410a80cd213a090424e80bd016a358a197c2eb139901de3a3862700461f2c84187b10e6228c408f80770bfa072c1d384591449047e1aa815314661f144e88339042a0cbc0c381ff093a02f42de88391681046608f81190a930394073802a858706fc04c820e85070a0c19e86a506aa054c06680b90aa20672141c35502a608541618283166e039407385488ea30ce410a80cd166e07fc84e82412466176c2ce916c8e9f01dc376874d8bfa18623a5c35502a60ce410a80cd065e1274120815e8e8f189c7dc474389721f2c3a182e505de1c045104745a06e04ec51447438e6228cc4988d5b0dad1cfe519918713a1189e0b586268e4b29644ee854b14ed1c7e5058a77096a298a313c2fd0c4e008c38f8a7906a21c94279835114ee1bc42ac873f0a0d1d0639886708e7f1f2c398873b988e282a38fc2fd0c4e008c39484170e3d1ca61a887258be6250238fc0fb05fa1c7c25c84ed8ce21cc4276471f941a311c39887cb0276296a362c5df188d19c66238c3d1399189e3138023127e0e7c4ee82fd0ce213cc53c4671865a42d43e5863182762962313c02305fa189c1bf8943125213cc8c3842b126d189e07d82fd073e18444f089cd09e6311c39887cb02762752308c32d216a13b63e58279882e141a138c4ff09d907864d689a10a9625aa02ec4a900b9023632389250c4e01bc338869080bb19d4308402380ba27ac046805d03c20d343628023148d078617e8a5080bb078402e827904e210ac0468c1f073e18c213cc08d03c2088c02e82fd0df61c7a0f0c1e104e210ac4f641e184e210ac04681e105fa30840f08271085601740468c1f085610bc13c8630885f13cc89641e184e20234392842b085e0bf46058b4709520782392c34d011a1bec1fc471f8c36151432046dd94f61f144f045358a12105e27884f314b909c6046805d082e09c40b58731125627dc61e853513960cac270450b9406311c49b4417882e023417e86dc882f142c3e5808d05fa017437d841706561564181816b0e3e29ec390ca7d12851c7e28587c921021c843e5441782d60bf420b871e8e47172c669472198061cc439044178a161f248408c03082d173e19485ce882f280c20b89368e431c8c52d84e1126d1c2e2c28d228b9f0c8c4964529941a105c4a042f1a52a272a0f8c6f50662191c3e38d810ab20c0c726405d811a01740f8852905e210bc52286f520e60fe67f485e70c310bc6046805d03e214a428587cb0e6205ac17883f91286105c2dbc5771b02283a1fcc16b0a161f2c39887c921020d346018fe90bce379439142f193f2142c1fc85cf0f961cc48f782f10bce16da1fcc50b0f961e5c39891ef0e160bc41ef85e70b6e16a439083f88e47275461e89368a6b24ac20b89e280bb07c402e85290a691c864f4837713dd1c7e4a18417141d125e24b84948aef278461e894284a7277461e893e83e314a40468577095207c42158c2116ea13cc12985068c6305ac4ce45778a52023425481f10a6b29e427985090f92420429a42538aee1f220f8c6f123de186c30c85c7234607c41298631072d0bc67f482f1069a24ac6fc89ee8aef42042bb470b92da30f458446dd8a161f2484086dc8e0713c409d46dd94f215de6018a588a6b29644fa8c0314f114a617e808c89430c6418e8b3e884b000421243098dd60c22155c2ab0aed117e37c845e86e30d3c2944307859247f207ac6db01e90a1e36d828685831b8c25041418dba050203cc35500f102ee1aa80ba821b0ca416040098aa60022010c307004103de1a2834713f102360868a47021a023407b842d146d0436046842f01ee10ac51c40f781ee291c08680f713d629341b8830f05de274c17589bb0a6a28021b8c0f706e2) (q (ReplayFast.packedGroup 6 0x61e1fa811f00c201f40ae89dd1b12164c4ef415d911e1f2c84187310816197c32b815d139e30f43e28a1f04a6261a0aec88f0faa1c543e587310816195c1a3818702ba1aa47348c3d12e20a0403c895682bb223c3e587310816195c1ad850112ce057483a8b4b0212193423887f4830f223c3ea87150f96420c39883471fd2179c2058657030e1aa47348c3d0f8a0a04014897300f225620c3c40b0cae0944129888f0faa1c541a3840b0cae0a744b4835d05de0a143ae915d030e25a444787cb2106102c32c8b0f12ba363435a815d0b5e18e2128c40b0cae0944129c647008109461a38fe90bd6223c3ea871505721f2c84187310f92102c32f865d0cb20a7434f896906ba09444b48b4512c622dc35a815120ea16bc3b3810b02b30a3c239407d80c20fd408f800900fa118c0ac84f309560b946c48bd9230e10ac5e6415989560b944c18c3d0e6210ba03ec3f5023e002403e8253074e0fd408f8009052205645bb840b0826195c27480790c8e3faa129c3a704a5003e13e8213001d094e03e82531b12104e44787cb2106102c32b8347082601e423f8e690f8a0a0457d441388262c32129c6a913b105663548b4c80fb01f41d383470816223c32b87cb0e62094c03c84b912ca05644a944b9987a11fe1778a8a80fb0ae403e83a78ef21dc444741eda0ea0424238407d8d522d0a030c3f5023e0024030807d03da102c32f8d81143d07b66c0846280fb01841fa811f1b020bbc29189c480c3047c004807d00c2118c205865f143d01861fa8291023e01f419981ed019a01846a286310ca107b653b888f0f96420c18e803d1b1a0bbc2d4862d256e1cf44ab4061911e1f2c841840b0cae018203ec3f5023e00240f6807d0816197c1d3888f0f96420c177847f01be2b0a23fc0cd1b1a18b432789b4874f0bbc44787cb0e62102c32f81d1130e2b0c0ae82770c9a2f4a0e8d083063a363435a862d0b521cf495b894880fb07b444787cb2106102c32e86590cae11fc06683a700c2037c4fb82b905de2bba030c333063a363435a862d0b52493c0e8824700c20c14124807d23c111fe148888f0faa1c543e584b905de15ac841833304460c747178d8d0d6a1384142862d0b5616bc3ae8c43106a11fa25cc291111e1f2c398833305720bbc25c8aef03220ac40849075133d12e6148888f0f96420c18e8d8d0d6a18b42d48c43256e253a0f6c4b90a5207b4177851283db0bbc1728bd916c22af44c182150b2a07b484a4529857213b2289c2e501be2af2284c0df15f513b61728bcc89730bbc44787cb0972037c4e044b9a1061cc414883330972064415982b10c5a04246c69075135112e61998afb09c2254a1fac11f07ea0bac50583f98dda0d1c1fc43f5823e0d6c28082eb07ea1bf45dc888f0f96420c205865709430c74359862d0d210fd608f82eb0b2628321f6c3f51cf505763d88731086e04440ae928907da1152228c65308a1094e5868c3d12dd047e129811f146110c60e4808f040d094e0b5825288271f145bc4253823e094c53c42778322193c2b382b684a7047c004850102e213cc53585070f9242044798a1f127e13cc28387cb0e62311c398825314160cb427091f114ed078649d8c47140d047e00481e104ee05ac5fa84130a0e1f243e59081210605ac218811f166a1f143a78bfe823f05ac4798a110e9e047a218c16b074e4b1a209c16b145909de0f0800902d609da1bfcbeb0f8a2cb213bcbf5146a141c13b89e6855327f48d68a2a8123024407941e180120aa4209893100120dfc96184310a0e1f243e5908121060784356872883c312840f0443186fe0d442f98430882713b420984b910221f2c398924c89732fd41798b2e882712e451688110f96104c3a144ed8a1203ec276450b8e821f2a284c0fb0972184453688110f9614a4398842b0a150aa600482a90a1110c64d489ab1336259427984308a134b0c498893b0a12073428387c92102250c479892e8a134b0c49d85070f921f2c8409083128612864798941125e1f1422b89288553002415444758dda1aaa154c2a908ea29bc40887cb0e62311c2db447588ea128440887c90f96420439888f3188e30f44fd8d81139d128637689f1069a0fe223ac501039a05c2154d2c3055229bc40887cb0e62420c6238a7b0dba28d423a8a0e85530aa440887c90f96420439888f3188e30f42098a2113f6273c508847586660dac1818a7c88271cc461e84131466274414486d688271bec22b857d0ce10aa651685070f961cc46238c3d13b20cb453684e1140d07361a786f50a2504762788c1c80ef13843e5405d8ee60734734402389e24432004c6070a1201dc01180090ab61adc2ad805c801301dc28486070046002435b805d81761a6a004c0770c0e142415480091b120e0a004c2a900ee181c08e85650aaa01dc02e86070942142423b84f30706394452385ef0a0e3fa43f4803d0f960b942f485ed2106238459292cb0c3a0024403438385d618ba154c0230a1202ec154411d868e294205dc67506aa054c19a80bb052224948cb84751e3e00cc09a81931cbe047401582b304360aaa154c0770c0e0a0e1758a0080bb008c284805d0826156c1c186010bb5017601182150a120334303805d00ee0aa41418626855318d410a80cd0a021bf43138215067207fc000815306aa19d405c83170ea2) (ReplayFast.packedGroup 6 0x6ea119c2130d521ddc11942a185d62ed2141c2e5165109de8f182dc809b0cf42749265009909c6181815f86160a540af425997a22f5421b84b7179d0486376812084a71b8c731425182a20c7c21b83ea842f0d540df80ad22e107f626b846e83f70ca415041f38322425432781fd03e507c60f883aa83ef1ba42fd836483e3097c2c1919b04e5078600980e882e7054c19c8258823f19bc08f90f70bf617fc2fb83a502e611ea030c1e703c2018436f8a2683cf079c21c804083cf079c0f0806102d60e0c51341ed826228520f0c061149a07840a7804083c301840f0816b03da14040f3817100821b842be41ed9f7200240308a4b03ce0a4419588110f96293c53e893483cf00240308a4b0bbe20420f1c34b0cbe1fa20f0c283144d01060208061149901060308a510082078c1fc81e083c7018452881e3068e01840bd8a4e831f10dc40887cb0f6211543e690ff0f921ed48408ff51806195c32e91e1090e04bc3c781fb031e05320f1c04103c301840b58a2680830784030800903c601044ca89990816197c4c082eb0dda04844bb4041801201840f081e303ce20443e5873120ea311c172810900822e8c2eb8451179501063e5873120ea04246238dff0816195c02083370dda11c401685f880832e64322804083cf304c27982eb17361bb43e181210bf2141a0f1c935149629440fb88110f961cc46238dff21060d1c2058fe90cb219740f38a4f0e3a078c4e941e7919e2e8401e86b30b36128a0f1c34709e64434447803d0f961cc42a041598d3e0d347fa876f0cb219740ac41e183c201840f186ed102224d43e587310a6a36043e1827113a5078e40889350f921f2c84087310a6a289c5288a4f065608944798a1483c300240308a4a83a304c450841ab8262197c84841418c32186c24485c7015a1a4431d80e121f9048632387c70b8e16ec07ac0ad0d2102e60e691ef01f6191c0f381f124521a6425981e3236901f632690e880c30024030807d024202e407a87251da60bac50540f581ea1de43b887031022295207ac0f509de20443e590830356050452d81d1085617fc69a852482833b4c0a082eb0a9507464ef86a905e106ae37186ad05ca36340d5862d0cde1a4207ac1d103c203d42ff8d3505ca2f620f0c2eb03c23b4c58c86a916ad07865a786a916f1074617284d103c2286a05cc12100fa02e417782eb0d6e282c08e89c48173048403e80610012134c17782eb03a213bc28380b90e021bcc4e340b989de141c3e590830f620bac37184d30cde12844e380b91419074617582ef09a613440e881e105ca286a0f0c6e30cde1a44316870d1b1907462848bb081730ce405c41cf8bf600ca0ccc6e30c3504860cc807c81730644148818705620484532407d80c201f405c8ed3039e3ee203ec1cf00fa00240e88a2c839f02e421c80608173018405c816b039e13bc28387cb0f62078419e86db005a2e9431682a883c3073c03e80b902d6074627785070f96420c1bf842b0e7d073e05c816b001228b205cc50102e201f400480b900c1067e1dd89790226268a05cc0b90a7213bc28387cb2106142c49487c5128105ce0578d23079e1a5c34884b324ee026410840b989a2141c285893a80fb01f405c8173033e0024030813d1462033465f84d3145a28cc2778a111456141c09884370f961b8c6a681d0833f02e47dc817380c20d4c19983610dce018205cc07d017205ca0c9c6d1177905ce4fe813b85c2284205cc16b0012018405c854309de141c3e58731027502e60b580b909a2141a05cc7cb0e62078203ec0610d4e140403e8173009602e40a9817082e701f40c9811d00c20d5c35383330522054c18b821702e6113c1f882b11a46073c0db4173823a03341ab86a706660a440a98317042e35440cf817323c243c469181cf0b0a06dc68b86d883a30e041ef8a288327064c7dc407d80c2002403e816b0cde0ce406681d10db613a41868547033a43dc0948585244507463378a311a6a1b8c2fd85f7079e16f203ec07d032613bc28387cb0e621b5a0c9c11f00c101f6030800900f904ee39d893e80fb01f4268813b023e2f9a03ec7cb0e6201f408fc32d06e501f64c58c4717190186030811f00fa05761728a2280fb01f4030811f001205740e881ed14de13bc28387cb21060a440a98355066a3c7c36e84e903261d3c9578fd31fd507b60ae81ed09de141c3ea8715038507b65a88b7b06de30946c48c2283a3047c03087108387278435489f882bb05743884187852206441588e6518850576384811d819a064484a81f3042e06dc04781c324a101f6004811f00c201f408e84ef0a0e1f2c3988576823b26ac5a8811d05e501f603e857102ba13bc35181870a0e1f2c39882ef05ca191c13b8ac4830f141c3e582ef05ca07445f0415d85ca2f6a03ec07d14de13bc14882bd04460bbc0ae87070a0e1f2c39881ec82bb141c17787cb21060a7411187170a0e1f2c398833320ea042415881910d0101f603e84ef0a0e1f2c3988943188e283a03ecbb31356311c39887cb0e063072030c11f00fa223c3e590830816197c03083f502ba061c12887c5143e362451042518816197c4e7418787ea047c030807d02ba0cd40a9888f0faa1c543e590830816195c1a38291030e1aa473487c5050209442748d8913ea0d5403c8f1f03263faa128c55113ed))))) (q (q (q (ReplayFast.packedGroup 6 0x20443e5908308ee04f40c389cf14464b2c7fa862d0cae1a420c3c8110f921ed43e5869d09de0d240f1813114ce27848488d4d04260c9c15f41839442078c53d417b928229942dc89de81af287c0f18a7880ef035c007807701ed056619a848e80ef0c340ac806109de060c28c88110f961f5439890830e2a0bbc0bd85d1030e01dc6c68605124d061e4e382f11281060e186815900c213bc40887cb0faa1cc43d8871505de05ec0c1818714ca01dc49c4187866637fc49382e5030e24ba0c1c5d1050e19fc4df8109064a44f20bdc30d02b21aa417289cf029e05ea0acc061146620443e587cf0e621ec48418793030617440e18a2b195a24c419488051872252c31680ab021228a40ac8d6f1f8e28944db8375085a022c16d41c38ba213bc0f78437126219fc0848da72279060e030850113a20da440887cb21060c9c35a85a900c213bc51581ef126207ec273843708ee053c371813d03a235341c080cf0551035e007818301ae28c40e18811127e0a2453b41c3881a0ccc40887cb0f620bbc53189c505ca061c50f40d7830614040b880d700c1060e00780f70306089440887d50e2a3d5451841838a0205c427481c30c8e4abc2d48337001e03dc112827f05220acc0c18a310466277213fc6b71422078c51a41c38a02112a061c1c306d5003e07b800f018609fc146893b03ce29b41958177258629bc0f7834d14be1bec3268361060629f44128fcf0d210a360b5800e84ff030c53541f594b217c453c40c3801e03dc0fa86fb00120cbc17e832b02d6156418183410386030c13f8009018613cc1468507082a1f2c2f88a7d126d0a3627989df1282290c52d85f1085a14143e487cb21021cc436685b90cae1b0c532427f801229ec4a18a4504fe1cc43e584170846297213fc9911296299c08482a083eb00241978a7702d600240fa893e83e707cc4df400f801e018210cc781092d00be49286e30cda0b0401785f719ca00ca0e1c30505f2430a007c00f01ee070c516806f14da09fc876877321020d1416985a914aa300c0cc8a6e838714040e18e5102e1070e10c800e82f70d1435481c302f6277a10cc0f71f720864198831b082e141c3e487d521021c541b74219819e0cd424785d121861c8c1468245043212a415782f50d290dbe35481c31806275218dc92506350cc63638a29124a141c3e49081180628d418dc6e3058201ac30d427f84fe09f44e0833113b107ee51a811d869a3fa42f88a28801f29ac00480f71462047449f800f14ee07d652c84f103de298c21d84a509be1a3c0fd8a79104a300a007c31b02a20d1419b864709ca15ec23c849f0d7e08944ee8a791cd207d4109869f0eea042400786fe823b28c41a2836f14ee0c7452c84f1221a089413f82e5138a047450f436f8af611e44ee8a79061e29621b4c51902e10896518827d13b901de19980770a0d079e95a806081ef03dc4f1410d89fe094a07bc0f703ce27d4037832b13ee05dc4fc84f302d624ac0f789ef09be141c27981ef13de1f2c112810d13e2078c4f240f793ea01844f3836913f203dc4f3806f02f627da1b4c14f0da5035e06885d91ade035a197c4e5065d0d9630f8fcd1d3d0d76104846d2431030e25480c286b717c45f4418f869a3fa42f58ff50cb218b4319924f0212063a192c4371b4d056626f8cc3070e23bc687412b89be043489640f9869a1a7c109832502a220447f48ff5007a1f243e587d50bd6197c2d887670e6204ac0ac80f921110a3606885d125220a32007c755001d0cc60c8828c85130a243e5431f8b92186a186c06f00c10c06257836885e335cc94b42dd8cd24322154c3dd08210a863268f0c850f17446ce42838ba2186a12cc0d10ba20c041464235837e0d54337922124e60b5407280e7020611b401541b58dc619bc69a86910bee17ec0da41e18dc617fc30c41c79aaa094a0a1c0170026050a0d5ceb11d7d05a60298392828300540f041219eca052c76640c981fa4532046c1ab0f723da2016c02d019204840468169028236045ee82e71385050619d819106c20c140a0909482d31bc4064414181e20842064c1211b22023401686470832310c3278293019a032409281410f85056e2c0803282833f4432985571886018c14a808f0a4e071c9284121a3e200b404685231b020b745fb408d805a023437886ab061902e60098122811b023423a802c811b0a845fb402d94e20504016806f89ca1734957402d828229c401686f500dd00b6016814114e22cc40908282805b050453886ed005a01be04680b8805b29c40a08121005a0aa45f1402d82d229c43768141066e00b4037823502b60b945f6415b81620c94037811102b61cbc3da81ab14e21bb40a087c70b8e16ec323864b05ca2fc20d5c4f7035508d60b4806f14e205046c482e5131901be34f8a710dda05043e385a9066e00b46c4812117762f444c28dff046a054439c8b63179e13e412c89250e9a01ba0b4ca7102820a1c53a411589ca1bb42e686bb0c761b0417c912302d204547038032839b0394942414194120b8450e8a71039a0c7c5c7814105e10c7e0a082ef05d62ab20a0ca710dda0502186cbb50de20cc47e282e117b90bce33a81bf244203bc10342f185da2b2a16ec2ef15f9087610e90aa801f0a2c00742b98c8e0a44056876285631b6c31d910485530b945e341bb8ba6) (ReplayFast.packedGroup 6 0x452011c2e11422008c004804109ce00dc00780e5019e0464519804d033a01a4218811585da26da011cbef08ee00dc0048041001e008c3168a33084e0cf42e985c1091e0bb40568129136e45bc93940f782d6002451a40d383fe00040694027895e1a52011c11302a5003e004800f01ee27e427980230d8a24aa011c00f01ee05ac17589e6801f003c011813300460454011811d004e24da08ec023001e0474099c027140504760b5802305d6047208ac4f30d89008e0048417001e002450785070f961cc462382eb128605ac51a4009806e04ec0f081150276018409980f700120d14506831d0dc60a0c4e68a0304fa008a004c133001227f208ac115027700dc09981550d7a04cc09d8155046a4b7a0aac13300122e4209dc133001e282a099c18705d604ea069c3390266085432a80d282a7204421b82c6827701840aa813b0cda13fc0a986a708763b54252849507c20f8c30b817500d2160c91b848e827705540048193021a04ea0c9c009032612d45f7419380122fec0aa829d0012170c0c94155836200240aa8a2c836300245184119826604643a541879f72002601b81870012282a0c3c2fd030e00245354187801205ac20e893e80130bf401b86eb06a614040308083023e0784141815f22f2074c00489c1030e0b9c5b040098dd6020c503926d00120c7c18440dd81de03720c3c9c113b2061413d8f890362286a0bdc2fb259105ce19680d10e360d82083c1070c35057e30d861906ba1614724835d234a06b400990d28107055401b817b02d627f4030817b019e0554277815f0a0e1f2c8418173006e0b9404189fa82f70554277815f0a0e1f2c8418173006e1b8c496868d118505ce0aa803702be05ec0b5817313f905ee0aa815f006e05cc507815509de141c3e590830e6200dc03081e313fa24b42e789fb0df607bc61c88051186115c502862d0b5227341d6854104622e4c7d14173806e164c507415f82aa00dc030815f141905560b9832309de141c3e590830d6a16a40cc817307de13bc283817b06461f2c84186b50b5201840b580cf053a0bac5158a2902aa0c044e88a25085a100c105417b82e60c8c27785070f96420c35a85a902f6060e37d861a82f710741758930822b0454030417380c205cc290816b05d628ca0b9c41d00c20bac0b981e7128105ce4c7815f8b9a0576376861a82b30bac4bf4155819e174489e867f0672118423480d70d29050e0fa89f48257076c1b2404380863f0a08bc25922f1039e2978216801f0a7400740d7a13a19f2069c511024d02ee0aa80d28123100c0024085810a3ba41168ee0810b3f2c18a90048107473c2d481c680ef2c7459982df165501be0a192c521ae036201bc03700de1a9c14e800f06b234b4030807702e60ccc10a80d101ca060c123824102be00aa037c061006e0ccc14e800f042a430c280829d001e00dc025806102e232b401b8061053a003c199821501a2091c2e28241212a1404025857b0dfa01dc273831300de1a6432584b280ef0a7400780370a02012c0b84037806e0182037c0e502b2033c0db80e7012100de03b829d001e00dc1ac85ff0dc61a84676866b00d6184a01bc29d001e01dc06b8085025605ec0ac81170a321d5c0378a6704f2278419a8153053a003c3e487cb0f6a420c965815d0c5a0d5414880bb010629bc10d8037005504ae0f08a34810b01bc06b8077053a003c0bd808513a2102c17282ef0cae11644e7408589e6141c3e59083259618b42c981590a320cd40a984f30a0e1f243da829d001e28ac0428a1106aa0a4405d8083145a086c0db803783924964878812f006d02160ac810909e6141c3e690ff053a003c1a587e91cea021407280cf025603ca0bdc0d71f7101be06b807700de05ec6c48a3314f6053c37b417b89e6035c0378077053a003c6c48a3313be0d1c2058319221a195c17282810aa22882095c0e7036d01be03b829d001e04ac0f0806f14f504ae06b807702564b34519829d001e102c17286570e3e2882095c4f30a0e1f2c398806f02f5035e03b829d01f6003a03bc06101ae0cd40a9829d001e04ac28c8159021228c4531818703a229ac28382e50f96287c3d88355052249ec3168083043606dc0e4925921e204bc32b8076830f0a7400780bb0d6d04ae0b580d78a0205c414e800f030e0cac0dd812b14ee24fc53588110546035a095c29d001e061c0dd8a77127e29e427981ef0256298a0ddc06109ca06ec14e800f066e191c24f85c105720cbc35b8a3083f704f408d40e5843603941f180bf0151057e073815e83a313bc26841bb8a5614b40dd40838522020c00082b281f322fc07c8ce4830f1b9c0c341c3877e410a0c7c4bb2489061e1959096830708541998c2a81f314bc2958684818713ac748407789de1f243da909114c5003e03b80f7001e030c07c86fb0af903e607c829100c20cbc19584770306114c54383670cae204453b8ff50e421f2a0c1c0f905220d3c030832f065611dc4088a770f9629f40c1893f052235141a7832b02a619fc6a880ad06cd060e5318a7910221f2c841887f13ba063c96540f986560dca061c06100ee03dc007832f065611dc09e84390306035c37d80c3030e070c0e8892f139e03e451141d190221dc43e5869d0692078c09889e112863534109832714fa0a2c17b41c38df60cac27a8d0a830f)) (q (ReplayFast.packedGroup 6 0x3f641ae81f7025600ec5698ad115b62b345528a83159e1a7c27c825102da24ca01dc19b05b2062455d8ab9156e00ec55e408d85e612c431d86431ea20564256919d24be136c2f386ed0d4a122430d803300b216a42e68fd906ba07dc0958019011a04fc0d2809b003a007c07b41a589b61a9400a801701ef0f9c22380f6833702bc0cd408d95a62a545688adb1506023413e8a1323e22b1a0c9c5a50c4905663218516826719cc2fe81cb0b1904a61c992f90721034e08e82791806045202fc1910529015e91681c305b63ae2025c2c707860ef47bc402182de0082022c26f043a09ca013c32d1aa10086180802706a205ac0108657060201140ff81ef022a311c397867505861ed4109820b09ee012c17d88f9025e120c08e404ba292079a022c1bf08f5010e26d802c804305bc01092710602009a010c355060200841b0816f05f60b540df8027830e0bb40f74021808a009c1af8020804f0d5491d402182de00b4022816b0602008400b80270086034c02b81bf05da012a02bc16f005a0d540b5804504de03bc1078e9f009705640c9813b073e04ca022c2670491010e0108017019602541aa849d008a1f7c0b7830101e6010c307828a808b008400b80cb004e05bc016816b060203bc1368045040e012c207838d016a04ac094404b840e16a430790ad0256015c0ac82b9027501161079178804f05bc016821500c64274120860f00960e8a010c35502d60c04010830b05320a5c091802b0a92039413783cb0fbe072c02f802700c61982013c16f005a06940698045013606dc0134045835601120dbc02d037506ae30785e0804f06dc4948321004e06aa0ddc2ed02b204ec1cf82ed0265017e0b7802d1f4e0384121804501e202a41f2805e81a706ec0e98153073e074202fc6e70df6180a022c1f901a605640c985b302650086010816f005a0d540b5830105aa0b5c0df826d04ce179418b849d00020bfc0f7805f0c5a011407881f90276043c18240458c5a038402281b7125241f40e94301860215f2182c1590e6a04ea180c6fb02de079a08cc02d023109de1aa82768227282c087811283d70e3c7ec81ea85530aa41809061076e40ba180c3bd07724092154d03f20320f0c8274225a09a40f41e1901681070aa40418f59028e3dea041c3b90786020c0a38f7e842f0b8411241c9822207220aac1c702aa085c19081e284630bac172823085ef0bac11842f389f6129c03042b3886e0df214ac333052a18fc15942f18b46104216dc3bd1d91070e1e481c2857f0f448c1400f801e2ff20cdc72b231204fa0bcc0af231104fe15f813f02f2066a163cf851f020edc7be42c19cfe3a0c1e18e8683db07b452542bf827e0afc1e283b71d750afe75983bf202100ee21b803a8573042411741139416044c4d342af8c9a1a62154cf85028e3d8a069c0d31e92052c74a40d38292051c744404b805a05ac069811903fe16a4025812d03dd06760fa82e103dd057e0b7815f05c207d20afce1106561bac0b7854304620b9c0ce81e102bd0a9e2b0861a85470344207921725a90a76409820e851b199431f869080770f7c1bb84290075002600489a4805b0024016428b80124892144c0091f750a1e004922a850700246c8427f80121e7a13cc00913e5098e004843484b30024219423580122d8a119c009130908c60048b84844b00245dd421b8012298210bc00917d9084e0048a688417002451f41ff801224f20fac009143907be0048a0883cf002453841e380122fe20e9c009163507460048b9c839300245d741c780122e3a0ddc009176d06de0048b52836300244ed41ab80122d220cec0091559064e0048a8c830f00244e1417580122afa0acc00915fd0556004898c82a700244bd413b80122552099c00915c104a60048afc823b002452b4119801229ca08ac00914e903de28684d481ab3d64041cf6307723d72034c5cb2325018626d853a806f136c01b40418356010482a83c5205101061e4929a807b002451740378dde098a011c67519d1003e1ad8b6c801300dc007806101ee010403480230012045419480d509e6020c08e85d5140627344ff842d0a0e00f485b87cb0b5218b439883ad023230e208ec02301aa13cc08a81ef00122812041c0f70106002450340d58012035208ccb93097d045603080f700824ad40048a0c81ef002450540238012008c496406981a2133a004c00909e61b1400480690046045407b811906962504191803d1fd216a42f38597127d0466011892e81ef01a407b411581ee008c03092b5127d03de170802302b101a600484f30d8a0024034804109e6008c4a084b50646141c49c87cb21061acc316893f01061bec349893a81a703448594069a3e201060118fb8801301040048c470e621f2c28384f114b9010601180091285008e03480d301ee164c01b80230082283207bc037004603560048a0e80830024020852101a7008c01b8a0a80d305ac011803713f9008e175816b001e00240208a31054e008c19180f7006e00f42d48069019e020c9738b93145a2744252808480d3008c25a8a2a804728cc01180090a420102011c023009b0b845de402380460024020800f009a2fec06780e5067a03541d9819d0c8a442403485c1015a3e440198bf3094a16641d491ea809b003c1aa802300120104273803701a628cc516804d05e6) (q (ReplayFast.packedGroup 6 0x111426a83710175009e02a8569072e009c5c991170e4e0764167806b007d009e2b48055072e10f40008237084a08ec1b6846b0a6600fa012c58b00360044079840103a9000e00d805512c2466c1e680030b16004404081bf0082027c013826704d60092013c56900aa00048cd801b0082027c1cb8003037e162c008808101e617d411f8271014a009c0fd80c6804f25842c5801101e60e5c0df83cd010201bc06c811b0142009c80480ba814b03cc4b0808103be029406c80a1039a402417c80bb08ba116c15a40bb82b205c2052c0c702ce046c248856e813f162c008840901e50096079806b00aa009401f406b80aa15a400082ab02c606b4091823b0ca9010600d858b002203cc03580010ad201544b0919b0006076c00d81bf008209ac13383cd0b160044040803f055606b411d86550182048a035c0010ad201544b0919b0006076c00d81bf00820c44035809f23a2123429f409f8036162c00880f280d700042b4805512c2466c00181db003606fc020826b04ce162c0088081004b000407990d102720c5c012823b02c9010612583cd076a25842c58011010218540f3916302b205b4079816f004e009402680d90082433c090864904460a143b087a9228a3ce482a841f04b1013620080c2808318541cb811b0099009e01580cb0272028c1cb845d007d006e02a801b04da01ac30a81e70a92006c2b480550102000c000896123360f3413681bf00d618541328027245247942c58033218e09a4803829b0882092c1f483b503b600448b1815902da15bc8e8804124fe108486782ad035a088c3248285228a1d843d4826302263d8a020c4930c520104093406b8b164844013922900360994134800100aa25842b4858b014e152402081ad047a18f2020c2930556496a00dc00100aa25848cd80fd004e48a405d83ff0ad2000c00d809f0f020f342c58041118e02940358191053e08f42bf85d1093a1a1c220835709aa056437e83a080d701548cd9229079a162c0088b9301fe162c492806a81ff00fc092816d03cd03f62c59210817715a48cd80272452006c04f83cd0b1648443c0858b01da063c6aa841109320f84333409f8f020f342c592110cea163a00dc7810b16006c09a9210803701544b080270f02057400d82c903b248a4000919b079a020401580a508d6027c5c982ad0d29029e24684910809027e04f867f04720cb48a084d902e1006e02a8569000203f400d80a508d60aac3ac81ac804f02ec02a8961000615a4013826d04d209940df82ab035a1524155800101fe195411c832d0329009e040800100aa258401380bb08d2466c1e680e90b16020486380a709161a5205dd19b079a162c008803f0006000402a89610b16466c1e6838702ba009c040830703160414020846f04da09940df8189218e0c5c0ac816f01760ab426a859f032b1854026ca0b05d601320c5c961010200ac3b280a7087646fa0c4c9610b1602042a4826d218e041424880bb09aa167c081c61503cd009e000805512c2466c1e6858b0022135c2718467004e15241348265007e040c0b88317065a0cac5c940278b1600448cd83cd08ce135c23284e3097600fc3c0805512c2162c2b4830702ba07640b8862b090200cc01381ac82bb09a4166878082b3162c04084c0818718540f390c709f615ba049c093011e00aa021c54904e5005e00b801f01350106012801f01d100fe0ae80c2806f01041ed808c805300b492f86ef0a9a05b41fd8043067642fc17992431ace00dc8ce818902da00a495f8ccb0d1637a400a8013249603ca014c127005248342c38697096202348c18159007d00a60938029011a12c43314189805a497c377804303121a5c2c48587024e11b41ea8397005202320c4c2f324be12c4093808d03d600a48c1829c8053044c014415d828e052474241599d3e062a0a9c39b011904fe01090f708f61c2c1d241318e5a1852088c38502223b741158ef6822308a41168fb2821b1a0c035408b8116023202bc3d900ad03de15391e880af015c04640d587ae04fc046c0d5011a289207ac19125a503560b7820a811b2904003820b148205b449986f914860bac4ff808d147612b4157408d84161be4088868d045d020e08681e6809712ec96d403f858200fc7ac83c91eb500fe1e383c51ec500ee17682e716f900a604680d4800f00a4003802c801300240e48152800f1bb400384db02ba00ec35c803f0d2d00ee3768699000f12c4179803b000e03d47a8804b0962497c4dc89ff05d22892025c0f5095a12c4376803b098a12147ec82f3027e05e407a84b1095a1bb401d84c5090a3f6492f919d034e06542dd85c725a2049c1798083011a067c02580f7015a0aa423e8225054a28042148a0281eb1bb401d84ad096213142428fd90b76171c92f92d1000e0bcc07a8159031204f4098408d811a3d7c1db8f5a826312c40f8804b095a049c0f68083085203dc2768be6811b0ef4046404b809604c20c4c4b100761214179815903e2171c37685bb01ea12b492f92d1024e467425e8a3d06ba3b8c09e8f431e8e3d0413f8f0682b31bb401d84850b8e16ec26d86bf05f20bec92f919d06ba161407182b10c1904c67c28f7b07723dfa07bc04b026207b42148a16811b0f0c7ab403b811a0bcc258863b0c861a2431684ad233a497c37684890c3600cc02c85a90b9a) (ReplayFast.packedGroup 6 0x2417681d2801307bc0088104800f001c001812101f602340f74007800e000c0674007804200f2001c0070012000c161804d037e008c0f882090266158c0334003800600ec020800900ba07140018d31004d0176001800700ba02f402f802680bb000c01d8041822a01040d8827d04f1010608c8e2f0ee64204069403b801206d401d40098082000e00181210012000c08c80070b5205ac0bb832b01f61bec2ac81ff234a186424483030bce015434882b505ea04244a58731104a04540fa8f690425015608c862d0c9a02aa004c19d0007001c2d4802d001207fc02e800300aa001c01084570df60d7430c8489038a0384348866f0c19000e02e80090a6e013416e80030c8200b437d815480bb0174195803c80bb003401e400982d600f2003c61b0df600f430d86fb0dc6048400380230232040c2f3811f022a047427c86cb2102002402e8026804719d401181bf24420a5c23685488013186c37186fb022a040c08e812104f2468c0348078800f186c37186fb0206179c01e8115023e002460c86cb2102001c37d86e302420a4409788f9022a047c08c811d04f2017406f8079861e06c2003c61b0df61b8c08185e7007a047c08a8c190d9620b438a88270e1e420400481210232084c003805d83fe075c02e81b0800f1bec09082911a16037c00381b12122195c03c86a904f101a6066833900d2035c08940098c361bec0044121808200f208fc287068a0d0c13c926103e9019e0c680668227064c123410ba33619ec86a40fd81fa3182065c48901950416170823480ab071c09681e280830b940fa403b833200ec0a7803b0dc6015402083f70505010637181e10c3212248d281ce8077000c0b58009804e00f2001c1710006010400186eb024e0024144813d1e9500be017803a81ff13648a040dd8a56037400e90d481fb386c0358e3681eb3a1c0418e8081d73e140528f7c81bb14b41c583e6817f3afc1f68eca802309ec00840b585f2477a008c1850021023617082ed02e900ee01d8ab305c22a8a036d085253a07f2033c0b50a3d006e10782111026006a025c1a3009613ec2028fd880b700a432d401180223e7201ac4fb1da9004600880671f320f4474b803500f6052c0a48f4d23b23daa01acf0f00223e7c07e8f970a9e019c7cc83d11d2e00d4036800500b61c6485e80bf089203d40f2406d8022019c7cc83d11d2e080c7cf406781fa0e6406a80dd01fa0e6406a8011013203f41cc80d508ee3e5c0028f9f00da3c3c0338c6901e23b6a036c01108ee3e7c2b980eb1db62e9c634877f00da44947c4808d04ba106c7d040fd80223e7c1e683d31f323a5c0a4814b1ed63d3407e84a922d103f6002827f1e1d00460088f9f1d2e01ac00240119f3e001405180831f2e3e6402480750022026a07ac3f31db6052c0a48f4d23663daa073c01323d10346761905f014240ea03ec6fb0ab201f40c185bf06063514065c6990d2e032c30c407d8df60cb42ac816f023205ac18183410a8601f4068861a80fb1bec196855902de04640b5830308ae01f432684a501ea0ad4144810901ce252c39990ff029a022c0c340e784660b9c09d40d18c3216a42f380d1056a1a440848657032e07fc4a5872f2102045460c86cc81a318b40ff80ab86521ac440e87131322001e531821b000e275c0b6893901560412003c0e701a2299c10d816f1456294c27c800714ca0d1c0b6893901fa03fc4f78281137e0b9402e8a1921023f3c03c410582de28aa068c21b02de034451540e7843605bc0738a2a81fb02ac4eb800704fa03fa068c21b04c203f2055c02901ce29940688a190156207c40288c30c5a16a4171873d137d02ae39c8c3905c602ac0f940ff94ca03fc4eb8151063a0d1c34f887105d639a43eb82d300ba1dd42a985ad21021cc44a58c3914a6042c11384f90ece0b9436486cb0c420a3c2f6847281ff299418e834701fe27bc28e8a5281ff29941a382eb02c20b4c6ac8a0481fb0b9450c40e785d62812068ca6503ae0bbc4df40cf85de061a063cf09018e07f2065c62302b5031e2c0817c8187012409440b389ae02ca060c549099502fe1da91dc811b0ed489440898112023205dc3c7011902e6214808c814b0f1404640a387860232043c087011902861e0808c813f0efc0464083877a0232040c3b9011901be1db808c80d70f2404640638dce04fa02ac6e30519008e1aa8022809b14f407340418dce047a017c2ef05d60b94550401f803e02e2012c00317ae0b945f9400380060092013c2eb03dd009601284ff05fa009c0e381e704a6085a013c025004e0af41184027804a020c17b4025800600bc0f3401ba42e0352008d19b0411000e33686e5094e1a5a000c0550ad20004040858b12c2004400d80030f0203cc0138397004a08dc21280cd0476018c235829705ae49f40b88201218d00960138025000201544b0801b0b16004407980030f022e4c020816b06e2087c06c404180062e4c2b48055004e006c000839712c2162c00880f30f020204906843b008200ac06380a3017605c48b184d4808304d408d4027800201544b0801b0b16004407980030f02020406780d1019610242038b93009a1e2c1b880270886431a013c0bb23a10096000805512c2466c00d85690b16004407980030f020f340408033004a009c06780d1017e032c2038b930442)))) (q (q (ReplayFast.packedGroup 6 0x12406986190086050a005c59d0b02031c3068395003d000e02f8041000e004c8c1800301a603bc01d807d00160814007c2730285002e030803b00fa001c00991830006034c0058031009203bc0788027003a16a42b083ff2492006426a843f001e19e4062809300e6187c4e2400f8bba16840548093005601cc139800f05de271200ec245010a2772001c007002600c402480ef01e200ec00e809b099a008c014818f00064a34015807d214a429c304860323d200b42c080b52442427409e811b21fa1a52014c0230062001c00e84cd0092026c00580f101de0ffc9248405087e024c06280c1215a019c30440238082017a00ec05f0082001c0398031009203bc01d801300fa429430491e9003a3d4c1aa8044803b001c0398071011e03bc013827721e600ba009c031000e0124009801d018603c4011921723d24924104852b031e4624019402380ba00c4003801d0186002c01d86770876133426a840507c200a430a8131018e008a014c031000e007406182a1000e00c4009804900ba19dc04d820908760074061800b099a101401480d7019a1664031862d004e004449f8a0b021e1cd45fd82df17bd00a60148fd117250076009805d002200c40038049006a007433b809b001600e43af82088073017433b804901ae03342cc90ce803b001c0188049002200d48f480c90a5600ca009c0110062001c024801d002600d621d8100802700c4003804900e6026c00981bf003a433c0e080338e6e02f200ec031000e0124039809b002606fc0e084cd040a0174061803b00be039401380ef01e200ac00584430ade10141f08737048a021401180bd02fa01b415b91e90a5e00cc133826b0d9e02ac00e40338c2a01da009c031000e017400980c301e200cc21d919b092d00ce02e804923d24924295818f0e6e125a009c0070062012403980110026032408080bd0216126a009c00700620124039809b00ba10ec10c8497038a1cda003c031000e03cc0278011002647a4295805721aa414c03f803e802700c400380f3049e004c02b919b1ea207c430a8f2113e9004e018800701e6017421d800b00ae03f48e88012800f015c03d90d900663aa43a98ecd00f603b473d8031006a001c1f4803900063b2c8cd80e9045a3a9c764824b07fa0934142403980ba00c407680331d5200d40038c6318c2101421d92172492050412580b2800f318c6308a4d017e001c02540358ea600cc0768031002601747548ecd18c631840188615021a10142c5843b1d42485c12b80b28067015c043808b006601ac01a825f01da01ec3a980950062466c009900320d23c047f38e39016e029c8334035806601ac04580ed00ae1d4c018825f006a485c8cd900320d23c047f38fc904521d6a01ac2bb00f100ce045808701da015c03d80950ea600c470e8ffd1df241648cd8fe5016e415c2b08033028a014c0b491e907fe00d412f4033a0ae3874076807b012a00c412f804b014e001a018c03700620de401b803101de3ce40518f2c806300dc06780750066037401c80470136076c02a8031013a15e43969069014640aa02ac0f1006d00e606e803301b2095401b8065035e01540ee80db0ada06e43a490df007203c401840398072370c81440db806e1cdc067403381ba40740d780db0066182c3f08ffd20aa07a42ba854f0b21037606785a7019e0374051919b1fcd00e62ae822900710376067919b1fc1036680180a31fe5015602a8fc8816739ec74d81a11d9100567478e8b01463a4a003c015000d01560518fa880730fcc01c4033a0aa3ff479a8bab1fc900c677780a31e010056020800d002a004c01b401580661cda003c00d019e16d4003401380621374005843b00ba015407e84d501ba0e4c0b48013002900c61c78097072214ac1c48056802b015405980fd002a00c206bc03b02ae426a065c55f01950336066851b00f1000610780010421034e834905901064112067c0cf203a403c0419028819f033c81a808120a9033e03780a32085000e07f8002818f031c001404b8096000a061c0c30005033696e8002817b0e7400140b38166000a01ac035000501b60368002815706f4001406180c2000a052c37b0005023622f800280fb14c400140798402000a034c2610005019e1d8800280c74214001405f915a000a02ec4fb0005016e256800280b3129c001405589ae000a028c4b10005013627e800280831be4001403d8a1e000a01dc4d9000500ce02d81a8805b000c2c284d901c60bc4019402782de000a011c3af0005008601080231d8a028c7674023817602948304021a05e3ad40359024803b09bc13a90a500b100460b68002801b145400140099af2481c5c540078006145402b400383ce001c00180cf0079001e001800700c6057a003c6fb0c32002400686fb02d607fc003807d0656156418180030c3603e42d48054800f1bec0038003001a48fc0c380110c35003637d80070006115c2be800d000604ac0c3400d869e0034010867302d61bec22b882325ae371c00e801301e6041c06c402185f605ec38582d48013001c0018009069e003433a82fb02f60b5409b882280131bec0c185a9004205ac0d9800903fe015434840218306167437d802d004201f42ac85e30a8a158c02840218306001c001923f030e004630f90c11d3d002637d8003022e05cc0038003030e) (ReplayFast.packedGroup 4 0x5e0068019002d0076395801d0033003400c806f0146414200ec72b001a005e052801720c5005600a80eb017601ac7bd400b803e002c00e809f1da1007e831904101423b1a00ec08300150066052901b010640c200bc0812081004e86c83ab0a56039a007c0f51d05001e05080831d05001600380f101aa15a400380ed01e242940098005013e020c7684005800a0344763808b0112028479b8fff001e4172009c00b1d6e00140688ff720723cc40458089001f096c1b1400ba0a201ac75e4007a14a001c207838b06ea15a41518011004e000c02c89dd0222024404180091836106c837400982a6267460b82b317d1001e0088009048a000c02d8a4d13ba024400380b913390026852875f01aa03bc102827302fe27d2003c111012202c40378083013e39f404b8ef0800700c400380030ebe16d407880090c360072004c0070062000c07885b50ebe010400e4003800600f434b80090006130c026803d000e03c46aa800b0062012492485610992131c00880270d3202b4322864d0b8a168419f82cb06b90026001803d009a001c009918301de002406986190d2e2e2c281800e8013004c0038003009a00f407880091aa9002e0188007009249240088013002e026c0bc80730032002c004c0090d2d002e00582d88033001c00991830062)) (q (ReplayFast.packedGroup 3 0x1c02d801d002a035440981470292007c008905311d60022003c059057e001a004c01b1d3e0062003c051002e0016028805b0026001404b8705001e001a002c005001a004c028805b01ee01240054005801a004c028805b242e0dd40138021225e1584008800525aa03c4034805100b62774012800902210086006801300a2002a009c05900b60144009401f830239fc0518e868033005416c8021058a26d2007c05900a20062003c00f000d006602d9217001a006410680af027a0b443bd8690801f052c0038181028e3a4c0418e8c800f003c0038f5f013e3d8a003c00f000e01ac7ae4019803a1cac226800d0015) (q (ReplayFast.packedGroup 1 0xe013800b000e28c2000c9c5000a000c04c8000801700140014009800a001c0014001806e000402b40078082186c00280cb011900160288059000a) (ReplayFast.packedGroup 0 0x2400182ef0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32522 : (runProg 6 (evenMask 217) (s32522,get4 s32522 0) p32522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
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
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h28 h44 h46 h56 h64 h72 h76 h79 h80 h88 h103 h104 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R (R Z7662 u88 88) u104 104),(R u1 Z3 1)⟩,⟨Z1008,(R (R Z5238 u15 15) u79 79),Z1008,Z1008⟩,⟨Z1957,(R Z5753 u103 103),Z1957,Z1957⟩,⟨Z2828,(R Z6576 u44 44),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z4239 u15 15) u56 56) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1212,Z5315,Z1212,Z1212⟩,⟨(R Z2212 u44 44),Z6034,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3044,Z6755,Z3044,Z3044⟩⟩,⟨⟨(R u65 Z441 65),Z4600,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1488 93),(R Z5413 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,Z6196,Z2435,Z2435⟩,⟨Z3318,(R (R Z7016 u44 44) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5129,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,(R Z5590 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z6410,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3633,(R Z7364 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3880,(R Z7743 u104 104),(R u65 Z26 65)⟩,⟨Z1091,(R (R Z5256 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1996,(R (R Z5834 u56 56) u103 103),Z1996,Z1996⟩,⟨(R u49 Z2908 49),(R (R Z6608 u104 104) u116 116),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4282 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 Z1322 28),Z5340,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2269,(R Z6074 u44 44),Z2269,Z2269⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6811 u44 44),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z504,Z4676,Z504,Z504⟩,⟨(R u29 Z1506 29),Z5442,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2495 49),Z6240,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3373,(R Z7100 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z928,(R Z5171 u103 103),Z928,Z928⟩,⟨Z1787,Z5623,Z1787,Z1787⟩,⟨(R u113 Z2714 113),Z6442,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3684,(R Z7508 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4155,(R (R Z7775 u64 64) u104 104),(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z5273 u15 15) u56 56) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2121 109),Z5968,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,(R Z6644 u44 44),Z2979,Z2979⟩⟩,⟨⟨Z281,(R Z4354 u56 56),Z281,Z281⟩,⟨(R u28 Z1368 28),(R Z5359 u56 56),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2317 109),Z6116,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,(R (R Z6857 u104 104) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5071 u15 15) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1553,Z5480,Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z6274,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3493,Z7179,Z3493,Z3493⟩⟩,⟨⟨Z969,(R (R Z5202 u15 15) u79 79),Z969,Z969⟩,⟨Z1828,Z5670,Z1828,Z1828⟩,⟨Z2768,(R Z6480 u88 88),Z2768,Z2768⟩,⟨Z3738,(R Z7542 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4211 u15 15) u79 79),(R (R Z7806 u104 104) u116 116),(R u1 Z92 1)⟩,⟨Z1167,(R (R Z5293 u15 15) u79 79),Z1167,Z1167⟩,⟨Z2177,(R Z6002 u44 44),Z2177,Z2177⟩,⟨(R Z3021 u60 60),Z6680,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z323 u8 8),Z4477,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5385,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2361 109),Z6154,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3294,(R Z6952 u44 44),Z3294,Z3294⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5093,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5526,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2554 113),(R Z6371 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3550,(R (R Z7265 u44 44) u104 104),Z3550,Z3550⟩⟩,⟨⟨Z992,(R (R Z5221 u15 15) u79 79),Z992,Z992⟩,⟨(R u109 Z1905 109),Z5707,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2784,Z6550,Z2784,Z2784⟩,⟨Z3793,(R Z7590 u44 44),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R Z7680 u88 88),(R u1 Z7 1)⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R Z5242 u15 15) u79 79),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z1969,(R (R Z5764 u56 56) u103 103),Z1969,Z1969⟩,⟨(R Z2837 u103 103),Z6584,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z156 12),(R (R Z4251 u15 15) u79 79),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5320,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2225,Z6046,Z2225,Z2225⟩,⟨(R u124 Z3081 124),Z6759,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z459,(R Z4623 u103 103),Z459,Z459⟩,⟨(R u93 Z1492 93),(R Z5423 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6204 u104 104),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3327,Z7039,Z3327,Z3327⟩⟩,⟨⟨Z905,Z5137,Z905,Z905⟩,⟨Z1751,Z5597,Z1751,Z1751⟩,⟨(R u113 Z2616 113),(R Z6418 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3642,(R Z7489 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R (R Z7748 u44 44) u116 116),(R u65 Z32 65)⟩,⟨Z1107,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1107,Z1107⟩,⟨Z2031,Z5899,Z2031,Z2031⟩,⟨(R u113 Z2934 113),(R Z6616 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z244,(R Z4300 u56 56),Z244,Z244⟩,⟨Z1342,(R Z5344 u103 103),Z1342,Z1342⟩,⟨(R u124 Z2276 124),Z6082,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6822 u44 44) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z5058 u15 15) u79 79),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1510 29),Z5449,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),(R Z6248 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3430,Z7128,Z3430,Z3430⟩⟩,⟨⟨Z932,Z5181,Z932,Z932⟩,⟨Z1811,(R (R Z5628 u56 56) u103 103),Z1811,Z1811⟩,⟨Z2734,(R Z6456 u88 88),Z2734,Z2734⟩,⟨Z3694,(R Z7524 u44 44),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4184,(R Z7782 u116 116),(R u65 Z65 65)⟩,⟨(R Z1147 u88 88),(R (R Z5278 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2136,Z5980,Z2136,Z2136⟩,⟨(R u124 Z2986 124),(R Z6654 u116 116),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4392 u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1400,Z5364,Z1400,Z1400⟩,⟨(R u109 Z2321 109),(R Z6124 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3234 u64 64),(R (R Z6863 u44 44) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5076,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1564 29),Z5489,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z6284,Z2522,Z2522⟩,⟨Z3500,Z7183,Z3500,Z3500⟩⟩,⟨⟨Z979,(R (R Z5207 u15 15) u79 79),Z979,Z979⟩,⟨Z1837,Z5678,Z1837,Z1837⟩,⟨Z2772,(R Z6488 u88 88),Z2772,Z2772⟩,⟨Z3758,(R (R Z7546 u44 44) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4219 u15 15) u79 79),(R (R Z7819 u44 44) u116 116),(R u1 Z102 1)⟩,⟨Z1191,(R (R Z5298 u15 15) u79 79),Z1191,Z1191⟩,⟨Z2182,Z6010,Z2182,Z2182⟩,⟨(R u124 Z3029 124),(R Z6686 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4548,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u28 Z1424 28),(R Z5391 u103 103),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2365 109),(R Z6166 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3298,(R (R Z6975 u44 44) u88 88),Z3298,Z3298⟩⟩,⟨⟨Z722,Z5100,Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5531,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6380 u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3591,Z7307,Z3591,Z3591⟩⟩,⟨⟨Z996,(R (R Z5225 u15 15) u79 79),Z996,Z996⟩,⟨Z1924,(R (R Z5728 u56 56) u103 103),Z1924,Z1924⟩,⟨Z2801,Z6558,Z2801,Z2801⟩,⟨Z3800,(R Z7614 u44 44),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7735 u116 116),(R u1 Z18 1)⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R Z5247 u15 15) u79 79),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨(R Z1974 u104 104),Z5801,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2887 u104 104) u116 116),Z6594,(R (R Z2887 u104 104) u116 116),(R (R Z2887 u104 104) u116 116)⟩⟩,⟨⟨(R u72 Z174 72),Z4256,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1281 93),Z5327,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2233,(R Z6054 u88 88),Z2233,Z2233⟩,⟨(R u124 (R (R Z3100 u92 92) u116 116) 124),(R Z6772 u44 44),(R u124 (R (R Z3100 u92 92) u116 116) 124),(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4635 u56 56) u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1496 93),Z5431,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2474 80),(R Z6212 u116 116),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3335,Z7085,Z3335,Z3335⟩⟩,⟨⟨Z920,Z5148,Z920,Z920⟩,⟨Z1760,(R Z5604 u56 56),Z1760,Z1760⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6426 u116 116),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3651,(R Z7494 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4123 u15 15) u79 79),(R (R Z7758 u64 64) u116 116),(R u1 Z37 1)⟩,⟨Z1114,(R (R (R Z5264 u15 15) u56 56) u79 79),Z1114,Z1114⟩,⟨(R (R Z2053 u8 8) u56 56),Z5938,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2953,(R Z6624 u104 104),Z2953,Z2953⟩⟩,⟨⟨Z267,Z4330,Z267,Z267⟩,⟨(R Z1354 u92 92),Z5351,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u124 Z2285 124),Z6092,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3180 u64 64),(R Z6841 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5062 u15 15) u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1530 93),Z5459,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),Z6258,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,(R Z7137 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z941,(R (R Z5194 u15 15) u79 79),Z941,Z941⟩,⟨Z1815,Z5641,Z1815,Z1815⟩,⟨Z2752,(R (R Z6464 u88 88) u104 104),Z2752,Z2752⟩,⟨Z3708,(R Z7533 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4192 u15 15) u79 79),(R (R Z7786 u64 64) u116 116),(R u65 Z69 65)⟩,⟨Z1152,(R (R Z5284 u15 15) u79 79),Z1152,Z1152⟩,⟨Z2156,Z5990,Z2156,Z2156⟩,⟨Z2990,(R Z6662 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z289 72),Z4435,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1406,Z5375,Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z6136,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R (R Z6873 u64 64) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5081,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),Z5498,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z6350,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,(R Z7207 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z983,(R (R Z5211 u15 15) u79 79),Z983,Z983⟩,⟨Z1853,Z5688,Z1853,Z1853⟩,⟨Z2776,Z6536,Z2776,Z2776⟩,⟨Z3762,(R Z7555 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4225 u15 15) u79 79),Z7844,(R u65 Z116 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z5303 u15 15) u56 56) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2186,Z6018,Z2186,Z2186⟩,⟨(R u124 Z3033 124),(R Z6700 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4560 u103 103),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1468 29),(R Z5396 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2384 45),Z6178,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u124 Z3303 124),(R Z6995 u116 116),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z5111 u56 56),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z6388,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3613,(R Z7312 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u28 Z1000 28),(R (R Z5229 u15 15) u79 79),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1936,Z5738,Z1936,Z1936⟩,⟨Z2807,(R Z6565 u64 64),Z2807,Z2807⟩,⟨Z3817,(R (R Z7644 u88 88) u104 104),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,Z7739,(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R (R Z5251 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1982,(R Z5823 u103 103),Z1982,Z1982⟩,⟨(R (R (R Z2891 u88 88) u104 104) u116 116),(R Z6600 u64 64),(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R (R Z2891 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u72 Z186 72),Z4276,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1293 93),(R Z5332 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2238,Z6066,Z2238,Z2238⟩,⟨(R u124 (R (R Z3104 u92 92) u116 116) 124),(R Z6798 u104 104),(R u124 (R (R Z3104 u92 92) u116 116) 124),(R u124 (R (R Z3104 u92 92) u116 116) 124)⟩⟩,⟨⟨Z492,(R Z4648 u103 103),Z492,Z492⟩,⟨(R u29 Z1502 29),Z5437,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6224,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3352,(R Z7089 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z924,Z5164,Z924,Z924⟩,⟨Z1765,Z5618,Z1765,Z1765⟩,⟨(R (R Z2654 u56 56) u60 60),Z6434,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3674,(R Z7503 u88 88),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4134,(R Z7771 u104 104),(R u1 Z41 1)⟩,⟨Z1128,(R (R (R Z5269 u15 15) u79 79) u103 103),Z1128,Z1128⟩,⟨Z2107,Z5958,Z2107,Z2107⟩,⟨(R Z2970 u60 60),(R (R Z6632 u44 44) u116 116),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4340 u103 103),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1358,(R Z5355 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6102,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3202,(R Z6849 u44 44),Z3202,Z3202⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5066 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1534 93),(R Z5469 u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),(R Z6266 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,(R (R Z7152 u44 44) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z959,(R (R Z5198 u15 15) u79 79),Z959,Z959⟩,⟨Z1821,(R Z5648 u56 56),Z1821,Z1821⟩,⟨(R Z2757 u56 56),(R (R Z6472 u88 88) u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3722,(R Z7538 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4203 u15 15) u79 79),(R (R Z7799 u44 44) u104 104),Z88⟩,⟨Z1156,(R (R (R (R Z5288 u15 15) u56 56) u79 79) u103 103),Z1156,Z1156⟩,⟨(R (R Z2162 u44 44) u46 46),Z5996,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3011,(R (R Z6672 u64 64) u116 116),Z3011,Z3011⟩⟩,⟨⟨Z298,Z4444,Z298,Z298⟩,⟨(R Z1410 u92 92),Z5380,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2357 109),(R Z6146 u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,Z6946,Z3263,Z3263⟩⟩,⟨⟨Z671,Z5086,Z671,Z671⟩,⟨(R u93 Z1594 93),Z5516,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),Z6362,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3540,(R Z7249 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z988,(R (R Z5216 u15 15) u79 79),Z988,Z988⟩,⟨(R (R Z1869 u104 104) u116 116),Z5696,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2780,(R Z6542 u44 44),Z2780,Z2780⟩,⟨Z3767,(R (R Z7572 u88 88) u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4232 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,(R (R (R Z5309 u15 15) u56 56) u79 79),Z1200,Z1200⟩,⟨Z2203,(R Z6026 u64 64),Z2203,Z2203⟩,⟨Z3038,(R Z6712 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u1 Z414 1),(R Z4590 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1484 93),(R Z5404 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),(R Z6186 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u124 Z3307 124),(R (R Z7009 u44 44) u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5121,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1729,Z5575,Z1729,Z1729⟩,⟨(R u49 Z2588 49),(R Z6398 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3618,Z7353,Z3618,Z3618⟩⟩,⟨⟨(R u28 Z1004 28),(R (R Z5234 u15 15) u79 79),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z1945 u46 46),Z5745,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2817,(R Z6570 u104 104),Z2817,Z2817⟩,⟨Z3824,(R (R Z7654 u88 88) u116 116),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,(R (R (R Z7667 u44 44) u88 88) u116 116),(R u1 Z4 1)⟩,⟨(R u28 Z1009 28),(R (R (R Z5239 u15 15) u79 79) u103 103),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1960,Z5754,Z1960,Z1960⟩,⟨(R Z2834 u103 103),(R Z6578 u116 116),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z139,(R (R (R Z4240 u15 15) u56 56) u79 79),Z139,Z139⟩,⟨(R Z1222 u8 8),Z5317,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2214 u44 44),Z6036,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3045,(R Z6756 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z446 65),Z4602,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),(R Z5414 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z6198,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3319,(R Z7017 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z883,Z5132,Z883,Z883⟩,⟨Z1736,Z5592,Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z6412,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3635,(R (R Z7370 u44 44) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R Z7744 u104 104),(R u65 Z27 65)⟩,⟨Z1095,(R (R Z5257 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1999,(R Z5859 u56 56),Z1999,Z1999⟩,⟨(R u113 Z2921 113),(R Z6610 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4284 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1323 28),Z5341,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2270,(R Z6076 u44 44),Z2270,Z2270⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6812 u116 116),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4694 u56 56),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1507 29),Z5443,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),Z6242,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3375,(R Z7106 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z929,Z5172,Z929,Z929⟩,⟨Z1788,Z5624,Z1788,Z1788⟩,⟨(R u113 Z2719 113),Z6444,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3689,(R (R Z7511 u64 64) u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4159 u103 103),(R (R Z7776 u44 44) u116 116),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),(R (R Z5275 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2122 109),Z5974,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2983 124),(R Z6648 u44 44),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z282,Z4386,Z282,Z282⟩,⟨(R u28 Z1369 28),Z5361,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2318 109),Z6118,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,(R Z6859 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z5072 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1554 29),(R Z5482 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),Z6276,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,(R Z7180 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z970,(R (R Z5203 u15 15) u79 79),Z970,Z970⟩,⟨Z1830,Z5671,Z1830,Z1830⟩,⟨Z2769,(R Z6482 u88 88),Z2769,Z2769⟩,⟨Z3739,(R Z7543 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4212 u15 15) u79 79),(R (R (R Z7807 u64 64) u104 104) u116 116),(R u1 Z99 1)⟩,⟨Z1172,(R (R (R Z5294 u15 15) u56 56) u79 79),Z1172,Z1172⟩,⟨Z2178,(R Z6004 u44 44),Z2178,Z2178⟩,⟨(R Z3023 u60 60),Z6681,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z4520,(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨(R u28 Z1418 28),(R Z5386 u56 56),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2362 109),Z6156,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3295 124),(R Z6953 u116 116),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u80 Z708 80),(R Z5094 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1659,Z5527,Z1659,Z1659⟩,⟨(R u113 Z2555 113),(R Z6374 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3555,(R (R Z7266 u104 104) u116 116),Z3555,Z3555⟩⟩,⟨⟨Z993,(R (R Z5222 u15 15) u79 79),Z993,Z993⟩,⟨(R u109 Z1906 109),Z5720,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z6552,Z2785,Z2785⟩,⟨Z3794,(R Z7599 u116 116),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3855,(R (R Z7684 u64 64) u88 88),(R u1 Z8 1)⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R (R Z5243 u15 15) u56 56) u79 79),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R Z1971 u104 104),(R Z5767 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2838 u103 103),Z6586,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z4252 u15 15) u79 79),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1254,Z5321,Z1254,Z1254⟩,⟨Z2229,Z6048,Z2229,Z2229⟩,⟨(R u124 Z3084 124),Z6769,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4624 u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1493 93),Z5424,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6206 u44 44),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3328,Z7054,Z3328,Z3328⟩⟩,⟨⟨Z906,Z5142,Z906,Z906⟩,⟨Z1755,(R Z5600 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z6420 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3644,Z7491,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R Z7750 u44 44),(R u65 Z34 65)⟩,⟨Z1108,(R (R Z5261 u15 15) u79 79),Z1108,Z1108⟩,⟨Z2032,(R Z5907 u88 88),Z2032,Z2032⟩,⟨Z2942,(R Z6618 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z247,Z4314,Z247,Z247⟩,⟨Z1350,Z5345,Z1350,Z1350⟩,⟨Z2279,Z6084,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6823 u88 88) u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z510,(R (R Z5059 u15 15) u79 79),Z510,Z510⟩,⟨(R u93 Z1527 93),(R Z5450 u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6253,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,(R Z7129 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z933,Z5182,Z933,Z933⟩,⟨(R Z1812 u103 103),(R Z5631 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2742,(R Z6458 u88 88),Z2742,Z2742⟩,⟨Z3697,(R Z7525 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4188,(R Z7783 u116 116),(R u65 Z66 65)⟩,⟨Z1148,(R (R Z5279 u15 15) u79 79),Z1148,Z1148⟩,⟨Z2144,(R Z5982 u88 88),Z2144,Z2144⟩,⟨(R u124 Z2987 124),(R Z6656 u116 116),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4395,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1401,Z5368,Z1401,Z1401⟩,⟨(R u109 Z2322 109),Z6130,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u64 64),(R Z6864 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5078,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1566 29),(R Z5490 u56 56),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),Z6288,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,(R Z7187 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z980,(R (R Z5208 u15 15) u79 79),Z980,Z980⟩,⟨(R Z1840 u44 44),Z5679,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2773,(R (R Z6492 u64 64) u88 88),Z2773,Z2773⟩,⟨Z3759,(R Z7547 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4220 u15 15) u79 79),(R Z7825 u44 44),(R u1 Z103 1)⟩,⟨Z1192,(R (R (R Z5299 u15 15) u56 56) u79 79),Z1192,Z1192⟩,⟨Z2183,Z6012,Z2183,Z2183⟩,⟨(R u124 Z3030 124),(R Z6688 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4553,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z5392 u103 103),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨Z2381,(R Z6168 u64 64),Z2381,Z2381⟩,⟨Z3299,Z6992,Z3299,Z3299⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5101,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2574 u116 116),Z6382,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3594,(R Z7308 u88 88),Z3594,Z3594⟩⟩,⟨⟨(R u28 Z997 28),(R (R Z5226 u15 15) u79 79),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1930,(R Z5730 u103 103),Z1930,Z1930⟩,⟨Z2802,Z6560,Z2802,Z2802⟩,⟨Z3811,Z7625,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,Z7736,(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R (R Z5248 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,Z5806,Z1975,Z1975⟩,⟨(R (R Z2888 u88 88) u116 116),Z6596,(R (R Z2888 u88 88) u116 116),(R (R Z2888 u88 88) u116 116)⟩⟩,⟨⟨(R u72 Z179 72),Z4258,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1286 93),Z5328,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2235,(R Z6056 u88 88),Z2235,Z2235⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z6773 u116 116),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4636 u56 56) u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1497 93),Z5433,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2477 80),Z6214,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3337,Z7086,Z3337,Z3337⟩⟩,⟨⟨Z921,Z5150,Z921,Z921⟩,⟨Z1761,Z5608,Z1761,Z1761⟩,⟨(R Z2651 u56 56),(R Z6428 u116 116),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3656,(R Z7495 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4124 u15 15) u79 79),Z7761,(R u1 Z38 1)⟩,⟨Z1117,(R (R Z5266 u15 15) u79 79),Z1117,Z1117⟩,⟨(R (R Z2055 u8 8) u56 56),Z5942,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2963,(R (R Z6626 u64 64) u104 104),Z2963,Z2963⟩⟩,⟨⟨(R Z268 u8 8),Z4334,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1355 u92 92),Z5352,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2290 u76 76),Z6094,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6842 u116 116),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z538 u15 15),(R (R Z5063 u15 15) u79 79),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1531 93),(R Z5460 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z6260,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3454,(R Z7139 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z953,(R (R Z5195 u15 15) u79 79),Z953,Z953⟩,⟨(R Z1817 u103 103),Z5642,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2754,(R (R Z6466 u44 44) u88 88),Z2754,Z2754⟩,⟨Z3710,Z7534,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4195 u15 15) u79 79),Z7789,(R u65 Z70 65)⟩,⟨Z1153,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1153,Z1153⟩,⟨(R (R Z2157 u44 44) u46 46),Z5992,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2991,(R Z6664 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z290,Z4436,Z290,Z290⟩,⟨(R Z1407 u92 92),Z5376,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2326 109),(R Z6138 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3259,Z6876,Z3259,Z3259⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5082,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1583 93),Z5501,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),Z6352,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3527,(R Z7209 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z984,(R (R Z5213 u15 15) u79 79),Z984,Z984⟩,⟨Z1859,Z5691,Z1859,Z1859⟩,⟨Z2777,(R Z6538 u104 104),Z2777,Z2777⟩,⟨Z3763,(R (R Z7556 u64 64) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4227 u15 15) u79 79),Z7846,(R u65 Z117 65)⟩,⟨(R Z1197 u88 88),(R (R Z5305 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2187,Z6020,Z2187,Z2187⟩,⟨(R u124 Z3034 124),Z6704,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4574 u56 56),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1471 29),(R Z5399 u56 56),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2385 45),Z6180,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3304,(R Z7001 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5113,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5555 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z6390,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3614,(R Z7314 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z1001,(R (R Z5230 u15 15) u79 79),Z1001,Z1001⟩,⟨Z1937,(R Z5739 u56 56),Z1937,Z1937⟩,⟨(R Z2808 u56 56),(R Z6566 u64 64),(R Z2808 u56 56),(R Z2808 u56 56)⟩,⟨Z3818,(R (R Z7645 u44 44) u88 88),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R Z7740 u64 64),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),(R (R Z5252 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1983,(R (R Z5824 u56 56) u103 103),Z1983,Z1983⟩,⟨(R (R (R Z2892 u88 88) u104 104) u116 116),(R (R Z6602 u44 44) u104 104),(R (R (R Z2892 u88 88) u104 104) u116 116),(R (R (R Z2892 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z191 u76 76),Z4277,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1299 93),Z5334,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2239,Z6068,Z2239,Z2239⟩,⟨Z3105,(R Z6799 u44 44),Z3105,Z3105⟩⟩,⟨⟨Z495,Z4656,Z495,Z495⟩,⟨(R u29 Z1503 29),Z5438,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2491 49),Z6228,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3353,Z7090,Z3353,Z3353⟩⟩,⟨⟨Z925,(R Z5166 u103 103),Z925,Z925⟩,⟨Z1770,Z5619,Z1770,Z1770⟩,⟨(R u49 Z2682 49),Z6436,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3675,(R (R Z7504 u88 88) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4136,(R Z7772 u104 104),(R u1 Z42 1)⟩,⟨Z1138,(R (R Z5270 u15 15) u79 79),Z1138,Z1138⟩,⟨(R u109 Z2110 109),Z5960,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2973 124),(R Z6636 u44 44),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u72 Z275 72),Z4344,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1359 u92 92),Z5356,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2314 109),Z6106,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,(R Z6850 u116 116),Z3205,Z3205⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5067 u15 15) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1535 93),(R Z5473 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R Z6268 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R Z7154 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z960,(R (R Z5199 u15 15) u79 79),Z960,Z960⟩,⟨Z1822,Z5658,Z1822,Z1822⟩,⟨Z2762,(R Z6474 u88 88),Z2762,Z2762⟩,⟨Z3733,(R (R Z7539 u44 44) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4204 u15 15) u79 79),(R (R (R Z7802 u44 44) u64 64) u104 104),(R u1 Z89 1)⟩,⟨Z1158,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1158,Z1158⟩,⟨Z2170,(R Z5998 u104 104),Z2170,Z2170⟩,⟨Z3015,Z6674,Z3015,Z3015⟩⟩,⟨⟨Z300,Z4452,Z300,Z300⟩,⟨(R Z1411 u92 92),Z5381,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2358 109),(R Z6148 u116 116),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3291 124),(R Z6947 u88 88),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z692 u16 16),Z5087,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1606,Z5521,Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6366,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3545,(R Z7251 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z989,(R (R Z5217 u15 15) u79 79),Z989,Z989⟩,⟨(R (R Z1870 u104 104) u116 116),Z5697,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2781,(R Z6544 u44 44),Z2781,Z2781⟩,⟨Z3771,(R Z7576 u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4235 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1202,(R (R Z5312 u15 15) u79 79),Z1202,Z1202⟩,⟨Z2206,(R Z6028 u64 64),Z2206,Z2206⟩,⟨Z3041,(R Z6724 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R u1 Z415 1),(R Z4592 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1485 93),Z5406,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),(R Z6188 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3308 124),(R (R Z7010 u104 104) u116 116),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5122,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,Z5576,Z1730,Z1730⟩,⟨(R u49 Z2589 49),(R Z6400 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3619,(R Z7354 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z1005,(R (R Z5235 u15 15) u79 79),Z1005,Z1005⟩,⟨(R Z1946 u46 46),(R Z5748 u56 56),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2818,(R Z6572 u104 104),Z2818,Z2818⟩,⟨Z3830,(R Z7655 u88 88),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3850,(R (R Z7668 u44 44) u88 88),(R u1 Z5 1)⟩,⟨Z1018,(R (R Z5240 u15 15) u79 79),Z1018,Z1018⟩,⟨Z1967,(R Z5757 u56 56),Z1967,Z1967⟩,⟨Z2835,(R Z6580 u116 116),Z2835,Z2835⟩⟩,⟨⟨Z141,(R (R Z4247 u15 15) u79 79),Z141,Z141⟩,⟨(R (R Z1224 u8 8) u56 56),Z5318,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2223,Z6038,Z2223,Z2223⟩,⟨Z3051,(R Z6757 u44 44),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z447 65),Z4604,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),Z5417,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6200,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3320,Z7029,Z3320,Z3320⟩⟩,⟨⟨Z894,Z5133,Z894,Z894⟩,⟨Z1737,Z5593,Z1737,Z1737⟩,⟨(R u113 Z2614 113),Z6414,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3639,(R (R Z7371 u104 104) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R Z7746 u104 104),(R u65 Z28 65)⟩,⟨Z1101,(R (R Z5258 u15 15) u79 79),Z1101,Z1101⟩,⟨Z2001,Z5862,Z2001,Z2001⟩,⟨(R u113 Z2928 113),(R Z6612 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4296,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,Z5342,Z1327,Z1327⟩,⟨(R u124 Z2271 124),(R Z6078 u116 116),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6819 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4696 u56 56),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1508 29),Z5445,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2499 49),Z6244,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3382,(R (R Z7111 u44 44) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z930,Z5173,Z930,Z930⟩,⟨Z1789,(R Z5626 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2720 113),(R Z6448 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3690,Z7522,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4160 u103 103),(R Z7778 u44 44),(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),(R (R Z5276 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2128 109),Z5976,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2984 124),(R (R Z6651 u44 44) u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z283,Z4388,Z283,Z283⟩,⟨(R u28 Z1370 28),Z5362,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2319 109),Z6120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,(R Z6861 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z567 12),Z5073,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1555 29),(R Z5486 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z6278,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,(R Z7181 u44 44),Z3496,Z3496⟩⟩,⟨⟨Z971,(R (R (R Z5204 u15 15) u56 56) u79 79),Z971,Z971⟩,⟨Z1831,Z5673,Z1831,Z1831⟩,⟨Z2770,(R Z6484 u88 88),Z2770,Z2770⟩,⟨Z3741,(R Z7544 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4215 u15 15) u79 79),(R Z7810 u104 104),(R u1 Z100 1)⟩,⟨Z1186,(R (R Z5296 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2179,(R Z6006 u116 116),Z2179,Z2179⟩,⟨(R u124 Z3026 124),Z6682,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4524 u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5388,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2363 109),Z6162,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3296 124),(R Z6973 u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u80 Z711 80),Z5096,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5528 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6376 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3559,(R Z7274 u44 44),Z3559,Z3559⟩⟩,⟨⟨(R u28 Z994 28),(R (R Z5223 u15 15) u79 79),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u109 Z1917 109),Z5723,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2786,Z6554,Z2786,Z2786⟩,⟨Z3795,(R (R Z7605 u44 44) u104 104),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3857,(R Z7733 u104 104),(R u1 Z11 1)⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R Z5245 u15 15) u79 79),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨(R Z1972 u104 104),(R Z5779 u56 56),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2839 u103 103),Z6588,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z164 u8 8),Z4253,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1255 29),Z5322,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2230,Z6050,Z2230,Z2230⟩,⟨(R u124 Z3090 124),Z6770,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z466,(R Z4628 u103 103),Z466,Z466⟩,⟨(R u93 Z1494 93),Z5425,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2468 80),(R Z6208 u44 44),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3331,Z7082,Z3331,Z3331⟩⟩,⟨⟨Z907,Z5143,Z907,Z907⟩,⟨Z1757,Z5602,Z1757,Z1757⟩,⟨(R Z2626 u116 116),(R Z6422 u44 44),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3645,Z7492,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R (R Z7753 u44 44) u64 64),Z35⟩,⟨Z1111,(R (R Z5262 u15 15) u79 79),Z1111,Z1111⟩,⟨Z2035,(R Z5922 u104 104),Z2035,Z2035⟩,⟨Z2946,(R Z6620 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z255,Z4316,Z255,Z255⟩,⟨Z1351,Z5347,Z1351,Z1351⟩,⟨(R u124 Z2280 124),Z6086,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3158,Z6839,Z3158,Z3158⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z5060 u15 15) u79 79),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1528 93),(R Z5456 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6254,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3434,(R Z7130 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z934,Z5192,Z934,Z934⟩,⟨(R Z1813 u103 103),Z5632,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2743,(R Z6460 u88 88),Z2743,Z2743⟩,⟨Z3704,(R Z7531 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4189 u15 15) u79 79),(R Z7784 u116 116),(R u65 Z67 65)⟩,⟨Z1149,(R (R (R Z5281 u15 15) u56 56) u79 79),Z1149,Z1149⟩,⟨Z2145,(R Z5984 u88 88),Z2145,Z2145⟩,⟨(R u124 Z2988 124),(R Z6658 u116 116),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u72 Z287 72),Z4430,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1403,Z5373,Z1403,Z1403⟩,⟨(R u109 Z2323 109),Z6132,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,(R Z6865 u44 44),Z3237,Z3237⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5079,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1568 29),(R Z5495 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),(R Z6289 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3503,(R Z7203 u88 88),Z3503,Z3503⟩⟩,⟨⟨Z981,(R (R Z5209 u15 15) u79 79),Z981,Z981⟩,⟨Z1846,(R Z5681 u103 103),Z1846,Z1846⟩,⟨Z2774,Z6533,Z2774,Z2774⟩,⟨Z3760,(R Z7553 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4223 u15 15) u79 79) u103 103),(R Z7835 u116 116),(R u1 Z104 1)⟩,⟨Z1193,(R (R Z5301 u15 15) u79 79),Z1193,Z1193⟩,⟨Z2184,Z6014,Z2184,Z2184⟩,⟨(R u124 Z3031 124),Z6694,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4556,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R Z5393 u56 56) u103 103),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨Z2382,Z6170,Z2382,Z2382⟩,⟨(R u124 Z3301 124),(R Z6993 u104 104),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5107 u103 103),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5538 u56 56),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z6384,Z2575,Z2575⟩,⟨Z3595,Z7310,Z3595,Z3595⟩⟩,⟨⟨(R u28 Z998 28),(R (R (R Z5227 u15 15) u79 79) u103 103),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1931,Z5733,Z1931,Z1931⟩,⟨Z2804,Z6562,Z2804,Z2804⟩,⟨Z3813,(R Z7629 u64 64),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,Z7737,(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R (R Z5249 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1976 u104 104),(R Z5812 u56 56),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),(R Z6598 u64 64),(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u72 Z180 72),Z4273,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1287 93),Z5330,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2236,Z6062,Z2236,Z2236⟩,⟨(R u124 (R (R Z3102 u92 92) u116 116) 124),Z6774,(R u124 (R (R Z3102 u92 92) u116 116) 124),(R u124 (R (R Z3102 u92 92) u116 116) 124)⟩⟩,⟨⟨Z478,(R Z4643 u103 103),Z478,Z478⟩,⟨(R u93 Z1498 93),Z5434,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2480 80),Z6216,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3339,(R Z7087 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z922,Z5159,Z922,Z922⟩,⟨Z1762,Z5610,Z1762,Z1762⟩,⟨(R Z2652 u60 60),Z6430,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3671,Z7497,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4125,(R (R Z7769 u44 44) u104 104),(R u1 Z39 1)⟩,⟨Z1119,(R (R Z5267 u15 15) u79 79),Z1119,Z1119⟩,⟨(R (R Z2056 u8 8) u56 56),Z5954,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2965,(R (R Z6628 u64 64) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z269 u8 8),Z4336,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1356 u92 92),Z5353,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2302 45),Z6096,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6846,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z554,(R (R Z5064 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1532 93),Z5463,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),(R Z6262 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,(R (R Z7145 u44 44) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z957,(R (R Z5196 u15 15) u79 79),Z957,Z957⟩,⟨Z1818,(R Z5643 u56 56),Z1818,Z1818⟩,⟨(R Z2755 u56 56),(R (R Z6468 u44 44) u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3716,Z7536,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4196 u15 15) u79 79),(R (R (R Z7797 u44 44) u104 104) u116 116),(R u65 Z71 65)⟩,⟨Z1154,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1154,Z1154⟩,⟨(R (R Z2158 u44 44) u46 46),Z5993,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2997,(R Z6666 u116 116),Z2997,Z2997⟩⟩,⟨⟨Z291,(R Z4440 u103 103),Z291,Z291⟩,⟨(R Z1408 u92 92),Z5377,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2328 109),(R Z6140 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,Z6887,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5083,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R Z5513 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R Z6354 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3528,(R (R Z7231 u44 44) u88 88),Z3528,Z3528⟩⟩,⟨⟨Z985,(R (R (R Z5214 u15 15) u79 79) u103 103),Z985,Z985⟩,⟨(R (R Z1865 u104 104) u116 116),Z5693,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2778,(R Z6540 u104 104),Z2778,Z2778⟩,⟨Z3764,Z7559,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4228 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1198 u88 88),(R (R Z5306 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2188,Z6022,Z2188,Z2188⟩,⟨(R u124 Z3035 124),(R Z6706 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z406,(R Z4575 u56 56),Z406,Z406⟩,⟨(R u29 Z1475 29),Z5401,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2393 45),Z6182,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3305,(R Z7003 u116 116),Z3305,Z3305⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5117,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R (R Z5562 u56 56) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6392,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3615,(R Z7320 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z1002,(R (R (R Z5231 u15 15) u56 56) u79 79),Z1002,Z1002⟩,⟨Z1940,Z5742,Z1940,Z1940⟩,⟨(R Z2810 u56 56),(R Z6567 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3821,(R (R Z7646 u88 88) u116 116),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R (R Z7741 u44 44) u104 104),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R (R Z5253 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1984,(R Z5827 u103 103),Z1984,Z1984⟩,⟨(R u49 Z2895 49),(R (R Z6604 u44 44) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4280,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,(R Z5336 u56 56),Z1307,Z1307⟩,⟨Z2240,(R Z6070 u104 104),Z2240,Z2240⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6800 u116 116),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z502,(R Z4659 u56 56),Z502,Z502⟩,⟨(R u29 Z1504 29),(R Z5439 u56 56),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2492 49),(R Z6232 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3357,Z7092,Z3357,Z3357⟩⟩,⟨⟨Z926,(R (R Z5168 u56 56) u103 103),Z926,Z926⟩,⟨Z1784,Z5620,Z1784,Z1784⟩,⟨(R u113 Z2708 113),Z6438,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3680,(R (R Z7505 u44 44) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4140,(R Z7773 u104 104),(R u1 Z43 1)⟩,⟨Z1139,(R (R Z5271 u15 15) u79 79),Z1139,Z1139⟩,⟨(R u109 Z2115 109),Z5962,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2975 124),(R Z6638 u44 44),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z276 72),Z4350,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1360,Z5357,Z1360,Z1360⟩,⟨(R u109 Z2315 109),Z6108,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,(R Z6855 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5068 u15 15) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1536 93),(R Z5477 u56 56),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),(R Z6270 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,Z7165,Z3489,Z3489⟩⟩,⟨⟨Z962,(R (R (R Z5200 u15 15) u79 79) u103 103),Z962,Z962⟩,⟨Z1824,(R Z5659 u56 56),Z1824,Z1824⟩,⟨Z2763,(R Z6476 u88 88),Z2763,Z2763⟩,⟨Z3735,(R (R Z7540 u104 104) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4207 u15 15) u79 79),(R (R Z7803 u104 104) u116 116),(R u1 Z90 1)⟩,⟨Z1160,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1160,Z1160⟩,⟨Z2171,(R Z6000 u104 104),Z2171,Z2171⟩,⟨Z3016,Z6676,Z3016,Z3016⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4455 u56 56),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1412,Z5383,Z1412,Z1412⟩,⟨(R u109 Z2359 109),Z6150,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3292,Z6950,Z3292,Z3292⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5088,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5522,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z6368,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3546,(R Z7257 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z990,(R (R (R Z5218 u15 15) u56 56) u79 79),Z990,Z990⟩,⟨Z1871,(R Z5698 u56 56),Z1871,Z1871⟩,⟨Z2782,(R Z6546 u116 116),Z2782,Z2782⟩,⟨Z3773,(R (R Z7577 u64 64) u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4236 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1203,Z5313,Z1203,Z1203⟩,⟨Z2209,Z6030,Z2209,Z2209⟩,⟨Z3042,(R Z6725 u116 116),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z434 65),Z4595,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),(R Z5408 u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),Z6193,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3314,(R Z7011 u104 104),Z3314,Z3314⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5126,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,Z5587,Z1733,Z1733⟩,⟨(R u49 Z2590 49),(R Z6402 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3620,(R Z7356 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u28 Z1006 28),(R (R Z5236 u15 15) u79 79),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R Z1948 u46 46),(R Z5749 u56 56),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2820,(R Z6573 u44 44),Z2820,Z2820⟩,⟨Z3842,(R (R (R Z7660 u44 44) u88 88) u104 104),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3852,(R (R Z7669 u44 44) u88 88),(R u1 Z6 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5241 u15 15) u79 79),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1968,Z5759,Z1968,Z1968⟩,⟨(R Z2836 u103 103),Z6582,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z150 12),(R (R Z4248 u15 15) u79 79),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5319 u103 103),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2224,Z6040,Z2224,Z2224⟩,⟨(R u124 Z3079 124),(R Z6758 u116 116),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z455,(R Z4608 u56 56),Z455,Z455⟩,⟨(R u93 Z1491 93),Z5422,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z6202 u104 104),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3325,Z7037,Z3325,Z3325⟩⟩,⟨⟨Z904,Z5136,Z904,Z904⟩,⟨Z1749,(R Z5594 u56 56),Z1749,Z1749⟩,⟨(R u113 Z2615 113),Z6416,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3641,Z7390,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R (R Z7747 u64 64) u104 104),(R u65 Z30 65)⟩,⟨Z1105,(R (R Z5259 u15 15) u79 79),Z1105,Z1105⟩,⟨Z2003,Z5886,Z2003,Z2003⟩,⟨(R u113 Z2933 113),(R Z6614 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4297 u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,Z5343,Z1341,Z1341⟩,⟨(R u124 Z2274 124),(R Z6080 u116 116),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6820 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z5057 u15 15) u79 79),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1509 29),Z5448,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2502 49),(R Z6246 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3385,(R (R Z7117 u64 64) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z931,(R Z5174 u56 56),Z931,Z931⟩,⟨Z1799,(R Z5627 u103 103),Z1799,Z1799⟩,⟨Z2731,(R Z6454 u88 88),Z2731,Z2731⟩,⟨Z3691,(R Z7523 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4175 u56 56),(R (R Z7781 u44 44) u64 64),(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5277 u15 15) u79 79) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2133,Z5978,Z2133,Z2133⟩,⟨(R u124 Z2985 124),(R (R Z6652 u44 44) u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4390 u103 103),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1380,Z5363,Z1380,Z1380⟩,⟨(R u109 Z2320 109),(R Z6122 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3232 u64 64),(R (R Z6862 u64 64) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5075,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1557 29),(R Z5487 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2521 113),Z6280,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R Z7182 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z972,(R (R Z5206 u15 15) u79 79),Z972,Z972⟩,⟨Z1834,Z5675,Z1834,Z1834⟩,⟨Z2771,(R Z6486 u88 88),Z2771,Z2771⟩,⟨Z3756,(R (R Z7545 u64 64) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4216 u15 15) u79 79),(R (R Z7818 u44 44) u116 116),(R u1 Z101 1)⟩,⟨Z1187,(R (R Z5297 u15 15) u79 79),Z1187,Z1187⟩,⟨Z2180,(R Z6008 u116 116),Z2180,Z2180⟩,⟨(R u124 Z3028 124),Z6683,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4536,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5389,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2364 109),Z6164,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3297 124),(R (R Z6974 u88 88) u104 104),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u80 Z712 80),(R Z5098 u56 56),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5530,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6378 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,Z7285,Z3589,Z3589⟩⟩,⟨⟨Z995,(R (R Z5224 u15 15) u79 79),Z995,Z995⟩,⟨(R Z1920 u103 103),(R Z5726 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,Z6556,Z2787,Z2787⟩,⟨Z3799,(R (R Z7612 u44 44) u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R Z7734 u44 44),(R u1 Z16 1)⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R Z5246 u15 15) u79 79),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨(R Z1973 u104 104),(R (R Z5792 u56 56) u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2868,Z6592,Z2868,Z2868⟩⟩,⟨⟨(R u72 Z173 72),Z4254,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1278,Z5326,Z1278,Z1278⟩,⟨Z2232,Z6052,Z2232,Z2232⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z6771 u104 104),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4632 u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1495 93),Z5429,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2471 80),(R Z6210 u116 116),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3333,(R Z7083 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z908,Z5146,Z908,Z908⟩,⟨Z1759,Z5603,Z1759,Z1759⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6424 u44 44),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3649,(R Z7493 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3946,(R Z7757 u116 116),(R u1 Z36 1)⟩,⟨Z1112,(R (R Z5263 u15 15) u79 79),Z1112,Z1112⟩,⟨Z2041,Z5935,Z2041,Z2041⟩,⟨Z2952,(R Z6622 u104 104),Z2952,Z2952⟩⟩,⟨⟨Z256,Z4318,Z256,Z256⟩,⟨Z1353,(R Z5348 u56 56),Z1353,Z1353⟩,⟨(R u124 Z2282 124),Z6088,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6840 u104 104),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z512,(R (R Z5061 u15 15) u79 79),Z512,Z512⟩,⟨(R u93 Z1529 93),Z5458,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z6256,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,(R Z7131 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z936,(R (R Z5193 u15 15) u79 79),Z936,Z936⟩,⟨(R Z1814 u103 103),Z5633,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2751,(R (R Z6462 u88 88) u104 104),Z2751,Z2751⟩,⟨Z3706,(R Z7532 u44 44),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4190 u15 15) u79 79),(R Z7785 u116 116),(R u65 Z68 65)⟩,⟨Z1151,(R (R Z5283 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2146,Z5989,Z2146,Z2146⟩,⟨Z2989,(R Z6660 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z288 72),Z4433,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1404,(R Z5374 u103 103),Z1404,Z1404⟩,⟨(R u109 Z2324 109),Z6134,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,(R Z6872 u116 116),Z3242,Z3242⟩⟩,⟨⟨Z618,(R Z5080 u103 103),Z618,Z618⟩,⟨(R u93 Z1580 93),Z5497,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R Z6292 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,Z7206,Z3505,Z3505⟩⟩,⟨⟨Z982,(R (R Z5210 u15 15) u79 79),Z982,Z982⟩,⟨Z1848,(R Z5682 u103 103),Z1848,Z1848⟩,⟨Z2775,Z6534,Z2775,Z2775⟩,⟨Z3761,(R Z7554 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4224 u15 15) u79 79) u103 103),(R (R Z7839 u64 64) u116 116),(R u65 Z115 65)⟩,⟨(R Z1195 u88 88),(R (R Z5302 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2185,Z6016,Z2185,Z2185⟩,⟨(R u124 Z3032 124),Z6696,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4558 u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z5395 u103 103),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u45 Z2383 45),Z6172,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3302 124),(R Z6994 u44 44),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5109,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5543 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z6386,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3596,Z7311,Z3596,Z3596⟩⟩,⟨⟨Z999,(R (R Z5228 u15 15) u79 79),Z999,Z999⟩,⟨Z1934,(R Z5734 u56 56),Z1934,Z1934⟩,⟨Z2805,Z6564,Z2805,Z2805⟩,⟨Z3816,(R Z7643 u88 88),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,Z7738,(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1978,(R (R Z5819 u56 56) u103 103),Z1978,Z1978⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6599 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z183,Z4274,Z183,Z183⟩,⟨(R u93 Z1292 93),Z5331,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2237,Z6064,Z2237,Z2237⟩,⟨(R u124 (R (R Z3103 u92 92) u116 116) 124),(R Z6794 u88 88),(R u124 (R (R Z3103 u92 92) u116 116) 124),(R u124 (R (R Z3103 u92 92) u116 116) 124)⟩⟩,⟨⟨Z491,(R Z4644 u103 103),Z491,Z491⟩,⟨(R u93 Z1499 93),(R Z5435 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2482 u104 104),Z6218,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3351,(R Z7088 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z923,Z5163,Z923,Z923⟩,⟨Z1763,(R Z5613 u56 56),Z1763,Z1763⟩,⟨(R (R Z2653 u56 56) u60 60),Z6432,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3672,(R Z7502 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4132,(R (R Z7770 u104 104) u116 116),(R u1 Z40 1)⟩,⟨Z1127,(R (R Z5268 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u45 Z2084 45),Z5956,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2968 u60 60),(R (R Z6630 u44 44) u116 116),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4337 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1357 u92 92),Z5354,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6100 u64 64),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3195,(R Z6848 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z558,(R (R (R Z5065 u15 15) u79 79) u103 103),Z558,Z558⟩,⟨(R u93 Z1533 93),Z5464,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),(R Z6264 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,(R (R Z7146 u104 104) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z958,(R (R Z5197 u15 15) u79 79),Z958,Z958⟩,⟨Z1819,Z5645,Z1819,Z1819⟩,⟨(R Z2756 u56 56),(R (R Z6470 u88 88) u116 116),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3719,Z7537,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4199 u15 15) u79 79),(R (R Z7798 u44 44) u104 104),Z87⟩,⟨Z1155,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1155,Z1155⟩,⟨(R (R Z2159 u44 44) u46 46),Z5994,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2999,(R Z6668 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z293,Z4443,Z293,Z293⟩,⟨(R Z1409 u92 92),(R Z5378 u56 56),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2356 109),(R Z6142 u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3261,Z6918,Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5084 u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z5515,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),(R Z6356 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3531,Z7248,Z3531,Z3531⟩⟩,⟨⟨Z986,(R (R Z5215 u15 15) u79 79),Z986,Z986⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5694 u56 56),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2779,(R Z6541 u44 44),Z2779,Z2779⟩,⟨Z3765,(R (R Z7571 u44 44) u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4231 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z5308 u15 15) u56 56) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨Z3037,(R Z6708 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u1 Z408 1),(R Z4576 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1483 29),Z5403,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z6184,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3306,Z7004,Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5118,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1723,(R Z5573 u56 56),Z1723,Z1723⟩,⟨(R u49 Z2587 49),Z6396,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3617,(R Z7341 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u28 Z1003 28),(R (R Z5233 u15 15) u79 79),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1943,(R Z5743 u56 56),Z1943,Z1943⟩,⟨Z2815,(R Z6568 u64 64),Z2815,Z2815⟩,⟨Z3823,(R (R Z7652 u88 88) u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R (R Z7742 u104 104) u116 116),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z5254 u15 15) u56 56) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1987,(R (R Z5833 u56 56) u103 103),Z1987,Z1987⟩,⟨(R u49 Z2901 49),(R (R Z6606 u104 104) u116 116),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4281 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1321 28),Z5339,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2241,(R Z6072 u104 104),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6806 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z503,(R Z4660 u56 56),Z503,Z503⟩,⟨(R u29 Z1505 29),Z5441,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2493 49),Z6238,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3359,Z7093,Z3359,Z3359⟩⟩,⟨⟨Z927,(R Z5170 u103 103),Z927,Z927⟩,⟨Z1786,(R Z5621 u56 56),Z1786,Z1786⟩,⟨(R u113 Z2713 113),Z6440,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3682,(R (R Z7506 u88 88) u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R Z7774 u104 104),(R u1 Z44 1)⟩,⟨Z1140,(R (R Z5272 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u109 Z2116 109),Z5966,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2976 124),(R Z6640 u44 44),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4352,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 Z1364 28),Z5358,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u109 Z2316 109),Z6114,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,(R (R Z6856 u44 44) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5069 u15 15) u56 56) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1552,Z5479,Z1552,Z1552⟩,⟨(R u113 Z2516 113),(R Z6272 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,(R Z7169 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z967,(R (R Z5201 u15 15) u79 79),Z967,Z967⟩,⟨Z1825,(R Z5664 u103 103),Z1825,Z1825⟩,⟨Z2764,(R Z6478 u88 88),Z2764,Z2764⟩,⟨Z3737,(R Z7541 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4208 u15 15) u79 79),(R (R Z7804 u104 104) u116 116),(R u1 Z91 1)⟩,⟨Z1165,(R (R Z5292 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2176,(R Z6001 u44 44),Z2176,Z2176⟩,⟨Z3018,Z6678,Z3018,Z3018⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z4464,(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨(R u28 Z1414 28),Z5384,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2360 109),Z6152,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3293,(R Z6951 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5089,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u80 Z1648 80),(R Z5524 u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2553 113),(R Z6369 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3547,(R Z7259 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u28 Z991 28),(R (R Z5220 u15 15) u79 79),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u45 Z1873 45),(R Z5703 u56 56),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2783,(R Z6548 u116 116),Z2783,Z2783⟩,⟨Z3774,Z7588,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4237 u15 15) u56 56) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1206,Z5314,Z1206,Z1206⟩,⟨(R Z2211 u44 44),Z6032,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3043,Z6754,Z3043,Z3043⟩⟩,⟨⟨(R u65 Z440 65),Z4596,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1487 93),Z5410,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z6194,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3317,(R (R Z7015 u64 64) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5127,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,Z5589,Z1734,Z1734⟩,⟨(R u49 Z2591 49),(R Z6404 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3632,(R Z7362 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u28 Z1007 28),(R (R Z5237 u15 15) u79 79),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1956,Z5752,Z1956,Z1956⟩,⟨Z2822,(R Z6574 u44 44),Z2822,Z2822⟩,⟨Z3843,(R (R (R Z7661 u88 88) u104 104) u116 116),Z3843,Z3843⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32522 ok32522)
