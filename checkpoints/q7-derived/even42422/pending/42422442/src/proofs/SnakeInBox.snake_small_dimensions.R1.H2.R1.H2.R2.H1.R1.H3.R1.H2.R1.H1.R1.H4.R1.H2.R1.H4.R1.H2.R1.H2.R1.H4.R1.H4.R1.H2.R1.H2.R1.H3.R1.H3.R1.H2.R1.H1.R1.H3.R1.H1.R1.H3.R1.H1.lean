import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s30704 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781442908838841073806) (lf 774706000279355420) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 9150666041026793046100) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722466349) (lf 114362363281476) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891447050372) (lf 3408255) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 95668115193886) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 1130531059214909452) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085498367919587536) (lf 8781397854696597929998) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5972877333) (lf 11678277678) (lf 5972877333) (lf 5972877333)) (node (lf 1400987) (lf 136350985551916) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 1130534360165761072) (lf 1728715) (lf 1728715)) (node (lf 8121147449) (lf 8781587019075087368230) (lf 8121147449) (lf 8121147449))) (node (node (lf 7046750245) (lf 136347495137296) (lf 7046750245) (lf 7046750245)) (node (lf 98531217821732469624815622) (lf 112162400469046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 96766955749396) (lf 1876069) (lf 1876069)) (lf 3424537))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 35737416605713) (lf 95662746484764) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192721) (lf 16845537300) (lf 62128917192721) (lf 62128917192721)) (node (lf 1067481769849749676) (lf 129756331606096) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783713206178758790) (lf 117653516083216) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 100617327796375) (lf 1080950779504345118) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 1130534357884059662) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 9002749779680795328532) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606868) (lf 12886237248) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 112161863598126) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 1130534361642156102) (lf 1826911) (lf 1826911)) (node (lf 136905775325369) (lf 8781713125362212110384) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15772000427) (lf 1116987273641295888) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 918839882334961728) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 108861718052886) (lf 15906676901) (lf 15906676901)) (lf 3227941))) (node (node (node (lf 2617434119) (lf 3228003) (lf 2617434119) (lf 2617434119)) (node (lf 12282405043) (lf 116553870278684) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 13959913552) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 135255903092846) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161436819) (lf 548892) (lf 14161436819) (lf 14161436819)) (node (lf 4362543157) (lf 7527082324569524437036) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 1130494776941264932) (lf 6510288983) (lf 6510288983)) (node (lf 1117027414004498612) (lf 6789194535126662774806) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 15033958558) (lf 1080976073842098252) (lf 15033958558) (lf 15033958558)) (node (lf 11806208975238779568176) (lf 7084369478396991160372) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12986944728738600517712) (lf 82472767504396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 991329) (lf 8560226107782356140102) (lf 991329) (lf 991329))) (node (node (lf 103915728511141) (lf 954862082686615568) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 1080976068271767624) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257863) (lf 130852890460196) (lf 15638257863) (lf 15638257863)) (lf 3506479))) (node (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 1080980466318344220) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470319301) (lf 1130484879725854732) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584194609) (lf 8707754992490189996044) (lf 7584194609) (lf 7584194609))) (node (node (lf 3691241495) (lf 783720904101576748) (lf 3691241495) (lf 3691241495)) (node (lf 499755) (lf 918828887218683948) (lf 499755) (lf 499755)) (node (lf 136354476007636) (lf 1044926383417786406) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905775308983) (lf 7305703376888051138596) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1026919682631049378) (lf 15033983072) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 123157382692916) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 90169483231246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795)) (node (node (lf 61026184060967) (lf 112155421147152) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707800064226900869260) (lf 9150548943038434689100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803301) (lf 118759067680816) (lf 136905372803301) (lf 136905372803301)) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 10603446300) (lf 1450033) (lf 1450033)) (node (lf 44535523123217) (lf 123159664394326) (lf 44535523123217) (lf 44535523123217)) (node (lf 13429734148748914294828) (lf 130855037943876) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 43432789811215) (lf 3211649) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633159703) (lf 819741998432305182) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 738675560569667598) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085498367650955440) (lf 7305739393590442262542) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 153937533648916) (lf 98966985883700) (lf 153937533648916) (lf 153937533648916)) (node (lf 4362575925) (lf 7896026214343152943150) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 1130531062167699512) (lf 1663131) (lf 1663131)) (node (lf 8121131065) (lf 9076626843361478115376) (lf 8121131065) (lf 8121131065))) (node (node (lf 3825606693) (lf 819741997224149008) (lf 3825606693) (lf 3825606693)) (node (lf 117661100425350) (lf 116560447045686) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852630117) (lf 114359142055956) (lf 7852630117) (lf 7852630117)) (lf 3375389))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 7583703057) (lf 864790088797028380) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353741) (lf 16845668388) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584210991) (lf 127557845188696) (lf 7584210991) (lf 7584210991))) (node (node (lf 44533509398541) (lf 548880) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010591510958326464662) (lf 117658348077086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 1130494775867523092) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724918087124272185396) (lf 6789194534027151147028) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 10551960965571011592206) (lf 112163272884296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516151) (lf 11677581358) (lf 516151) (lf 516151)) (node (lf 6510338079) (lf 1130533263338471512) (lf 6510338079) (lf 6510338079)) (node (lf 136904835801273) (lf 9076689898154307928120) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1417261) (lf 864786790262095888) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1080969471202017344) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041038983332) (lf 129752439291926) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3227943))) (node (node (node (lf 11208351879) (lf 3228009) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 954875276826345500) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 15570526312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946257) (lf 8707538819708075819020) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3557007381) (lf 783715955963707422) (lf 3557007381) (lf 3557007381)) (node (lf 532537) (lf 9150404810258172526636) (lf 532537) (lf 532537)) (node (lf 5973385289) (lf 1130504672546062372) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 7305739397988488773654) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 13691805772) (lf 1351843) (lf 1351843)) (node (lf 12953559217) (lf 9150449850652492824628) (lf 12953559217) (lf 12953559217)) (node (lf 123709890961617) (lf 101164465455116) (lf 123709890961617) (lf 123709890961617)) (node (lf 794689) (lf 8707836094666878156880) (lf 794689) (lf 794689))) (node (node (lf 130304007577741) (lf 100060793061392) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 639048) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 107763280150566) (lf 16040911015) (lf 16040911015)) (lf 3309873))) (node (node (node (lf 42334217707533) (lf 3277173) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859493557) (lf 15033171996) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307415701) (lf 1130494775330652172) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 6493920524759159963662) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615985488019) (lf 107213927022636) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 9150503889449974857772) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 1071947981182058534) (lf 778323) (lf 778323)) (node (lf 1117028513516142774) (lf 8707755005684329529380) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1368103) (lf 16644333688) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 864791188845625398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 107761669537806) (lf 1876163) (lf 1876163)) (lf 3244301)) (node (node (lf 91277957943850287122169894) (lf 13690830864) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028331806791) (lf 131955086458956) (lf 61028331806791) (lf 61028331806791)) (node (lf 136355080093924) (lf 134152230699056) (lf 136355080093924) (lf 136355080093924)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 1335431) (lf 1335431)) (node (lf 3288719377) (lf 918828887084204060) (lf 3288719377) (lf 3288719377)) (node (lf 62127843418185) (lf 131956428636256) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 118760544075846) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 81605370723245044522893318) (lf 95668450738192) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 93696104703966975552176150) (lf 100066161770526) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038389123694614) (lf 891797947900542990) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852679251) (lf 8781478919489890746382) (lf 7852679251) (lf 7852679251))) (node (node (lf 1269787) (lf 12080144436) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 9150449847353957941294) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1107986673805738040) (lf 6510321741) (lf 6510321741)) (node (lf 8121032761) (lf 8707800048277673082928) (lf 8121032761) (lf 8121032761))) (node (node (lf 1333096279248781348) (lf 10603446288) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 44535120453701) (lf 117659958689846) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 130851816718356) (lf 7852564517) (lf 7852564517)) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 132503030849709) (lf 12080021532) (lf 132503030849709) (lf 132503030849709)) (node (lf 131956429430988) (lf 11812429872) (lf 131956429430988) (lf 131956429430988)) (node (lf 110620845065368920025317422) (lf 135254426697816) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1225023082331250702) (lf 98966985670684) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 9076653869361651826838) (lf 136350046027806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 1130522263658627092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641320661) (lf 9002839851673342902292) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671546511) (lf 117653516124227) (lf 10671546511) (lf 10671546511)) (node (lf 12953575607) (lf 8855401021365870575662) (lf 12953575607) (lf 12953575607)) (node (lf 778319) (lf 1130533264412213352) (lf 778319) (lf 778319)) (node (lf 9187586568371679461560) (lf 7674737355146901635140) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 59926403915789) (lf 954858784151683088) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 116561118134336) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274567) (lf 96768029491236) (lf 7047274567) (lf 7047274567)) (lf 3457321))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 1117004865827602460) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 15973179502) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856913457) (lf 7305649320498383061004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283283) (lf 107212987498526) (lf 117110136283283) (lf 117110136283283)) (node (lf 136901614297269) (lf 7822284272944942678060) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901705) (lf 1130537657895387172) (lf 8120901705) (lf 8120901705)) (node (lf 7986896951) (lf 8560262110191096102934) (lf 7986896951) (lf 7986896951))) (node (node (lf 1351717) (lf 14228414548) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 7822338320538517733428) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 118756651761676) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3187075) (lf 8781713156148537688168) (lf 3187075) (lf 3187075))) (node (node (lf 8707709976289488486564) (lf 954868679756480528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 14362001480) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 127554489745446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506485))) (node (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322458773) (lf 7527046288075924013086) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1130504670935449612) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 8781325797102559870990) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118209782210711) (lf 94568939372588) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 11543363628) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 1130511270421233712) (lf 1810643) (lf 1810643)) (node (lf 1112522164304265398) (lf 7969786164642314584102) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 127005875364007) (lf 95660598853648) (lf 127005875364007) (lf 127005875364007)) (node (lf 954875284410613892) (lf 7896071254737473241142) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892547) (lf 127552879132686) (lf 1892547) (lf 1892547)) (lf 3326223)) (node (node (lf 131403519221927) (lf 136347495546896) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197523471) (lf 1080981565829988430) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976939) (lf 114361557975096) (lf 7449976939) (lf 7449976939)) (lf 3195205)))) (node (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 62125695688721) (lf 1116987273641295900) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418129) (lf 16845471756) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080994218402152652) (lf 134153707094086) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 86871016292486) (lf 13086818320) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015777091751) (lf 10603790366) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 1130531059349127182) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 8781623034677966864398) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269907) (lf 963877534855512118) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 1080959575597318190) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 1130531062973005892) (lf 6241755165) (lf 6241755165)) (node (lf 136905775554777) (lf 8781623053369664536624) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3154485291) (lf 918828887084204048) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 131953610063926) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 91269531746326) (lf 15638241477) (lf 15638241477)) (lf 3440927))) (node (node (node (lf 882795696851353733) (lf 3490145) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 131954281685166) (lf 954868679756480540) (lf 131954281685166) (lf 131954281685166)) (node (lf 5839167571) (lf 13154607172) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 135255500439656) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 112163272884252) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 783720898397323308) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 1130494776001740822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205941) (lf 9076536757075279380502) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8191210140077751713934) (lf 589891) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 123156980039726) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 1130534364192292972) (lf 15101321375) (lf 15101321375)) (node (lf 2056427) (lf 8560226106682844512324) (lf 2056427) (lf 2056427))) (node (node (lf 97318390292645) (lf 11677319184) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 131954281152576) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798631) (lf 114360215797796) (lf 7986798631) (lf 7986798631)) (lf 3506477))) (node (node (node (lf 11476770955) (lf 3162479) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 131948912164892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974708232082422267924) (lf 16510050422) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584194665) (lf 7305703363693911605260) (lf 7584194665) (lf 7584194665))) (node (node (lf 116560313360530) (lf 1116982328389730334) (lf 116560313360530) (lf 116560313360530)) (node (lf 136351858475188) (lf 918828887084433452) (lf 136351858475188) (lf 136351858475188)) (node (lf 136904298930389) (lf 1130504672680280102) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775538391) (lf 6494001601647080685604) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88255274414894044026257412) (lf 14362632278) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 9150539922645040398388) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 134149814779916) (lf 876647) (lf 876647)) (lf 3318163)) (node (node (lf 8707709976289488437388) (lf 112155286896656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 16643981384) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161865) (lf 101166881374256) (lf 7584161865) (lf 7584161865)) (lf 3359035))) (node (node (node (lf 94567463469188) (lf 3219847) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002839869819446395028) (lf 7527055295275178770462) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 1130517865075179532) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 8781388847497343172622) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 963870386419851410) (lf 11544059948) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056383) (lf 117659287601196) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 1044931880975925296) (lf 1827027) (lf 1827027)) (node (lf 66528440393817) (lf 8560118003799113007142) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1035927981061849222) (lf 112155286536208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 47834058006599) (lf 918834384642572342) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 135249460641806) (lf 1925283) (lf 1925283)) (lf 3490065)) (node (node (lf 131403384938639) (lf 14362001424) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 16107044942) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 130854232637496) (lf 16040943819) (lf 16040943819)) (lf 3162439))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715651726) (lf 783713199668314140) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523155985) (lf 131955623329876) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429734148749317144652) (lf 118760409858116) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 112161729912964) (lf 3441023) (lf 112161729912964) (lf 112161729912964)) (node (lf 65424767508519) (lf 810734799177547806) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 1062934733606715404) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587504) (lf 6789194530728616263694) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5973155863) (lf 11677491246) (lf 5973155863) (lf 5973155863)) (node (lf 2056363) (lf 98967723868206) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1130511270958104632) (lf 2056403) (lf 2056403)) (node (lf 66528440295481) (lf 8781623047872106397734) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3825606695) (lf 229392) (lf 3825606695) (lf 3825606695)) (node (lf 98531217821735768159698950) (lf 963870381587415094) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 101165002326036) (lf 7315726437) (lf 7315726437)) (lf 3473689))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446957) (lf 1080959575597105180) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298487368) (lf 10403102742) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1080994217999302828) (lf 130855843250256) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 26939175854093) (lf 123156241842192) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968418967) (lf 1116979577060179998) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 698140415546802196) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305913909) (lf 6494001592850987663380) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020038606860) (lf 12885450816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 532543) (lf 963865983540903982) (lf 532543) (lf 532543)) (node (lf 6510338135) (lf 1130531063778312272) (lf 6510338135) (lf 6510338135)) (node (lf 136905641238745) (lf 7674737348549831868472) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11745452171) (lf 11543085072) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 7822338327135587500096) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547845) (lf 114359276273686) (lf 16443547845) (lf 16443547845)) (lf 3309861))) (node (node (node (lf 4764917767) (lf 3342691) (lf 4764917767) (lf 4764917767)) (node (lf 12148170899) (lf 123151745351708) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 16846028880) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 6789041407241773760524) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1597468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 7822230229749414133804) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 792723704772952100) (lf 5973401673) (lf 5973401673)) (node (lf 1117027414004367540) (lf 8781442895090918227990) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1835200) (lf 1117004870861127756) (lf 1835200) (lf 1835200)) (node (lf 12953575609) (lf 9150404814656219037748) (lf 12953575609) (lf 12953575609)) (node (lf 123710025179345) (lf 90169349013516) (lf 123710025179345) (lf 123710025179345)) (node (lf 991297) (lf 8560262136579375169606) (lf 991297) (lf 991297))) (node (node (lf 97318390243469) (lf 12080021520) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1117004865827602504) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257831) (lf 135250937036836) (lf 15638257831) (lf 15638257831)) (lf 3522863))) (node (node (node (lf 42333143932939) (lf 3178869) (lf 42333143932939) (lf 42333143932939)) (node (lf 99517816152213) (lf 14227767324) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 738675560435449868) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722499121) (lf 7969930265536739541004) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838725143) (lf 878297596391964716) (lf 5838725143) (lf 5838725143)) (node (lf 516147) (lf 7822338316140471222316) (lf 516147) (lf 516147)) (node (lf 778333) (lf 1130531060959739942) (lf 778333) (lf 778333)) (node (lf 135805995245751) (lf 7969786163542802956324) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1026915284114751620) (lf 16107462768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943860034904130) (lf 9150666023434607001652) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 91268994875406) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 61026184060943) (lf 1008918473160097808) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132620) (lf 117661435084876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117024664621465828) (lf 127555160834096) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 3288719405) (lf 783720896249823260) (lf 3288719405) (lf 3288719405)) (node (lf 53331750412305) (lf 9150666042126304673878) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057873101) (lf 134153572876356) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43433863553039) (lf 86865915133968) (lf 43433863553039) (lf 43433863553039)) (node (lf 93694038668630720082395158) (lf 819741998834958366) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 747682759824424974) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085497268139327664) (lf 7674674275065304383502) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1261056277933637652) (lf 954862087988478004) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362575917) (lf 7527136368864564609070) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 1130534360702631992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528306077785) (lf 7969885249331675054128) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7046832165) (lf 918821190502694928) (lf 7046832165) (lf 7046832165)) (node (lf 126457193447558) (lf 8265105215404137693238) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693637) (lf 118757188632596) (lf 7315693637) (lf 7315693637)) (lf 3391773))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446929) (lf 98960878764060) (lf 62126769446929) (lf 62126769446929)) (node (lf 131956429430988) (lf 11140382747) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856700463) (lf 129756868477016) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1225005488064806924) (lf 1597456) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 9076653869361651925158) (lf 123155906297886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 828747553519894548) (lf 122609976533143) (lf 122609976533143)) (node (lf 112434528969722038816768052) (lf 9002803822876323872788) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10551960982613777399830) (lf 5235081283) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 7896161322331974303790) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 1130534362850115672) (lf 6376054863) (lf 6376054863)) (node (lf 1121531563521933528) (lf 8560226100085774745656) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 26941055082509) (lf 95662343831568) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 12885540928) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 130851950936086) (lf 1892455) (lf 1892455)) (lf 3326247))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 963882476215304220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 16846225512) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 6125057699778824273932) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5704491029) (lf 810737553727979550) (lf 5704491029) (lf 5704491029)) (node (lf 8120705081) (lf 100067101294636) (lf 8120705081) (lf 8120705081)) (node (lf 8120901717) (lf 1130531060825522212) (lf 8120901717) (lf 8120901717)) (node (lf 8121147479) (lf 7969822184643240591382) (lf 8121147479) (lf 8121147479))) (node (node (lf 1368227) (lf 117653516173379) (lf 1368227) (lf 1368227)) (node (lf 12953526449) (lf 105565196386356) (lf 12953526449) (lf 12953526449)) (node (lf 15101305049) (lf 107761535320076) (lf 15101305049) (lf 15101305049)) (node (lf 8121098337) (lf 8707908152260916215888) (lf 8121098337) (lf 8121098337))) (node (node (lf 130304812884133) (lf 954863182198259728) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1080980466318344264) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 108862791794726) (lf 16577781959) (lf 16577781959)) (lf 3375413))) (node (node (node (lf 42334217805837) (lf 3309941) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 16107044892) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 792718755963994124) (lf 134704738771093) (lf 134704738771093)) (node (lf 7583965233) (lf 8781316789903305113614) (lf 7583965233) (lf 7583965233))) (node (node (lf 118208171532435) (lf 918828887084204067) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 112161729380396) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 1130534359494672422) (lf 680011) (lf 680011)) (node (lf 1117028513516011702) (lf 8781541981979301953572) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 3691372583) (lf 16643981379) (lf 3691372583) (lf 3691372583)) (node (lf 125908377247941) (lf 7527136373262611120182) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 108861181181966) (lf 1876131) (lf 1876131)) (lf 3293453)) (node (node (lf 91277957943850287122169870) (lf 116553870327824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 136353133035596) (lf 44535523106831) (lf 44535523106831)) (node (lf 136355549880550) (lf 135251742343216) (lf 136355549880550) (lf 136355549880550)) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 7583703087) (lf 963864884028997660) (lf 7583703087) (lf 7583703087)) (node (lf 44535388905489) (lf 136354475212896) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823917) (lf 127556637229126) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938911371) (lf 98966985670672) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407757334) (lf 105563719991326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 1130512367651176462) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896691) (lf 7969885230639977381902) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 13087703092) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 105564793733166) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1130538758749208632) (lf 6510321693) (lf 6510321693)) (node (lf 8120901689) (lf 8781587024572645507120) (lf 8120901689) (lf 8120901689))) (node (node (lf 1333122668064800806) (lf 783720896249823248) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 48933166964805) (lf 9150593966940080570422) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 134150351650836) (lf 6778560549) (lf 6778560549)) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607919) (lf 918834384642424860) (lf 132504104607919) (lf 132504104607919)) (node (lf 16107962577) (lf 16845766704) (lf 16107962577) (lf 16107962577)) (node (lf 132507192090799) (lf 129757942218856) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1225023082331250700) (lf 100066497314844) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 9076653868811560468630) (lf 6715398563727063498796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 1130531059751780372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641320629) (lf 7969930269934786052116) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12819095703) (lf 117660831105096) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 117659421818926) (lf 12953575599) (lf 12953575599)) (node (lf 6375989279) (lf 1130534363923857512) (lf 6375989279) (lf 6375989279)) (node (lf 1121531562716496056) (lf 7969885260326791331908) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 90671650296583557193433100) (lf 963865983540641808) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 9150548936441364922432) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 101166076067876) (lf 7047274535) (lf 7047274535)) (lf 3375405))) (node (node (node (lf 1138699) (lf 3260781) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 13690830876) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 16846274670) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211025) (lf 7969732107153134878732) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136283269) (lf 918821190502998046) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184567) (lf 8265006130714777223212) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509781) (lf 792724804284579878) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798647) (lf 8707836062781040951318) (lf 7986798647) (lf 7986798647))) (node (node (lf 3557138469) (lf 14227767363) (lf 3557138469) (lf 3557138469)) (node (lf 614467) (lf 112162266251316) (lf 614467) (lf 614467)) (node (lf 843877) (lf 127552744914956) (lf 843877) (lf 843877)) (lf 3195139)) (node (node (lf 8707655931444491223180) (lf 1008911876090232848) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 15033172040) (lf 121510062301325) (lf 121510062301325)) (node (lf 1908841) (lf 129753513033766) (lf 1908841) (lf 1908841)) (lf 3359031))) (node (node (node (lf 81000834017453136196747268) (lf 3277175) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 6936804533563976614036) (lf 7895981169550786134046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 882790748511567884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 6493992582353198022670) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145159) (lf 107213927071788) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564851) (lf 8855392013067104190508) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1130517867491098672) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 8560081975002093977638) (lf 2039929) (lf 2039929))) (node (node (lf 819750800901554310) (lf 98959536390160) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026932878448541828) (lf 8265006136212335362102) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892515) (lf 129751902421006) (lf 1892515) (lf 1892515)) (lf 3375377)) (node (node (lf 105015240155279) (lf 638992) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465414) (lf 14362001486) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742795) (lf 118759604551736) (lf 7315742795) (lf 7315742795)) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 4362477613) (lf 11543085084) (lf 4362477613) (lf 4362477613)) (node (lf 62128917192777) (lf 10403037198) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218402152620) (lf 135253218738246) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95667109314694) (lf 112155286855696) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107859607) (lf 918821190637289502) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 1062934733740933134) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880243) (lf 8781695092272004923406) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269899) (lf 12215148598) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 11677532206) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1130533261996294212) (lf 15101305045) (lf 15101305045)) (node (lf 136905775554745) (lf 9002983982254581809200) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7181033515) (lf 94563234840592) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745223) (lf 136351656640566) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 96767089967126) (lf 15638241445) (lf 15638241445)) (lf 3473695))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 131954281685164) (lf 12885426204) (lf 131954281685164) (lf 131954281685164)) (node (lf 5704933395) (lf 16845930564) (lf 5704933395) (lf 5704933395)) (node (lf 1080995317913796782) (lf 130857722298476) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161191059) (lf 13086867484) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 8264925065921484406828) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 828747553654112278) (lf 1777753) (lf 1777753)) (node (lf 136905641074869) (lf 6494001593950499291158) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15101075615) (lf 1597512) (lf 15101075615) (lf 15101075615)) (node (lf 12819226783) (lf 9150666020136072118318) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1130537662727225452) (lf 14967038111) (lf 14967038111)) (node (lf 974959) (lf 8560262135479863541828) (lf 974959) (lf 974959))) (node (node (lf 97318390292621) (lf 864790088797028368) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 136352327729216) (lf 59928820162573) (lf 59928820162573)) (node (lf 6912794663) (lf 118758262374436) (lf 6912794663) (lf 6912794663)) (lf 3359023))) (node (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 136347495546908) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 16846340214) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722695761) (lf 7969786150348663422988) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087049461892) (lf 10940039198) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136352328261814) (lf 963864884029227052) (lf 136352328261814) (lf 136352328261814)) (node (lf 123159866687700) (lf 1130511269750145062) (lf 123159866687700) (lf 123159866687700)) (node (lf 136905775538359) (lf 6789149506826970382372) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 116560312827956) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 135249326424076) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 1433647) (lf 117653516124176) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1008918473160114252) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121032777) (lf 107763951239216) (lf 8121032777) (lf 8121032777)) (lf 3391803))) (node (node (node (lf 112159649513604) (lf 3416479) (lf 112159649513604) (lf 112159649513604)) (node (lf 9002857884217955877012) (lf 783713201815928862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 972862741059141644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 7305658328797149446158) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963870385950048390) (lf 11543273516) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466539) (lf 9150593961442522431532) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 1130531061630828592) (lf 1827019) (lf 1827019)) (node (lf 66528440393785) (lf 8781478932684030279718) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8486322024707295297670) (lf 5234720784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 963870381587365942) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990851) (lf 82473304375316) (lf 1990851) (lf 1990851)) (lf 3522833)) (node (node (lf 131404458745999) (lf 15033171984) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644899552838074382) (lf 16643981390) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943787) (lf 134152767569976) (lf 16040943787) (lf 16040943787)) (lf 3211591))))) (node (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715618958) (lf 918821190502694940) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412361) (lf 136353669906516) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016382146554406048989228) (lf 127556503011396) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 98966650126366) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 1130533258238197772) (lf 65426915254295) (lf 65426915254295)) (node (lf 8892402629997261095088) (lf 7674638246268285353998) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5973155861) (lf 13087653934) (lf 5973155861) (lf 5973155861)) (node (lf 2056347) (lf 7084369475098456277038) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 972878684984377400) (lf 1728667) (lf 1728667)) (node (lf 8121131113) (lf 7674674293757002055728) (lf 8121131113) (lf 8121131113))) (node (node (lf 7046832167) (lf 774706000279355408) (lf 7046832167) (lf 7046832167)) (node (lf 127008023044231) (lf 1116992771199713334) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 107762072190996) (lf 7852597349) (lf 7852597349)) (lf 3490073))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 4362477585) (lf 1116988373152940060) (lf 4362477585) (lf 4362477585)) (node (lf 101553901283135817486237712) (lf 16845553686) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 134154378182736) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 131952334995472) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642742935) (lf 10603839518) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 1130493676355878932) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724918087124272316500) (lf 6789149498030877360148) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 1080959575597367342) (lf 4228309039) (lf 4228309039)) (node (lf 6510338127) (lf 1130534362313244752) (lf 6510338127) (lf 6510338127)) (node (lf 136905641238713) (lf 7969885253729721565240) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15772016811) (lf 810743593928343568) (lf 15772016811) (lf 15772016811)) (node (lf 12101532535098593321028) (lf 112163071557696) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16443547813) (lf 118757322850326) (lf 16443547813) (lf 16443547813)) (lf 3326245))) (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (node (lf 16308936883) (lf 589852) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 14496784472) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 6493920523659648335884) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 774708756708950046) (lf 1220629) (lf 1220629)) (node (lf 466997) (lf 98967589650476) (lf 466997) (lf 466997)) (node (lf 8120901719) (lf 1130500274499485732) (lf 8120901719) (lf 8120901719)) (node (lf 1103514964915290292) (lf 9076590800270807924758) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 303139) (lf 13691543628) (lf 303139) (lf 303139)) (node (lf 12953575601) (lf 100067638165556) (lf 12953575601) (lf 12953575601)) (node (lf 15101321433) (lf 91268860657676) (lf 15101321433) (lf 15101321433)) (node (lf 925793) (lf 8781623065464292442182) (lf 925793) (lf 925793))) (node (node (lf 130304007577765) (lf 864791188308672528) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 13690830920) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577847527) (lf 96768163708966) (lf 16577847527) (lf 16577847527)) (lf 3211569))) (node (node (node (lf 24740957921293) (lf 3195253) (lf 24740957921293) (lf 24740957921293)) (node (lf 103916265447589) (lf 1117010363385823260) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007239381) (lf 1130493675819008012) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584161873) (lf 8707800028486463782924) (lf 7584161873) (lf 7584161873))) (node (node (lf 5838921751) (lf 810742501865848876) (lf 5838921751) (lf 5838921751)) (node (lf 417835) (lf 7896125292435443646508) (lf 417835) (lf 417835)) (node (lf 761939) (lf 1062940781927301158) (lf 761939) (lf 761939)) (node (lf 135805189939383) (lf 8560081973902582349860) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026919682161262724) (lf 16107044931) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681079912863791333380) (lf 131953475846196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 96766553096206) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 61026049777679) (lf 1080976068271767568) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 123158993305676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117024664621465828) (lf 129754184122416) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 1138823) (lf 1138823)) (node (lf 26941189365777) (lf 819749693805658140) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843434513) (lf 131955757547606) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057873069) (lf 135253084520516) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863667727) (lf 94568939094032) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855654) (lf 8855256897381701435422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 792718756098211854) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1990771) (lf 7969822180245194080270) (lf 1990771) (lf 1990771))) (node (node (lf 153937533927446) (lf 963869287243235380) (lf 153937533927446) (lf 153937533927446)) (node (lf 4362575901) (lf 7822284274044454305838) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1098979474550980664) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 8707755012281399296048) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7046897701) (lf 86866653331472) (lf 7046897701) (lf 7046897701)) (node (lf 1035945575395639430) (lf 8855401025763917086774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 127553281785876) (lf 7315693605) (lf 7315693605)) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3539291) (lf 10000375941) (lf 10000375941)) (node (lf 91882494649641645491191824) (lf 918833285130780700) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15034097868) (lf 11141341222) (lf 15034097868) (lf 15034097868)) (node (lf 7449960527) (lf 130856380121176) (lf 7449960527) (lf 7449960527))) (node (node (lf 1225023080250851340) (lf 94568939094044) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653869361651925142) (lf 9150666011339979096094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1130504671472320532) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724904574675183108148) (lf 7231952420594004721684) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10551960982613777399822) (lf 13086867528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516143) (lf 9150539919346505515054) (lf 516143) (lf 516143)) (node (lf 778327) (lf 1130537661385048152) (lf 778327) (lf 778327)) (node (lf 1121531563521933496) (lf 8781587028970692018232) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 59926672416805) (lf 918829986595848208) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 7896161332227578953792) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 135249997512726) (lf 7449944167) (lf 7449944167)) (lf 3375401))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 1008918473160097820) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 15838961772) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211049) (lf 6493992581253686394892) (lf 7584211049) (lf 7584211049))) (node (node (lf 5704687637) (lf 819744752982736926) (lf 5704687637) (lf 5704687637)) (node (lf 991289) (lf 864785691287486508) (lf 991289) (lf 991289)) (node (lf 6510288969) (lf 1062939682415673380) (lf 6510288969) (lf 6510288969)) (node (lf 8121147447) (lf 9076626829067826954262) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400995) (lf 639043) (lf 1400995) (lf 1400995)) (node (lf 869299194305118384) (lf 954862082686779444) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305041) (lf 108861046964236) (lf 15101305041) (lf 15101305041)) (node (lf 1729448235124916288) (lf 8781695128555888640080) (lf 1729448235124916288) (lf 1729448235124916288))) (node (node (lf 130303739076749) (lf 1116992771199516688) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1117009263874179144) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 114360350015526) (lf 16577781927) (lf 16577781927)) (lf 3391797))) (node (node (node (lf 80999653353768227677749252) (lf 3162487) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702591025317) (lf 16643981340) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 1130500272888872972) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107241) (lf 6124994650483552600078) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985488007) (lf 918828892922937388) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 954857684640317484) (lf 1548459) (lf 1548459)) (node (lf 12765570287955020955674) (lf 1130537658029604902) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9150697582724241866934) (lf 8707836070477622345764) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88859811120685952352403462) (lf 16644595832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 864791189248278582) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 114358739402766) (lf 1925351) (lf 1925351)) (lf 3244303)) (node (node (lf 91277957943850287122137102) (lf 117653516173328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028331806735) (lf 1080980466318344270) (lf 61028331806735) (lf 61028331806735)) (node (lf 136355549880548) (lf 107764488110136) (lf 136355549880548) (lf 136355549880548)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3211601) (lf 1204363) (lf 1204363)) (node (lf 35737416622097) (lf 1008900880973791260) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192781) (lf 136355548954736) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057627309) (lf 129755660517446) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938911367) (lf 107215269134352) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107957927) (lf 963857187447832606) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 936833944174329870) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662547) (lf 8781587005880947834894) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 100066497462326) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 918829986596061230) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 936856485035114564) (lf 6241820749) (lf 6241820749)) (node (lf 66527500640313) (lf 8560262124484747264048) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1333122668064800804) (lf 810742494416699408) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 57729259987013) (lf 123157516910646) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 135249863294996) (lf 15906709733) (lf 15906709733)) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607917) (lf 100060793061404) (lf 132504104607917) (lf 132504104607917)) (node (lf 131956429430988) (lf 12349300792) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192058031) (lf 130857453863016) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 107215269134364) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 7084333445201925619756) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1130537656821645332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134706483601589) (lf 9002947938064399990804) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14966579343) (lf 131954482479176) (lf 14966579343) (lf 14966579343)) (node (lf 12953575583) (lf 8855446057362144362542) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 1130537662458789992) (lf 778271) (lf 778271)) (node (lf 1121530463204868280) (lf 8560181070686570725444) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 90673421184014633310388236) (lf 1080959575597105168) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388921925) (lf 117660629778496) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927751) (lf 107763145932836) (lf 7449927751) (lf 7449927751)) (lf 3391789))) (node (node (node (lf 1006739467) (lf 3309933) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 116553870327836) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 16375832692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584210993) (lf 6789149493632830849036) (lf 7584210993) (lf 7584210993))) (node (node (lf 98966046916740) (lf 86866653634590) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184565) (lf 8855301941074556616748) (lf 136902151184565) (lf 136902151184565)) (node (lf 136903762043093) (lf 1130500274633703462) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986667575) (lf 8781623039076013375510) (lf 7986667575) (lf 7986667575))) (node (node (lf 3020201989) (lf 14228676692) (lf 3020201989) (lf 3020201989)) (node (lf 680003) (lf 12080234548) (lf 680003) (lf 680003)) (node (lf 876645) (lf 129751768203276) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 8707709976289488486540) (lf 1080969471201902608) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 1117024657037197384) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047258185) (lf 130853024677926) (lf 7047258185) (lf 7047258185)) (lf 3424567))) (node (node (node (lf 112711552835723) (lf 3449251) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759972) (lf 9150359766565317345310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 1130511268005314572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074417) (lf 6789140487533087719438) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 819742003734659206) (lf 1080971124496269356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564843) (lf 9150539918246993887276) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 972874282441244699) (lf 2056413) (lf 2056413)) (node (lf 8121147509) (lf 9076590809066900946982) (lf 8121147509) (lf 8121147509))) (node (node (lf 1035927981531652258) (lf 100059182235664) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026937276495052932) (lf 9150449851752004452406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990891) (lf 130851414065166) (lf 1990891) (lf 1990891)) (lf 3408145)) (node (node (lf 131404458762415) (lf 1117009263874179088) (lf 131404458762415) (lf 131404458762415)) (node (lf 100948774286038799349235726) (lf 15033172046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 127555697705016) (lf 16040960235) (lf 16040960235)) (lf 3260741)))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 3288702993) (lf 819750793317302300) (lf 3288702993) (lf 3288702993)) (node (lf 53331750363153) (lf 16845488142) (lf 53331750363153) (lf 53331750363153)) (node (lf 8855504637150434525356) (lf 118761215164496) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95668115988618) (lf 112163272884240) (lf 95668115988618) (lf 95668115988618)) (node (lf 135802102669479) (lf 112160789856286) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 1130533258372415502) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 6789077440436839301140) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478020865789331144716) (lf 918841539252813888) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 918829986730311726) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1130537660042870852) (lf 15101305037) (lf 15101305037)) (node (lf 136905775456473) (lf 8707908134668730171440) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11745468587) (lf 954857684640038928) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 954868679756546112) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 101165136543766) (lf 16443613413) (lf 16443613413)) (lf 3490079))) (node (node (node (lf 2617368583) (lf 3162467) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 112155286896668) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 13288824902) (lf 14430150867) (lf 14430150867)) (node (lf 131957436268718) (lf 134156257230956) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 12013723795) (lf 116559171977244) (lf 12013723795) (lf 12013723795)) (node (lf 466999) (lf 8855220876281263800364) (lf 466999) (lf 466999)) (node (lf 48934106603593) (lf 1130531059885998102) (lf 48934106603593) (lf 48934106603593)) (node (lf 134705544077493) (lf 8781397859094644441110) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1573022) (lf 112155421147203) (lf 1573022) (lf 1573022)) (node (lf 1581121) (lf 131953073193006) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 78074720927756) (lf 1843297) (lf 1843297)) (node (lf 1720439936224313406) (lf 8707836088069808390212) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 95119232770189) (lf 918833285130780688) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 112155421147208) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 127554355527716) (lf 16040927463) (lf 16040927463)) (lf 3408175))) (node (node (node (lf 13624270987) (lf 3309935) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 639004) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530437) (lf 698136016963354636) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129722695729) (lf 8707691942095406694412) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 116560313360516) (lf 10603749406) (lf 116560313360516) (lf 116560313360516)) (node (lf 136352328261812) (lf 1080958476085690412) (lf 136352328261812) (lf 136352328261812)) (node (lf 136354006221012) (lf 1130517866820010022) (lf 136354006221012) (lf 136354006221012)) (node (lf 136905775440087) (lf 8560036937906308562980) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125906229502117) (lf 15033720928) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 117659824472116) (lf 1728707) (lf 1728707)) (node (lf 876611) (lf 81373390077966) (lf 876611) (lf 876611)) (lf 3449251)) (node (node (lf 26941189349415) (lf 131948912115728) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132676) (lf 1080976068271784012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751488355205487820872) (lf 108863462883376) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3440955))) (node (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 8855220868584682405918) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 1130522263121756172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507057660081) (lf 7674593210272011567118) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870386419851398) (lf 13087637548) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1466523) (lf 123156845821996) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 1062946279485440048) (lf 2056415) (lf 2056415)) (node (lf 8121147497) (lf 8781541983078813581350) (lf 8121147497) (lf 8121147497))) (node (node (lf 3288653861) (lf 116553869918224) (lf 3288653861) (lf 3288653861)) (node (lf 47833655336967) (lf 12214403126) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990819) (lf 90169885884436) (lf 1990819) (lf 1990819)) (lf 3375385)) (node (node (lf 7010555477762724118670) (lf 16107044880) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 117661971955796) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 135252279214136) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227975))))) (node (node (node (node (node (lf 1204357) (lf 3375437) (lf 1204357) (lf 1204357)) (node (lf 8781505959233624260750) (lf 86866653331484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 9150593984532266614870) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429734148749316948012) (lf 129755526299716) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258023) (lf 7084369466302363254814) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 1130534357749841932) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919390896) (lf 7969786151448175050766) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 153935386165268) (lf 819754099167117364) (lf 153935386165268) (lf 153935386165268)) (node (lf 9224227824150015983770) (lf 819750794927980590) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 1130522266074546232) (lf 2056395) (lf 2056395)) (node (lf 8121131097) (lf 8560118009296671146032) (lf 8121131097) (lf 8121131097))) (node (node (lf 7046897703) (lf 810734797835190288) (lf 7046897703) (lf 7046897703)) (node (lf 126458200121538) (lf 12214452278) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047258181) (lf 108861583835156) (lf 7047258181) (lf 7047258181)) (lf 3522841))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 7583834161) (lf 11677319196) (lf 7583834161) (lf 7583834161)) (node (lf 101553901350691461298487312) (lf 11007123492) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584211023) (lf 135253889826896) (lf 7584211023) (lf 7584211023))) (node (node (lf 44533509398543) (lf 1335312) (lf 44533509398543) (lf 44533509398543)) (node (lf 135801968320663) (lf 116558836432926) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 747682760227078164) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724918087124272316468) (lf 8560036929110215540756) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10551816850382935736334) (lf 112155286896707) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 1116988373153202222) (lf 4228309023) (lf 4228309023)) (node (lf 794719) (lf 1130531064315183192) (lf 794719) (lf 794719)) (node (lf 136905641107641) (lf 8781541992974418231352) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8633859947400709554314) (lf 819750793317302288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 954868679756595264) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 127553416003606) (lf 15369543845) (lf 15369543845)) (lf 3162407))) (node (node (node (lf 10134610055) (lf 3211625) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 112155421147164) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 16846094424) (lf 16309182611) (lf 16309182611)) (node (lf 7584211053) (lf 9002677717688710758412) (lf 7584211053) (lf 7584211053))) (node (node (lf 1946329107) (lf 878296495940796446) (lf 1946329107) (lf 1946329107)) (node (lf 8120639541) (lf 7527091331768779194412) (lf 8120639541) (lf 8120639541)) (node (lf 6510288981) (lf 828752501791981604) (lf 6510288981) (lf 6510288981)) (node (lf 1117027413064843444) (lf 7231952421693516349462) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 319523) (lf 13690830915) (lf 319523) (lf 319523)) (node (lf 12953559225) (lf 7822284277342989189172) (lf 12953559225) (lf 12953559225)) (node (lf 15101321425) (lf 96766418878476) (lf 15101321425) (lf 15101321425)) (node (lf 925761) (lf 8560262142076933308496) (lf 925761) (lf 925761))) (node (node (lf 103915728511117) (lf 918834384642424848) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 131948912164936) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911047) (lf 101166210285606) (lf 16040911047) (lf 16040911047)) (lf 3244337))) (node (node (node (lf 42333143965709) (lf 3228021) (lf 42333143965709) (lf 42333143965709)) (node (lf 103916265447573) (lf 14362001436) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771141) (lf 747682759690207244) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584161841) (lf 8707836057283482812428) (lf 7584161841) (lf 7584161841))) (node (node (lf 47832447049751) (lf 864785697394393132) (lf 47832447049751) (lf 47832447049751)) (node (lf 11584834534455200006170) (lf 8265060173910305767468) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761931) (lf 1130533259983028262) (lf 761931) (lf 761931)) (node (lf 1117028513516142806) (lf 8560118002699601379364) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 8412526040113556504708) (lf 16107724912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 136351522422836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 101164599672846) (lf 1990885) (lf 1990885)) (lf 3195149)) (node (node (lf 91276186993368266130636814) (lf 1117004865827602448) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898083468) (lf 9150666036628746534988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957033582820) (lf 130853695766576) (lf 131957033582820) (lf 131957033582820)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 4362477615) (lf 94562832187420) (lf 4362477615) (lf 4362477615)) (node (lf 53331750395977) (lf 136353804124246) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 114362497499206) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81605370723237347941498886) (lf 107213926793232) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730989123407855638) (lf 9150404802561591132190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 882790748645785614) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913395) (lf 8560117990604973473806) (lf 7986913395) (lf 7986913395))) (node (node (lf 153937533927444) (lf 12080930868) (lf 153937533927444) (lf 153937533927444)) (node (lf 4094074925) (lf 8855301942174068244526) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 1130537659237564472) (lf 6510321749) (lf 6510321749)) (node (lf 8121032793) (lf 8560226095687728234544) (lf 8121032793) (lf 8121032793))) (node (node (lf 7046897713) (lf 1116979577059786768) (lf 7046897713) (lf 7046897713)) (node (lf 1035945575395639430) (lf 9150548930943806783542) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 129752305074196) (lf 7852564549) (lf 7852564549)) (lf 3473693))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783085) (lf 1008905279020367900) (lf 106114751783085) (lf 106114751783085)) (node (lf 16107839692) (lf 16845684774) (lf 16107839692) (lf 16107839692)) (node (lf 7449731119) (lf 134154915053656) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389090457605750796) (lf 107213926793244) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9076626847213796245654) (lf 131951999451166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 972862741596012564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724918087123332661300) (lf 7674674278363839266836) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 86441664369572064459407374) (lf 116561319460936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516127) (lf 116559910174766) (lf 516127) (lf 516127)) (node (lf 6376054815) (lf 1130538760896692312) (lf 6376054815) (lf 6376054815)) (node (lf 1121531563521802424) (lf 9076770962947600744504) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 59926672416781) (lf 95662746484752) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 8855392024062220468288) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 91270471270436) (lf 7986815079) (lf 7986815079)) (lf 3408169))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 1080976068271767580) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 16846258284) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 6789140486433576091660) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801187861) (lf 86866250981406) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 7527136367765052981292) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120967257) (lf 1130534359360454692) (lf 8120967257) (lf 8120967257)) (node (lf 7986896983) (lf 7969930271034297679894) (lf 7986896983) (lf 7986896983))) (node (node (lf 1466531) (lf 1597518) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 12080185396) (lf 565315) (lf 565315)) (node (lf 15101272273) (lf 114358605185036) (lf 15101272273) (lf 15101272273)) (node (lf 3162371) (lf 8781713142954398154832) (lf 3162371) (lf 3162371))) (node (node (lf 6936768500368374268044) (lf 12214255632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 14227767368) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 118758396592166) (lf 15503777959) (lf 15503777959)) (lf 3424565))) (node (node (node (lf 81000833945388945089052676) (lf 3211639) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702591025301) (lf 6420241643651337650206) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 828747552983023628) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107217) (lf 6493929531958414721038) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118208171532423) (lf 918841537910636588) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 963864884029276204) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 882802294390292528) (lf 1827037) (lf 1827037)) (node (lf 1117028512710705334) (lf 6789194543922755797030) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 100617059360903) (lf 86863432089616) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276964839618) (lf 7822284278442500816950) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990887) (lf 118756785979406) (lf 1990887) (lf 1990887)) (lf 3293455)) (node (node (lf 97318524477583) (lf 131948912164880) (lf 97318524477583) (lf 97318524477583)) (node (lf 43435743043599) (lf 14227767374) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925227) (lf 108863999754296) (lf 1925227) (lf 1925227)) (lf 3178821)))) (node (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 62126769446959) (lf 1080958476085461020) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395921) (lf 10403020812) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307497500845) (lf 130855172161606) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206178758790) (lf 4832387088) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669491) (lf 1080950779504295966) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 1130517865209397262) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 8560262105793049591822) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302683) (lf 963870386754863158) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 95662746697774) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 1130522266879852612) (lf 6241820701) (lf 6241820701)) (node (lf 136905775554793) (lf 8707836077074692112432) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1400875) (lf 864785690750451728) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 9150666024534118629430) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443580645) (lf 90170020102166) (lf 16443580645) (lf 16443580645)) (lf 3408159))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 105564995961004) (lf 12214255644) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728595) (lf 16845832248) (lf 1728595) (lf 1728595)) (node (lf 131957436268774) (lf 134155988795496) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10134659219) (lf 112161125400604) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 7527055302971760164908) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 738675561106538518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641205973) (lf 6789140491931134230550) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14966841503) (lf 136352529055816) (lf 14966841503) (lf 14966841503)) (node (lf 12819292335) (lf 9150593962542034059310) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 1071986464089030764) (lf 15101321431) (lf 15101321431)) (node (lf 2056435) (lf 7969930296323065118788) (lf 2056435) (lf 2056435))) (node (node (lf 90673421238059478307602444) (lf 1116988373152940048) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162629) (lf 123158187999296) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798663) (lf 108862657576996) (lf 7986798663) (lf 7986798663)) (lf 3457325))) (node (node (node (lf 9597722763) (lf 3342701) (lf 9597722763) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 123151745400860) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 16846323828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 6789194529629104635916) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 116558232961156) (lf 963857187447791646) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897460) (lf 105564659515436) (lf 105565532897460) (lf 105565532897460)) (node (lf 136904298930391) (lf 828753601303609382) (lf 136904298930391) (lf 136904298930391)) (node (lf 113038991888536552793096246) (lf 9076770944255903072278) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 6778429477) (lf 14362001443) (lf 6778429477) (lf 6778429477)) (node (lf 1614019) (lf 8265096207105371308084) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 130851279847436) (lf 942181) (lf 942181)) (lf 3293443)) (node (node (lf 8707709974640019669132) (lf 12885426192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 16107044936) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642313) (lf 135251071254566) (lf 66528037642313) (lf 66528037642313)) (lf 3506487))) (node (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 94568603549726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 936833944040112140) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507191877809) (lf 7305649321597894688782) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963857191810515078) (lf 1116987276527599660) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564827) (lf 116559775957036) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 1130522265537675312) (lf 1810587) (lf 1810587)) (node (lf 66528440393833) (lf 7674674288259443916838) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1035923583015338118) (lf 4832067600) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 134149948997646) (lf 1925315) (lf 1925315)) (lf 3457297)) (node (node (lf 131403519221903) (lf 14227767312) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 1117024657037197390) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 129754720993336) (lf 15906726091) (lf 15906726091)) (lf 3293509)))) (node (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703085) (lf 918829986595848220) (lf 7583703085) (lf 7583703085)) (node (lf 62127843385361) (lf 10403086356) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080994218401956012) (lf 127557308317776) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 95668115988614) (lf 5234778128) (lf 95668115988614) (lf 95668115988614)) (node (lf 135802102669463) (lf 1008893184392675358) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1071941932995690510) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 6789140490831622602772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164980977407000588) (lf 107215269249088) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 9150503890549486485550) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 1130517868967493702) (lf 14832804045) (lf 14832804045)) (node (lf 136905775456441) (lf 8781695110963702595632) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11611234443) (lf 963864884028997648) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 12885491776) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 107762206408726) (lf 15906676933) (lf 15906676933)) (lf 3178789))) (node (node (node (lf 4764852231) (lf 3195235) (lf 4764852231) (lf 4764852231)) (node (lf 3691421747) (lf 5235081244) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 16845946950) (lf 16309199059) (lf 16309199059)) (node (lf 131957436235950) (lf 135255768875116) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161207443) (lf 1335324) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 95669054717996) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 747687708499165220) (lf 5973401685) (lf 5973401685)) (node (lf 1117027414004498644) (lf 9076545764274534137878) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1835166) (lf 954875284275494988) (lf 1835166) (lf 1835166)) (node (lf 4362543153) (lf 136351119769646) (lf 4362543153) (lf 4362543153)) (node (lf 6510288977) (lf 81373255860236) (lf 6510288977) (lf 6510288977)) (node (lf 991345) (lf 7969930297422576746566) (lf 991345) (lf 991345))) (node (node (lf 130303739125925) (lf 98961281417232) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 954875276826345544) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577798375) (lf 129753378816036) (lf 16577798375) (lf 16577798375)) (lf 3457327))) (node (node (node (lf 7453250302387237781643) (lf 3342703) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 1008922871206674460) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771155) (lf 1130481581190922252) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194641) (lf 7969876222341210996748) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237015) (lf 783720896249823267) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 11543314476) (lf 516157) (lf 516157)) (node (lf 136354476007638) (lf 1130522264866586662) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775440055) (lf 6789194542823244169252) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 810742502000967812) (lf 15033172035) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 9150593965840568942644) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 82472901722126) (lf 942147) (lf 942147)) (lf 3482023)) (node (node (lf 26941189316623) (lf 589840) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 13690847308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803303) (lf 114361021104176) (lf 136905372803303) (lf 136905372803303)) (lf 3473723))) (node (node (node (lf 112161729912970) (lf 3383707) (lf 112161729912970) (lf 112161729912970)) (node (lf 1499191) (lf 9150368773764572102686) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1044920335097200652) (lf 1761367) (lf 1761367)) (node (lf 132506789224625) (lf 7969741115451901263886) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825393685) (lf 1116988376039227438) (lf 3825393685) (lf 3825393685)) (node (lf 2056371) (lf 131952938975276) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 1071953478740197424) (lf 1826971) (lf 1826971)) (node (lf 8121147481) (lf 8560226090190170095654) (lf 8121147481) (lf 8121147481))) (node (node (lf 3825524773) (lf 123151744991248) (lf 3825524773) (lf 3825524773)) (node (lf 98531217785703672605851654) (lf 918834384776822838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 91269397528596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408153)) (node (node (lf 8781505959783715651750) (lf 16643981328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523156041) (lf 123159530176596) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 108864805060676) (lf 1941613) (lf 1941613)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p30704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e44173883b0fc11eae3f187aaa11b0ebc1f1508b852a0c1a7cec14b054e3e72844c7530ff51bb638c86eca10f052c14e85cd02e905e60a581788bc7172c2f1481d90f6207280fc34f0b0e407a3c5c78b068142161a89084a01b1a5428580bf089111be237900c86cf0d3c1b3508589060e02413c14b053a209a0bcc5cd02f1420e0288f94a0ab12a482a50818f5615843f18842a0bf013c82f484f90f2213a83fc58f08a61aaa83ec1af0b160ef4830507b8b3240fa83cc13101ed40fe234903e8fb321fc3ec82e6a0ef0d2c11d40fd8b8203f283ac56d0bc941ce18c827aa0e3159c2f4506f8b2a17d4336861ca0db16d41f8837ea0d7052c41347a98f52023a23ec6e1055d11e623c84f108f90dd61ab8374a0d3023c3b687fca0cf140427d84aea0cb0bec0fe50638b2e17a21edc35700620f6a830c5f10c09417e2e0838ca0bb04c404c505b83de3f1a82cc5710ae6007a1edc3db06e5415e1ec83cb0a154156251850aa0a700b403d505184de0b6241fc5c10bcd1fde43c883f0ac11d663ac87f690db21dc436504f8b8241362cc85e890bb1ffc318882f10b9412e2cc903ea09317d430e4179853a05e2823c66d0b7a18ea822c6930dd140fe1ab903ea0871de43cb5041834a0c1a81fc03506e940f62e1846ca077052c0bc503986ae16641ba5037805a3f7a81ac3510b6e12041c050338006004c2d1846706e940c6001800f08d2035a817c7f10ff540b613780daa05713ec1ee50298aea18e2813c5c50de240962ba86408937126c24b850a896f0d3c2c7844d06cd12d625a84f9096d3e7e0288f9ea04710f425950218d26168c2bf501f889e0d9a31fc3570c7d40761a5813c856316dc2438380855f0abc17982b0a037165c39185e8a033165c39285e88f531ea43b6c8710ed9405e003800301e90e2e00180f6870f0d641c3427d80960e2a13cc27d05d609e2413c051104d178e24e838681fb16642f140f981fa003c07c5015829200bc0af46c7859a0b245a446c3816e0352311c6c70ace1b0a30fc6230aca187a3dbc8610f6d404e3518bb0a02306640f5500f8b4e059a806c4630a15402e2fa8638a013015c03c5007866e0aa2789c0b701ed3a5e3888e968ddf015c04b407d80ae01f2375c6eb0ade1bba788cf111e2619147874fd986663f62802c09b033e015c0eb4883851e220c3eac8750fa9400e02b807aa003046c03d4fff887e1a7a432c87910c93ff602b809884bf097c06a4ffb829a067c00f4ff998aa1be46224ff7802215fa7fac5bb06ff0d441bf4ff386a201141c0486990b621a27f8c241060d3fbe01a80d69fdb052c2e4857e9fd702fc24b84489fd3270c35189f68f8f21c43e34fc5801e3f127f3c399187d343e0ce81fc996b343c1278cb4903f21d440f4fe58afe1cdc34c850a9fc716f42f24365869e0d923fcc8770ff11a5639b86949fc30d3c2c3839f06c91a5634a850a9fbf02dc06b4083875214441df407f80fe00140414fdd822a0c9c070812a9fb70454195808d02593f660ce822f0405122e2458fd78eba1e627eacbb71fa71d1c60840dd84661a0a06cc0d9000e03727e8c03506e11d56222801d001e12cc25885cb07151d4e00087550ea53f3e2fc83b0871f013c1c74fcd906a1e0643a8780871f0d6425685cb071d3f2e2cc836e9f93166c2f3446d829611b21c6c359071911b614d817888c31184236850a9f8f052c2e181769f8b005404c4fc384920c1a7e0c51f07c53efe12082aa94a304c404b801501ed28664f38a5100d228621c4c35907113ef61ab8149006e007a435c43d0a15216643b88588eb31d644354c9f9942327c2854fbb8b4e00dc1b94fb9905e1fda7dbc13101ea005404b4fb58cfe08e27d9c13101391bb634986ec8713127c1c448858b823eb21c6c49f07191e9609888848eb71d6c3d2405f8236017a7d8c05d01313ebe1ac83889f5b0d641c54fab8b8e3ea62e781fe9f3f0d647cf4fa78e8a2bfa7d2c33306990fd61fa8fa38ebe1e6a442c099002a03d2407c885101d3e862fa86369f3f173c1c54f9d8b9a05e27cdc0b701e93e6628f84749f2f0d641c74f9586b2173c1c7417b8296173c0bd4f93862e0d327c8c43d08f53e3e3f9876990e21da2406c87f1019214643888509f1b304430a8afc9f1714741ef47f190f21fc2413c5cf02f1208e43f8822904b1de4419475f8ebe203a3dac87b0f691d763ae88248faf209c41d87d69f130c5c7b74f878f9e21d43c64f858fe221e44234f83822e046c04c4f818b8a18da7bfc19d03fd3df62df85e29797158c37445ed89962f2a2f5c5eb0ac617b27bdc56f0aea18da7bcc5630aca18da7bbc5c50dd13dd61598f7385f6081a7b8c14d029e0c1a7b7c19d03a93db61d7850a815f1d7c3bb80ae8f171f9c3bcc87b0f151d863b087788f9b21ec3e64f6b86b60d742854f698872122a7b3c07702b6075a7b2c25d0f4d20f612087a68f870c3452247a7833a0c64183463f8b460dd231ec8770f4d027e31e856d0c7d027604e800d013d1d8e3b187c28ea31d4441e8560910b21844424f6383d63d8644287bf90c21efa3ddc87f0f753d7e21e84768f2b21fc3ca479d90761e7243ec87f10f93d7617582aa9eb71d843c84f59822601940918f57815e2ba63c5887b0ee9279e4f38ae900ce26824f3c06500d6279a7aac3ad07b93d4e2fe83010a15) (ReplayFast.packedGroup 6 0x46060d18202a2ff0d5c1ad83dca2fb14441e0517b8a2645da8bcc21d016506de28084fb096506d60db82e1036945de1898065024541263379048a2eb0e446f745f78bee0ec222bc439097e115a1dac5750d89081627583b508a9080610282f504013d8e3178f630e7945ce19981fea2e317340ba516f89e212ca8b6c04902e53e561c78f95055545ae2d081628ec707ac3b183f6a2cb45940f55169809a05ca8b3c5a102c145963ce87c087830ea41e0516382de401a8b0c6130c1a15fa8afc377095d45761208276a2b713ec1f151598b3e0dd28abc50107c51f563ea8798a2ab168c1b951538b9205d28a8c049040520863c98820a29f073c8a6c5a102c9452e21e84b0a29305ac146514787520fda8a2c049003d450e7d183f6a28308fc0b587db0f7e07a289fc5c50dcd44f62e58386a27701840a881ce825f14cc073837907ea04ba407c80f07e544e60648120a26f0bec0e85135887a11ca899c2f503a1203e407873c8bdb17b45ea84c9180144c6199820288bf117c285512f847e1f62896d125077d44ae7bc91298b7a179a893c5c302e91d8e3b18810a24b202c3c751238b4a0582890c3b10a15447e3bc877ea23b11dc239911b806a21ea2f6c4d10bd94466019815ea22f0b4c2f551158b360582889c16102be158c0018176a2232f1c2ed8bf6a21f013c7d7510d8eee1e6a885d10b008a010c6cc510b9b9601046d051098b32179a883c04b21292a562298a94a20b169c4174873809221ca814c56f2051440e33985e687b300c41ec8372a1eb169c87a50ef806643ba880c697049543fe0188370a1fb092c2b38164a1f702dc13580daa1f300cc13890cea1ef09b40b250f5806e0dd224cc4990926142a1f3c54f07cd43ce023905ca1e316644174471806a11c2417c031105d43be2cd90ed84d60592875c04f110943a61d685fca1cf090415650e580962212871c5c121c31ca42f450df80a2221286ec26b01a9436e2e78176a1b306e418350d7849a056286ac53d0285434e07089c8a1a317a42de8686a19f16940b250cd89de12ca865c5631f5943262b18162a18f0c647b750c58b36058a861c5c30b36430681d817702ca20f40b150bf8b4e059285ec2f503a942ee33f85e6a173169c0b144f38386058a1f3c34b02850f861f084f307cd21ce0fc8872a10b010c84246ed8b9a0a9c37648298d1e12dc36b88290fe942de198834ca16b1edc3ed5069807e41b40f19068a167090413950b18b9a05da857c1a50afd42b618a8274a157121436b50a98d7611ca4f6c3eb13d93e3e2c58055004a06bc0388f8f06c93f862de85950cda179276ecfe11dba1092850c51d0aa1426609290898a7a04fa83ec5830cb61772137c26f08e540be28d8474a04314741ee40c381a2030a43fc02510fd407e39485ea952b163c1b34a8995122a540708b7a951303940718a88a01b0ce409c4fb785d20aca40cc819011d3dd62cc83729eb3090413a4f538b7e1c7c2f44819884e1dc440c438381c60e0a773c05b00f53b6e27c855090ef21dc7738edb030a3b7a2a9c55306c93bae81783809dcb14041ef4edd902e1fca1bfd08906fd3b6642285dc88e311c431f405f875e017a73cc3371ee939de391847a94a316c41bf487f87723f8243dc59f06e521e643c8e7707da3baa43cc3eb07d239e243bc8771dca060c76e4877830e063c76c487583e221ce2e481768f5301540f287a902d921c62e08f9690c33dac806485b86263d62421c02d213121060238fb69077011c52847a5808e1e9241cc7391ea520be1ab90a0905b192c83e482b86ae4082158c3510561097e05c825e81071004041412182260482093c115024d04b608a812c82b305140ac41238226048a08ec1130239047e089811e86c70d3c1b14369869e0da2097c115025d04ae08a812a82530454094416d828e05b21c0c35107010e0e1a883828fdb0e8480f47938fda1e4a3c3c7ed0f0d1dee3f6877a8fbf20ec3ef47e3907620e23c2c83b0f091dc63f187708eaf20bc3ab47ff905e1ffa3b7c82f0edd1dae417876a9017218440547b190c21ec23bbc8610eed1f3e43a87ce8e9f21ec3a7480990f620223f0c87f0fc11f4e43f87d29053216c439481790e2205a3b3c8790ecd0eae43b83aa800321dc000456190861582402c8410ac113b641684ec8fc320a427647df905613b21d5c80507550b9e3f082e68fbb1f7417347db8fbe0b9a3a7c7db05cd00063a780008eaf1d5c00050a78aea186a852c5bb008a0fac1bf50a38b8e0e1a836c03f20d909f61ac827ca01f05248074fff8e6e3ffa7f5c35d1fd53fd60228ff49f9f0d6c7e74fdb8a663f6a7e8c3571fa10e2602783889f970d5c7e5446d809a11b21c6c04f0719030e08c80c28d3f1cdc34f41a7829a069a0bbc14b02ed05d60a5817487630d6c1d841678292059a0b2c14902c905860a4816082c705240b14173829605ca1b8c35706e117f639c85fc8497053c125444986ba11220afc14902bd04e608b813886e70d5c1b9436f86ae0dba7cec04d1f3940f6026903ca0b7012482d417b80a205ea7ddc3571f7542861e88372a13f007c2b88176a13b10f425741d98aaa18c20e9c1d305da076284dc5cb1f59407e014901ea133035484bc01500f142562e38faca12717d430c43db8b3e0f6a848c2390f4e08ea41ec3371079423e05e80fa8f23)) (q (ReplayFast.packedGroup 6 0x305c00086790b2a30c408c811b0c3615dc2bc856d003e23d46748c2d030631fc8ca8c3499d3326c00085950cf2186c2b6830105ee33a247ac30105ee23d4674cf83040605da47acc5106020bdc61681ff03c223d460d80a318fe315461c84f70a0a00cc60f847b08a626c2672cc3505de0bdc1a68655067e2c3a64dc0010bea19bc64d87ed18913386337900a993716f431b4c8b830630d23f6c00106020464177811b0fda326c6458ce11f7a073c6334ce1a12a334e61e83951871322e3f68c310232046c6458ccd98820e7c61c4c9b993632246184c9b8fda30c4180811905ee046c7de8c39072a30f464d8203030a436c6164cc380d6264a64dc30105ee046c08b80a11f5209f2646c5c70c6d319e2cf8c668fdb1fb46228c6b193632342e98688993732346288c310ca23e0c628830105ee306c10181e31631323e02a80a307e241a2646c0010bea305c6468c390fda31146188c8f188219bc0c28c2d0b9218da647c6670b0e21fc3f88847191e17740c2818f0dfa30b461a817918b1323e2d585af0b62316461e849d1f2d323661881190236322a3f6cc310232046c3f68c3919173ef4644c18b184d31ce01a86c298cf0f3c82447ed98621c3c0c78587182e30d4012818b030a309c6168c670fda12dc60f90f918a9319e0bc8c590b5e12ec27f85050fde1fc43fc88470bba194462885c908da308c25990851f2e30f256cc5f51fd909be08c84f70a0a035c13780d49423046408b849f01ed266608c80d691d7167c1e78372915f16542f3488f8232046c82c479f8ada188221dc5c30bcd0fbe33c85e6800330c40008c4c875719cc217400180020bbc18081d5111e22bc60b81af075610ec1de88c718ce0fba21dc8af111e0bbc18081d5182e000484a8c3d188a06bc010843b118e30e401a8c1f18e61e843b480711f06306a038c055014601c221dc50909ee0d7c1c983e515b10fbe0c58c48875731140d782ef0602075428484ff09ee0f8c62083bb0aa214fc573400185de0c040ea8c17035e142427b800107c631041dd899882230e4461e400185de0c040ea888f115e12ec60b81af0042142408884f7022e0ff43cf835f069e162c1de83e511d62844538854f1f062b9c60d85290a26150402a80a3106201c43b28769212a1fcc61e83691912000421d87e10be60fbc1d5479f911e22bc60b81af0042231c61c8145006a307c6399095187a0d446448f8318360154051879e9913046c01f8043183641746114c838312062c61a8c490ce6407a639c58d02a206bc0ac818918fe062c12a8c350b92312480c8c548f3f1e7c60f4c6b822e31aa4ccc0a9133131ae2a7813e8f3f1e7c3d080010ed2031c0364c678ce6318e3308afe91e30ef47c748ef90aa3ee41b248c7987200dc61348af86020bdc4578f83040522be4578c27115e31fc0c581770b863122457cc5109ee142408d81191f7a0f94177830103aa305c0d78c39077a2adc3178ae0911f0bbc18081d5115e223c177830103aa046417b811b11de23c463388c703fe052c47e801e918f319c08d81172336231c69b81e3012e326a463d19b0236045c05081190236318c0a5801f06ae231a633cc672332320a478c8ef111e0bbc18081d50a12046417b84f702360f941ab801f029607fc47a8c632336319c4788c8298cf06ac0d78ccc98c7318c0f181df19d1318e28484ff09ee141464581e1193d23d608d8117014123be44782ef06020754284811905ee13dc08d811719fa31ac67f8cc311ea06c41f28357003e052c0ff8cd3233607940508c8c911f0bbc18081d50a12046427b811b111e33f463588ef198623d41f183e506ae007c0a58cd30ae615ac0c0910319f123d666181b10232046c63983bd19de0d5c00f856b06e523be6358cfd05de0c040ea8509023213dc08d81491f7a007c1f28cef077a23bc45c8065113923c66338c5d18c6077c0d6919a915f046408d88f4911f22bc177830103aa223c08c811b11e206b40d78c630292007c0d78f8318ce0c0417b81fd18ba077c48248f582c605242b4801e91e30bbc18081d5111e22bc47a84f70a120f947c188f098e7046408d88ed11de007a479c8f307760edc63948f398ee0ef468a48f18602046417b811b022e07f48cd88c7003e23c44628c8911d9231e08b88f311de231c644c08d191e0ef462e4c7f984e05f461648f585de0c040ea811b02320d5c00f856b111e142427b837307c623d42b9856b031605f48818ce091eb046c08c8fbd197e3e0c08d811906ae007c7de82f7231232240ef919a915f0bbc18081d5111e046408d8ce5115e007c0a488f4915f0bbc18081d5111e339445788f582fa3332457c56902c5223e284811909ee046c0a5801f06ae15a41f2888f190622bc0b18ccc915f06ac8d0488f89ee14241ab83e5233a06b4477888f115e062c63f48af89ee14241ab83e5035a23bc4478c73076e23d463b488f835a22bc033888e91eb19cc33088f4911f06b4447519d8ad246740d791a191de22bc8cfc067111d46760b18c62a337046408d88e311c2007a8ccc1ad18c5465e0718128850f1cf414381e8a32b09b40b0519380d6048a8c8c6351f59182e30586110afd463e200851100d6048c892917ca31b14ec37080f10965462e39c85f90a1546260a6814b03f9461e2899138a30b03ac077801ea30712d425c843d09c1) (ReplayFast.packedGroup 6 0x54443a8ab30282008462088c71836305c62883b907da31243278ccd1db92ace0e2867b0c3d29ce3e48a6f186a267c4a08c4894df309c616817f186927b63a08bf6936726cc62449e7838a186a4dec7230bd526ce6168181184d267e0c68c26839b16840e6816280e3022403849198232046c48b8919003d26660808d04928319ec2ca843a91eb1c7c7be461d8cf6165430e48f18cf6165441f48df838a45aa44fc0471f0520562d290f68f93045c80e47c78b3642ea3e2c99500d626f23b7c03107a240023b6c30105de046c03d807f005e07423b4c67f203d1d9e2cc90e08ecb074428484f7023601fc03c803107b910ae0f7842a8ea7013414d81728aa714d4096442b8236045c02480a0870717747c2887e86ff014486d422d93ce26020a0cc1b182e029462040718a1213fc27b8505192a327c1f48c9080df045c09e406d822e04fa011c001000630c40118c1b009201b4177830100de01b400080231836012c02480470b2a30b4618830105ee060c61a80b518a207fc0f08f5300e102d600880130b7a326a036c0010046306c618806d189101c66118c2d187a13fc17b82fd0a0a316415984b9090e0a24584406d809206146164023986200040118c3d00a230b40368185189101b66188001004630f4028804f06020504611800305de01c42ca806d016a073a0a0cc8b185902d687190ef188a023e0808c1e80e330c40008023187a0144180800305de01be0ea806da18a31fa011cc3100da078c6288553188a008c6138c83182e30c461381ab05de0c040e787ed18820fac4cd402380de30c403681e318a2076c8a98001009a308c1a88c1700aa1fb401d8141189216c41168c1f016a008c0388c4107d60e6444f837e80e301bc618806d03c631440ed9153028231242e48553188a0ddc60b87ed011e30e46698071102908b6595818f18690506000804d0006004c18082ef218a1d940ea408f98620004001830105de23ac0ea90b91906309a036c553188a31ac0364071987219bc3398c4d1892334c478406d800201bc036816f009a308c3f6811718820fac869898c80db1fb447a8553188a153c000806f009a308c60b80550fda00ec08b8141067a01b4047876d0ffa01c462885b5070629ea038c00100761fb460b8055011e1dbc3e4806f18621724116900b1862305c18082ef03aa31340d78ab880db154c622854f022e050419e800100de0134611837706a2305c02a8c310fda00ec18082ef07e231442e48071183e10ac337822d03aa31343e281af11be01b2215cc1718620c0417781172016075462681af157a29bc32e80e101fe31245599117186901c62a78003133240c4235844b18723154012858f08561fcc3b487c7045a402c62681af077a01c2116c6430cde08b40d78c4c885730e41b3836919a60ecc6248673085501be2a98c45010a30c43f6830105ee30b40fe81df128101b63b380230ea6031c036806f035206bc0d583b3189a309c2d090489283045c09f854f11eb31041f589ae8aa712ec1bb87ed000213fc28288f5185a013461184b10906154c4f68c408aa7000447a8c2d009a308c24184bb09fe14141bb84b1182e30c418082ef022e154c0ed81e318a225040ea8c4d035e29cc0468aee9283172467047658bea172417b82fd0b2a33947f08fed0db60ab22a9c00111ea30b40268c23097613fc2828377096225042a98483182e30c43f6830105de075462681af133d154e180808505ee080c000804d182e30c400185530eca06ac8b58c268ecb319c61c83931846120c25d84ff0a0a0ddc2588ada8aa70c0404282f7040619bc2fa8001009a308c2418c17186200ec17781a9039e168430c83b3079e30e4012839300e21d943b487f90fe6154c1c04941800201346118483097613fc282837709621fb44d948f58976021461887ed0002000c18082f709ee14140b481df03fa31fc0c28183189230d42cd90ef02ca307c1368c5508ee11444d84815a01623c462647ed98621fb40518c168fdb305c618800100760bbc17b81170152310460d804b0092011c61e8c2d184616ec09e813f0a9e0d346228483102a20043d582110fda05b41448c58902b30b42dd830105ee045c1c0839b072602746248c3903fe1664409c67322511fb66168c310002000c18082ef18fe0614624859b218a1c7c2df81d50cf21792212c18b1b7107662fa9046800323d462081d9076630c43f68ce918920004180811905de046c60b8c3d01520ee461c8fbd039e309c83781ab19f907660008c310fda23d46748c490a12046427b811b182e33e46138fbd07be30e40ec85bd0cda17d40a48c3d0c7610941f58c1b03f230b433589411936322a212c66d0cd62f720eccc3d07220094054811b022e314432b83e90b6a323c2128c1b102a204c05087f110b2076c0ec836499f30bbc1808151039e305c61881ab015233a461e8cf919fb31441f4899a99f300043f68c4919df17d42de866d0c6d109632b83e9084933a63f68885189133960a58c9b8b2a0bf428285f51fc215fc392871f0d3d2cae08c803321b923d63f68c49193630c4000830105de165433c88f5039e179c628811b02323ef418082f70b8617042df888f185a07fc01981e11656407c6724b2b983e316461e8c3909fe13dc2828c45095e11d42278481165523d600088f50cf20f3c30f48f59936))) (q (q (ReplayFast.packedGroup 6 0x41248c786290f3a05a444382ab0d921cf28e4d1ad155646f45db8319172a47241a68333167245940438211057a3a0a8e4d1ad15562e5419391bd176e08241178235167245948e3cc11231f021c8248629231e1e6a8e2c5c303fd47060ae83d6a35b25844ae91bd176e0c6408b8335069a08bc11a8c1114d247041209195238a464c67e82ad0556037c07680f11f8e30248d6872d0d421aec5ff80cb0a2e042422b881d0efd471639f8c12a383304459c8b9522ca0af431491c12387454c6fc51c198222ce4314809f1df546fe67286330c6a334c39b90baa35b12ec25f91ad0e6946f619e8142a22f1f4c3be47a786761e9a672c61319c93da625f8f6885cb037c09c428d8f761f4c0f4873b051907b60f682e503ce07a4042873b222e04e20f6c28b051a037c39d8139010a07b28dac62f23693b6637080f105591b4e29a8fdc8da31b4436987511db146ee001817282f745c40bd8173009a12d28dcc08b236f102405851b5811607b28d8c241232620f439b91b08523039436a8290a36702242998c00a33b090c13a5165a33a2e52304c62922c9181e3c5811c8aab18242aa8606a363090441e83370e7234128d7cc2717fd46b635d8bfea357171437851a98e86304a8d3c61503a5469682182e29eaf019c7ab41d785ea075a8d1c61503a1468618682e2a33b05ac59c519b8642403a8ccc4f10a020f928cbc15104f143660a790d8a2b713bc8ad51958e72068418351938632057435c8274a09314d4824518f8f7e07b2057c0af0f3545f634186890c2a10b28a8c32b0259451608c82430f4d438604a90e09d073a0c8b68eeea2731854340513782b6400a894c04d02ed445e06f8290a213067483f510385f60bb41809078a1ef026410350e9881a02c2870c093003d4376122869ea1b709d413b803302c54366121801ea1a71ae439650bb86321e9c7b882450afd42e67ed832b22c942be017827aa0ff07fc82c8202834f0eb41d781a6a0f33dc48578306a0eb00bc86250698eee02c282ec04902f14166024903aa0a309141835049810e04b2823c3071ee206842bf4ff986323fe254fc08701162a7a818c31904ba436280fc01501f53d960ce8319011e3d940e7501d85ca07a2807c0890a6604b2800c15b03a53fe60e88ff784ba0c1a1e0c40307813ea60d090e89f1f0ce41834f8585920d0276ec1a10bf913ce01784f29a6f039c297812a9a2b14041ee4d058afe33f40b882aa99ff074c0eb819d047133f636d86df0afd33e615d8ccc99d3031411e827699cb0c64118815d033a0742670c06922f1334e31986350afd33361128340825f0c9c097420589ce081264fc313231d326e200917c992b14bc8cb4c91862244e2647c04720f131f61898c7c9423013c5084c8b8b82442254ac02915291bb625086ec9913166c0b245e386b2178a158c043056116d61f8864b0b6a078c2f88630990700dc85c4c7f806e403a63ec519232531ee28c878b232531ae7dd83db039d319e1ee83e10a02018423d80c50239314636d86df0c150c2e28e84290aa1088618582210681309e28b917685c714641714c1f98fa31ec285448b891604aa600c12d221a02c25eec52f01c604aa5c7c1ff0406015c8a243d7863244dc13a42e380ce048a149c3c907ae142a148c29305c60a425c6c02b0b260d9a595c5bf0e3a17a2577cd631aca06146b84adb9ac605f46b04a8f81c6039454741eb84220cb40f544b78232046c25b4ab98bea3232539c0031f59028602380a087df16542e083ee9233185403d48f580963e0a463c0491ff920a60098ff68bdf03340658972896f0524017801e88570f3c7dd408f989a023c137c26f004630c462481cd191109be1378023039b00bc0e6426f81fa170c6188c27031230d42158fe118a209bc39d8c588857062461a871f18b222bc33685ee84df0c0417b908722a205e207ecc7f1861023e626808f118d02d602680f6811f25042158c4501fa308c04780fd184630b42158c450cf6165427f82f705fa14141378a6f11ea12cc1598c590b720a242428b8d096e246405a8c510c4e2e0a25bc67b0b2a23d462c842b188a008401a8c3914e620a45c790511ff103f661684b701fa29bc137c03311bd03f62158c450cf6165408c84ff0a0a045c47a90ef18b2309c2dc8adb04fe03f461c826f14e600ac00180f708fe12bc2e085e510531bcc392882918a903f613f859511ea31642dc90ef184e311408c80351572035c06a8c551ff2112c12685910d1e1aac431886d05a21b5c07e848118792b6e27f8505022e3e6c07c804f095d12de2158c450cf60bbc27b82fd0a0a307c25b89e714de309c55c827b18aa11dc228c45104aa2d6a55cc7250bd5279e01b88de896f307c2158c450cf630e425b89e7020a30d24f3c59511ea1c9462c8fe10bdf1cec62844b794e610ac6228c1f00520d3c61681470cf6165462a858f096e1fbc3fa8869157223d462c85b91ff21a3c83f875104aa17bc4f38c2695730bbc17e8a6f04ee071488a4a73885631141c988f11879231e62687c9118e267e61a899f1891231e21588df006630d460f8105188918763268c008857142417784f705fa31ac3e48a730b42237c0e28033005e00dc0b083df04ee1874559842b118d187633d861d0e4641d2559cc49185a061c61a48c78a1231ac27b8a7311be00dc01783df0006) (ReplayFast.packedGroup 6 0x297a933c6e10e6549960ea81a10c81498e19a82d906994986169834c87ef0ea420183f6a4bf1e14443525d887e1bc21e0c519078148b67c3811c8c130cac304521b8b8215fa90ac62b07ed47f6001809a9caf0ce490d47dd8f9e1f723dcc79102391ede19387d30f2a0a2c0938169010a07f20dac08919290656916878c817307ac3dc80b91cae08241198b6114d22bf490a8c1106220b140648153023a1e3c3bb87b10f6e45e40ca865b036902e63dc80b906620c5c8fe525b82de07f292cc19d1ede495e0e89255805e3222927c2490d623ffa3dcc7b903d62d841628b39182218a404f8df8a3af166c0e947b983d6395c104823516c22ce45348afd242a0c448eb87b91eb63e4e064811c9caf07ac7c98b61058a395a8ebc15323ad3e4e05c83311f2502e605c8142a3870dac2d44efb8b2e1b1205cc0b903d60c5c1a48efaa16b170c82c50298d6e1cd277dcb61172a0adc72b40cf8622145c06781209caf2d849278afd242a054c72b90151dbd34de1938d369d07158c36040b9828602e40f58333069a08bc5b08b3594d22e5457e9215047e0adc18881530192494c08e40b98172050a54fc037217d02e60f58b61167229a45ca823f056e0844192811306222a7c05c823515fa48540a98199216a06ca05ccb9503d62d8415b8b3904222a7c1a2831102260c948b28c11166a045c06486292282065c8e18cd91d4a3bec18380b92052092a54fd16516720d347418335153d494e3c687cf04ad3e961198fa4a38f165c36050cf8d6e15fa59acb39065a2cd459c9165238e2aaa603c1d503a22e2e01790ce8d5f00bc01682728d532e2c36686d5180d155e35785570d5149466ef86651bc548fe00180d6a35f09dc0198274a32f00640058078a2fb14d4197812a9487290c7fe4553865e154a7ccc36d01a63e62857c51f07ca140423d4b7385920af45b94c678cb2313a3dac29f027114363ca80df025107ae0a190af03d608cc8c081eb215e08cc1a5820922fa2bf490a8a6918220c4c5fa840d22f21dd43bc87b5235e45dc08e8c7d0bfe1aec28680c517ca09e4641843318cd1ed618987790f6a46bc08e81b50d76465a90cc77722f147260428a56a37f166c2cb8278a303472460950afa47e42bc16782d1157542be0a1923f215e098412282d524322e5460986cd1bd21c146f191bf1bd542be91f834705aa0d0c90c81eb22fa2e5490a8c130d9a46048578d46a30309b46a39181000637ac0bc8693237e4812857d181005a42ba927c21d15f9486610e9218a49b0134100524b829a052c0ff47d58faa0a2a463c203118e07fa8c4c09923114926139922b02c5491e2d0861aa47f48fc0a152458daa1cf2820c7392081490e2b6861aa48348dc02681fca47f07ac91ec3151f4948ee28f91caa0a31cdc8285239805a00bc13c5237a46e080a8c0d00900f200340d19181246f07f48d4c5c920753d8628f886a957746a45db41eba2fa07ac0a182d5059e304c59c832d172a2aec36691651ec22fd291ac69317961afa919c43d07b611ea918c4450a1548be3cc922d8f02042a76cc3391db148ae13985a504ed48a619c82aaa44f0cb4045862f0a62100c1d487629f1f09047c7448b8a5e12fc2454609810e18248244f638a623d8a912c7990f02041a911c8870e7948860b482aa83db0cb43dd87d303d9487e15d8340a43b0b3408751d780ca06640d951cb89aa3d7a8cbc0c5232d46e6018900894af14ec09c41eb83d6050a521c0032011285628f83dc8fb71e040844761859a04320f5cb390fb6475c8be8a15041a066452b862f03d61f043b091b914851f6e59c83150226486410681990626019490e832d01561ddc3ba878f0fb61ed408e823d239606ca90ecb3901162fd290dc53b01e204e290cd17d15f9485e31590b89de70634779521595fa019453452139b8e36bc0c68dd0a423140c27a8474a41f06643db81b29577084410e8abaa41b2ba4059520ba23e043a903c517240d1bbe3778003200548169028de29093214442452098a2e0c34903c0cb0241472e0a891caa26744cc1a651d9863209748ec52059b6206046e25203885a1a1a900c0cb08ad47fe19991fd845e0d328fdc5710aee18da8fcc00b003a035a8fbcd671a9202946f851f5827e0cd41a651f38b9218e28f8c53b01de04e28f7c00d02e547b6033811e966b08441148b34a3d7060c6e451dda3ba1e628f4c5df0e65479e22186d90d6643728f2c6d501ca36b2245c439091543a604490e897172e4c3658b8aa3c70e5470751e184820aa28efc4d1021947763c0810ca3b708440b58dc4a3b306fc18349199232073a8ebc08b14ad47566198c37031e312a8e9cd651a8e02946ef51d19ac2359c0c68d70a39f1ddc3c151cd8b9a01240bb51cb818a09ca8dfc5bf0dd146f61318306a35b1f4c3c44f618c5e14c48da8f610e79463e0b582bd1b8d45f68de8bb7231e0d0c09f91bd176e463c167834b235a06744b0895d022e472c1148c11237e07fc83f85c322f9472e08b82cf172a0b54609896112ba472c39f86cd182246fc7ec905d1bd5472e08b8c1312c225747bf91bf23931cfc60851ada37a2edc8c78b3904220b3c16a8c1306962e5436691ad22e237aa8d6d1bd176e463c167834b22ca2ce41088dc4a31f46f45db8319235a2aac8e4824106620d34104822f046a2ce4608832b0a6a)) (q (ReplayFast.packedGroup 6 0x2d948568b9886cf1c7438f83671b8237ca7acc4a30a3611ca1b3cf590e3a16fc38b871f0b0215942cd85e10b2a16641b3933309860af44fc86e1139d4cce38e859b1b761c742df85650b3617842ca81890fe93d6638e85bf0e3e15942cd85e10b2a08a46e087f51be5370638e85bf0e3e15942cd85e10b321c5c2ca858106ce3de476f8dc10206191c9958f9d1b5137067048dc1072605fc70b8f9f1ba93b7e6fb86471bf137ee6f683931bdd1fd66dd8e2b1bc205fc3238dcf1c5a07c431c436793be08a41b39133265a2b7c76f8b4e86cf1bcc1a48367058a0af45a78f5916f90d9e6f98df71b6637b46fd802b089a191c1b38df90fea21a42ab815315be08bc31c4edf82a60b1476f53319b9a05fc6f850ad848242b24f2c51b1db611ca4eed32f13ba103c4f2532f883a105c5e0532d862a4bb41a6532b9b7e37dc0bf8dd2a6533ee41b453278a3e11ca4ecc41b0842276291fc00f247d44ce18b9132a26b146c89a5325823e4c8e4128540a05714748158550a6430af40864f5f8a36134c7af50439922410c5ee531f8b820e1a98ec08d2285485e0469216a637135c09f53198622048298bc0491f8d47b628c91eca30f0c448c353158602023c2ff82ef03a92e3e9258b8e98f70c4c63d4f95809e3e52989c32916094c469618de0a383165c8e04f198dc212ba781ce03073e38a2743c27508e209ca73fcf031cfe3a640f08e869e073c0c78c8ef0a61f005406b530d85d20ab284fc14b213d4b7e2cc92dea3d747ac6f6530b88ce09da984c32117b93c4e0268f12a2a3021c8a85307a3a6028c0538d4ea60b02a469e5303809e3e5a980c00d000601e297fc5cf0afd4bf605480a71a794bee0188372a5f33784977d2ef1add276e26684c113b54bde7ce84aea53b4a746b752d1a5a2378297ac6b902ba16a296dce0325b638a2979ce29030a373a978cde31bb60e546ee52c1a58211ea977c0a31aa14bb617982e904e902ee05d80d6a5d705f46e652dd82924b7289bc31903a244dc0ea52e9911a082c4485239a472400a973c6af20114b962898982a5c717048c140c38882030a95cc24525713e3e08b8f8ea5c3144c42d52c7a1ea070c1f0489d913a103c44c52a5a58e4a9296fc03106e94b760a681d0a5b70e5470852d9a1ea0f8296bc5ff011d4b560c48df0a5a73eec1b78fd10b4609e2968cdf3031e38a2967d0db0ade1afa966c5970b3609d25d9c6cd0daa2eca965cd491bb202a46f8421b8626086c63d52c99a9e38841de8e00a58f4b1c0c2818f1b8d4b1e6e881831be94b1606b9248a587373c0be8dbaa5833eec13c4a0180ce280295fc373001215fa061c24301854af62b585790c411e7e2b1879ea56f3eec95b52a184d64a8295dc5130a22294a95cc6b51ffd4ade23a827108e511960028003012d117e232845ea08f0c6482352b58a26143c53152b38ef231f2479c8f318994ac62cf836ea55f0bcc174827aa55701a40328a049fef09947fb5213a5564ab46d9818124254ab6955818724254aae6de8df502fe484a954ce291b7606046e752a785f60bb413d52a59b8a378c0c38dd8899f133c26384cd17994a8e2cd8f52a53f011c02491e0956b4a7c55a52a19f7609b423c529d814e387255ad29d156a08744d44f0383c6077c781529f844a4a7a78cc1e51e313b8e2b785630d7d396e72d81b11dc52c5620e8417162945261929148a53f083c10d8992a03f003480f529d8422082c4cb50cf8d62433a945c32b17b907a610581e8a4ff045c9458138a03b1b4c3cd87bf0c52084c0b5901d24fd07a60cc81e8a537320c8b3901507c14a660649296a4ff0cbc070927ea51b1314071922f17b949fe3ea86d2a4ef08fc9464295860e0a540fe4e978b4a1b02747d27716c13a3674b8e8f0e1e3a3274bc7131d2d450693f91410afd4a2e18380bd854602f28fec00523f949160028003013146060b2800f0ace092a8b2c015001e025a8a0c8290032025a89dc5a30d8942be1258306817b02f4824c69b04953f5690c878e9f2714c4045928a8f6f03843db40b983d62d8460880b91fa92cd60c08e1e94bf0ca49224883810e30023d6c32d209107b60648a5e81732cd418b918114d202e49308b95056e08a418b81eb01924a5c555833503da06745fa840d0f5a01847b781cf0b4205940198d808f5b48347c941ed81922e5419482b7047e0c440898b3922ca18a48a08883032e302429d81ed0f121eb408e913b03213e8e7d183f69fa714ec81140b9869602e263fd12322ce405463f9119215d2cd67e98b34a52f0ca429a80e1244b48940954bb78dc203da59ad181166a07ac5b04b35966a2edc16980b8a4c30cc49305295a08a1a4c74152938886142a948c6d9088612ba947c6d90dba45827f2c5cb1fc94a360cc830f0e9d4a2e31783f6a51315bc812528785720962942c6e109aa1cba910c7970f361d3c3df823d2442079a941c6950d8946968d2900ea313005c0089188a3871adc8e152818b42186293fc0170022025a93ec05d076149ee00a800f013549e68218c90851f0ae414752778d462ffa7c3cf87192149d611f8790a4a70c440649253192149ce01680d4a4e31a74222824aa4df092415548838652491436a80e5110549b600a800700f549ae00a807a9f270c447c952698572095a3b7c76f08e9182610c8608a48b14b49224a5f819a) (q (ReplayFast.packedGroup 6 0x43e490886be937b0ef460f48058c5e18a45e347f78fee20142f58c571876166c39c873709ea140c0a489bd18b616fc38e857f08e6311c2268954937b166c58348058b361cdc87c89bd1842484462386bf0e4a041461b47f78b36157439c8737029219cc629873b18b616fc49d857e8c9f1c5c2f4455d8aba193c2cd87f71f7642145958c5b100a218c583c81310cf1cec629486398860e4461d48058aba30fa3fbc64f0a0e13d43fb90f5105a201492387f507c92016327855d0fee43d4842882d0a9e0bc417c88050e521382416c50709ea218a3fbc50709ea20b43fb886387be07341ee47f78aba20b484287f70c9e00cc877859b02c60bc42a78863038647d40a148638aba20b4842854f0fee193c01990ef0a0e0bc417c84f507ca237c402482d8fee193c87790f90aba40d483d85bf105a0f44355872f0bd520b64318c3e8fef193c2cd87f70bd617a42de86ab039a41d40e1882d21e21a1a431cc43072e311a416c64f0fee17ac355907503860bc492a81cd0aba141c17c84f50a06421423d83dd04da153c402c34d02851aae28384f50d56320c1ef867907c91fde327855d09ea140c3678a9f1cee4212367c2f109ea0bfc28186bb08ee1ca413b46ab8606141c17884f50c2a0f8c33f81d48c9f312c2ae86ab0c9e30fc1cd854f188d193e2ae86ab05e20bfc61f839b072a311c61d8a9f21ea193c233846902860d2c13b46ab9fce310a316c62d1f75193e4758c828c5b141c27a89e7105a0f8a2eac5f10c8a18122afcd1b248e33c22aed34b189617543168c3b206a171c62984fd06b2052427a87390a0e0c142d38fe518b64bfc61790f508963eec1d98a9f049a320c0d4934b189620142ae855f0d9e310c1d1864f188e119c62b86f70d56219c42886050fed1b3e402855f0c5a30ec0a485a725fe30bc87a844b153e09349a58c4b0d9e214c43485db030e1aac61b826d18ad20160a4862d1876169c97f8c2f028e40d42e38c5309fa0d6427a87390a0e0c147f28c5b0b5643d401b934b1896218c621842b0d9e313c42885f1100a1a3c62b90f9102a30dc2338c21020a311a431c14721ea112c81a85ab153e09341d18c4708ce315c37b868f0d56218c3a885f10fef313c0c289e718651b3e81a85c718a63eec1d98c830352169c9a58c4b06060bc4215882f03aa313c99a90608c5b0d6439c83030a0e1cdc18284fd05f213d417f8149069e4d342c3934f25fe3f942bf85ab0b8e1fdc01d804f00960e1461282b3040e30746178c5b18a60a240f2814716122c1c0b6862d0d9e42023fbd34d02924d3c97f83a1073e30bc0a387370e720d642bf85c718a613f427a8507060a3f9462d8c43188e16ac2c3834f07123ebc612847f05124d442ed8187186e3a5c62b868f0dae21bc3fb85f1248e313a9a8cc2f030a30ca9a7d34d073e0e8462193338b4a16842b18587069e0be417f827d219600ec0278051184a30bc6238c4f18ae30742d9910518a617c40f2856118b64d0c15493328ac3051c34782890ac21eae3d5816ca69b312c9a5c1490b36486a882c7390b8e44149a4c6770c6d4cce39b85cb26654bfe39c873706b24bfa9a3c84f0c054c2e87a8469261543ee01990faa6871cdc3909342a68b0e5454a53418e6e4d029a1c5cb093a1b9a475c03706060bc44754e978e6e09b43938e96a68309b474b51058e720c0c17c85c7220e07f432048eba20a23ac0ea533f9f8a323a90dc7390e6e0d6490d533d805e070c03e52478cfa491a99dc3591fc92c663138b18a6730ef41b2533788ce1afa923c739248d4cd639c86430c8a313c923c1c5248d4cce24e86f0a10b311c61d8393187d344e38886fd1a2540d639c873702920d5c2d3857e86c7162422683b706c534762c385851a3926ae214867300fe354c214807f266626ac81a8d4d0736153c6a849ab885201fc99989ab1a9a40d67cf8acd830a35124d5c42900fe19bc6aa85832666190c2d889ab1a7a061401f8d45266a153c6a8870f0bba21143fc8381210a40d423f8d411ab60a9c07c49ab885201fc9999337030a35140fc89ab159a027299bc1db013a4cd656689de9ca706b472953338cee351a994c00306e115262a48498a447168c7af4acd885201fc33986771a8e354c09d854f1aa206146a28f9f1a9a089410e839b159944d616a8fa4a15b27f430089e89dcb147c772847a9fe709ac80a4f598a6a0cb47ed862f0f3a488a0cac0cb032a481a76fc6150d0d37ee0708fdd057248ba5c5c26d171512a6254913c98234ca442a48ef8dc203d2416c1c319051fd60e1907487af16ec7f94367877a0094477882c82ab30442ca85e10e3e3b7c0aa82091bf63d6460883670b2a17842cd85bf0e3a0f5c2b287f487af0af42618bb50dc22dda0aacdfb18220d9c38f815507ae37620aacdfb18220d9c0aa83d78452275a0aacdfb06ce16542cd871f0e2e055456b83d7058a2d2a0aac71d1bc216642cd87171b6242b40aa4eaf84aa3aba76fcf791dbd055660885990b2a160438b86f31bca05540a986011bb637a41b487590aad42b66ed844d1bd13d661b38b9f1bf71d1c6084dc185d20bac1c79083055130461b385990bc21c7c38b871d17722f5c1648df3099a130c2648c11181a44d460143678b3217842cd871f0e2e1c741b38bd71b8237cc6fd84cd098613246088c0d1eb2300a6e0c2c5057a) (ReplayFast.packedGroup 6 0x17c43248c4b1876160c1db836518660d9c60c887f0fe621443014367808630ec1db83fd105a157499e8c1d07da2ef21b2c04318760edc32486250bfe0ff441682090d0a2fa2021c0290086312c0b6d34b187d010e0218c4307ae314c0228c331f3e0ac2022c7390b8e4d22021cc430ba60d9c02291d518860d941b383d7008a19142d683650b06157461b8043108e177438687030e2a315c0b68c46808730ec1b285830aba1fc443280431832070c27990150b4a4ccc1268c570e2a11342ab40458b5a0d9432285830aba108c42387f11866011461d8c5700862a5460c8c2103863fca022c7370b4a43e4022442386ca160c2ae85dd0de64d043828c5686cf30ec62183d70b5a0d9432285830aba0d9c2118c191716315c22787f1108e177415886f30dee160462d444f8b5a157454a8c2119e24ccc2268d2918b606144138c2e884708242e991d487af00a461f4365805230fc9a5836518950e0e7cf910486cb3e7c69a82b1830a30ba03eccf3030a3372022ce9706c900a602280291885011661d8029105a157439c87370292113c022859b0b7a15fc03e8c4f076e24a203ec7390cda1862022cc3b00fa0edc1dc80451a6207346404045808a113c61d807d07721ce439b8587056207342d0842318be3fb41f5894e856330ec03e83b7189d01162278c3b00fa0edc1dc83830c8600a4416855d070234c464284f3267a169464e8d3b008a0ac21c1c029105a157c6988c8507063de4279407d889e30ec014882d0aba01f42af83d71a6216c42c28cfa8b63157c69885b103ee027a2d8cd1b19c6162c2ae8c991ef2429427987fb19021fc402143d780fa00a4416855d0cca2f021c1c5870e720c0c17c8637013e17240fe407d889e30ec014882d0aba190c1c1807d039a0e0464083d718be161e4399350884731b40c28c6880fb0e0c3218c3b005220b42ae868b00fa0f5c60e933d18310f5e2c385b107d60ac43fe87ff102e212c21187410bb901f6640802f038601f464c83eb17bd0e0e32180290c3a1a2c6258739089e18ac61d855d10fe0e0c3f787f10ff2211c1eb462b83e2172432043d78de6157439b862b07ae11fc31e913f1a2518f63798c3b0b0e16c42ae93410b6e315a30ecc3b0c86157430e8c4b070716c42c383828c3b00a441683810b42113c30e862b18660614625462b8de6338c382871119da4d0466c461d8e6e252456c444f889e314a2c2c6631781157e39c9280889f0fa42ae8bc887031ce42d081c50c410ac601f83eb14a1010e012933880531fdc6258c3b008600a425d8737186e0ac42d290f906cb09b490886c4856300a425d850309ea11cc2ae8c57089a2f3a021c7f7005212ec2ae850709ea0ad40c3818f0e2a475461d8c2f1a6a491c02185a521f213cc9088c2107ca306422783bd177d010e61d82b5097613d4281847318ae11340818bcd184a3e743984029988e153c584802900860ac43fb8c370e0a16142d8855d030e063c8ea8c2f1a6a316c32c8bd717a6177433b8749108a314c5cf87f920da08cc8e68c1c853f20347c940298fee312c02180290b0e157c0c78d028053010c1c088470fe20a7c2ae8d171a0e34b42d290f9196200a41b2861d031e33da30ec50709fa13d4281924713790e062d880430aba0a7c6838d2d0b4a2c1c37985dd0c86193466f8d2a853f315c02182b1186e05b60c38c2f21f2316c61086ed01fe3092021cc471d2e315c1588c5b188e1fdc2ae8721008605b41c0829f19650e061c08d188b031cdc250c5cd053a1ba20b6c6431d2e34742d8855d053e308461d88672689011668e85b10ffe212c2db4043988e1c843fb855d0e721cdc14f85810b62187437386e908fe128413f829d008601140b683d70c7220040ed87aa8087336c6548cb9152a010c775461d8aba1fdc6238721053e13d42818e9708f616042e685c50c56336c6548ceb08a61c1430e462b8b8a311c74b855d0fee1c8414f85811a3a16c40b6827f0dd611fc1eb87ff10962f520b6cc471d2e18f40228d1d0b6215740b6818514a21ffc42587050c56177231ecd1d0b62157431e884517ab1c142ee81850c5719643268d39248e34020b6c0450b6215740b6862b0e0a2f52315c62b18a5160668c8cb307032a543f7863d0ff20e042d585cd0b8a338c699804507ae3fd423f8ce70dd50e0639b86e70dd211fc14e83d719c50a7e39087f70aba33c413585810ac6168416c829f053a312c2d887370dce11fc1bb910b07021ffc4258c670b6d339e13f862f02d9219e3f888470b6f1c142ee42b190ce339c6238c3b1d2e190c3fb82b10b6e112c87d8c5708a630822dbcb090c863a5c2db855d18ae34a62c3868f0dee17744238cbd90ca1a92584c7f718950ac636483770aba13f428184b9056232f42438bd0856315742db85871612177442287f9056230924decd2909e626f2433cce70fee475433b886699bf063c0c38cf71a36337a673c7f719ce349c2ae8e770e8a153c5e94e778aba2f5a673c73b19ce314a68dc73903e247ca673c6fd0b6e157439c809f0c6e076c2e48d1b108a39dc66d85870bba19643338ce7248e335273bc6fd0b6e15740c2855f0bba196469acc4f248e30ca2afc5870b06157a68dc55d0ff218f42db8c2f008a05b436a83d696131b245848e971a2533c601990ec983f41a441b4b098dfa1bd469a4b078e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x484a102c731040a2522398c60512c2153c2d9462b82fa062c6e842059186081430289610b6647ec2bb856900160d5c00c854b0a8a01ec398862111e63dac315806b233d18ae1ab862b190a0edc63a4731846a1cc2102c949040a1464461420580160064102891d116a01ec44a80670c0a258448f84030c551cc600980011ed60bc4181870f8052073a316ceef03023c1a102c7311156181442482050c5a1d0c4a1462d8032002c03d860512c216cc26c91f90c5a1c3c69f4205861a044c4b085b30976104c17187890f1a207c3a1893709ae1364499892f019614b421c82050fc1212645c840311751cc600c800b00f618144b0862b11561c3e4a48067118518ae2d9854f0b6631dc63c854b0a8a3daa302d0d50e822124293860523f61c3c29e896d1186212c398862b122608d4428c31705aa47d2425c4cd127521263028847913a105c20e89288d570c543554845843a391230ec4c70c3920a610e81531c9918ae3878949118623f4293932318f918168fd85770ae215a41ac800b06ae1814339866f0cee19044148741127622ac4b692f1043a23f418b819d226a05940e84605a3f618ac2b8835b06ae24ec1ae84bb1186149c28987f30a823804336901b106628541f08e250ef225540308604905b149c39848298e922492413c74112d9200629285408fff259c47e860112911ff601481d08ff700a418182f1045e0742057c0af025915ee117857a8ff3144c39847f7862a1c5220ac9dd082a27623f9c3570fe6387c1ca8e008fe70d641ab8f3123c63d023f7d2070196482a3eec33d21a901f62638541104a481a021c07d00851eae10e821111c51da60668dfa8e63150441291868e2b0b541a64713857a054c11f925282170324085470f8a26144445c470d8656220a385c79522a11c0e0cc808d21711bb610992048daf1f7412b46cf81c23a72355c2cf216d196e39284788c930c5412082cf04ed191612082cf0c7b0cc4154462d819624fa315c8ab0816253a1fbc3f7101a1e2230ec0cb26491816229811e8bbb17741f883e91cf9177678083eb1d0117361178f888b6f14dc25745b386ba24ea2c3c537096116067868ee1036239622bdc3331a1d157e0d58e6687af0e4c1cd8e0486bb0d744b085810abe15dc2b885690af613342d9867f07ad157e2af85868b670d641ab92da8b5f1d144b3458186ba160421985868b03157c219835d86ae0d6484285810abe16bc1c98c3906b916c61d08e128b5f16042af835706b2421461e835c8b030d5c1ac9085188a161c1aec35b06ba16022c3c35906ae380c70883911c39161628e917e8b0315342a3850a8abf0d641ab855f1bfe0e5c700455f873a0e4c707455d8462431a2adc3152269156604485528aaf019c896444f8f1a207c22a4423a3d6376a1ebc00b105231146238de1084636ec1eb8c891b9e113c0c18df2889f0d5c701826d21de38bc23c8d8b08a62552211c3591c2205440c492c31be640ec14e846d1c62369425a848712b50a6614c908a87af052c2bf8829001643021b1ce291b76062c6f0416d88ea455423b407d8316010c0c68f0480873cac0c48f0e805300a40b68c42805300a454f85a70e6e01f487c826d0086108c37986bf1f7620bc1eb86ab06c510ae36e84ae884700a487a8029153e01f435d855d17b10f5e389870f1a11010e03e8029153e0f5c35d804304da341c81a855d17b21c043888d2f0b7e349a1f3c70507cd01f6014804300fa169c67884f50a0611dc87a43e78cb230521b3cc5b188e120461f407d80fa312c0148c8308560c0c17885a7105e0754104844e80fb00a402190350aba4d2c61b82ff05f216fc2e182ab09fa140c2578c2f18b630fc623828309022dea021c029153e0bc417f930b00521ce41ab87370b4e0d9c0b68029206a320c02188eb00fa348c2de87291f763b7c2f5407d82da00a4641804311d601f2021c029153e09b410489e708460f9c021844f9f760ecc01490350b56320c0d4855d1a6a315c63385830b6e21242aa442380521da431643e782da0f9c69143d7a1ea00a21b1c6cf0bd505b6014816d06c6169c0a48c4f187e279c9a583d682db05b439c802906ae1cdc2d3842306cf3fb41b39034884700a481a855d26a20c0c17c8c33185e312c2de81ff18a60fa40f08b1687af30cc62592ff05610d8e0b68363189630cc1588029206a169c1ab87390e6e3fb41b3c5cd18a61cec62d4363805205b481a85ab0aba174c9a585bd0b860d8c1b3438187d60fa46504367987e30cc6298c2f0be20fa40f0885d1fe90d9620b8be686c7198c3248cfb0b7a34020b6c3fd008718b4014c02902da00a40218c3e80a30fb4649404380860ff4416814900a20d8c62785a107024bfc9a8436380a20d6402183fd105a1ce4181873705f205246988d19039a16841c08c8125fe15fc67d83b919c6171c0548d3303fe07844d6405186ca0d64021855d0e721cdc0a48c4b18a630ec2c1865b0b8e0edc2bf85a518ae0d9c1eb8c19084641f442388450fe221b41b18a95188e30849a3855b00a230bc0c28c33038640541358187186d01462e3906b00a209fc7cb847f093a1b5c62d4423989616cc2d78c2f18b6014443a817923a90f5e1db865b0b0621fc3f987f110a2211c2ee85590b66181461781af00a221d461943678dee1c2c3868c5b188e4d0c61b43658086) (ReplayFast.packedGroup 6 0xd0c1a3876e8c7b04dc00d8009119a035431e8343068e22fc064876f829605340a7814901fa0c1c61987f3194918f600d800901aa1dbc45e88b10c791dbe064863d829605241628db31d5205f475241378036002446680d50276232c46d801b002204ec47780f709b2229c3b7834b06920d1431e8137050222cc4868f71019232c23b7c011002e04ec04c801b11de03dc26c851b122a498448b890909fe1dbc2a84917868604dc48d49098022006c47780f7121124560048017068e0c5c31e807925f2243407082b91b39243648b84c3122924269308f7112360384612476f8a0a1dbc3f6463d8296053c31e48cb8036004447780f7002e224c465890d01c6026448480891abd23be4b384d70a6e004400d914b11de24724b3c57300223eb2473c6d5051d2336466813d0a72239c45f892112a2136418688a7064633343f387792342251418589078e8e258a466c13d120e233448788e7117e256418884bf0fdd241e490890f11ce22fc453891b0622482418e87790fce3332466c14b029e0ce407886e1056522de28d84d90aa122c606580cd116122b66c38d850722362238cc2c525311b3e4568069116d077606f917c826f25b448788bf0192006c004896d01aa0af40a68281029e32b4183814b1d4a052474f81370022006c490833501ea1b3c46d413786360c44064814d02921d243a381370f121f9408e834100c208240d581cf11f104de18d8311022608fc3ca87d90da604dc3bc87e70682077446d833b120104de64880cf0a32254446d895d128a258c26c813706150a0600480110036045c4b680d512ce03d446682811196038461142818036004408b896701ea052c0a4828119ae331c65d8cab051209546888d0d0e322662140c14b0292241c1278cb7050232fa483cca70502328a466c01b0022045c4b380f5001225b406a88cd1166241c0648cab1946040c0718caf2636245a4b3c2f7022e052c008801b029e259a4b6c0090036053c0a4827504e61aec06b48e591ca0324456496785522edc15548e7921e0b0c49048e1843a089410888e711c20ccc8c4428f847e0a3a20dc41d083610144f74961a3a64c1c9828d6c92b742b44d149559b46362407f8df09173080c45c81fc929f41ac028494987ae37fa4a1c203249623aa49fc00d000601ea49dc24122c513ae1df84eb08a90fde1fb82e28a5714ac204837907f1115e22280eb0965072e22b81cb17b924de23b8c7308e524d6917812a903f4c747ed448b81c6122a0e5c81f0f3106fe0df81cb060d0a1614282811de90a0e76282831d75228e05c88a2926706747bf82e903a124be0258fae925b17d42e3857e92531a5423086c4924b02ac5748122923f0bfc178802904e61b1248ec5372139002e00592be9227002c82349058016436247ec00b219d23ce005928e91d7002c87048e9801642ea471c00b20f123460059102918b002c8d848c380162e3a45dc00b18a122e60058ad8916b002c8b048ab8016341244ec00b19a522660058cfc912b002c8c2460b8016182a441c00b1ff521fe0058fec8aff002c2bf401f8016007a43bcfad0ada0ec2436c88500063dd2433c8671d320fac7a2486787d20fb4749486385a23efa42ec02d2011212e85882ad02e52126014884b10923322425c029031a061c6604849831a060466c4253805221246648cd104a63292424ccb504a2095465648478052062c61448278e6e168c99b4805831605f467147ff9192082c46247fd80520c0c17881cf07b60e023f9c17d185d1eae3d5862f0c4e2cc23d5cb230c522fc2357c80516322c5a349c5630dcd18b621e84d308e51816065811e8b67002c19b819d048220f48a2811b262a1abc00f929f24b516be17d82ed04e515c601b8c83218e42fa25bc5eb0b7e0f7e0aa85e6871737bc6fa83991be10d6600584b700010d5e003838a80e31a4c9374013802601c473183b71cbd01c61dd83bd1e6d004e7a48e6707723cf2005c0130016050a009c5b300e224ec2a7801280e316cc2a5854f0a8a3dac08b807080270d641ab83de8017002c0094569845202c21aec3310ad108161678fbe80a30ccc1178f7e801716bc028800b046a08141ac8357115624ec1ae872925e208444824051801608d418b805123e90816005831724c208142b88333221116be028882712c1002e00583fd00a2258445588c311fa1616289917700ca3f522bbc313240d15a616790e682cf0cbc5ee401d843a300200cc877003206240c5817d1df10066316817f1de5002e005801380a216bc4b0400b80260d5c005801900f20f8449d88ab00a2258420e882706ba15a4005801d0fe60c5433d872902ce377c96a8db8803b01444b0841d104e0d743f9867b0e52377c7d287aa802701444b08847002638842bb85690c41004e10285ff00261a043f98584802717fc10280130d0e1ffa009c7ff001615a40b18db90026007400c8233213e15c42f4893b06ba1ca4998458591d224a4300893487030c0c3fe40518b66152c0284111873237fa028c5b30a9e081409d85b3002600642a2809900e23dac4a78051070234941f88c9680a308141ac8d2100a2347a038c019002602641028359022223444968071113104461ac83571882044461c43df90c630fa1adcdb925d6377a102c60512c247ec1ad8357040a10a428e858507be18548cb47318696)) (q (ReplayFast.packedGroup 6 0x226654f86bb21e922560ce820690930bcc7b9482b9bde060c6e547ff8e8a2f4a3f4cec91d9a1204765476f8ede03240668a408edf28ac0658b4c8df31a3c37c90aa8013002449645b3801216ca381c00924351b3e00488fc8c73002499d461b801223ca305c00911d515fe00488c48afb002445d4579801222d22b9c009115515ae004889c8297002444c41498012225209bc0090c150206004882a803f00242bf40198012007a00bc62f0e05002e0c58ea68013002c004801901021dbc00b40818012002c00c8137029226f4040876f1202084410988a4826f04dc0a4c00900161fa400c8317069a0cc415e891a826f00240058c3306861b3a04dc1011b35006e6df8e330302374a008c53709ae0c2a004c009002208cc00540118022228c3ff85730ad60d2c1a4801a801315cc2b5800901360d2c1a481491146006e09b85e50035052600480108137002411c40178022228a004c009046a002e4b4800b124100463a28962801308dc1a48901068a229c2bc85730012005c03c8011117e18e404d8f7111f2258c0328629190d026e2b585790012005c03c88a70ae615f408b914111b5004611b8349068a0d2c0a58149002229bc7b84011846e002400b8079068a0d244b6834b1202229c2bc857302960044283809b0c82212433d867f07c6186c63488ed02fe31c2424c84911ee338c0f28c9892db13d427b8f7091b7240447c88bf11b601940438c5c826f25b409b49bd85aa04da47bc8f71a1605fc6754999887a134c25949698e9224823f4c7e91bb1259e6418479806611e24aed06b25ed241634485f50d150a960ad890485430a94150830692b3052400f81a3110643240bb49518b4e33c24a2c56306e5247e36d8249055924760aa9028923308c47b740fb800e000c07d491783a62a7c1f04043808636e231ec40b0c79245639b891e837f00a40df46058a2e18123d3c1170f4d17562c185d4921f0e7c8f1490d810a4c1a485c02921850a1628d82849213134c48e44578a76115a483c31723fd081619882048c5b146c316489385ea224a1c0c2f1070123fe3078fa891ef00a466748ef805230a2476c02918c90a36194828c8da31b3436848e5864a407214ac337052922ae19b88aa91c3071496348d980524762468c0292061233619691b4918b0b4446248cb865a3d8a464c595238122ce0148ff691630ad4956489386062342402c2490d3d20060c181891b5d1ffe48389208fd3052c0a487319b6605f46e346cf9162006231ec20d01164b8230dc63d0d9d0ac62249120829f3d5c8d0414d9b960604709400b80162572040c31702960144117833325ba22c47f082b08037052c0a487308017053400584d70ffd002e3ff800b029a14dc45f80090292005c09b896d05d20c6419188f90e8e258c185894501024af4035801b12360aec72e8c7b035a393a00dc14b029e1b84155400b80161ffc15a88bf061a04dc168891b063a006c1a08225114d086e8b78550803704dc0a68537117e1f9c3f487790f02200421e86bb1ebe12cc06280df020d002e15a87ff026e0b4438d891b063a241c0a68537117e002400d830b0016086c06b861a900348244a8400b8af215cc2b5857d0a36002c316463d80ca019c476461b829e052483942a984f61c9c139414d85921ffc09b8573029615f40a7863d0d921bc4168896d05d20aa400d801101ee04dc4b6831912b214b447c88bf026e0c8c4b6831905d2052c004814d002e186c03c88a71caa088409887e51c8621f439e862503ca081c480463d8ffe04dc00d80110c7a03ec4ac91e51235086e47c821b128918f60a582d10c7a0aba3ffc74312d11d3e0c08c2e850b14dc26985508507019408e42538816200200cc01904a60ccc19a88e125d10066129833506621d3c14282e9029e052416a827504e61ffc402814b05061c5c00c47ff80223e6a142c57d04a60cc42b986e9100a0ccc19a8011003603d414287ff0296052444986cd01c23ae40be8ebe912723dc10588fe850b052c14286cd11b223fc0b580e11d750a160a58ef51d8a05ac07088c88507224c14282831d810a1614482851ddd224e78482851d892016129833112351d3e129833306620cd418d88f9121e236c48d890103320c3c08a823f0e9e1e5c3d688a68e2b1904343434788ba415a129c8f90e2a0d1c004801704a601e448788a7117e01940648c608e2b0d1c1788715100a15cc2b585e8900b0d1c158c14b02920ac467d8cc503023352158c14b02920ac44028cca8c37019445343478c36224c1a388f90012005c46580791165232e0a481b1035e36c2459c14b0292351c0d68db30306392a449c14d029e22cc183461b811e3dc4465861a912306146de488d82a63a8230dc315068e224c0a4814b003215e42b5814d2656186c33681ff111a22440a9820b1b61232e0478f71062a232c00d800901aa052c0a4821d11ca35f40be8d7e91970d1c0a58149117b37646d8817f1b8922ce0048011002e01e400048b1829a053c18b92dd25ae0c1a3b7c317001205340a48017046a246496e463d8296004400d814f01ee48a407d42818a3610f48e5871b0965094e004801b01a904de2b58009029a006c2be814f119a035409b86c50c7a0d2c1a4834505020c1c129890e8c7b04dc00d8009119a03540a581490c7a242c458876f1b0635f40bf8d7e8edf) (ReplayFast.packedGroup 6 0x236e9448b250c810b2e16588db176e2dd21b2c42106c90b2e46d82ca96872ca40448a8085970b2c1618b42976f0b1c5a04b919776404c5a5482185a220825c7c4c713ed2e0e27890cc91b70afc46d4b7b84820aca307c6170c1e007a02fc05f00312dc6210932e96bb37c46e681871c3d2d3601491bc8d5f027c3578e229693387c4878e0096670c8c196931291fb0cec47e4b31888612ca592c24b23292c8e2b186c49633462c47f4b17887a1b3c44b8b0986d64c9a02fc88300bd2c1e20e840b082e2ef257cc4450a762b9625c8ad99f3e441c7bf4abb802a11148904aa997b20d846024a95833a08c40e74a678af21fea528c9ff0e9627f2525cab10e962aba520c745155d28ae3a089fe942b1d144fe4a138e92275a4eec04b00310a6614c88c10ad607fa06dc00f0006036a4eccfcd09c926663c084e4815f0224057460785860324303496b8eee33824b3c0890a6615643138fa292cb242c10046998ef24682224c08b06220fda05fc699017e11224b1cbb316e1257e7bd824a82470c4409149578ace429a4a9c72f096e1cd24a6c93f1ff9252e7bd90ae924f158c0b241c183720704183431f863e01a40338a12863f2b940328a4a85cb27e40ab894b05ca0c7c1128bb4863f08a46068211166610a449c894c85cb249c09e8927176a27e40ab831f12a63034191894b0852147429c833b17e61d0c2a88c0f14ce12ec26c895712c62f445fe878d236e032c3c0808505ca04224abc53911362ff49048a6692a7249c3a38bb4924f27e40ab813b15522fcc04485590f361ddc4a9431f966627e418f895715510c7e5998927063e252c0ab89f90a72257c5338bf30116254c4b1c30d0eea1ddc3bc87eb24120d045fe82cb1136303a4afc7471819249e5da892715522ccc4fc89578f5a1e6c3bb808717e6254e8db8bd0929727e44a58bb5044a27e44a58bb517c6299c18691a10ef21f9c1918f8492972f8c4fc89271552252c533494d843a2be24a5c06717e6100c04486d091831cdc7e1456191820dd2096c12d0ac11d4609687508eaf04b43ab46cd8d9a2e0a4a3d09701ed24f64628688927308cc18b8615033a24ac343868b03a218d42cd85e89263100c056460d8bfe023c2ca8317120e06747ec80510c1a170c82c801f0e6e0a621aac31706a924ae2ad8233062e18540ce88a724ae1a2a493c13b02ad248e19d813890370cec08b8615063206741188ce50aba41441c080770ad645144a146d18aa6443405641579812055c3a48bb482af055c604428d845e206a0abc91113f2055c53389230466144c1468b5d230e1e3c40589030da20c5c0ce890724c22fcc15a8b91047e494c0a881d1039e17fc30a806119362f8a491c40b17e51b4657c8065051a2d747ea9186851b156c481415782ae04fa0cdc2350fed055e09689031666190c4fc8957066a299c2898923062e08d41a687f724c20ad45ae8b910422461c064816b047e1e243c7878d051a494c3e987b10f02066c0ab91490326043c26686d0924727e45338b3315f218f45f9491b810e0cac1088c00851705ac14549118e8a3032481c741181d23ee33f8d5291bb0d74789820491af15e447548d5826e1a2a469c5270802233e1d48fdb011a18bc8a148c1800e112244dc4d90615222e16e82ae90370b5491e47df82be448c4b34355846a49821a9c5a306dd04b6096888b0e8225aa1a7c6bb0c9104b6445834f12a6226c3a28965119e1e4c460811306a60d5444585130a4e1f7c8c38911062a0b5435d855b12060cb409688fb062606640908ce905cd04b64678793111623048c38911062a04b411a91f4869f2304445851302260d541a985270fc2206c263834e919f2304445851302260d541a9852709d90d3e065834e9137226c49148a9880a1502450c72d0bc2201400f489b8e92222a44bc6dd0db2007a445c12d12bd124629d8149027111560d0819f22410d3e1a783550a1e11521a8c22f0d5504b61a8813b12722374454832f02590d461a8892289130eb400f43518e860d421fdc53713310d461a884bb12d6136448d43f5806218fa096c12d081225321a8c9d906a20fd429c830b128d0d464ec83f506a2225c44d888b061614dc24488a086a30fd41aa835106a6234c49388cf12560c2c1908535201e022429b879b0f3224c43af875d01c60fec39d849091a70fd446a840912c6234c214830b1c3a14dc26188d691ab0fd449e88d5061614dc244894a93b31d1c4b249bd870e3ebc2b1800306e525b61b9862c92d3013c7d6448989861222096c8dd025a25324b1c321025924b62e5827c87eb24e445483f51181248600190ca825b022409643f588260fd2244c52f09123f5c984491b9182254c1a78355089f145c065844f241120861208ed88aaf208490343f5869e0d4c8d085190aad04b61a883530a660fd4096448986aa0d44071848889cb0b14087445b862a3fc222cc45909ca116a480c9010116021c5504901964a022453e48ed95761d244768aba8dcf395c37341bd837a22ca47ec60b027123e64f4840113e523de0f589fa91e704348e780b291db1d045dd48eb833a0bac12381d1123200bc00c428f992246b414748db85720aec5a448c5809621c245fce8f182522ee016926b01ad22d633c8f7c91570f3c95848a78c2a1732452c199041a489a451c5950bd1227624284811d91))) (q (q (ReplayFast.packedGroup 6 0x165414b92e30bd106f686a83350a7604e40778e5702e60c5c2f2841524c60d3446b853d085a2c1c0de482d8e8220b21b2c5e5082a14f41b284311bbe08a41088b3c837b25840de835a852f1b8c37282968d5f2a8c593808914fd179686a823516e214f42188415062e0d141a5806d0bca027493d91fd1f6614ec3578b4d20b632625a6cbcb192d1abe0dc8955169a03522f2c53d027e1abc86a83450a7a0d2c11a8b710862105429d8e57027203bc0b98c990b3637c42f285bf1c4e1c0465146afa1aa0d1429e834b046a10c409f823516e214ec72b813901de05cc9098fbb0d5e2d2424f8e1d0c77303470f41d9882a435418b81d923fa3284801863b0b7a3f84932463ba1aa10540ec91fd194214f418b883f200618ea639c525228d18ee04e853b085a441c8c185c518ce18ea416ca6d105a2d9a1b2c74106c9076663985bd03b2328446b90d5062e19040d081d103aa495465490d5066a4222654c381062e3fe41a64c738a7a31cc29e813f082a14f465090d5062e47d416c88d722a60cd465488d9112132a686a83350a7604e40778015082a14f4650831723ea0b6446b915307023fe4441815b1121329e7bb85c52049329619888c08a5314a4525474b8e962cf2651cb9b231e2cfa650d0d5046a027a294c5291942246c59f4ca18a521d2c48d8b3c990b0944757424982de09241ac8306976f08bc0ce8317176d31a60828d8891af023c3f6876d8bfe1db2124c24902e2235a62fc16f0af530a63518aa6852f0a5c614461d8a261872612c59523ad18ee805863a97970dfc8e69182964b159c5e547ff9cae46ec248418f9be21ffc0c78e1f0b8617a42cd8db90312377a0c7c18f1bbd18ee592863a900b110c371880488af405c49f845697fb0f440e94bc3882e10743a08bc2882b435418b853d082a0674146822f0666241c930813f022e14ec628894f0e422ae47ec857b10fe2b9609c863508d92ae63d28ae4929f0c5c0ce822f24c20a34199811718a214ec4a78ab8976f17345db81d0957314ec199857b12ba04e24a7c7a5129e12c234bc317033a0a34199811718a214ec1178c790f4a2b9425886dd20fe3de455c8c2503a2001c0b24415882a435418b853d0d2e1ca438e91f5046a027c219841b1c4e2c5639d8e228d2f105426a90d5062e14f434b823506aa47d416a8c9b0ade158c58a91530d122d765fe842c962b158c2b7853d162a10b45fe85c711222a7c0b28b5d25e247f403b8c6915dd2c56344868b0b8e18549588b1516922d7606c876f163608446c04697882a135429e8c5f0866106c5ae837f0cb62d2464286e126361cb476c88210d2e44ea642d17102e640cc3964b5d883614f42198b5c98bf105486a853d05a6317c219841b18ca45b40b9800d00064c6c1a1849098d3028c5664415990a435418b853d082a47d25dec08718d1005600a800724f61242482c43d0d1224142e3842a882b435416a8415062e3214930853d177a17842ef871f027e30be18b81170a760cd46178c9d990e12ca5dec2d5062e326c2b78563177a10f4650842d193a2ff2650c689193b171c215853b027d326e633842d0c2a1a0c3208565034207540e8807702c9320692b81d4920b1a2c482861b0d9e1caa20ad0d5062e321429e841523e91ffe6f881838306377a32dc53d0ffe2f5a20ac53d0866105222bd26b01e9105604f8c850a7a320420a88ff027e2c5c29d8bc108ae2f74098805f00ee258220ad0d51902106c18b8c8524c205ec16a835b082a2a7c877865a882b435418b8c8524c205ec20a8c6492bf1ccc4af873499334cc46dc4c85990a42221efc6dd07bd325e6dc8c97031a05fc77f4c979e56060477b4c938e8a300a642d0d518be0cd429d8235062e320421e8c85096e3f4c643d0eb095d321621e918d0a76045c39987350dba247436786bb0e720684612927b24fd320620d853d0866131c70e4c7b845217647874c79845e395c43f4c77845e067418b914f0b9931d66f08dd9020a360227dc4ef09f60f92639ce57027d253e883894e98e3159c2b785e698db37646f081031b3520fe098813e8cbb20fc25a46519e22192c7a586511e9d192e325865d1e9931a60448b2898cf1a24482864096f31c7c34544c7898e13345e74847908e312a448d2050c5622446d74acd959a354a58ac417083a2c548ed8b788307060c6e6495f8b4a225a43fc333062e3f642bd895f1ef63de4820887e92bf0ccc0ce92371fb2003c4af4c659bbe37340c28e1e8b4307542d081ce80e31cbc39985970d8a15bc0389129123d318634a8efa98bf0d2c86a4c5d9182183a628c50324e20c1a617c44324e230a68ca801e984b225c82491949547022c0438aa298470c4451d44498c5e1122607c23f01924a1a606c3a11c0101f6289807c98131d2460449d9819a131c4ec854098131d145dc4c01887a1354854455d8ad615724b2cb6f16d60d845b4455d8462067418c855d03a244dc341893f02b625925fec61511fe1a0c2ef801e97e70c647b34bf189e234525f3d0171fbd2c2635e8b0897bb10f4257804f20452f567dd8db8979b10f426a918c978313547e98b1789aa1b7458b4bbfa1ea074a20dc40b083610845e34bbd8ade158c36e86c50e552ede017900293833fa44ff491780ee245a4bec1192461017e02f8075003117be2f7897d01922702592c1a103a9) (ReplayFast.packedGroup 6 0x27a4575819903ce2e042248a9d066a0c3c5a982d50a5201fc52982bd02d6019472a430f80162bac4f4830f047e294c089879122ed112600a800b15d627a4106801717bd079e0cc832d0dc20b4c0f38a9d1db2294c11e811322ee0c4c3c841e786620664106832d022a1eb4043879b24421efc18781e716a6103e0b48204853f3384959877480e30d7406c40158f26005486a840f0802002c32d833500e20b544108529053d100620b88f8853f002c32d8527098e1504419877918fa27b44d140718016149c22486e105a601c425d8401053d103e200840e8cb7297450d88a51305112619681130cb611240cc8c7d062622943c48b87225e2d52224caf108922b1232dc1131346273c4e181990cb631f214fc5270a821fe441889c3053e2d52207c0150016135429e842d1c3a10ac2668bc9148a18f456f4401881e10045e44793802a4354005879314122a9453b863d13211e4e196811511a62bc452e819918fa0c4c3c487950fb21b4c8be823d170e037c19886e105a60ab227ec32d24ed005627e8741002a2fec4528b0089fb1d0429e800b1342260463e81130f121de43c9887d101a20cc4f7898f0a7627c429383a9080213b42a08437097613f24f7c125027d11661dc845893db27b4033860515ed27b68c78a0c935f01a450049718c0229da085c2c702150d961b28970933725ec63e899a929f253c03380691415253e66189708503189c53d412d8a6e0a02020c0410259252e56d8d648fff1ffc0bd4663880231ca1efc3df0bd5192e331864a92870c44607445b8662116a45ac59511692146194885092530c24611490580160b92475c22f2479239e2d1892885031364140412d8b7204b2472c2bd11c921fe1c08ff890a30394473476d8676250a2d9c3190b651da628985408d730c34529469788022eaa32dc31324e911e67dd847889fb0cb4317873d07e613be364915e88db032c5a3443393de18a44d7436598fa264a02fd1e70d72007a005d0d5001608bc18b805f0a7a11b4277926106ca04fc2198a5089df11b486a800b0a7a0ccc02f84ef114e04fc03b80750a76052424888fd145608bc18b8333069a253c3908af889df14f486a800b0cb601b4117831706660d340ce82d518a204fc34b8c7888db435402f876d08da0d54515446d80be28ac005876d21aa14f403683170666067402f855b18a211b43d284ef1f8a491463b8ffd009613f430d84b509aa1da227ec333045e067418b87fb03a243f418344ef866608bc29d8ab90c362eda236c00b0eda43542ad805f062e14f4036822f06660d340ce8fd90af648dc31a800d001e000c2368c77092213bc27e9053060e214488081d124661da23b6d0d5001608bc18b805f0eda4984528476da1aa002c29e806d00be2944117831706660d340ce82d518a221fc34b8fc5248a1db463b88c31ef2424a34bc333045e14ec34b8721157111b619982d518a211b483584b90e4212c2124c19d049121468c092368edb0ccc117819d062e17343fd894b118d1386047876d2629002e0059088885713344ef400ba1aa0cd4270823500160c5c1a682d500be28aa005c05f21aa002c270853d145608d418b8335069a14ec21e84d50856326c428871f17b910ae26a843d0ade158c2ef842b120a171c5ae485199363eb438f84ae8017017c0058a2b21aa138411a853d10a1002e29e800b027d1da62938b8f1322270c4fb8769139d002e02f80d9145643542708235062e0cd41a692610a52002c2f0871f0e52177c617400ba1aa0c5c270823524c20d3415a805f0bde4b9486a84e1046a26e44c189c3139e08fc0b5925300163a8a294d16d0a51211e4db808d13e120fe4db8fdb13e11ffe1bf9087053612d23a5cb230e59196e02f8a508a53395c8f787fe89c3017c50a44158dc649ba0c7cfbb18d6074202fd0d50a7a105400a818f00be0d9409f84338c2a1fec4538075066608bc0ce8317022e206c04a830711d6498a02fd089031e435400a89070a7610cc5db86130262025418b822f0666105429e8b0715b2460c82e8f5300be0142219c3331fb22b942bd405f8cde06748c88c6b1692017a0c7c53d21aa105400a822f0866106c0c74365920e0ccc7ec857b0b9211b452b813e837b211c619418f8bd6196c3a08c7b1829005600a8529037a105486a83170a7a027408b853b066a0d3441f8bcb031e18541c084210e9627b4872918306ca3d4c9518c25078e3d84270931093db435420a81bd0a52005404e853d0a760c5c41f818f0c2a1a0c88391830b8a329c3558c9a8e971a2c343835b220e4a8c8c1442188160a5e20e8bc8831f14f414b8421086608446ef405f8e822f6200ad0d5082a06f4294818f0c2a422418b853b066a395c09c801524c603bc02f80772001063e29481bd082a435429e8297042210842198e85031e2584043834300ee01d42488a4a8e2305d48a985c30d051086205842113d914a686a8235082a14f4219841b046a17ac2948c411886387c19a834b1be21c440c682bd058a2f646dc85d903722d8c22d8b968bcb2fdc3178b3a837b14f40de813e86cb12ec8a584ce852f1d2c59f41d98e822faa0dec1bd02620d9486a83170bca0cd41a6853b11ae076420a853d17960a5c5e1842d0d0e23641ad42978a7a10540de81310a760d9486a83170bca0cd41a688d703b2498c21686890d0e)) (q (ReplayFast.packedGroup 6 0x1f8c12941e98862258a074c0e903d20cd4293832d0e822294536898303360b543fb8a1b0412066414382e50982297414b862f0816022c57c4297865a2974317808b0f790a1e4108529231e28da0f4c7dd01d228ea0b4c6cb0daa2732090c53b022e12bc39c83ad1ec103a63ee829703b203a429285130226284c5158a15066a066c3fb820913460c4c0b48789106215dc09089f7018a2b1c4ed88a913bd05a60cc862f065a284c292887d0f760a1c39e81e9139e1b2420740e98c5e022c205863d0a4a144c5728af102d22b5c48284c104a620c441a887d0f02297c0748b7682d318bc196808b066a066c16a87f7041202c43b9887d0f761cf446686c902d205ac7df8aca95e31d0404581170a7a23b449a8335120a08d430a86ab195208445cd81970daa232a572c40b0a2614f43c88c091f4e241416a8315098247d41298209183d0a5e3ee89f30f9e2c045d5833503361fdc5788ae5041201943c78777052e02ca580c74117f5107620e917883370cd40cd4af989ce1d8a257c53b0d7613545e0843d162e1cac0778885095d2b96578917b14b92b6e36d924e8f7b40443de87c10ef21f8c8bd825314b92b1e35d923a8daf08fc19286d6957314d419786f50e791f568b391150d05039e11f816b1a6e039c3ea448987c23f041b58488950f37c46fa839f1bd918ee31d8a8695470bac7db463b8c760e741d18e04951f387c70e839b1c1d2a1e7818e1c94ff00d41b940f7809e03da1dac59d076a188253dcdf91c5a04146c84a67816e3fba04dcde101363602528c00301a9292e93c86d28b1f158c7bc907e8a5b14b42c74a0d83321b2c4654a0b92223eb2467c535119d2806007800325890a1e298862f10fa1eec14387d893db06947c049c7a0ca0aca4d0c5650bd126662f0856a853308d4270819d06660c5c14c8ca5129a231c14a863514cd0fce194853107e6297c39e837705ca1b2426b84ae88ef146c23b47598eb234da4c4c5e10c261a2a34cc6990fcd261636d82410d6643748ae91af017525664ac838693034ac47e5868a92d73f64463896a92eb090413d496ba48a31da4acc92f122125264a492da9223171c41bcf9f04010a7e370917d01be0fea147c28f145a0334524428f8192032c5a841d9851e076414f4511a22e4c820ecc74921120a3c28881d91749105e20b878883b30a3c0ec8a53066a066c2ad8b2115d627a431e8bde83b30a3c0ec45118a220a3c41b4903858a1fba479c0c909c920de52984c116a6461c3c680c9133120b64e38065158d15060d180188a230a3c00a8be2851f1f7414790d4882f208c7b4428f8e8a0a3c4168015122213042918a6b082e14442a088330ef231f47d34417851e29ac00a89110982148c3c88511062e285420b854100ce20dc41a87770f0202cc2d9820924c22e62416c41714291f3e3a28bf88f7f13043fc471396da0de45b4469781ca038c543420b8416483a2c7c0e50daa3da2200c2b51f490a3e34b87cf2112435400a82e50982148c19a858f051e1fdc10484011306286c51b841700d2039415e88f28b1f144438986ab0b1e0824200c4010a22150441988370ef21ddc63e89a300ce02ca389c5110e26163e4c1858f14351c4e28887bf0ef220cc38947cf802a1a5c49a89030982148c2888a2b0b1f105c2c74697802a422441687cf176a149c2608a3b0d2e2d2c4eb84170ed220d43c080e90b662dda34bc4c10d2e1fe23e7c355066a0b940cd828f8a221f3c20b89831386273c19486d501ca0a3a3e7c4c10a4615044ac88350f9e28da4acc4c10a4615043fc88350f9e2d12416c511002a14f4476823505ca28ac20b84c10a46150441a87810a7a23b43a0882d0d5616cc5cd47cf8f0216ca3acc79d110e297a389c4010a811c3e3a08b66842f085c10a89fc8d4b0c647c74691859e42ca331c2df05c516be07280e313110a2e192828a821306e42d740ed8632067438787a681d30ce4168824123260c6408b91950296439c07480ed01be3efc08480c522ba09cc35d891502b625647c7428b857a0a2a2d9c0e5264102d61ae80b5040910c65d986cb16e90c163658a8e810715fc18285b2802b435400a8083053f1d145f44015802a0a7c2ad8233010642244ba92bb0016294c5758b810e262d4a14fc1d901071004041853d086228540058fa700d2187c03f8e65053e1122041c08321a909663a48ad68107020c84480150a4e09644c18663099a2912331c5110b1f15044b5883684b308cc29e8c7d0f12203412c80850b1e327c33185ff0c4a480a12ccc7d0f1a1e043c78777046609642ad89750676295c06f8ce1139e270c06482b9020d163e63e878f0eee33844f9425994560a7c2d04083a112005429387410466002c2888af114362c044d183a90226019c4ba855b0f7e18745658ac50f121e3c3c680c906220ae411f87f90fc2202c3e7825924a61334041858f0d221a943ac8b8c92eb0b4c930896f85d63b6249ac741160123e64b7806b1309234e4ba80691419092601482488b670b442d946c7858a1b1a452c74514d51efe6488c7d158916863a08a6c8533067454a93150b4200a414c47918e821d1460a4015802a1e4459047938e8a2cf23c8c0151372105c0058abf053e289a32dc741167d005695d801488931804535430f81c20afc49a41e786261fba00ac00b002a0cb43a090d517d6) (q (ReplayFast.packedGroup 6 0x26720c8c19d045e0c5c2e6931518b903060ce822f12d501f65a180158116021c552400ba1aa002c03e8015034101f600580150e1e06440ec909904a6045c03e8a3104b2102c2928335158a241c45380c100c218745ad4335802a09640c8840b0b0a28c212cc01516a9094e00a8a848323270c00ac53d02860054452909914820cd48c3878d0f0203242898015142a0b1427281070a7e130406f82e5120a295c7d380850ed1005600a85b104b200542188a13081614943ee401584b210840c882e5120a005412680d904a61a342938a63019a1f746be83fd2535094e95a865b0f1a1e0426388f283cf0b4c930896f027d064629e825303220ccc0f3813f022e08cc0ce8355062e11fc12c824d09b6076430a87fb19021a0c60383070e561a6c8d5442184b2260c4fb83110856240a20ec0651051094e12c86ad0a1e28ac26780cd09ca1e0441a825285174aa42428d9684b30964482841d0516284a20ec9050322093429e890700da10740ec80c186aa0c5c1998231033a229c30a851f125601dc1e887fb180e0c1c060825f08f510762108a2a84b3107450986bd04b245ec032878f0eee14442d8441d8322093411981e705ca10742d0898309aa1a343ef8dbb1b62133410e8a0e883b461c3c7878d0eee1e0420e80c915be1334272441d8a520194288841d179114a6293842b0b751446205917883cf079c3df8a5d143611fc0c8823312b229141bc8233043a3772129c2531601079e4c181e70a2110862d084210a2113f654c847d8ab22f22145c6bd0a22102c2d8419183224352105c20b0f1d0a1e36980e123b906461458a2721120a1c172828b120a18f43888335049a1a34162821108fa14a451b816b032230ac27e87ae88fb03c4169847d222636ca145d089050e0b9448287110516461c3c687810f1e1ddc55f80650192139429f91788517461c19a80c90f1a1e043c78777058a084427281070a7e037c8e480b0850f1efc513863d0f7e13041438355051628da143c7bf09821c4450d828714b913f627e8a1a8cb745dc0678af68c7b1c442d0865b0f7e241449a863d16011efe8c3878d0f02032426084e48e2310ac29389830b77079c3fc45238b7626e20cfc1d103a616a40cf803107a201ea145c23f01ca0a2a288c5230f7d0a2e288828a8d831c44360430984623dfa160c309058233323a5c387227a15bc3a540e79412039c51b42b785d64c32073c2b70656039a236c46d101303240668a388d1b286c0a98a3085031a341408a7c825f2e9c5d18b6f175a0ea409747e38a66207a306c5172401092e336860c8183030412547dd8a1e27623e7c11915750a0634682808d83234c519455f8abe396c0d78e528abf3bb42af8f168b3b167436047c18316387a275c809103a13aa3dec153150908b650c822c8f770eb482a4433886618bc31389b48bfb224c2fe47938062456a3c8c9af255629c23c3c45d05251da610e885a8ec7011c9264749a59a17a23a2c2fb1f551c46033882c88631d245d8441b82e22dea005c00b2111105e1ab92488243089c10f89968017093421881210016206c0ec400b8242002c1268431051a3022090c1d90836002c12684310e22156c50982590b620484292840b05ca130435e84170ed11c4650a8fa7114a1f3c8bd806508163f5220dc53d0836050a35ec7491475106e005824d0862156c20d85250f9d16c63a48baa883722946498a151f4e019420d861c87af4b6c4a483d70b6115067188da5090e3842248d29d1bc1117e2789156880b1c8c13c4203840207f42de889281bb4b3486d400b849a10c429e800b0f2223b411984c103b228ac35585a110361c4449a87450b65030e2a0923680730694101400b85ca435412684310f2208cc18a833b022e14f429d80150016147c7d286ab080a025409880c30c16034c3a0836d1f221af435a826104da15ac8208039003e037434488851ea6460a06ec2330676045c1e383d508be037418191c4880b147c29d833b022e295c07792370606068c7b0849101a60db47c886bd0d6a09b42b5803904020f1c81e868883cf10144f9400ba1aa1e44126843100160c547d282b5126a168435684cf03cd1d466ee80a31a991d1688f917a8b17162c2f88c110c051d0621e8f988de3159c2b186f0838300a40e092488e231d045cd46ad8e823012202c40513bd1a36317868c8d3b1a1c34485df026d0a1e196862f050d1a363148aa08be70b4493345bb811a021c4f944ed8c8216f434544af94ee01944c8443180fa4222074c84b0c8901f603e80e90f25105e412917a80fb03a420b8b0303b2196c29e819b00fa055c4dc8a27157e144c260917b0ef220cc1298b2880fb066c0908b2f1372289c55f8b290a4e0c4c205807c882f03a43ee8b12881f15bc741424b8d3a092a0a3c06700ca2b02074c14701d21c3a0a3c0e9028e06863a28b64828f1f740748b4b081e08d41aa833503b218543888905062e0d34005811716aa270c0458211028e48143418aef24f647f449388da828f18541d981a90c861784392871f0bbe1ca4640838705f6068400f868d1ffe4ad40a3440f81d22d544e18ac50c7a28c214bc417240d051e26085231e2e3bc467a8f0b1e36051c2dd85890aaa2134429875110d217cc356843909da1f843c3883104a616cc5c34287841a0664292808b081640443b187c109ce) (ReplayFast.packedGroup 6 0x194432586650cbe3c720d0c1a113a1020631f85a3010211841d6837281d3090419880e88d23453c28844cd8e7e02e2194c3150d210b9e19482e715610ca65b38c0514da0c4490387890f2a15645fd42c18f2a1f9416042e7827620c205cc0b902850a4611284cc80d32414034870e847f14b43eb8290817302e43df419980c2019c032881f0e22185411a81d2817318f405c83070e9608fc40d83110192044c194819904b21b5c1738f5b023a47b40308065103e229c38846d781720c1c3a5863d0332212c40d81970cb61b5c03287b9062e1c4236bc1970c7a1d2c18880c9023a1b943c7815110161b5c3ecc1530e211b5e18b883303a2207c2ff83c083330ca415c823f10360c4406480b903321c4411a83170dae065c3dc811d0dca1e240a8880d1066207c7c9865a8f731c44030806703aa20a440f46d7862208fc19481990e22044c17386d71eb6054408e91ed00c2469c40f4199822601940cc87b88f6f3e1c4a14115864e04543ec81970f6d239e19c82af055604c442440b9817227f21dfc3a908060efa469ca8f11a6239c708497f9f563eb24bdc0e301ca2a2a4bcc73f15611a8e53686a314c5033606480cd14c51a4e2b3869292ef07f44f6820091c7147c4714971858a25c24bac40f203125c616687688fbf0cdc4e3469b819a12fc272406980d21f7c035869a80d301a403286ac92df2bd40a98b5892db34fc0808d4092d7253c4b649639f6a1caa404c9fd0e8e275a236c46d101228a24a7c62d006a3d7a44fcb650192227a4a4c6590c9a38ea49dc421173d24d639f89fc9257188c06c85ef13823ac2493ce111bde040c6d040bd89a6242405e914a921f20b46f78df3072637b23c5c0cb0f15241603380691435240e0b58b0a91ef38cc32f8e1e91eb03e454483dc91e735c46b181811ac1239e46983991c51236e6dc8b351b99234e54783a3072e384a445cb7b1115233618c8974919709ec12082da918711a4533489d9b6e06347094455913a3ca20ebc2e903ad044622a8b49121e0442460cd851b120e7c6c648bf85920b3415e8b7484e709cc15482da9153189c59347cf8c52189c58e4455969238141c88e1286030c0422a42a1854245a215fc563259d0a1e15f828681eb10f407a90171f361f3c23a856506e5181e1868606914b0c7467c489f96ca033453046cd8d763d7a365c6cb0d9921a69588bbe90a72bcc2648adc825714d419791dd02551d862628760882f0cc416983150482237420b90e6909709641198767817218f2372c0c9245a1b92360c0b315d2047226dc94f00ca287a258c563248511266d48df701fe363a1eecd9d1b4a04146bd435989b62ac217ec97115390bbe50b8449149d057607180e5151903f6214868a80db01b41778333069a01b404785ff06020464177833305fa138498a81d100ee0d6446180470092012c07e8351051a05745c5808f0bfe0f741e884b10d16023c27fcc4907ce3152258c4ff0a0a3f8c2de87670ad612c437590dc87bb023c2ff850909ee0f74409885285fb046c08b809900da4c04011406d845e08cc83b8f8303de08bc119884b066601b436082ef05fa011c500893b0de21bac35d90da8d8321a428484f71f7e023c2ff8a6f19060f944ad8c35182e0af4360486985de0bf4973406d909608bc17782fd113e21a47c18a0109a601b2434c4ff0a0a23d4258484b846607bc1179077109503f607e886900060d62000c00106b21d9618082ef011e17fc3b2486981fa3224429cc49185a0614618484b94de4454559483785fe00a413948359cea0d2c7394833862e08d48d146e5847e0324934421984321c3232bc5990b3e1a2a325c64b0ca2195c3348f508837186c598857883db0cdc372841a8017002c0f64831801622fa416c00b16e5206600588189053002c7c648258016304a40fc00b17c9206e0058a688ff3002c5ed47df8016278a3a6c00b0e991f760058b928f7f002c5ca47af80162ffa3c5c00b16ad1da60058b5e8e97002c5b0471180162bf2387c00b15cd1af60058afa8d5b002c52646a9801628ba34dc00b12fd109e00584268cb7002c5fa463d801627ea30ec00b166d16ee0058aaa8b63002c5e945a18ffa0f0c473428386260a0a2c2c61f189914fe50e8f93146514f651d8067174914a6078813c8a4f14a44bb852712f114a62948a3d0812291a294c413080628fa210c74317b1102e20584208a4f104c1ff897a844717fc309808f0445122e258909b0965072e24581cb0df64a32187c4cb061d116655c84588a4b16548494523a1fe353a28fc7370e72007a289c2c9057a2712109c30d0f164822107c213041e2752288c2e9217907763ca81dc8a1f0e1c89e85c10e65136e6148a8489ab0f4487f44cf84fa20da266c00b15a608744e944c79be2029c6b344c18cda320223dcedd003d085e10b89b8825f2e745d38089025d10c64ef89f313ee27a41b084bd06f23cca215c3791e51108660a87471775102e39f874317710cd61c385c10e950c263a18b66860f002c47b41eb801607aa152c00b0d5109660058b388173002c05c42538332232a076c19d063203b415281ce80eb1fec08b8337033a0c5c2e6830700ee01d4123860b18be0062124c62713d5088e0ce8337118215ac118819d066e23041848171049215e40e840159322005454041d9977a148a0d0c22b0446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec03c81be818700f437581691bf900f6061823305b622fc075863d08520cec29d8a5701de045c0ed8d671be200f44f883eb07da37bc8c88df8807b37c410480df0c860ecc8ef85db04ae1e0c6fa8d490f6219d48758055032637e46f7803d07d22062075c33b018608cc16d853b14ae045c0758429047a37c416d840908522fec12bcc370bb613446fa8df321d6125c82b81b2847b10a48fb41bf814a35220d9cdf122ea37b2075c6430171030e06182db05b204ec18340c38676295c920819d05da030c214863d03d625c46ec8fa50521030e19d8a572482067417682fb01d603bc0618a0b036604ec11e82cb032e06fa11ec23d02221d2414282be847b320c74341bf9256242494a894e836718f40f58971032f131c6ec419191a6016208ac65706e90446088805882170f5c02c410986c20162079c48f09d2123202ec05d13b9033e22e8bf081070b146a4405980b2020c5cf40bd8c2a10a481540598b6204ec02c8a9901e616c4522810917b2065c1888c91019e03241638519179e04745e2806113be0a0c56f831703662c6c199822f033a17343f681cf02a206fc11e82570f961f4408a878516fa042c0c885371f5602f20d9c9df01e629140cb8c910a322f140678bcf09c6139c0848bd9058e032454c85b10656021c8a8928d0f362f443af84d30a6e0a1418583fd17ae48545e4419780b22d3a084c059169e03cc5228311019204740848adf00ca277a084c0f3148a32445e484e715320c5c0848b7d06aa49845eb822f0c4e277c58d840d0fc5042652287191531016602c8a9913be2f3c0798a45240e0b842bb8adf019647b45e2810916fa0b7c2d885350da61e643ae852d17a20c3c5ec828d00222c6c3048bd682130d4458d86ab041208d45eb92171791016618a85b107f2090416786ab13be04245e280590d7613643978735235e09d436f86db11be1fd43e3848880b32a641fc86ab13be0b3c120831501e629145ec8059065209d4062846b05062b7c5e4822f046a022404e85eb1d1901665ec83f90d56065c014802f038601e408d805908b5065e1fc86ab13be29140cb806508fa2b7a0cbc3f9005205443558209059e291423e8adf0626105422d819703661ecc3ca855d058111f611a82c082130b3c18a80f3148a31f48f6806715be03140848329069e20dc22d81c317b210561668c6e87f329140798415018a2a645be83270b6214d4369879b0f3a1d7c443847d0a6e134c21e828507fa277c8f68bc506162f245eb80890c4e0fe4277873c88fb2df454c86d30f321e0418a8bd10eb21b5427e82d517923d643138b1b1f4a2f5a20aca9916fa16c423e82e51a6e1e643c0841509fb2df45ec84c50b6511f62d88f5f0d762f64269851b087a11d47af853709fa41142e5847d229513f6269851b087a11d429b83fb08fb405c328830b0581108626985371eee1b5a20ac51b0d760b541a784d9239623d2079c421082a03cc5ec87890f2a0b042ae8a9905be1f5c4ef442181e62f643c68781148a2f3c06584cb2439105609d85b081e716c43c487950f5a108417285b109ae105418a82d508fa2df437082410e6608141ae92cd0b8603cc7e3855b0bcd10562d8841502762a0a23ec47d0b6110863c4879505ca10843698b7c884316c426b82d30dc21ccc397859708421aac102835d0b8644a411985e688431b842d887890f2a45f406f83fb0f8510563c48795082a10840b382e4884310842d8410b8b6229145e884c50216038c21044158b6210545be847d8f121e5423e44158b6214dc27e824d0ab20b4c26b86e10e5e1ccc2cb84150a3a1a642808505087a4a0a20ac4d705a61b84399872f0b2e0cc4126843b09ae1b84399872f0b2e1054362842f050915665ec85b1027613f42ac873f152d156627e85590e7e2f1a2acc4fd0f121e542ac89348d330b4c3708c9d0e6513f627e85b1049a1e343c087890f2a1a643b78bcf0f7e2f4409d8a9922fa037c3e18bd9099613923e1c53705a6135c37084b3036e2e0c28288f88f7f1e243ca85b10f5b059c21046998b62291418887890f2a04ec2aeca990b622914197816717a214dc269830b0f7d13f63c487950b622df423ec13b0da62a62210c13b15310f0603383c0864749b493942c18e7e2f5a110cce523ce1572041c42101062b7c4ef8323059208843f2879509fa277c0418adf06460b2411087e70ef21d1c5eb85b10a7229142d88c7d184e2f1444d8bce8107291418685b101062a6429c833d12761d1c5eb89df06460894164894306821a645e2408393be0c8c0418b1b042a1eb43ca87e50f863e12041ca450e8e0cf45eb823112760b045a7808316fa277c18688a50fca1e5423e46078c2a03f2160c6071532277c1918bc90582466a303c9df0e8e0c8c2d8833d0a722f5c49d82c3148a181c4a1c9df064616c444d8bcf044a084a303cbc500ce089430348f98e5e3184399479386de0dd43c9830a89e313c476d421b8a6e086a073ca2701ce28c23e2c973120a28b20a3c1470f890ac61c3856f0ada0ac2453c79111f2262a419cdd7090a3662414c9051492019457142b19f5e003400782b0903f0af45a0478b82e208da354c2c51375002e005878b0d511f5e8078bc88f7f2f1454c89df234a2f223dcd0f51d0d1b9638f84b28daf24245ee909480730ec42fc80388ca30dcc91183708c97) (ReplayFast.packedGroup 6 0x54c162834b1d6d082e6fa8df107460e7c6f984691bd902ae11a87111096206c032820a810708d4055807f05060d2c482808305810a0e11a80ab120a01fc1418c831a9608cc1a58d4909c619fc2a78d5307423542271cd4b1a9e0edc6aa867b1aa604440c3837f1a890a0e14182350156241403f8d428863104c6a74283846a02ac482807f0696104c6a48d4f031a23ea055c23509c610c414180ab0f2214cc184891a81570a0c21884e30116082405587730f2a3f6c54e4283846a138c09d82828863138c11a82090ff22b84523831300ca10c409d8a9a85071c3c03486ad04170c4c16080c902a6082c14144e384662c8222bc3130863021c05589250ee6138c38541d582ce08d4119843103aa2afa218c233046a286c29a832f14420224184801c83ab1e6c3bb81250412019400a80aa83370e746f9415b873a38aa05ec2d5046a1fdc17991930ab60c5c18380bd09b2152c2a787b902b6066c0ea868908621acc004811088630b5418b830709b21ee426b854f04ee1cb491f85c51f2e04420eac7230e3a177c13b91af0af202ec86e419b85e6144434588bb0e4609da0adc6070c2a3d542ef8714817b0c1c2ad835505aa08d43fb82f323260bd40cd831702b644cc28880bd0a361aec39a872f0bbe07544b5925d256d07562148011204e1a1a05ec7b9017a115a0adc6150c66056c35d90f908ae073a0adc6330c2a446c39a867913ca0c1c3dc80bd08ae07540e7863302b643e406b87350e5e459430d867912c20b9498f84308c6709dc18886b30c6603e222bc45711760c42319c61b23d215e22aec6330ab918a626487ee8c27171c98144978322119c08840598212016424b88028c1316cc2e78c0a8c07173c4fe45d98b6617622edc0670112100c05687730eea1e543bc8663201d05b628d816c88eb14dc23a914a8bb3173c556420f87f2083c4d445d7961a08444e843a585ea0ba43484059874a01622e7c5d900b10e861d080588827104c02c4407880e01621ffc3ff00b113462688058883f107c02c439f873e0162261c4c300b112f625e805887370e6c02c4399873201621cbc39700b10e561ca805887270e4c02c4391872201621bec37d00b10dee1bd805887470e8c02c45b38bb601622d8c5d700b116ae168898481d30b3c074430186060c022c0c675013d14f629e89d68a4b43fc434420f8422083a253c66d0a4902fe25380be8aef147c489455d8a3e23a22acc74317d514ae3a18b3e8a2b1d0c5fd44fda63e0cb2277c59914fd13ae0078a5089d30d5c36144758a3614dc1fd843d1ebe172c23a8fad0006020200ac1d900290e761ce805884b7096c6f844e7a04610f464344e5a59a434a264c4c900b1137e36c8b3089b7252471a86471c6513360bf8dc2898f359c6b0817f1ac512ae02c84130992387224bc51509d5123e295805885fb0bf4557448d89b6241455b447d862a03742cb82bf0bd1111e342864b13f9111601e813c87171294255829286230c441c543dd814e357a188c31107b910ae08891070d11051e0a387c487f308941fc4415890e3672208c21d044a2b3a204c6af108e263a1fcc22904222c3a1fbc5050a02415425282b287af18a4454438b87ba37cc0808d8286f338746c481011b450d862e785c3022106ce0d9805885030a0407187aa86a338b46c881011b550cb631d80588657104402c431181fe040c6c5429580b2230443888ac84b738740818da284b3040c6d5422380523eec87a819987863d820a8c6430ecd04fe1bc805881ab0874388407586aa209409f807504b207ac1aa89710cb60cb416080c90c5e14c406a815111021dfc39e86ff09c9054618887790f9a047412d81510331035638386f509ca497c39e4075822e0d5411a831706620b0406481eb033a32944b8807501aa07460ce86130446024c45c40d5833a0c5c2e687fb03a22edc936802f052a03546c140758c2a01d2184c40900b10b2e298808b042218bc91382e107ed0b060f5874a854b0cec7d5897f12b209f48f842918192032c561416982d227e211ec0cd061103ae30880eb026d00f601e805883d31bac6fe822503d106fe19d87a5248103ae28f9292807b00f4075813b05b504d62c081351ca206b47304135835606bc77440eb8c7a00f40f582d881873244064920a807b00f4061813b117d030e31e81eb099a1f7415c8768807b03ac061803d026a06fc09d8dd9047a095e4ff874313ad08f604a8c371be202a46a4823d03662214543423d8126025419d81170062415c8dc801915b211142208447071616642b041bf837e1bac1528dfc837f00f404a80c301d604d411e81bf071604c42cc85e90b7e460a0dfc095037d08f60d981bf910a3e7c95240eb8c8610a405c40c3807a030c04a888504660b6c45f81ef046223b42148a871906484a061c0c30a7608cc16d88bf007a23b4214830b03660e2c14281310cf616641ba8b2b0062117c25c40c38466030c21488ec818708c4119803d012a3ebc45f82db0dd60b940fb86430766076c0d9838b190619ec2cc8df91bee17a46d985f10b561634301884d10b218c439d842a807b190c01e813b017100f645f803d01d60b9416d80c281d700f4075895905b6065c21484df1bb2243c14883d1079e064e2b881d281d700f4172833b046222fc16d80c30986359c6f984df0a7210a409c8df1203e)) (q (ReplayFast.packedGroup 6 0x111410484290d16115e214819703f6082419f92cb08ae004407c82e5044a1a5c6ce4457a0ea004455a84290a720254185889b10ba46e414a872304f2089423641fb84120cfc21481fb05ae4b2c30a89170702065c22b813d0a7237c46f78c35072e0e641c88df31bea37b41a3903883f710a410486071dbe16f40fd85e905b623220fdc20908523b7c30385bd032e2624112855d00de07ea2aec01105ca130c2148197067e21042ae80e504222c122aecd9d0e5236920fdc1fb0ab90f7634e899907b9120e34f801e884b1324325441b858a207a1eec42b0d12195c2b541978db206fc10481970d1608240538e1f12c20734212419784121af41ee8729032e0cfe19f82bd16ed0f760df82090d7a178436186d9014e258494e841b0b8a00c41b9801106160b9498f85391c1e03e424183dc8b8b4a7436182090db2029c4b08e0120560e4c70784c320d60b9436b828503be171449f8a0a8837177c104866d07b638041c98e0f20d613f487582010a6e106c55a46c384121b0a367c6cf1ebd1b661128d6d06122eaa36bcd63014e37320dfc3f908b6067409e8209067606fc09c85390d870c1c36143dd87ba368a361c82d05ae065a35ec2db117e065a357c22504222c42356cd510746354a348cf530e3e2c92346ce390d0b0e8470646639c120e8471a465b872a3842325c1091c0518ee6ff83a11c2518ce6a58d4d0726354230ece270baf0e5c70d45c5895e04241128b0a8b7738341c88e1a87b3016c1ec453b9c1638641c88e2489f700c41e8900289c708945c844af844a175a02ec51b087a452c02e850a88fb08a4108821d1579116e1128229043a2b5221ace1b1c620f4e1c98e0c877308945b7422d844a08a45d74199845a4c7c11683b9086a13446d890eb0332026c2e08fad000640e46ed85931f3e37148758d9b001e43941e9845b1bd611f48168de888b737146b2871f1efa19cc6f3820103ca1874596842902122c7a1e9c5c11f5a000c81c8ddb0b263e7c6e290eb1b3630cc61885650b2e37a4226845b08fa0f4c6f5447d889a0a242dc868f0df232f4437445b9bca376c6128d47077a06c45718af509f6466437243d38b823eb4001800d07b241541e9807a87b30f1c1d84199845a0ee426885c11f3e43ac8728c3118660f6438f84a90332116c23e8e57027241141a1862d11d911f68728c33186217047d6800d1f3e11f482a851b085911f66b28fcf0402102222dc43d20324c9a0ccc19910d90f666b28fd307f61d9c0a880b90b7619cc73c81d8877310d411684550b321c0c618845b077200c41ec90df06ea0dcc21e83cb0a16415429d828521d61d9c0a88687220e359405c85bb0fbe076222dd31f04590ee622a83b9050a14dc8508fca87731d9c1dc8457a20e1a1a21ac22d0b8217fc2ca808f0e060fbc98f845507b610d222acddf073a376a21ac41704fa0ee220bc28509e214dc14992b0845b13441dd8ddd0726376c8788d47045a19e445583cf082e22d46f58481086a24245f08a6500ce27e220bc3931bb60eec45586790e3e37ac240876712120b92116cddd07760e4c6ed90f10b3213446d88de503a608b438f8deb10261cec6f3422d8726376c8788d47036217ac35e90f11a8e10a411643bb9bbe0e5c6ee43b992c218f21c6c5371ec10ae6001837485070b342f585b31be9094e32986650cbe3d420f0c25303c2078c0ef8ebc83c339b40f08e7084a73aec76181e51cdd08d63f482351e4a121c797423589061152119c30913f9069e261854082eb13648ac415382a605d470083bb1c0d05d61dc83bd1c41054e6aa8d4f076e352a0a0ce1f0776354a073c991010f04ec31e4017810618f409d8991010608241198235137227cc00b89a28107039c041823303b1020e04380ab0282020c214834b050a004409d8233013a35b46b3830902ea054c6bb4175a46a3b8c6bc81750e02358c5c2816b164d054e04e8d6d06121c245fd40878282039c0438235046608240a98a31158a2c0c032845682a702ac04184290a3a14dc2a8834b06920a1400882350466090450082bf0f7211f4074838d02210506055813b01ce0b94071814101f2054a0a0c14105ca039c07180ab02a704ec119809d1abd050604180ab085204ec11a823303aa0d241a5883b0282054c28381a708b60a8494d84c682a7020c05584290696147411a815307c619ec8e841d586ae4c044a340e7815608cc073813b00f9039e04180ab085204ec11a820901ce0b941428aa714ee282455285170612216a073c0ab027608cc0438235041211fc0738a85154a2a0453b82530d921b5420b8a9081cf08240734153990640840e68f8a81cf2a0453b8ab1141a2a92043c083046a02ac214824d253604ec1198209010e29dc16287bd013a005441a4087849a021c0418235015610a494d813b0466027400a80e705ca0a1431180d91ac235dc12a8d5c81cf038c64a87990f020ae43b08a6c810f08d404180ab027610a4073801105ca093494d8153010e07520a9c24d141229dc2578a910192054c16282d31d3e210c7274087846608d404180ab08520044172824d25360824071928b010e1e643c082b914361a3414182c5107620d215cc0c9058a041a073c083015604ec0088429046a093494d823304fe03e417282b9049a039a15cc2b901ca0324271852f064e4892271ca770507) (ReplayFast.packedGroup 6 0x373c71687a91aa10f561f08f8b0962255c1d6838707aa007a202c7290809148e3a38aae89c7042c43d8474897b44f4851910f1cf112be3498b2a89570e7c710447b8d4628c223ace331c2a0e6c715446d8a6e41ac4ae858688b7116c31d8e1088b70e6c1ca8e0288af38ac70383a11c65115670a8e2b0726381a222d1bf04f23b8c2f442ef9b7200ac70042918aca0dac1d8428f85de286c3008a52847b2d6c0658a30830b0a4450d408381060dbc2d185a7051e17bc2098e250a4636e403382551461020e1b785a30b4e3f2c00580831b7a38dc12a854f1c5213245ad40838016153c1b785a300164ac42a3856306e2000c87f85a71f960a3c7d6842f0bde0614041813d08da08f439a872b088a24146a8839b1a99111611881d705ae47f43da4185a5623f2c292818482830504719444188aa3782216c6e110c510ae322838f0409108616886bb2509054606482c081e704fc26180f2821b130c08640b982a202e2208c8ef0fe630ca1eac59502210ee61178333033a0c5c7ec88c700da49147b781cf116645321c0c3c308dd0cfe2b0918a85c70c5c93042678726376a122ce9b0cca3a5211fc3e907d63a4206ac6430172206c03a80d4845b15e423d4221866603020fdc53709ae3c620f4c13d0327064c0a141d189860b920c9c21d044a2b5c1148225037e00f419c8117041206745dc81d1175628ec5a582c5125203240f481fb05c604745d280610852064c1f041fb94762eac5a580c90a720ce43c7878d0eee1e0408781070976037c09c808506162e9429e893083d317fc30a8ba505c644941e041d1907a0c6482881d1070106fe11282111625067e261813f1c21065e09f83091c1d04be2a7831081d7093c75a407782fa370a02bc7a7027900f6104833f007a01dc0cb805701d64b2c6f890ff1bda0e7c1c88df521ca37ba075c12f082603aa097c03d044a2e92075c2db00ae01dc01e8225176212ac08487291c021f045ea405780ae03ac18382d681d701dc01e833f1be2104c18487f880af01dc0cb803d067e082407582db259637c402b841f0826414c5f4812f09a6067c6f6842b118a0e446f7419f8cae4bea097c2db0f4a0c42075c077032e00f419f84d901d60b5c6f88df3083e104c1d1839717d237d46f785df04f903ae03b8197007a0cfc10486bb01d648e496540eb89b201dc01e92a1037e0a141724077807a03ac16d8077025e136416b92a1033e0b940dfc4c304124b0c1b1906b207a1c7c0d3419f89b24a8435d851b04121b3421e8c0112d613bc133911d033e116c20881858d0624144d5412f844a04bc03b803d0412061422d8525037e153c21241bf84522fa20c2c12f03d203ac16d8077007a08240df8ab50a4a061426b87ff084a373c4818b6a830b06fc09781e901d60b94104803d156a149416d833f030a44f4887821123ca2c120dfc0eb05b604bc0f4803d067e08240df82e512b206147dd8fcb25620dc43418003235222420c2c185027e1c4c5d08109084a1b543908e0c830b38446ff872912ca384c0c2823e837f01dc07582db025e07a416b803d0412135c8f381fb19ca06fc2b58e1120d6080487292f283f70824208842509aa3eec7e592b126224bbc4398682837f14946728e030ad60e547168e290e761a44718412f83d203ac16d82d700ee0ff401e8209045a12bc1dc8225043a2b44292812f09ae06fc9798e031c5241ac32d412f833a2e9c172812f12b2039409f8aa71b4230fc29c81fb0f4e011c84741e9844a03ac16d803d099208b426182e505ae479c2578209043a2b442928ce50ad606fc33186830e76186c34641bf91ae19e411040eb80ee00f419f82090a9e37cc264842f01d612bc112821d15a214946f68393074237bc6fa906b01db4394339820081d701dc01e854f0a9a0cfc6f984d109860b942178209087a03b435780eb12d618b488e85670b32108434140eb81da153c10481bf0b4603aa0dfcdf31bda0e4c1d08def1bea4394488906281db153c6f985470a9a024c35b80eb1bda0e846fa871709cd03ae2a3854d0a9e30dc10488d706e620bc01a80031a9211d407a80a30262359a049c735239613bc3164077885a00f60a18077007a102a03bc13d01d600f422d83f9033a147410481170a720cec15281fb012602540df807701da0b5c2a789530b4207a408541fb8676490409c41bf807a0fe4075820908b606741528539022e147419f8093012a182c0df80ed05ae153c3d289530eaa1684172810b096e08d20dfc03d07f2182c075820908b60674152833b0a72045c28e833f078e0f541c0914512fa142c16b854f0f4a0b942208235045a12dc25e92d081d700f422d83f9033a0cfc10481bf027a024c19d8095054a07ec03b819d0b1e07a407541fba59603b416b41e9a25642d47bf40eb8322044426c8374807b0824214819701d6441c01e8011127900f6214819701d6012c10481fb156a0cfc16d92cb00ae00f404c40eb83f610a40cb851d067e082422285ff0c22023c12282db03d24b2c29b83db079a0734075856f050a1afc42e853b04f2138a122c20903f62ad4214819707ba111419f824525960f6c22b842a848b065c2b7905904120b5c12286b30aba044464188908abb1ca434884f10d3d11160fd8ab50852065c104844505ae0b6c5bc868b07ba178439492b90f2640aa222c1fb156a))) (q (q (ReplayFast.packedGroup 6 0x160476e40398072273c01d85ef05a618f44f4813b0c7a14644c889f70d6627e429b84d70dc2270c39787332632165c362878903ba137a01dc03b0c7a0c5409d80590b5601344fc89910d6627da026c63d062a090419882d509ae1b8421685f309ca0d742e1804d1f8e0a34471895b0b09016601c89ce807700e400b803b0d56273a01dc039139e021c31e80170bde0d5409d803b00b21a2c3418075114e26aa02cc07f13d2174c7e5809307fa01d455388a709920162049c15313d100ee043863d002e17bc93082eb06aa01fc169833101b200e495883b50076135c2a780470e5a370408840478e3a0ab4155804d052900ee00b926106aa0b4c39a872f20de19e43708dc1062227e414a861b1f3a130c01d804706f5021e31e813b132218f404384d90276007414284f113f2130c0718da509d20d5c0b6408789b2005c09640398c7a27a428c80870126005c01c84d9024e26341d48113025b0b5435d80bd265a1cd423c90c4822718f44c6853109b2146c089898719221edc3c486a10fa61f84428843713f211dc49b853709d6408c8a586dd1f59049e31e80930072136404389e90a320c9c00e88b7050a13c429089f91fba410c3cb877918fa049c4df89950daa1d647ac862504422692093c4d90a36005c16a86bb256e4cb2049c63d0072136428d89fd010e27a409382d50d76264404989f90eb2189c4f941279322146452589c2807327dc31e813b0072032c09380bd051a27f44dc88e51321049e16a827f00fe0af409380e1114e3522093c2d5089627a496981091d5a2f9c76340f5862e241c1a68017013d02b62a781108073270c38c8990803b27bc214812700fe01d400e8bbd0666021400b88d70a8e15342a792f909861324056800d000600e407a89ab183208043b1850b1f3e25b405d84630c6503d646b80a3063e20a4619886a815b27bc214812700fe0074042801700ea153c97c84c9098615342a380ad177a04945058751073604ac051831f105230cc07a914a825710a403f8017135618cc6a99131040216641b78a7f0b8606942f486cf05c9049e4f7842900ea00745de80850256153c49f8150815b00740ec801713de1aac03a801d011202142148125011a01fc05680a3028e241434e8ae1083a291a056c42900fe26ac6ab913104021cec176816f1ab605e47d2401d80ea0ff400e86d0811b0a64483401d811a27bc214807507fa0184095832f0a6a241400e8aea811b01d41fe86d1002e27bc056808d024a0274214807507fa049c171854f1ade3594268812d00ce296c4678a24825b084458f4127920a123429a870d041a2baa056c07513de10a419380e1024e0ff43cd8777016202b4060812d00ea27bc21485db1642084403a412d93de10a403a812d0422287a096c3fd119e289a060ca5d00ce2f7a046c9ef085201d41fe86d1011a28d40338b7e811b154c3cd875f0a7e176c5c04075811a27bc2a78075085201fc09689ab002e03043ea8d47004635446a184c309a213240c4817d13f235240ab8d4512de0a7414d83fa818302344f7854f00ea10a403f812d1356005c3ea8d471aa2350c261818902fa062c4fc8d491a8a354c7cf903d0d2212d2046c9ef0a9e01d4214807f025a26ac00b83fd0d5602342ad8d510182130c26884c9010a27e44fa8201087a11b2060cd3d1aa21e942688d4101c22732046c07f024a027469e808d03d61b4c3cb87791336233c1b2407593de01d42148125129a24fc060854f02a103064f7842907fa03044f44151862e005c0ce91311416063c339810a825b018403a815082570c5c0928fa5123219bc1dc40c19372233c4f9407580ea03044f7842913d20c5c00b812507fa04b417a83310a220e940c781eb0cf2405c07082bd1b3e369c1d0812a825b049404e831713de10a400b83fd069a153c09682e303ce13440ec8d6e825b0ad409282d903d6038494b812b018a17bc26189f9087a04b480b816c83d7272446789a681830c5c0928333018219bc48c407593de10a400b84e10d5602f403a89e907fa079c2688287139d079e4db88cf13e1055e16985470a9a153c6f984c313f21a643708501087a23e20a8c9ef0852050e4f4898300d6268a046c9e1011a26b208ec1af1a850356071812a80eb0c5c0ce88eb066622cc54a4069833a2b640fe400b8ece050c40d863d00ea0c1c0058143002e18f408e80d51b61002e0a180170c7a002c80a911918fe01a43888151108904763ec82c08017002c3b340aba32615da005c63d0286206c00580750e21002e0a180ab03d60364005811d03ce188c41880d51d55047640d87af00ca07ac3a58313001604743c687810d36055a359c4bf0196038c0b387db0f311abe28d846908ba119c96046a3a10610aa34fcc4b0e9e23ba0bfcdc51b6248140bf8dd90e5206646f0469d990644540b0815f12421a7220dc2c9083518063008e208d3b376c6ee83951bc511be1e1803508de40e2107c20f044e27f20a8c15110351a5e7248e6702063972349c51d2119196e20f841317d1192e26c87348c8b1344204402b80560da231dc66113f9186e7008e0f07263872308c1b11a8d182e82a913c8c0338541c88e06852329fc2378563052200347d645c5896e139a2d0c8cb05b9163e9578b7a8b0f36341cc8d868af337c46f6839f1be915762e78e1e86f7219c708837b1ade) (ReplayFast.packedGroup 6 0x38ea192c01b189e27a408485c1110a003498f83d721d60d7c1bb8c4d0966142c36483a70762268438b86e108e6272c4f589b1064a18bc298880e88c72214006931f07ae3134627832709320dec1d885f908c61a1a346c4bd110a4c7c2e0827d1f3e006c1af832b00220f847aa8003001a19be12b8017034a15ec03c44bd910a000c006931f07ae170413e90eb1f3e006c1af85eb06f60c9c6b9842f02aa0f94404813b00f215ec00a40398072260a231c01704ad113e055841304ad05561bd83d709be0eb40db8155003d0a464de83d70522118c00280031f5a21dc2b1836f08c2113a00dc01b1c0e38cc2cc85c1097a29cc1b944bd858216646278c4d263e22141eb800306ea0ed41c683c3064d006e70384bd1c560e8c7108c4f189a006c71f84a90c16172c89e82911f5a000c231460b85820f0c305401b897a38ac1d18e210ba631347cf866f07ae088c00d466f85ca443c2428da8897b12f41da90f50ba63e7c00d44bda106374c10682b91c420e942338e3d125e35cc1c485e3214636a471f8e3b05121bdc0f283ed170a12f4593429185223f4215ccfaf070e158c15c465d8b0e227c2e788f68b0f161c6c4461d855a083483d84390e4643d413c85ee8a2b14545d5427f9c7201dc718820d04fe386a03bc0770c3a386c1cd8e388c3b130c17283d700ee18747cf8e390d1a31646eb82230302370a30ece27086b0e8c71c407780ee4c7c25d83d709ce01dc44290eb1b5a040491f8d9480ef12ec32d84c30c3a386c62c8435072e1664713832b0bce0b942e183d307ae088c6eb80770331187630e82f50976196c2618c5b18b237f421a8105078636541728f612095196e32d931f0cb638c42e090eb07f636b40808d95247e3eb232dce31098610d47e5843705c916ee2dd8e268ca343d42cd8110828f04fc52c8bed028e2ea2325c2dd16f60b6a2c7c2dd0b1e0b6a31ec25b072e249a316d15b064d186e1b282c121fd181e91f83788bfb13442648c048bcb0a1498f459d8b3a37822ebc5e50b6e175a04dc1dd21d6026a2f2c5e50b6e3c722f2c5b70caa3d422ebc6670c9a3c822dbc6470cc2196478f45ab9f3e01a2138c4e1085209c4275459d9bba0e6c6f141e39ade078c716458586ae0c422bbce171c120e4c71644838e46178424145738cae0dca2adc6c705ba15e22accda31b3e0e7c6d34551857a378a2a7c54b050a26f22a5cfcb06de0dc42b18a7303210ffe18483ff13d1152629b82e500ea06441428fca8a6f130c09f8f3e872b14dc1ca40758c3601d430d8e0307223842266c8490ae50f4e1e985470bd6152c2a485c30b7a16fc2b18e411bae153c1a589531bfa2264266454f847208ec0ce854f115640e41b78e3f006a2fcc323889f1b29153e21b81d08a9b067487885c30b7a22ac81c90f5000a000c0eb90f687a7152c2df83d31c35152e2df8e308a9316fc71885490b7e389a2a4c5bf0bad151e2ef867b0cfe005c2b1854706ca0b0412b84790156104c30d45478cfe0c9c1ae80170279151648089fc8a87007c2b585fc81d7321407540af8a6602ba29cc5eb07be146c32e4127824e2fa202dc07900fe016c26945378a720e8c29b45398a720e5c1ce8f348a7314e479c453f87ae0c9a29cc3931e8114de1ca839b07423cc2049c44106b6024c988452383fe2ad2119c4070465046e160811b1ed9138621e84e08a430f5c33d8285061626020cdcdf1033637b228ecde91c4a02a46ac451b8b2e05543974395872a3cdc79983991e750e5628d8f3f072a3d1a28dc391073e3d0a01dcee320c5002e01d800a825704ac00544f18d26002a276c6af00150f561ea800a82eb05d40054417882e002a270d02f00150e361c6800a83f707ec005405d80ba002a097c12f00151366366800a8023004400544d79f16002a269d021001511de23b800a899f181c005448d89e2002a23cc793001511b64a7800a88c71944005444f92d6002a10dc21b001510e645b800a81fb03f400543f387e6002a1fdc3fb001510de484800a885318b400544279ebe002a210d02b001510762a4800a86170c2c00543d78a6e002a1ddc54300150ed6269800a874b1364005437b89ae002a1b2c51b00150d7629c800a827704ec005432b8852002a193c55100150c7e2a6800a860f152c00542f58a8e002a160c51d00150af66f083a11bb50ab62a2800a850b0a1400542ab8b82133a14fc78722b10a662db800a850f3834713839f1c7109fe1cc8e2684eb0b3c2f742678c46312c62b8c210e0a03345b3422b80520bfc394872304e9088620992c8842f37d41cd8dee842b054428540ad815a002a106c54f001507ae2918a928227196c08989e883cf22f4400873083bb37841338ddc83b3205c21341a589da1a1a0bcc3bb1bc102e68a68c890d15002e00580b882df0734448416d87223682072c0e51521055e4bc8aae82a3012c7d840af861202ba0a3c439097e113a096c217042a08ac59e41278e8e2e92089c32b0cb627f2073c961088d034e1d18dde815715645d24093873a36d40be8dc8810f0f5c2f24075872e0e746ff4059988a31041d18c48809b471c2ce868a807300e44f485190c7a0164073832f0076270c064931920861e244fc8795053d00ee56d82d30662136409d83150d760904355834f0842034c46e864b04ea1b7c48e88df218a02ac0a589070a12)) (q (ReplayFast.packedGroup 6 0x16f4871815b165616ec1b0856f017204ec087804d0a761bd41258edf00a21bbc0d2424b86c24c047fe82010349043e1da83a504420d0c2f4820d21c6056c59585eb002e16f434380b9027612ec4ba82d90b7616f41b082b50bd6005c29d86f504960314274810f05661df417d825f0f2a45cc2328961107e263a125c3611dca1e7c028809d034b10244a540b984420d0c1d285eb002e04ec1da820d02b6166c67892a30bd20d842de86870bfe0734047824b02c202e4028835705ca11944b081a506ed092e13688d91dca1e7a110c24b076a4c7c10683a50441092e106815b074a0ed4088855b049615e445f8251067204f2128c24121063e548f0424b841a0e940ad855b02220b6c09e8339073906ae0ad83a5076a044425785ba82b7119c1d2815b041a0ab409d81ab0496094414f834b074e0f1e70f8e371bea0c2420f870917ed0e9e1da846902b6083409d82ad0356092c128829f06960e9c233845d074a11141e38309083e44421e3cc431c4a310414983c6888b044c43d8e25078f0f9c00943a786da0d5c0898954853f056c10682ad027606ac1258251076a0e9414f836d00620d5c08983730202368a14fc15b041a0ab409d81ab0496094423383a5053e0f6c00984ff068e0e9c625434788ba0d9428583471dcd0e9e1f38c56853f056c10682ad027606ac1258251076a119c17283a5121a1474011837302020f9c2ec8013192a1e6443d8781053e043417882b505f20d321b9ce1f1bc602a46a94251802e1a2c32b86890bfe0f6c0478961248a0dcc14f87370ad60272125c1ab02b604ec156820d074a17ac2cc904d002e15b42de85c30d0e0f6c4b0825106da1194125862084a317fc0478f75053e0c0c8b9809c8357056c09d82ad041a0ed417283a5034a09442f58599209a005c59585bd0d0e17fc1ed808f06ee0d5c7ba829f1dbe06aa1bbcdab0e7636b2128c15b076a0b9409d81a5041a09441bb8da70c060df600b868886ef056c09d820d076a0d5c1bb8c49188228441cc8c3c84a3056c1da82e502760694106825106ae184c1bb8c3d18920e646204377855a08340ad845d06ee180c4fe8e1f189623dc149811286ef005c345857307b6185414f81ab934623bc61981ab183109466d18da70732428c6d041a581c626420adc20d04a20ed41d2815b153e0b74363837682b70e940ad82db117e095c28a83091be1056e1be825108d2119c1d2824102b609ec2058c8300520694267415b876a0b941d282e902b60e761da90830bc6443c5bd437d88d2119c1d28fbb06fa0b7416d88cd00fe095c055890508610df61d284ed04a20ed43638fbb06ef484c84182899be237bc1cc8df484eb02ac12b8413193109461d2904f04430ed40dcc15b05c9069664181b90d4a04f20adc515032e095a0a2c51504ae0c2464c4135a1461a22082c0631bbd040630480e30bb1033e16e86c71be1031e0c48db480c7376c1c88ddc8043074c09a89a28027018c0098e15020238841cb8e2b020a1804010803120720ed4172813f13e5008603180131c2a040471083971c5618040828599018e008423383b51c7a0b9409f89f10dea2cac71f4021804204048ad80c708be018c0098601020a385471083971c5641ec6c79039019e051412b813b04ea1a4480b84b8828b004c0808601018e018c0828e151c420e5c715907b1b1e17bc87a8444819f040406380131c2a38841cb84dd1c55031e0318013020218040828e151c420e5c715907b1b1e1ca430e406380420b0400981010c02041470a8e21072e38ac83d841f00c60dec1d287290e461c7417290f5207237dc13c8e3d1c7e121c6df803104a236a422f83e316ca03ec1d685df1141018e0808e210042004c30081051c2a0e5c7158c4f189a018c0189039019e0ab482b40638202388418480130c02041470a83971c5641ec6aa80a5015235cc6f2806320720ed428a813b06964cfc2244063a48a04ec28a40218026040430081051c2a38841cb8e2b20f6363c7dd8f751f96044c6df80210062119c1da83a51aaa0b9471e837d0b22095403184130152379400b80aa80c727a42938145018e01ac03187570f460562082c1010026385471083991c650406009820d08aa11d42cc8101020a1c7c71f881306ed0416009820d020a0cac2f58474820b0404009820d08ea11542cc8e2b1c2a3f2c7a98e3f086e120417241019bee0834715801308ea11546278c4d020a363c17a80a388de13ba015c10913d5004e00d835f0026115c1068013003612ac7194013a63e170413e90eb00360d7c00981a51ae6056c18f802b020219fc6aa80a31bc904062f5842f02aa0f92015c885034a00348758da91c5600ac82981011b1d00ae0d2801b0b82313c98f815b063e43ac6d48f9f189a0ecc19583c70bd6415471f8fc91ba60a242dc8e2b1b7e164c1108e3d0df2113443787f10055088639281031bed056e0ad8e20834b006c009931f0b8209f41af820d06f617ac0d283e112c2005c11080aa834b3134183931f07ae006c1068c4f0926142c2e0837b0bd62214001827d1f3e0d7c1ce8f55074e005c0d2857b00b50e9e009820d263e0dec28a83091c410e7600689a107610c96160893e8027221400d835f064a0b0418f830713d224fc009839d1c410c9634684bd1f3e118c1fe86730cfe08340768325263e128c71f83778e76) (q (ReplayFast.packedGroup 6 0x4ec106837b074a025c088871d0b760b9406e805100e20392028c0511b4503760d9895501ba014204bc097002e011c09d820d06f60e9487a80eb20f610144aa82e5046603346bd80e31322107c55040eb874a43d4023820d021e02f623880d91fde0c548ce4097808e08341d28097017a043c08880d908e243d499640bd812e0dec84192a4812f0dec98f871d008e04ec106837b074a02f406c8955012e03ac81c800301ea03dc7e381e681ef0ccc1a682ed056e48da07ac00301cd03ae06c82e5020a16ec0d980dd0312365a06ec48701fe361a04bc0d924aa322454f9115000a000c0828907012e0a5497e85ee817b0dec39182e50e3a0c1c15680470276083419e83a50de6093418a86ab0fee4cb411582f305ee0ccc2cd90f504ee03748d79127020a16ec29d80bb017a035c072868f0a16179c8b2824b0ada16f4009861903c20f344b089b8819b227c20f85ee808f08341bd83a502760d5c07c8fdf0662056406a81110e4619241bd820d0276056407c833101aa044439182e503660e941ab8fdf019a011c0898c891b7203ac1284047827605641bd80f906620e941ab8fdf041a005c930835505d63e540888105008e17bc10e8184819b04ec0ac837b01f20cc410680cd002e49841aa82eb03aa3e5426b83e1022214041d6857d0bbe120a066c13b02b20dec07c8331074a0d5c7ef820d047a241c17188e1107603dc172905f036603d412a81c90026033400a824f0c8e39aa12ac3e11282095464c84c7058a34fc11980a5137d095644f85ef083e326211ec37b03aa0f520acc37b06ae0e9481c8158819b033411e425196b628c43598a84849f29ac60186b3155d092e2c486610e9a1a9c4328888848f0c241068e0e8443362c6c6839b1b0d08166f88c691c3907666d28d9f0742369a0e7c3d70e661cd436e86e108e2168c28f8311202e0202068c3b5065a042c27080d10852103c2758fac81a310a435a843d076a0d9485480d116121d041eb832b0bd6042c7cf81ab0362142c39c851f081604ec31c838508563e6c1fd41b1989231141d08c3883570eb41d7801f070a00620d2c3b507ae17120c1c09d02eb05d418b833300da08bc0ce88c70b7a060c92c84c11f41060e0ce822f06660a344758fe110fd05d604e924518ee05b618b822f033a073c01485cd0bfe0ccc7b288ea81cb038c0724159841a009a0a0c4871b4e0e646d1410f8b0e0a244aa80ff1b4e0e646d040bf84ae0c2428a402781ee009c02680b9093e230c2c380f121ea043c05f80f106f643d420f813d0652227c04180fd002e0b0413383c904de126a05fc5ef065204f2013c0f7009a02e405f861321ea009c087ce1f1b72236c0c6829b0511009e07b804d017202fc30990f5004e384c6db889d03020a2414d8dca804f03dc0878013017e184c32f82e5009a02e4461858709ba43d409f83991b7a009c2c6816d0512093c0ba83f50c7e354c0a080070362323c0ac8d710f4202940ec41758e5a05be153921282db03dc02690f51b7a02e446180bf0c26161c26e872705a238dc12a823c821f03dc02680b9118602fc3098587055a0c1c26e90f506be4ac40ba83db0b3e0f242fa800706ae052c647811702760b9408782d1053617bc4b0816f11b619c420f8146821f1cb448a886081cf039c922837081cf49147fe809922b213c205fc04d01ee0e2405c90f509ba02fc31f91591186039c340865c81cf0b4413c40bf81ee01341c484dd055a0c1c05c90f5000e00c401a8357191e045c09d80e702da4ac42cf83c9021e142c43080bf0e5905b6168829b02da05bc46d88f3073202946a9416f9a9a383c0528d6a82db17bc2c3415b8476225411c40e78d02039c11d82390afe1972087c2ff05e2141c39c851f0552052c2e8928305361cb2086c04d09b902e607b804d017203ec26e863f06ea0b941c488c301be1bc439682b504fe04343be85871046043c36a8b88821f032c2968a368173013407b837b093e043c05c90f502da405c31f915906ea1e940ad88c301fa3de40c1896102de0d2c13c418393fa094c2ae40fd802e03f20b7c961002e19720b6c13b0262056e12b82db117e47da087d0f506e20dbc00190170ac640ec09d82db04e902e602680f721ea186c1fa90ff079640dc05c837b0202126c3b287c9133d040617f82f104f6099a05cc04d206e0ab401883750ace3fac87f83f521ea03e426e81170276415c37882ff05e202e439640f78712044205cc27305ad018e625839f187501361da815b041a088409d804d0222018c1a583450172156406ac0f701f2091c7ca40b982b60134106822100c60d2c2bc8017076a0b9409d83a501fe038c0808d8d1c3e11ac11983c71319018e1da820d02b60134088822102760e940318013026a044488782e50222420c2ac80e3132204040b7837280c708340ad804d0222088409d83b50bfe1a2c49790a3221e25642db85451aea0a046af404d809a08841d285eb002e0ed4106815b017217a41b085c10366060c2118063072220aa05cc5eb002e165c2cd932d263e06cc29d8709058a2d9a026c3b5041a056c15a804d0b2e4c7c29d820d076a0b94110813b074a12ec0d586f501aa2ac2026c0b904420e942f58017027608340ad83b50bd2438c59583610b76013410282e501f20c141ad805182da367a026c20d04420e942f580170bd2) (ReplayFast.packedGroup 6 0xcac0858fbb06c503ae04d820d01d61674195831f0256007408b819301da01fc0a1827481db16740c9810b09860b941ae8525229610f407883010a26063c18c82d7042d03ae095832b09860b9404d820d003a03b40ee819313d2095c2ef85e10422140483381fb1ea61c5c289842901d637b2076c32b1f963dd42cc843708da16fc32740bb82862414575409b9f3e04ac00e81170656026c14882f906061ff41c185231865026e18f820d025600741ae8117065603bc33c80ed110a43ac872931f0b820034001893f0272395c28882f9013641541d885750dd21c7c55a8c6c8137139c25980bb156a026a077c31f041a04ac00e8273045a130c172826900ee097c07790950e76198a134c01d022e0cac2e590551f5a09a400685f70d05097e26182e5099215447e9819313ed08b610685511f3e4bca108c67906560eac00e835d0bc209bc94881dd045a2ad2095c13b003b0cac108813d002e0074095820d04be235c1998277033a0c5c2d5818f021509de03f88a704eb354c6a88c1907360e846a682911a9504ae106813d003a08441958679075609dc2e688a7002e0aac2e982751eea354492284c3025509de4a68fd900fd09d62e688a70c6509ce6258c3b0742311a137c3d700660cac1d582ab0bc2177c948854284d30cac84a800d1f9d03b67cf867f01d9099e221854284c307a412b4211802a0842128cf9b01e9084609e809d04a234f412f801d0656084453c80671405084600e832b07fa08440338a9c842328145038f9310221dec10880b084bf04f400e899084ab08346b742518656027449f8c1d183609446b5825509aa43c40188d71073635bc1dd834684ab0cac04e893f04a208340a342519836307419582911f5a3ebc4428d690ada35c41ec83a1083a35ba125d23f1109036e06d842f02b212dc39d865a82b30cb42a7819081b70b040ac82c10c4a036c12582510c8e1cec0098077078a0f3c25b825f02150946312823b081623fc12884b71c52130c26482e5162e300a125c0db04960f3c009864713fa099c12a424b84c21954323824b002509864fe826104cf12dc128426183d2378a06dc5d30c9a036c4fe825503d20af212ac3d107861fb40f48de10b3a130c7cf82e507ae06f49028f6121e9036e2d685d304aa004c2f882c10766189411c823b03b606a447f85d50816213442c873b0c6201dc06d83d10786097c130819f833e0b92130c23b112e1b842d185a712a633fc18c82d684bf3e7c89e84a9094624b434f850b05ee056a06dc5d308b644f42e5838f112e1b8458b8fad25ea036c16b831084ab27f41e7825503d2092a12ac625047623fc30b840b04a212dc44b913d0215094639d807780ee38c2127cf9f0d8a158c13e815b04720cdc16b424d8ade25a426f424b8aa20fbc0ee40af849a00cc4a9834b048602bc39586e105ad090e09e82d70262395a057c3df22560b04019895320ee0d2c11c819d101210a412680d9041212d40db85c104fa3e7c47883e5040e004c030831b067607ac057803317f2191c1a8423d80661082115c03305e2209c13d41e187da3a220eac3e907e23a2a0cbc23718cd062e18e921e82b30c9c0a6c35d0279017e02f826904c241020a3cd691ade0e4c6b54141886a0e8c2428da6814b236c05288f2821302fc46d40ff9aa2353c1cb8d4c81f700cc01d40f79c2e388c1cb8e2c81eb0f5c24540eb821227da052c0a50d590376201825680e30ffc03840978de604440d98709007614ea038c07113e500ce10680330e421ca404b828701d6037458a839f0e76382206ec37b21460372075c37b012e0834019872901ba1c8414390a30e7638d206ec0330e5202b404bc3a500661ca4106872106f60ae413f90f5004e03ac39d80dd187a36dc7098e17055a062c6ee8875012e4ca2075c0cd01bb050417240cd829a36da05bd2050c5636dc1cc8dbc812f0b0407a408386ba04e2023c7c11bbd010e71b8e2507323862019c20d06f6010c019931f0366011c17282c913ae065c5d5403380860dec1d281110af20e242ac80ff01ba48fc7d74019816e00cc00c407188262f7a021c3a500e208340218fcb25a63f4404185868087010c066820d00e20e9404b80eb0d01025e066820d00e20e9404b80eb81d6456204bc0cd074a43d49098043041a0334345837b060e0ab404b83a501eb07c42e486412512159419f404380e208340668289012e0e9487a804701ea03ac31f827925da3fbc12187b905e2424407b8233008503ae01a80ea81ef0b245d540f5874a03641068071019a03ae013810e819b083403883a521ea0d7c023837b0e3a41ec20282e501ea03ac8958955019a194c39d81471c3503ae07a80eb074a40e4018907b21ea10142cc871d041a011c1bd813301f604c489585e7019a170c473815b12c210ca066cd91019a388a07ac5df008e0dec07583a5207200c483d90f5080a1c743918307041a03d407d813102b219ec4b0861d01ee360a0acc3e308be0eb445040f785921aa207ac04706f603ac172907b074a43d4202871d055a083403880f508360ce41578139123e4c5c82d83dc81eb37f420a8dee81d7011c09e4097808e01ba038c37b074a0ae2023c37b074a01c415c80eb008e083404b855881d701c41bd931e81bb25546c2839f1b19025e09d837b05ca03941bd8071074a1a8c19a4071808e))))) (q (q (q (ReplayFast.packedGroup 6 0x109c27c892f221e2bbc09c85b70a8906360ba882f078600741af801b1f3e10444d9920503a62b340d7818d12b208041eb8f6106ea491409d81930bae27f20c6d20508fa27f4376899282eb3e7c20885630b4e168c13e89b3240a252c1008175003a182c1068187262204ec395864482eb481446d80a7088d01667cf910715de01642b285a7240a063446d8175014e195c4fe418d8b8e007431b4059a12a000c00790a307ae3e7c208837503563d841da8059105e008a004c59f0011061e1fc820e82f7413c0a38c8a82f300cc02684dd21ea26cc24c417781820e8c63240c1a5e6030478a417591b6481431586691b7905ae01985e882ab100c6f8414780660c2a0a1c49f01f104ae7fe81832601030e095809715d627a403f80c302aa044c7108d4f00ca0a3a095c14301de04ac117858101de04ec077812b045e050c04b8be90186051a0aac14301de04ac04b8be90186187c253822f0276051e08981830f9e005474a41438256025c5f480ef018604ec0a3814311ed051e061809717d219643328e21012e03bc095813b0287187c117809717d2030c04e809f002a1f3c122412b93d2025c5f480c30256050c6ef86530cbe379c2538de4828719ac33086551c42129c711412b812e2fa4061812a825f494433586671c3d04ae1149250824f038c64a87990f021d8206bcfc5248a035a07fc13b2489025e04b80ef002e030c4f481270b82221413e80fe824f005c093837c80c30d94030409781de005c061802b00e215247078033009a260408880970d0e388c2ca83f10bd235b43cf813b0305025e03880c301de00ac2a48033009a005c4c08111007638942de85e90ace19445f586f5012e0d6c2508e26824f441c84a80ff927e2582077c0ab01db030c4f4812701d703ac04882e481d700cc2618e1d01cf0c2401540c3803a049c061832f13d200745f483fd17be0224807879b0eee15a2069c31505aa0cc412086e10be610b4272843a818704ec54e40c181a6378205dd2a91b4e121471c40b3881a46ca04dc2290832019c90691ec80f71b7c399402b818204ec552809b005601ec379810c813704f4015801d050a0cbc29a8a5d097601ec00b8bef0196145c1878b870d562d5416380c2805700ac09d80c0805701ec05983d70616134400e82850a960c9c09e801700ea056422085c1110a026c13e832525fa380c01589e881670074059931f00ea02ec060c07b0de6145205dc07b09a204ec00b80b30b320b9405d80c10d5601ec26880b30de617a42078e2f0dea38c2060c07b0d9603e44bd8ed681771bcc2df904c81670074059837d21460642059c14d003a02a6185815880f700745fd80330122022c03d931f2146153c1be814d061501ee5fd8091011600cc00e807b0bc202a42a592df207211e418580030cf60d74073896113e502a65fd80330122022c03d82e5003a10e41ae813d002e05e42618e1d13e601c41b68491015202740ba900901fd022e019801d01150246019801d050a00442a580710122056404dc01d110a43ac30340918066007403a408b89fa01d203dc01d00660642039d23f04a101860268326806b0c4401a80611fa200940cd4061806a0c44030819b09de082a030c025006b0c4401a806105ea01cc6fa83a1186a30dc1c08dec80e70184188801d186a30dc0518ded072637bc98f85c1071a05542f54061862218f42f2820a806b0c44030825b03360e8c01a90391be9018618882f500c201cc4938393186a30dc0518dec80e7092c18840619bea0e6c1d08def1bda3e7c87a921280bb04ec07c40559ada35ac1c88d6880a70cc47ae9260807f38b412c8df8804b10bc00ec20d007e005c00e86770cfe0cac01284c309920b940298049046201540608061011618bc1ae81171aea314c33191fd24f604c402e837080c32c840338a2680ab095c4f989f713722f34317817b00aa273a029c32b003a045c01f867f0cfa004c01284d100c2005c26182e50cee08241fe8275127e01fc0e181c70462401472b817b166601cc4f989cf00a626e2039c0b30eee1fac03988b1068101ce17086b9061a289c9138a5c80c3005c321874d1112213c29e827500fe06a4118855513ae28ec5d582cb162501560b58dd480a705ac3178dd4804b0cac02980250093050c05d890500ca294a012c053007e19f4009867f1c52160c33b8e2d188e005c00e820906ba045c1958643035208c40248fbb0216380c7cf8025077a373c055906110aa0c7c3b58fb906d2112c0c382b11be601846b78e5700aa0794599807304262c2a030c01723fa24b440a8962809300fc118867f065601848fe92a91f3e0124085894502ed018601f867d00a601840eb8dbb046219fc00e835d02724aa47148753031a37ca029c03f188e19f433f801d06ba045c1958d51127e01fc0e181bb0462071c80292a902e60a84806403f803a049408b832b0256083404d80eb1bc2384407683ab0cf238b400980ef031e07ec6a890f1007e014c016807b07e204fc6b782e5026247f425a812f20ba24ca03dc19313e5014e49f926d1c5a38446f0900311061db40a381e307e22ca201fc93f1c5a38446f0802f200601ec48581471cfe014c2da83f1007e217c3b8809083f701841de81d31f76380a0c7c19313d103be076867900260cac10680eb1bc201fc6a881af017503b6106809b01d6) (ReplayFast.packedGroup 6 0x2ad200fc0330bd6007c2cd804d0066002400e8013003643d459581cd0c2a19ec1eb810509ae05840b185010972098409d86ab202d007e02685ff003e1fd4014801d25b100a601985ea803f17fc01985eb0b3600cc00e90d0803700cc086401990f205f42ee8e7b07da3bf2008c1e9024227f2004cf9f0012006c008801f007a4a940148019227a0e1c88782e50276158c15784c309e60f8410680e51b4900a67cf92a5002e237c0e2800309623eb200cc01b1f3e004401e92a500120064026820d11c20f84017805a8033007c022801b002200f40048f9f156600a416080190e661eec4af40199f3e4a941a483d7002e00a40688283007e12b402784a500ee046c00c80578e7629ea01fc311007e036491f8263010e23ac15f8fac808b007c00d8f9f002200f49528017156600a400490a3212a013c0228271247e0c42022d0950006003c85182c109323de40d5403d803e0d2c00f801b007a000c84a805701fe011202bc01d06f9011684a8f9f0276282c57785450b9e378c71a8229086500f600f801b007a3e7c1a1813b00d2027400a8aee807b004400f801b00123e7c0af816322d60b542b18013070e3eb4068930107c20074106855125e619842f6401f8022006c0048f9f003e00f402285e307120abc45f820d0af10116004801b0022007c04f803d9f3e4a941608033065a007411d81c503860f941d6803d227a1cca01ec03312bd007e008801b00123e7c160801f00660cb4022801d00b200f402b805f038a070c1f283ad048632340db871b09b602bc5b2405f80660114196801d0aa216ac19b809280af0584490815e807b00cc196801d008a00a416082d104ba300402b823b0aa24bcc01e89fd0992068202cc033065a00740148f9f1f5e24bc851838712b2000c42485630476015c0b2401f8012007c086805f09f9007e16d852900220b7412e82db0052006c0048f9f0582007c0d8832d008a007402c833703da24b437390910271007e16e826b04da0b6c0688f9f0bc6192c02c8339041a027400f8aef081216cc7028dd11c6e36346328de303be114c05389b0803f238411b401180363e7c00880990bc60e2400f921305b6192c02c8339013a23cc20485b31b7a18ac9028239003a042200fc0990276002400d8011003e3e7c16092131366083446d806309320544479834b240a18ac06084090b6636f2060c3330282244409b80fc8133002400d80111f3e484c19692a9018200741a58101066604ec0a0827d009602640d18faa82833e7c488820103fa3de444941019f3e04ec04e810082733e7c09c814120aa1f7c159874504f905060db815112ed04e61eb804f094a085450540c18012006c008809e817714a416d409f865a017e00e840a80b30cdc3254045865a007411c81870aa1007e7cf913d221e043400f4011803600247cf8033002244f4887801f85ca076495480bb090a1a12008c033003600247cf8011003e171c022921325520d2c06d8662808b006c7cf8890803f004402c8033003600247cf82c11f5a09f428f801f1366484c02788f3075a415402f8551008a027c2fd81fd0fbe0ccc049c03d1011017e28f801f075a0e34008803320ee0d2c47f82390e5607d402f86c480b3006c0048f9f0ac60e1c13e8011242623cc7bc804520ee0d2c30792f50b52470c12740458066080402c855080373e7c98f85c107ae09f401b859b0036007489585eb006601140f3894b05564c440cc8059830e04ec00a40458b2e00cc00e912b12a60d2c0ad80c11f6900de2f481470bcd006e00488850006003c98f90eb1f3e0b0400d88f109a608f40d585eb0b2e005c21480a5247e163c0a2401b910a000c00685c104fa3e7c049835b006605ac2f585650b2a00ac1f083090cdd0026004931f07ae05ea004cf9f003600dc2e390a3212a0024001804500b226cc909813906ea0d2c7bc8f9f11b6428c00880be82730f5c1b58489087a147c82b40598b4e43d42798488808b425400190a307ae3e7c02290f504462acc40a8951084d011602283c3003a425400190a31f3e26cc1c68f7906e900de00d8f9f00b200dc10692a9027244f488782e5017620cc0c0828b1b8504e67cf89b3041a4aa490983d1079e0f0c00e82c107ae41dc0eb834b02b633fc175827d0ac60bc41c6850b06ea0fdc90982d724262fcc18c819d19fe47f409d82d502031914479403780b20f0c00d802921ea169c01b8a9f02c6013447f801f0b9604041eb838d17ba223a080c04d003a443c172810102761a8c2618e291b4a173c0ae4101925e00747cf823902b6030619d813c80b3006c1608059011e169c87a84f3009a18b2047c0591f3e0b04052808f221e0e2429f40a5a27a178c29f408f91b61a0411982532426023c954821b0271023e0198bf70e860d2c5d440599f3e0b041e4859f13ce0164019804d207e05e4413810080b33e7c4f388db0bfe023c1ed92a90746312c02c80c1125e44f4052814113f103061d18c4b082d01661c5910e80373e7c208801b0bfe0f3c1e4859f011e016401b816321ea183c026838d0b96030488782e50282319202ccf9f08220b04902862b02f205dc6de401b9f3e016400d8c6511223e7c952803721ea20544a8804d084e030489e910f02730504172401b82ea0d7c00d8f9f254a0074417818d21ea00dc0b1881512a215c4026851108ee)) (q (ReplayFast.packedGroup 6 0xcc0858025079e0f4423a80990696021a04fc13b010d02662ce92f90c75024e1e78bfc810f08e40c3859c80ef01dc043801d070e018c217408780ee021c0318386810f00cc034815880ef0f5c0348033049a0244000807680f3300c3a38bb080ef10bc0ac406980d231c403b8001085d01de01980690e3e01e4172931f00ee036c0d382d300b901e624683d7190e086a03bd12b00664c7c07b406980d2039c019801d012200ac172931f0a6d01a603482e500ee00cc00f931f0986384203bc80918e2000401c406980ee01a401c407781222022034c3d7028e31c400040478a5e038c26280cb0a2e072c16f8047032a1bec14b40638ade000202fc02b00be3c8c0ea8f2c80bf08fc0f08f2680b30c345dc4055a0e20002016c02d261e01e2023c5570c1901162958b10803310dc172836706ca064400e803f02160bd400c8045078610ba00cc19105ea10dc172801d007e042c395840b0276130c62380470702064421b872b003a102c09d804708ee10fc00c404785ca064400e84c31c521504717835707ce138a022c6950b46142c2308560807f312461e839b1889008e085820d00360e5200fc2e5027e00aa004c009035a1842004c11d1b61000600f80190002036c00c801f0002011401f8009008e27f489584b70aee38b41e784c909860b9421b8023044e2742023d12b01b603da01fc01f008a44ac0008019007e0b9426180db1c5900fe00f8045096e00040048055008e08a401f80238002002400f8045096e12d421b8019225617ac011859907a243d481c85e7000a170c0bf8239047606740eb90f3040d008e00f80452256006400080090045015600f8045225600640008009115e170c02a83cf0045015625b84b5086e01d496f813d026204cc0ad8960808f007c02284b700020024023803f807e01d2023c0010012007c02284b70532140c21b83d7003201bc023823b03d207746f080a321ea066463a40478002002400f8045096e0a6428184b5003201bc8958023096e10dc1eb859907a2028c87a8bbf0bce33fc11c854d063203c444f841b05ae360a022c001003e0064004819102160f3c1e883c30022011402385cf00de013c17283d7071a088c1788cfe809f130c708813f17f1011e00480010032007c0c8810b079e0f4400880450786312c0378e29071a0742008c23b00221672022c10b21ea33fc18c80d90442227c2e78045227638da022ce29021643d42288dbc8047036c2bb401f80320004004801d0322007c2ef8022807f10dc14c92df08bd008e00e830b07ae06e200fc01d032201d42cc814d006d006601183d700020b0400c830b064e0ff409d81a52256007c2648aa7007e060c7ec89f717de14cc48d8b2e807f0064011800107ae0c2c0d2813b003e132455382c1064e0ff400484b7096a037c01f8533008a0224094879b0eee15a4058821d15e5011600f84c900460024000801907ae0c2c25b84b5034a44ac4fe899d0492087c2bb8de714ce0d2c53d403f94aa27ac576917d00ca48643cd401f8032000401183d7061612dc03b912b003d008e00080090046067c01540238002006425b912b00ee074400fc73b1c59006600080090322007400c82e509863844714813f0b9e2fe200cc001003204ec004810b03220f441e78013078600741eb801f13fa00fc16a834b153e16740de83630046074c10e8f6110a500fe0e787351132267a00fc10b0b9e1984624859d0696073a00cc01f000200240c8801d0032173c2d98c14803f00040048191003a0b942618e111c5204fc2e791108033042c0c883c3189638a4624838d0bf900060048001015a0834000804d21ea007c01f8019046604bc5fc403f808e36e200fc01900020024013804d003e0d2c087803da1ea02f200fc0330815006602690f5000200cc004802b0032005c00f8029007a1a0400b86150f1604da01ec0cd11b60fa41cc8e34805322fc16d8288803f006400b804d21ea00a42e4801e805300ac000803311b60c2412b401f83e221d432080030aca0dd200cc001009a43d400486890032172446a4019816e0d6a000c04d0066002400f8029003a00ac000813b002e00f481c904d248a170c2de894b06b60fb400c8de6807b00a400080170056007400f8033001200f47f0813706c200fa01ec009005200740008017020a013407d853b027600ac00f803307c2134c01e812b075e0d0c02a801512724c0403c802d005e0b3c9539236805f27040448358800300a400e80330012000433a85bd004341341308104800300a400d83d7009a007400f8033001200bc82692df0b8616fc000867b08be051405d84b8800300a4019802f209a16fc2e1804d2072000c002907b25be006c1eb80fb0056007400f8009000210440f3835b05b60b742d08309254e4abc55181ff1fd603c4050829312960fac010402f8052006c1eb802b003a007c0198009005e041401f8361026e2fc401e82db053a40f425c403f820a0d6c01f8db702fa372a01fc3e90722382201ec1b3018e06246dc83911b6d00be014802f0012013407d801d0a7600ac321801f00660ecc33d823100260f8405f82571c460bbc12383f11c0201542c5885d08a63622017c0290012013407d801d0a76190c00f8033076600bc33d8237002606a42c4855510ae02fc3ad8db905de435c067402f8052007400481051dbe) (q (ReplayFast.packedGroup 6 0x16a009c0030036003400e801700560c246ef813b001e0f5c009801f000e007400085b30ace15bc01b8e1e803f007c070821d14e9007e10e8ac8801b000c00780130022268c006801f062a100200fc9830626001431489f68037000c00b800f0276001400e801b005a007c06b89608037000c007805d003a006c1bc80e7003f004c375800300ba0b9409d81690b5e36b2009c005000600cc0048091011600f402e8310801f000c09d8005002e007435580d9001e00cc00480910116161408a400f8006005c355800d0026003c0028623030a08746f440138006005c3558005000e188c09d802b05ce0d640178001100a049c172400f8006005c355800d000a001c31180d9027600ac6c982e706b211ec0178001100a003c172804715ed003e032821d1c8a290c734400d800a001c311801d253603644d185ef138222344e14007800604ec009800d13d2000c0028007002e003c4d1801f0d5603642f786231382391c0358982803f003c009800d0056268c4f48991139e14cc7ee87970ef231f44c1400f802600440018005000e003a009c01100060ccc00b807f127e0674483813b011a0ee48d48ffd03f90036001813b0022000c0028007001a003e483808d02da0b62006c00d120a025a006c02b003a0ffc6a74007812201640454005803a0a1417284c300060074142804d002e00444ac801f1c21000e008801d000604f41ae833b000a001c03a8599001e15bc2e18547001a080a007c599003a17a401b843900b100360088003000a04f419d8007003a01d40988095001a0b942ef85bf0b8601f444588bf046900362cc801d0a4203d425a85bf00bd001e87588850096020a002c13d003a000c1ae80a8800704f4002801b0066004400e8007000604c407882db117e00a40d986352099000e003830700220cec08b804d0066020c006800303ee19ec0098043003a00140288033001a006c1eb804d0022076c05f803b1c46373429d8c430be2162402085bb092a2cac2df850b0aca015493e4003803a00140198011000618d40104003803a0014001803300221a1c0ff859505f62cac022864b0366320c0f3400d8022007482d85c303f2228c343400780220cec00e80270106001c0f781f90d11001e0018005003a0444641803302110016001801b009a00cc008801d1f3e178c24f813d0676020c03e888b012a441c13e88bf110a158c344857906de320c0474003802208c40ce8061027a003c003800500060044118804d006600740068fbd130200c48d3400d802208c400e800c801f0044118804d0066007408a800d820a064c12b400380360f5c008800d001e000c09e814911f90186152813c80bf1404133404580220ad480388be8053007416d88bf00bd00666b68e0f07e2388a008c02b00ee00641ae801d00220114379830b00d201842fe8e1c80230114379801d00320d7403080110052010e82680631f9500a600e801906ba018400890f50036011416686f300ee024c014828900861b8c14e8001089e236a021c019008a1bcc00e80770052395c1ae806104fe1bd402191fd0c7d024e00e802700320d74030801121ea006c02286f300ee0dfc24e807d2425004600d8045059a1bcc03b8019003a004401381110af20dfc24e807d85b60ce4325401180360114379801d00320d74030807700fa12742e085e92036159c000801080fb006c02282cd0de601dc00c801d03660b6c16e833901e2395c98b8b7b0dc62cac951859504ae06fc0008105012e054c11b81c70376024a022c045003a00641ae806100ee095c0198009028e03b402c819b084a0b244e84059801200cc7e583530e69011600c835d008a051c00085670ade4a242f48077003a0162022c045003a03aa022c077037e0074022844f1bbd011604b807d003a10c403b8237012e007449f81c7038606ec0e4804501260b7436381550055011602282db02e6463c5cd409380320d7400e82411f1e13d46218c4f064e0edc0268c3b117608aa03ec06714d901de09d8019803204f2034c0dd0155016689c81968033006404e802b003a0c2403e8d6c80330064048801d050a02740158059002a26e4000862f251235d202cc99113fe00544c189e90aa61e5c3ce89b913ee1de440e8887119e18bc26580cb08b2181200cc2e50986007400d8017003e384498f8134802303bc2278e271c4a380437a8aa8801300cc03480770322004416a803300ee01a40858a9f004a0f441e784750696024c0044011804a0074008801900b1002616a803300ee01a40858a9f003a0d2c2ce866100122bfa00cc03300ee01a408583c3007e004400c84c305ca0e3439c8b1680b3132403c401180ee01a415a801105ea009400e8059010f28ec3a38a6a80b300cc08583cf08ea0f0c623803f003a38a432c80590fde01e47b0804f05c90046008803300ee01a41a58025021600741e783d1013211d2008c03300ee01a4085801d09f6004416a8a9f010e167401283cf012611d42af8c62810f0d2c008c03300ee01a408584fb007e021c00e8025079e027c050801103e608ec4688cfe8023042c1e7857100210286623803f003a0bac174909104ca004204fc03300d201dc043802502162a7c00881ef25510046085801d01260042043c087003a01dc0348033013e0272027c03308ea00747148659009d021e00e807700d2) (ReplayFast.packedGroup 5 0x139a030c3c1003d017e1df801e80bb1b0400f405b800604b202cc00507e5015e0da801e80ab001458c405392ce007a028c003010d013600284608097468400f4049a1d2007a023c0b1003d0116032801e8087022400f4041844a007a01fc067003d00f60018c148077000c5cc403980062d92018c00314d500be114801e805b000c5f4402b80062ee2014c005064d009e002803309be000200fc0031012002c00f402180124c7c89e800e803f000c4fe873f13fd00760028922803700cc28d401980562a8200bc02b17f1004e1da84e08023000c2f5400f80661cca006c3092365002e0048005001610e400e8033085e254c35880008017002c019800f0006003491f813b1f3614e425b82e510e2069a006c033001e00340088113085e0812008c0050066002c02e90eb25220002007c0330e661cd4005813b001e03e489e802308e20c42007c033001604ec3998735001e0c4403984710946042a007d017095a18fc085400b8066002c37087330a36000c06985e70b8616f42e08053086e0f4c06c805680170cc409d800b123e00040088003001d004609d800b006601fc49f890701d20c8c188400f8276002c00782e3120e082400882e50186004c297803900ce005c51181130e19005e20c8219144d004e061899100ce2822008c0331a8235240818d50801f04ec0058033001e0314172861f00921a5c01c828f05fa059c3cb877923da030a007c13b001600360198310801700141ab833100660354007800b08720dd403a400b803a10bc00e8331006604ec1ab800b01aa4cfc007801314f6003401987ab09860042006c0050276002c01983570662035499f800f002629ec006803718e215b40b884cc80270014019895322561ccc03d803f0216147c0404011802a35ba006c357001a0044019816f0e65003e19880330a361cd439985a30546003a008c03302ca166c2d28734801b1894005835706620c54355824124560ca400685ff0382001428284f70232142441c814b016900361208315245600cc1a7800d0d55003e7ca810a801b0ca4351837511be1152005c35709d2002c7ef400587ae0b94001800500220bd4156800f13fa0d7439f898f01c6130c006401185ea0ab400789fd07ae001439f89f1080e443c29b400585ea0ab400789fd000a27ca007c2f500220ab40074011855a004420f8bf880230bd4184800f89863872002c407000a14da006cecf0ca6199432f8ed51da233bc76940078006102a002c03307ae00242874003803a004400180071272000c00b800f000e04ec16080050056007400d83d7064e003418480131b46405c3d28143017204544b080190cda)))) (q (q (ReplayFast.packedGroup 4 0xdc00582e5001a004c01e801500ce00dc172800f23ce0002007c00d006e002c1728013007a101c00a8051022e00cc5a58929019201740228ad7001e01e406c84c91b15003e01b800905820b94019843d00aa003a00ac00b00ee010c2998015005e01243b9850d004d0056005807700a6030a009c747001b00dc00582e5006600ac00b8013001201bc006801500a2021472b803b063a0aec00e821300f230dc1c683ad001f2c5c031800e803b00ac01b800b002e019c006c077064201040064015801200cc00a82c3057600e4410803a802b359c6f981310069004e01b800b05ca00ac00b807101860054009804700a2019c03a4013810a010c03b8e57003a014401d80df007e146402582bb0f1e1e34405878100be0d7c08380c50196004c03c4047805600dc005807700e2154c3cd87770082011a00ac02b006e002c02882e500b6030c038804b00ea1de404280150fce395c03f803a805700dc005802a807b00dc0058baa806f001c01e803700e704ec0394037805e0cbc01b8bfa80ff0c340c5403b8e8e00ea00fc0cb17610036006801e80fb026c00f40038006036a01bc0b3003d0016002803680f3000c03c407b800608ca03bc00303d501d60a7801e80e7000c0ab406b891e007a034c5db003d019e0c9801e80cb107c00f4063800a) (ReplayFast.packedGroup 3 0x60018bfb0002015c3cd875f008601ac00080570f321d74071873b01e500160038003800600cc002802500510016002800b06ca01e4028800300e200cc00084bf01960c7c75940058006030c0058051007e0d9403c80710066000445d84bf063e398a001c00108fe008401982c10052130c0018023079e013a001c0010986002c01980050b7a000c71640058012006c0024001806e002c172800d002600f4203801500a20004061853d0752003c21e8bcd003e01844038b770c4e007200fc43d018614641d484070016191c5bb801d0f12047c09180c509b22d2a00ec87d101a0162007c00b00a2030c00f807c8003)) (q (ReplayFast.packedGroup 2 0x4940028013248a027400784d1001a01a4016813d041a01b40088001188e002437e87051c6238bc496810b0786013431f401380021344002807b008609546b6400f806200360008003000a101c26885b1001900160028000801b0044005ce1f0013083471440058e7e005a001c6f300030004002800300e5) (q (ReplayFast.packedGroup 1 0x1ec00c40078006001a002c003001a003c002812500f601a401682c10026491400480110002387c37e87051c4e389405284970c7e0442004c0010006) (ReplayFast.packedGroup 0 0x1c09d80050006000426880110b66002a002c00500ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30704 : (runProg 6 (evenMask 217) (s30704,get4 s30704 0) p30704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h62 h63 h64 h68 h72 h76 h78 h80 h84 h100 h103 h126 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30704 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1197,(R Z5058 u78 78),Z1197,Z1197⟩,⟨Z2032,Z5847,Z2032,Z2032⟩,⟨Z2750,(R (R Z6840 u4 4) u68 68),Z2750,Z2750⟩⟩,⟨⟨(R Z298 u78 78),Z3882,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1368,(R (R Z5233 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2197,Z6080,Z2197,Z2197⟩,⟨(R Z2887 u128 128),Z7103,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4414 u62 62) u126 126),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1496 93),(R (R Z5506 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z6480,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3059 64),Z7608,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4765 u72 72) u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1789,(R (R Z5678 u62 62) u126 126),Z1789,Z1789⟩,⟨Z2522,(R (R Z6752 u4 4) u68 68),Z2522,Z2522⟩,Z3434⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨Z1215,(R (R Z5107 u78 78) u103 103),Z1215,Z1215⟩,⟨Z2050,(R (R Z5964 u4 4) u68 68),Z2050,Z2050⟩,⟨(R Z2785 u126 126),(R (R Z6858 u4 4) u68 68),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4027 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1400,(R Z5288 u103 103),Z1400,Z1400⟩,⟨Z2225,Z6156,Z2225,Z2225⟩,⟨Z2946,Z7212,Z2946,Z2946⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4546 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z6588,Z2382,Z2382⟩,⟨Z3088,Z7678,Z3088,Z3088⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4810 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,(R Z5717 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2555 113),(R (R Z6770 u4 4) u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),(R (R Z5150 u78 78) u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R (R Z5998 u4 4) u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6879 u4 4) u68 68),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4183 u62 62) u78 78) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1424 20),Z5434,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u12 Z2249 12),Z6352,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2994 u126 126),Z7332,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4608,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1627 u16 16),Z5587,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2457 u16 16),(R (R Z6715 u4 4) u68 68),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7770,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z1132,(R Z4831 u72 72),Z1132,Z1132⟩,⟨Z1948,(R Z5757 u100 100),Z1948,Z1948⟩,⟨(R u113 Z2604 113),(R (R Z6802 u4 4) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3542⟩⟩,⟨⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1337,(R Z5174 u78 78),Z1337,Z1337⟩,⟨Z2170,Z6036,Z2170,Z2170⟩,⟨(R u64 Z2855 64),Z7004,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u12 Z518 12),Z4314,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1470 29),(R Z5473 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6426,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3035,Z7503,Z3035,Z3035⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4704 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1723,(R (R Z5645 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u49 Z2505 49),(R (R Z6734 u4 4) u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3337⟩,⟨⟨Z1155,(R (R Z4868 u72 72) u103 103),Z1155,Z1155⟩,⟨Z1973,Z5804,Z1973,Z1973⟩,⟨Z2665,(R (R Z6822 u4 4) u68 68),Z2665,Z2665⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1201,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1201,Z1201⟩,⟨Z2037,(R (R Z5855 u62 62) u126 126),Z2037,Z2037⟩,⟨(R Z2760 u62 62),(R (R Z6844 u4 4) u68 68),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z309,Z3888,Z309,Z309⟩,⟨Z1380,(R Z5248 u100 100),Z1380,Z1380⟩,⟨Z2211,Z6114,Z2211,Z2211⟩,⟨(R Z2891 u128 128),Z7119,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4438 u103 103),(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u29 Z1501 29),Z5526,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z6512,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3065 64),Z7641,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4772 u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5691 u62 62) u126 126),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2527 49),(R (R Z6756 u4 4) u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1220 20),(R Z5116 u78 78),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2070,(R (R Z5976 u4 4) u68 68),Z2070,Z2070⟩,⟨(R u63 Z2796 63),(R (R Z6863 u4 4) u68 68),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z369,(R (R (R Z4043 u62 62) u72 72) u126 126),Z369,Z369⟩,⟨Z1407,(R (R Z5301 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2232,Z6184,Z2232,Z2232⟩,⟨(R Z2969 u62 62),Z7227,(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4556 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5564 u62 62) u103 103) u126 126),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2386 45),Z6636,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3098,Z7703,Z3098,Z3098⟩⟩,⟨⟨Z1095,(R Z4815 u72 72),Z1095,Z1095⟩,⟨(R u45 Z1873 45),(R Z5728 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2574,(R (R Z6774 u4 4) u68 68),Z2574,Z2574⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R Z5158 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,(R (R Z6006 u4 4) u68 68),Z2133,Z2133⟩,⟨Z2843,Z6927,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z471 12),Z4198,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5451,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u12 Z2257 12),Z6360,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2999,Z7344,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4616 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1646 80),Z5605,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2472,(R (R Z6720 u4 4) u68 68),Z2472,Z2472⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7798,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨Z1137,(R (R Z4841 u72 72) u103 103),Z1137,Z1137⟩,⟨Z1956,(R (R (R (R Z5766 u62 62) u100 100) u103 103) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2614 113),(R (R Z6808 u4 4) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3550⟩⟩,⟨⟨⟨Z263,Z3847,Z263,Z263⟩,⟨Z1346,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1346,Z1346⟩,⟨Z2177,Z6052,Z2177,Z2177⟩,⟨Z2859,Z7041,Z2859,Z2859⟩⟩,⟨⟨Z550,(R Z4332 u100 100),Z550,Z550⟩,⟨(R u93 Z1484 93),Z5478,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),Z6434,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3047 u127 127),Z7534,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z936,(R (R Z4722 u62 62) u126 126),Z936,Z936⟩,⟨Z1737,(R Z5653 u100 100),Z1737,Z1737⟩,⟨(R u113 Z2509 113),(R (R Z6738 u4 4) u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3375⟩,⟨⟨Z1170,(R (R (R Z4874 u62 62) u72 72) u126 126),Z1170,Z1170⟩,⟨Z1983,(R (R Z5812 u62 62) u126 126),Z1983,Z1983⟩,⟨(R (R Z2678 u84 84) u100 100),(R (R Z6826 u4 4) u68 68),(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1207 20),(R Z5093 u78 78),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2042,(R (R Z5864 u62 62) u126 126),Z2042,Z2042⟩,⟨Z2772,(R (R Z6849 u4 4) u68 68),Z2772,Z2772⟩⟩,⟨⟨Z326,(R Z3994 u72 72),Z326,Z326⟩,⟨Z1384,(R (R Z5256 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2215,Z6134,Z2215,Z2215⟩,⟨(R u49 Z2901 49),Z7124,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z618,(R (R Z4463 u62 62) u126 126),Z618,Z618⟩,⟨(R u29 Z1506 29),Z5539,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z6526,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3070 64),Z7662,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),(R (R (R Z4782 u62 62) u72 72) u126 126),(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨Z1819,(R (R Z5696 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u49 Z2531 49),(R (R Z6760 u4 4) u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1231,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1231,Z1231⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5982 u4 4) u68 68),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2810,(R (R Z6867 u4 4) u68 68),Z2810,Z2810⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R Z4138 u78 78),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1411,(R (R Z5310 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2237,Z6208,Z2237,Z2237⟩,⟨Z2975,Z7245,Z2975,Z2975⟩⟩,⟨⟨(R u80 Z755 80),(R Z4567 u100 100),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1580 93),Z5573,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6656,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3102,Z7733,Z3102,Z3102⟩⟩,⟨⟨Z1114,(R Z4819 u72 72),Z1114,Z1114⟩,⟨(R Z1920 u103 103),(R (R Z5736 u62 62) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z6794 u4 4) u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1322,(R Z5162 u78 78),Z1322,Z1322⟩,⟨Z2152,(R (R Z6014 u4 4) u68 68),Z2152,Z2152⟩,⟨Z2847,Z6950,Z2847,Z2847⟩⟩,⟨⟨Z495,(R Z4216 u100 100),Z495,Z495⟩,⟨Z1443,Z5457,Z1443,Z1443⟩,⟨(R u12 Z2262 12),Z6392,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u63 Z3012 63),Z7377,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z883,(R (R Z4666 u62 62) u126 126),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5618,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u128 128),(R (R Z6724 u4 4) u68 68),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3318,Z7833,Z3318,Z3318⟩⟩,⟨⟨Z1143,(R Z4852 u72 72),Z1143,Z1143⟩,⟨Z1963,(R (R (R Z5777 u62 62) u100 100) u126 126),Z1963,Z1963⟩,⟨Z2626,(R (R Z6812 u4 4) u68 68),Z2626,Z2626⟩,Z3569⟩⟩,⟨⟨⟨Z270,Z3854,Z270,Z270⟩,⟨Z1353,Z5213,Z1353,Z1353⟩,⟨Z2182,Z6060,Z2182,Z2182⟩,⟨Z2870,Z7064,Z2870,Z2870⟩⟩,⟨⟨Z557,(R Z4338 u103 103),Z557,Z557⟩,⟨(R u93 Z1488 93),(R (R (R Z5486 u62 62) u103 103) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z6456,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3051 u127 127),Z7571,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z980,(R (R Z4754 u72 72) u78 78),Z980,Z980⟩,⟨(R Z1760 u100 100),Z5657,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2513 113),(R (R Z6742 u4 4) u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3390⟩,⟨⟨Z1181,(R (R Z4880 u72 72) u103 103),Z1181,Z1181⟩,⟨Z1996,(R Z5824 u103 103),Z1996,Z1996⟩,⟨(R u49 Z2682 49),(R (R Z6831 u4 4) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1211,(R Z5099 u78 78),Z1211,Z1211⟩,⟨Z2046,(R (R Z5956 u4 4) u68 68),Z2046,Z2046⟩,⟨(R Z2781 u126 126),(R (R Z6853 u4 4) u68 68),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4012 u72 72) u100 100),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1391,(R (R (R Z5275 u62 62) u100 100) u126 126),Z1391,Z1391⟩,⟨Z2220,Z6148,Z2220,Z2220⟩,⟨(R u113 Z2933 113),Z7154,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4492,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5547 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2338 45),Z6548,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3081,Z7669,Z3081,Z3081⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4804 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R (R Z5703 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2551 113),(R (R Z6766 u4 4) u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3463⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3762,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5141 u78 78),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u45 Z2084 45),(R (R Z5990 u4 4) u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2835 u127 127),(R (R Z6872 u4 4) u68 68),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4156 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1416 12),(R Z5423 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨Z2987,Z7318,Z2987,Z2987⟩⟩,⟨⟨Z776,(R (R (R Z4583 u62 62) u100 100) u126 126),Z776,Z776⟩,⟨(R u93 Z1591 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),Z6676,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7742,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1122,(R (R (R Z4824 u62 62) u72 72) u126 126),Z1122,Z1122⟩,⟨Z1937,(R (R Z5748 u62 62) u126 126),Z1937,Z1937⟩,⟨(R u49 Z2590 49),(R (R Z6798 u4 4) u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3818,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,(R (R Z5168 u78 78) u103 103),Z1330,Z1330⟩,⟨Z2160,(R (R Z6022 u4 4) u68 68),Z2160,Z2160⟩,⟨(R u64 Z2851 64),Z6973,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4242,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5464 u100 100),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2280,Z6408,Z2280,Z2280⟩,⟨Z3028,Z7489,Z3028,Z3028⟩⟩,⟨⟨Z908,(R (R Z4686 u62 62) u126 126),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5635,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z6728 u4 4) u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3326⟩,⟨⟨Z1147,(R (R Z4859 u72 72) u100 100),Z1147,Z1147⟩,⟨Z1968,(R (R (R Z5786 u62 62) u100 100) u126 126),Z1968,Z1968⟩,⟨(R u20 Z2647 20),(R (R Z6818 u4 4) u68 68),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z3868,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1357,Z5226,Z1357,Z1357⟩,⟨Z2186,Z6072,Z2186,Z2186⟩,⟨Z2878,Z7091,Z2878,Z2878⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4362 u62 62) u126 126),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z6470,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3055,Z7582,Z3055,Z3055⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4759 u72 72) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1770,(R Z5663 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R (R Z6746 u4 4) u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3397⟩,⟨⟨Z1193,(R (R (R Z4892 u62 62) u72 72) u126 126),Z1193,Z1193⟩,⟨Z2002,(R (R (R Z5833 u62 62) u103 103) u126 126),Z2002,Z2002⟩,⟨(R u113 Z2719 113),(R (R Z6835 u4 4) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1198,(R Z5059 u78 78),Z1198,Z1198⟩,⟨Z2034,(R (R Z5848 u62 62) u126 126),Z2034,Z2034⟩,⟨(R Z2755 u62 62),(R (R Z6841 u4 4) u68 68),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3883,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1369,(R Z5237 u100 100),Z1369,Z1369⟩,⟨Z2198,Z6082,Z2198,Z2198⟩,⟨(R Z2888 u128 128),Z7107,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4415 u62 62) u126 126),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1497 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6496,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3061,Z7614,Z3061,Z3061⟩⟩,⟨⟨(R u20 Z994 20),(R (R (R (R Z4766 u62 62) u72 72) u78 78) u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1791,(R Z5681 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2523 49),(R (R Z6753 u4 4) u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1216,(R Z5111 u78 78),Z1216,Z1216⟩,⟨Z2051,(R (R Z5966 u4 4) u68 68),Z2051,Z2051⟩,⟨(R Z2786 u126 126),(R (R Z6859 u4 4) u68 68),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z356,(R Z4030 u72 72),Z356,Z356⟩,⟨Z1402,(R Z5289 u103 103),Z1402,Z1402⟩,⟨Z2229,Z6170,Z2229,Z2229⟩,⟨Z2962,Z7215,Z2962,Z2962⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4547 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5560 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2383 45),Z6608,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3092,Z7697,Z3092,Z3092⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z4811 u62 62) u72 72) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z5718,Z1835,Z1835⟩,⟨(R u113 Z2556 113),(R (R Z6771 u4 4) u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),(R (R Z5152 u78 78) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R (R Z6000 u4 4) u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,Z6890,Z2840,Z2840⟩⟩,⟨⟨Z455,(R (R (R Z4184 u62 62) u78 78) u126 126),Z455,Z455⟩,⟨(R u12 Z1425 12),Z5436,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2251 12),Z6354,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2995 u126 126),Z7339,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4612,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u80 Z1638 80),Z5595,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2466,(R (R Z6717 u4 4) u68 68),Z2466,Z2466⟩,⟨(R u64 (R u63 Z3271 63) 64),Z7776,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨Z1133,(R (R (R Z4836 u62 62) u72 72) u126 126),Z1133,Z1133⟩,⟨Z1951,(R Z5758 u100 100),Z1951,Z1951⟩,⟨(R u113 Z2605 113),(R (R Z6804 u4 4) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3543⟩⟩,⟨⟨⟨Z256,Z3842,Z256,Z256⟩,⟨Z1341,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1341,Z1341⟩,⟨Z2171,Z6046,Z2171,Z2171⟩,⟨Z2856,Z7009,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z519 12),Z4316,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1473 29),Z5474,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z6428,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3041,Z7505,Z3041,Z3041⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4714 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1733,Z5647,Z1733,Z1733⟩,⟨(R u113 Z2506 113),(R (R Z6735 u4 4) u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3339⟩,⟨⟨Z1158,(R Z4871 u72 72),Z1158,Z1158⟩,⟨Z1974,(R (R Z5805 u62 62) u126 126),Z1974,Z1974⟩,⟨(R Z2675 u100 100),(R (R Z6823 u4 4) u68 68),(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1202 20),(R Z5088 u78 78),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2039,Z5857,Z2039,Z2039⟩,⟨Z2763,(R (R Z6845 u4 4) u68 68),Z2763,Z2763⟩⟩,⟨⟨Z310,(R Z3983 u72 72),Z310,Z310⟩,⟨Z1381,(R Z5250 u103 103),Z1381,Z1381⟩,⟨Z2212,Z6118,Z2212,Z2212⟩,⟨(R Z2892 u128 128),Z7120,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4442,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1502 29),Z5533,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),Z6520,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3066,Z7653,Z3066,Z3066⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4775 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5693,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),(R (R Z6757 u4 4) u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1221,(R (R Z5117 u78 78) u100 100),Z1221,Z1221⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5977 u4 4) u68 68),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2797,(R (R Z6864 u4 4) u68 68),Z2797,Z2797⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R (R (R Z4044 u62 62) u72 72) u126 126),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1408,(R (R Z5305 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2233,Z6190,Z2233,Z2233⟩,⟨Z2970,Z7235,Z2970,Z2970⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4559 u100 100) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),Z5566,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2393 45),Z6640,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3099 u128 128),Z7706,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1107,(R (R Z4816 u72 72) u100 100),Z1107,Z1107⟩,⟨Z1894,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1894,Z1894⟩,⟨Z2575,(R (R Z6775 u4 4) u68 68),Z2575,Z2575⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,(R Z5159 u78 78),Z1304,Z1304⟩,⟨Z2136,(R (R Z6008 u4 4) u68 68),Z2136,Z2136⟩,⟨Z2844,Z6946,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z472 12),Z4202,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1432 12),(R (R Z5452 u62 62) u126 126),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u12 Z2258 12),Z6380,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u63 Z3005 63),Z7346,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1649 80),(R (R Z5606 u62 62) u126 126),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2474 80),(R (R Z6721 u4 4) u68 68),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 Z3281 64),Z7803,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z1139,(R Z4842 u72 72),Z1139,Z1139⟩,⟨Z1957,(R Z5770 u100 100),Z1957,Z1957⟩,⟨(R u113 Z2615 113),(R (R Z6809 u4 4) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3563⟩⟩,⟨⟨⟨Z267,Z3848,Z267,Z267⟩,⟨Z1347,(R (R (R Z5188 u62 62) u78 78) u126 126),Z1347,Z1347⟩,⟨Z2178,Z6054,Z2178,Z2178⟩,⟨(R u64 Z2860 64),Z7049,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z551,Z4333,Z551,Z551⟩,⟨(R u93 Z1485 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z6436,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3048 u127 127),Z7535,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4723 u62 62) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1755,Z5654,Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R (R Z6739 u4 4) u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3378⟩,⟨⟨Z1172,(R (R Z4876 u72 72) u103 103),Z1172,Z1172⟩,⟨Z1984,(R (R Z5814 u62 62) u126 126),Z1984,Z1984⟩,⟨(R (R Z2679 u84 84) u100 100),(R (R Z6827 u4 4) u68 68),(R (R Z2679 u84 84) u100 100),(R (R Z2679 u84 84) u100 100)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1208 20),(R Z5096 u78 78),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2043,(R (R Z5866 u62 62) u126 126),Z2043,Z2043⟩,⟨Z2773,(R (R Z6850 u4 4) u68 68),Z2773,Z2773⟩⟩,⟨⟨Z340,(R Z3998 u72 72),Z340,Z340⟩,⟨Z1385,(R (R Z5266 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2217,Z6136,Z2217,Z2217⟩,⟨(R u113 Z2921 113),Z7138,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4464 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z5540 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z6528,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3071 64),Z7663,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),(R Z4799 u72 72),(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨Z1820,Z5699,Z1820,Z1820⟩,⟨(R u49 Z2532 49),(R (R Z6761 u4 4) u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1236,(R Z5129 u78 78),Z1236,Z1236⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z5984 u4 4) u68 68),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2817,(R (R Z6869 u4 4) u68 68),Z2817,Z2817⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4142 u78 78),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1412,Z5419,Z1412,Z1412⟩,⟨Z2238,Z6212,Z2238,Z2238⟩,⟨Z2976,Z7265,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z756 80),(R Z4568 u100 100),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1581 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2397 45),Z6660,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3103 u128 128),Z7734,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1116,(R Z4820 u72 72),Z1116,Z1116⟩,⟨Z1924,Z5740,Z1924,Z1924⟩,⟨(R u49 Z2579 49),(R (R Z6795 u4 4) u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3527⟩⟩,⟨⟨⟨Z194,Z3814,Z194,Z194⟩,⟨Z1323,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1323,Z1323⟩,⟨Z2156,(R (R Z6016 u4 4) u68 68),Z2156,Z2156⟩,⟨(R u64 Z2848 64),Z6952,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z505,Z4219,Z505,Z505⟩,⟨Z1446,Z5459,Z1446,Z1446⟩,⟨Z2269,Z6402,Z2269,Z2269⟩,⟨(R u63 Z3017 63),Z7378,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4667 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5623 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z6725 u4 4) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3319⟩,⟨⟨Z1144,(R Z4854 u72 72),Z1144,Z1144⟩,⟨Z1965,(R (R (R Z5781 u62 62) u100 100) u126 126),Z1965,Z1965⟩,⟨Z2628,(R (R Z6813 u4 4) u68 68),Z2628,Z2628⟩,Z3572⟩⟩,⟨⟨⟨Z272,Z3855,Z272,Z272⟩,⟨Z1354,Z5216,Z1354,Z1354⟩,⟨Z2183,Z6062,Z2183,Z2183⟩,⟨Z2872,Z7083,Z2872,Z2872⟩⟩,⟨⟨Z558,(R Z4340 u103 103),Z558,Z558⟩,⟨(R u93 Z1489 93),Z5490,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z6464,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3052,Z7572,Z3052,Z3052⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4755 u72 72) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1761 u100 100),Z5658,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2514 113),(R (R Z6743 u4 4) u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3392⟩,⟨⟨Z1182,(R (R (R (R Z4881 u62 62) u72 72) u103 103) u126 126),Z1182,Z1182⟩,⟨Z1998,(R (R (R Z5826 u62 62) u103 103) u126 126),Z1998,Z1998⟩,⟨(R u49 Z2687 49),(R (R Z6832 u4 4) u68 68),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1212 20),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2047,(R (R Z5958 u4 4) u68 68),Z2047,Z2047⟩,⟨(R Z2782 u126 126),(R (R Z6854 u4 4) u68 68),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4015 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1394,(R Z5277 u103 103),Z1394,Z1394⟩,⟨Z2222,Z6150,Z2222,Z2222⟩,⟨(R u113 Z2934 113),Z7159,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4506 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R (R (R Z5549 u62 62) u100 100) u126 126),Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6552,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3082,Z7670,Z3082,Z3082⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4805 u72 72) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1826,(R (R Z5705 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2552 113),(R (R Z6767 u4 4) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3464⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z5146 u62 62) u78 78) u126 126),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u45 Z2090 45),(R (R Z5992 u4 4) u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2836 u103 103),(R (R Z6874 u4 4) u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4160 u78 78) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1419 12),Z5426,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2242,Z6250,Z2242,Z2242⟩,⟨Z2988,Z7320,Z2988,Z2988⟩⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4584 u62 62) u100 100) u126 126),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1593 93),Z5581,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z6680,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7748,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z1124,(R Z4827 u72 72),Z1124,Z1124⟩,⟨Z1940,(R (R Z5750 u62 62) u126 126),Z1940,Z1940⟩,⟨(R u49 Z2591 49),(R (R Z6799 u4 4) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1333,(R (R Z5169 u78 78) u103 103),Z1333,Z1333⟩,⟨Z2162,(R (R Z6024 u4 4) u68 68),Z2162,Z2162⟩,⟨Z2852,Z6975,Z2852,Z2852⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4246 u62 62) u126 126),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5467 u100 100),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6412,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3029,Z7490,Z3029,Z3029⟩⟩,⟨⟨Z926,(R (R Z4688 u62 62) u126 126),Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5636 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2499 49),(R (R Z6729 u4 4) u68 68),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3328⟩,⟨⟨Z1148,(R (R Z4862 u72 72) u100 100),Z1148,Z1148⟩,⟨Z1969,(R Z5791 u103 103),Z1969,Z1969⟩,⟨(R u20 Z2648 20),(R (R Z6819 u4 4) u68 68),(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z3875,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1358,(R Z5227 u103 103),Z1358,Z1358⟩,⟨Z2187,Z6074,Z2187,Z2187⟩,⟨Z2879,Z7098,Z2879,Z2879⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4363 u62 62) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),Z5500,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z6472,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3056,Z7584,Z3056,Z3056⟩⟩,⟨⟨Z988,(R (R (R Z4760 u72 72) u78 78) u103 103),Z988,Z988⟩,⟨Z1773,(R Z5666 u100 100),Z1773,Z1773⟩,⟨(R u113 Z2518 113),(R (R Z6748 u4 4) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3399⟩,⟨⟨Z1194,(R (R (R Z4896 u62 62) u72 72) u126 126),Z1194,Z1194⟩,⟨Z2003,(R (R (R Z5835 u62 62) u103 103) u126 126),Z2003,Z2003⟩,⟨(R u113 Z2720 113),(R (R Z6836 u4 4) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1199,(R Z5064 u78 78),Z1199,Z1199⟩,⟨Z2035,(R (R Z5850 u62 62) u126 126),Z2035,Z2035⟩,⟨Z2757,(R (R Z6842 u4 4) u68 68),Z2757,Z2757⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨Z1370,(R (R Z5245 u62 62) u126 126),Z1370,Z1370⟩,⟨Z2199,Z6084,Z2199,Z2199⟩,⟨Z2889,Z7110,Z2889,Z2889⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4416 u62 62) u126 126),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1498 93),Z5521,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z6506,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3063 64),Z7635,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u20 Z996 20),(R Z4769 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1811,(R Z5684 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2524 49),(R (R Z6754 u4 4) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1218 20),(R Z5112 u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2053,(R (R Z5968 u4 4) u68 68),Z2053,Z2053⟩,⟨Z2787,(R (R Z6860 u4 4) u68 68),Z2787,Z2787⟩⟩,⟨⟨Z357,(R Z4034 u72 72),Z357,Z357⟩,⟨Z1403,(R (R (R Z5290 u62 62) u103 103) u126 126),Z1403,Z1403⟩,⟨Z2230,Z6180,Z2230,Z2230⟩,⟨(R Z2967 u62 62),Z7216,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z724,(R (R Z4548 u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1564 29),(R Z5562 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2384 45),Z6616,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3093,Z7698,Z3093,Z3093⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4813 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1844 u4 4),(R (R Z5723 u62 62) u126 126),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2557 113),(R (R Z6772 u4 4) u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5155 u62 62) u78 78) u100 100) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),(R (R Z6002 u4 4) u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,Z6905,Z2841,Z2841⟩⟩,⟨⟨Z459,Z4194,Z459,Z459⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R Z5441 u62 62) u126 126),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u12 Z2252 12),Z6356,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2997 u126 126),Z7341,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4614 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1640 80),(R (R Z5596 u62 62) u126 126),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2468 80),(R (R Z6718 u4 4) u68 68),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7778,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z1134,(R Z4838 u72 72),Z1134,Z1134⟩,⟨Z1953,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1953,Z1953⟩,⟨(R u113 Z2612 113),(R (R Z6806 u4 4) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3546⟩⟩,⟨⟨⟨Z261,Z3843,Z261,Z261⟩,⟨Z1344,(R Z5180 u78 78),Z1344,Z1344⟩,⟨Z2174,Z6048,Z2174,Z2174⟩,⟨(R u64 Z2857 64),Z7011,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z522 12),Z4318,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1477 29),Z5475,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6430,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3045,Z7506,Z3045,Z3045⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4715 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1735,(R (R Z5648 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2507 113),(R (R Z6736 u4 4) u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3372⟩,⟨⟨Z1167,(R Z4872 u72 72),Z1167,Z1167⟩,⟨Z1975,(R (R Z5809 u62 62) u126 126),Z1975,Z1975⟩,⟨(R Z2676 u84 84),(R (R Z6824 u4 4) u68 68),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1204,(R Z5090 u78 78),Z1204,Z1204⟩,⟨Z2040,(R (R Z5858 u62 62) u126 126),Z2040,Z2040⟩,⟨Z2764,(R (R Z6846 u4 4) u68 68),Z2764,Z2764⟩⟩,⟨⟨Z320,(R Z3990 u72 72),Z320,Z320⟩,⟨Z1382,Z5254,Z1382,Z1382⟩,⟨Z2213,Z6122,Z2213,Z2213⟩,⟨Z2893,Z7121,Z2893,Z2893⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),Z4446,(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u29 Z1503 29),Z5535,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z6522,Z2329,Z2329⟩,⟨Z3067,Z7655,Z3067,Z3067⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4776 u72 72) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1815 u100 100),Z5694,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2529 49),(R (R Z6758 u4 4) u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1225,(R Z5118 u78 78),Z1225,Z1225⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z5978 u4 4) u68 68),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u63 Z2801 63),(R (R Z6865 u4 4) u68 68),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),(R Z4130 u78 78),(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1409,Z5307,Z1409,Z1409⟩,⟨Z2235,Z6192,Z2235,Z2235⟩,⟨(R Z2971 u62 62),Z7238,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4560 u100 100) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5569,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6644,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R Z3100 u128 128),Z7708,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1108,(R Z4817 u72 72),Z1108,Z1108⟩,⟨(R u109 Z1905 109),Z5732,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),(R (R Z6777 u4 4) u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,(R Z5160 u78 78),Z1307,Z1307⟩,⟨Z2150,(R (R Z6010 u4 4) u68 68),Z2150,Z2150⟩,⟨(R u64 Z2845 64),Z6947,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z475 12),Z4206,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R Z5454 u100 100),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u12 Z2260 12),Z6382,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u63 Z3006 63),Z7351,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4643 u62 62) u103 103) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u128 128),(R Z5610 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u80 Z2476 80),(R (R Z6722 u4 4) u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R Z3290 u62 62) 64),Z7804,(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩,⟨⟨Z1140,(R Z4846 u72 72),Z1140,Z1140⟩,⟨Z1960,(R Z5771 u100 100),Z1960,Z1960⟩,⟨(R u113 Z2616 113),(R (R Z6810 u4 4) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3564⟩⟩,⟨⟨⟨Z268,Z3850,Z268,Z268⟩,⟨Z1348,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1348,Z1348⟩,⟨Z2179,Z6056,Z2179,Z2179⟩,⟨Z2867,Z7055,Z2867,Z2867⟩⟩,⟨⟨Z555,Z4334,Z555,Z555⟩,⟨(R u93 Z1486 93),(R Z5481 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6440,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3049,Z7547,Z3049,Z3049⟩⟩,⟨⟨Z962,(R (R Z4724 u62 62) u126 126),Z962,Z962⟩,⟨Z1756,(R Z5655 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R (R Z6740 u4 4) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3385⟩,⟨⟨Z1173,(R (R Z4877 u72 72) u103 103),Z1173,Z1173⟩,⟨Z1987,(R Z5819 u103 103),Z1987,Z1987⟩,⟨(R (R Z2680 u84 84) u100 100),(R (R Z6829 u4 4) u68 68),(R (R Z2680 u84 84) u100 100),(R (R Z2680 u84 84) u100 100)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1209,(R Z5097 u78 78),Z1209,Z1209⟩,⟨Z2044,(R (R Z5869 u62 62) u126 126),Z2044,Z2044⟩,⟨Z2776,(R (R Z6851 u4 4) u68 68),Z2776,Z2776⟩⟩,⟨⟨Z343,(R Z4008 u72 72),Z343,Z343⟩,⟨Z1388,(R Z5271 u100 100),Z1388,Z1388⟩,⟨Z2218,Z6138,Z2218,Z2218⟩,⟨(R u113 Z2927 113),Z7148,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4474 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),(R Z5542 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z6538,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3072,Z7667,Z3072,Z3072⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),(R Z4800 u72 72),(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1821,(R (R Z5700 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2549 113),(R (R Z6762 u4 4) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1242,(R (R Z5130 u78 78) u103 103),Z1242,Z1242⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R Z5986 u4 4) u68 68),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2820,(R (R Z6870 u4 4) u68 68),Z2820,Z2820⟩⟩,⟨⟨(R u1 Z408 1),(R Z4148 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z5420,Z1413,Z1413⟩,⟨Z2239,Z6224,Z2239,Z2239⟩,⟨Z2982,Z7269,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z759 80),(R Z4576 u100 100),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1582 93),Z5577,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6664,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R Z3104 u128 128),Z7735,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1118,(R Z4822 u72 72),Z1118,Z1118⟩,⟨Z1925,(R (R Z5741 u62 62) u126 126),Z1925,Z1925⟩,⟨(R u49 Z2587 49),(R (R Z6796 u4 4) u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3816,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z5165 u78 78) u103 103),Z1327,Z1327⟩,⟨Z2158,(R (R Z6018 u4 4) u68 68),Z2158,Z2158⟩,⟨(R u64 Z2849 64),Z6960,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4223 u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1452,Z5460,Z1452,Z1452⟩,⟨Z2271,Z6404,Z2271,Z2271⟩,⟨(R u63 Z3018 63),Z7379,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u20 Z895 20),(R (R Z4668 u62 62) u126 126),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5630 u62 62) u103 103) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z6726 u4 4) u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3320⟩,⟨⟨Z1145,(R Z4855 u72 72),Z1145,Z1145⟩,⟨Z1966,(R Z5783 u100 100),Z1966,Z1966⟩,⟨(R u20 Z2644 20),(R (R Z6814 u4 4) u68 68),(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3575⟩⟩,⟨⟨⟨Z283,Z3861,Z283,Z283⟩,⟨Z1355,Z5219,Z1355,Z1355⟩,⟨Z2184,Z6064,Z2184,Z2184⟩,⟨Z2873,Z7084,Z2873,Z2873⟩⟩,⟨⟨(R Z559 u76 76),Z4356,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),Z5491,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z6465,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3053 64),Z7576,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4756 u72 72) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1762 u100 100),Z5660,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2515 113),(R (R Z6744 u4 4) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3393⟩,⟨⟨Z1183,(R Z4886 u72 72),Z1183,Z1183⟩,⟨Z1999,(R (R (R Z5830 u62 62) u103 103) u126 126),Z1999,Z1999⟩,⟨(R u113 Z2708 113),(R (R Z6833 u4 4) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1213 20),(R Z5103 u78 78),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2048,(R (R Z5960 u4 4) u68 68),Z2048,Z2048⟩,⟨Z2783,(R (R Z6856 u4 4) u68 68),Z2783,Z2783⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4016 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1395,(R (R Z5283 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2223,Z6152,Z2223,Z2223⟩,⟨(R u113 Z2939 113),Z7177,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4520,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5551 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6560,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3086,Z7673,Z3086,Z3086⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4806 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,(R Z5710 u100 100),Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R (R Z6768 u4 4) u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,(R (R Z5148 u78 78) u100 100),Z1254,Z1254⟩,⟨(R u109 Z2110 109),(R (R Z5994 u4 4) u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6875 u4 4) u68 68),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4162 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5427,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨Z2244,Z6272,Z2244,Z2244⟩,⟨Z2992,Z7328,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z4591 u103 103),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨Z1606,(R (R Z5582 u62 62) u126 126),Z1606,Z1606⟩,⟨Z2435,(R (R Z6713 u4 4) u68 68),Z2435,Z2435⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7749,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z1127,(R Z4829 u72 72),Z1127,Z1127⟩,⟨Z1943,(R (R Z5753 u100 100) u103 103),Z1943,Z1943⟩,⟨(R u113 Z2602 113),(R (R Z6800 u4 4) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3824,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,(R (R (R (R Z5170 u62 62) u78 78) u103 103) u126 126),Z1335,Z1335⟩,⟨Z2164,Z6030,Z2164,Z2164⟩,⟨Z2853,Z6987,Z2853,Z2853⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4247 u62 62) u126 126),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5469 u100 100),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6420,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3033,Z7495,Z3033,Z3033⟩⟩,⟨⟨Z927,(R (R Z4702 u62 62) u126 126),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5641 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2500 49),(R (R Z6731 u4 4) u68 68),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3333⟩,⟨⟨Z1149,(R (R Z4864 u72 72) u100 100),Z1149,Z1149⟩,⟨Z1971,(R Z5792 u103 103),Z1971,Z1971⟩,⟨Z2649,(R (R Z6820 u4 4) u68 68),Z2649,Z2649⟩,Z3593⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3880,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1359,Z5231,Z1359,Z1359⟩,⟨Z2188,Z6076,Z2188,Z2188⟩,⟨Z2882,Z7099,Z2882,Z2882⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4364 u62 62) u126 126),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z6474,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3057 64),Z7601,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4761 u72 72) u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1774,(R (R (R Z5670 u62 62) u100 100) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R Z6750 u4 4) u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3432⟩,⟨⟨Z1195,(R (R (R Z4899 u62 62) u72 72) u126 126),Z1195,Z1195⟩,⟨Z2030,(R (R Z5841 u62 62) u126 126),Z2030,Z2030⟩,⟨Z2731,(R (R Z6837 u4 4) u68 68),Z2731,Z2731⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1200,(R (R Z5065 u78 78) u103 103),Z1200,Z1200⟩,⟨Z2036,Z5854,Z2036,Z2036⟩,⟨(R Z2758 u62 62),(R (R Z6843 u4 4) u68 68),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z308,Z3885,Z308,Z308⟩,⟨Z1375,Z5247,Z1375,Z1375⟩,⟨Z2209,Z6088,Z2209,Z2209⟩,⟨(R Z2890 u128 128),Z7111,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),Z4422,(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1499 93),(R Z5524 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6508,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3064 64),Z7637,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u20 Z998 20),(R Z4771 u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5685 u62 62) u103 103) u126 126),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2525 49),(R (R Z6755 u4 4) u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1219 20),(R (R (R Z5113 u62 62) u78 78) u126 126),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2054,(R (R Z5974 u4 4) u68 68),Z2054,Z2054⟩,⟨(R u63 Z2795 63),(R (R Z6861 u4 4) u68 68),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z363,(R (R (R Z4042 u62 62) u72 72) u126 126),Z363,Z363⟩,⟨Z1406,(R (R Z5296 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2231,Z6182,Z2231,Z2231⟩,⟨(R Z2968 u62 62),Z7221,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4555 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5563 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6632,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3094,Z7701,Z3094,Z3094⟩⟩,⟨⟨Z1091,(R Z4814 u72 72),Z1091,Z1091⟩,⟨Z1871,(R Z5725 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2558 113),(R (R Z6773 u4 4) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R (R Z5157 u78 78) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),(R (R Z6004 u4 4) u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2842 64),Z6914,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u12 Z460 12),Z4196,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1429 12),Z5445,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u12 Z2255 12),Z6358,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2998 u126 126),Z7343,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4615 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1644 80),Z5601,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2470 80),(R (R Z6719 u4 4) u68 68),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7797,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨Z1135,(R Z4840 u72 72),Z1135,Z1135⟩,⟨Z1954,(R (R Z5764 u100 100) u103 103),Z1954,Z1954⟩,⟨(R u113 Z2613 113),(R (R Z6807 u4 4) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3547⟩⟩,⟨⟨⟨Z262,Z3845,Z262,Z262⟩,⟨Z1345,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1345,Z1345⟩,⟨Z2176,Z6050,Z2176,Z2176⟩,⟨(R u64 Z2858 64),Z7017,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z531,Z4326,Z531,Z531⟩,⟨(R (R u29 Z1483 29) u61 61),Z5476,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2299 45),Z6432,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3046 u127 127),Z7516,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z934,(R (R Z4716 u62 62) u126 126),Z934,Z934⟩,⟨Z1736,(R (R Z5650 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2508 113),(R (R Z6737 u4 4) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3373⟩,⟨⟨Z1169,(R Z4873 u72 72),Z1169,Z1169⟩,⟨Z1976,Z5811,Z1976,Z1976⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z6825 u4 4) u68 68),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1206 20),(R (R Z5092 u78 78) u100 100),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2041,(R (R Z5860 u62 62) u126 126),Z2041,Z2041⟩,⟨Z2770,(R (R Z6848 u4 4) u68 68),Z2770,Z2770⟩⟩,⟨⟨Z323,(R Z3992 u72 72),Z323,Z323⟩,⟨Z1383,Z5255,Z1383,Z1383⟩,⟨Z2214,Z6130,Z2214,Z2214⟩,⟨(R u49 Z2895 49),Z7122,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R Z4462 u62 62) u126 126),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5538,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z6524,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3069 64),Z7661,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4781 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1817 u103 103),Z5695,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z6759 u4 4) u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1229,(R Z5122 u78 78),Z1229,Z1229⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z5980 u4 4) u68 68),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u63 Z2807 63),(R (R Z6866 u4 4) u68 68),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4132 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1410,(R (R Z5308 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2236,Z6206,Z2236,Z2236⟩,⟨(R Z2972 u62 62),Z7240,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z750,(R Z4564 u100 100),Z750,Z750⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5570 u62 62) u126 126),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2395 45),Z6648,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3101 u128 128),Z7716,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1111,(R (R Z4818 u72 72) u103 103),Z1111,Z1111⟩,⟨(R u109 Z1906 109),Z5734,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),(R (R Z6793 u4 4) u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1321,(R Z5161 u78 78),Z1321,Z1321⟩,⟨Z2151,(R (R Z6012 u4 4) u68 68),Z2151,Z2151⟩,⟨Z2846,Z6948,Z2846,Z2846⟩⟩,⟨⟨Z478,(R Z4215 u100 100),Z478,Z478⟩,⟨Z1440,Z5455,Z1440,Z1440⟩,⟨(R u12 Z2261 12),Z6388,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u63 Z3011 63),Z7370,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4644 u62 62) u103 103) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5615 u62 62) u100 100) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2479 80),(R (R Z6723 u4 4) u68 68),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3317,Z7808,Z3317,Z3317⟩⟩,⟨⟨Z1142,(R (R (R Z4847 u62 62) u72 72) u126 126),Z1142,Z1142⟩,⟨Z1962,(R (R (R Z5772 u62 62) u100 100) u126 126),Z1962,Z1962⟩,⟨(R u113 Z2617 113),(R (R Z6811 u4 4) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3566⟩⟩,⟨⟨⟨Z269,Z3852,Z269,Z269⟩,⟨Z1349,Z5208,Z1349,Z1349⟩,⟨Z2180,Z6058,Z2180,Z2180⟩,⟨Z2869,Z7056,Z2869,Z2869⟩⟩,⟨⟨Z556,Z4336,Z556,Z556⟩,⟨(R u93 Z1487 93),(R Z5482 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6454,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3050 u127 127),Z7567,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z979,(R (R Z4751 u72 72) u78 78),Z979,Z979⟩,⟨(R Z1759 u100 100),Z5656,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2512 113),(R (R Z6741 u4 4) u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3388⟩,⟨⟨Z1180,(R (R Z4879 u72 72) u103 103),Z1180,Z1180⟩,⟨Z1990,(R (R (R Z5821 u62 62) u103 103) u126 126),Z1990,Z1990⟩,⟨Z2681,(R (R Z6830 u4 4) u68 68),Z2681,Z2681⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1210,(R Z5098 u78 78),Z1210,Z1210⟩,⟨Z2045,(R (R Z5954 u4 4) u68 68),Z2045,Z2045⟩,⟨Z2779,(R (R Z6852 u4 4) u68 68),Z2779,Z2779⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4011 u72 72) u100 100),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1390,(R Z5273 u100 100),Z1390,Z1390⟩,⟨Z2219,Z6140,Z2219,Z2219⟩,⟨(R u113 Z2928 113),Z7152,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4490,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2336 45),Z6544,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3080,Z7668,Z3080,Z3080⟩⟩,⟨⟨Z1042,(R Z4802 u72 72),Z1042,Z1042⟩,⟨Z1823,Z5702,Z1823,Z1823⟩,⟨(R u113 Z2550 113),(R (R Z6765 u4 4) u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z5136 u62 62) u78 78) u126 126),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2083,(R (R Z5988 u4 4) u68 68),Z2083,Z2083⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6871 u4 4) u68 68),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4154 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1415 20),Z5422,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2240,Z6238,Z2240,Z2240⟩,⟨Z2986,Z7309,Z2986,Z2986⟩⟩,⟨⟨(R u80 Z760 80),(R Z4580 u100 100),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1590 93),Z5578,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z6674,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7741,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1121,(R Z4823 u72 72),Z1121,Z1121⟩,⟨Z1936,(R (R Z5745 u62 62) u126 126),Z1936,Z1936⟩,⟨(R u49 Z2589 49),(R (R Z6797 u4 4) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3817,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1328,(R (R Z5167 u78 78) u103 103),Z1328,Z1328⟩,⟨Z2159,(R (R Z6020 u4 4) u68 68),Z2159,Z2159⟩,⟨Z2850,Z6971,Z2850,Z2850⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4231,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5462 u62 62) u126 126),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2274,Z6406,Z2274,Z2274⟩,⟨Z3023,Z7381,Z3023,Z3023⟩⟩,⟨⟨(R u20 Z898 20),(R (R Z4685 u62 62) u126 126),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5633,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z6727 u4 4) u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3325⟩,⟨⟨Z1146,(R (R (R Z4857 u62 62) u72 72) u126 126),Z1146,Z1146⟩,⟨Z1967,(R (R (R Z5784 u62 62) u100 100) u126 126),Z1967,Z1967⟩,⟨Z2645,(R (R Z6816 u4 4) u68 68),Z2645,Z2645⟩,Z3578⟩⟩,⟨⟨⟨Z292,Z3866,Z292,Z292⟩,⟨Z1356,(R (R Z5220 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2185,Z6070,Z2185,Z2185⟩,⟨Z2876,Z7086,Z2876,Z2876⟩⟩,⟨⟨(R Z560 u76 76),Z4358,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6468,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3054,Z7580,Z3054,Z3054⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4758 u72 72) u78 78) u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1765,(R (R Z5661 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R (R Z6745 u4 4) u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3395⟩,⟨⟨Z1184,(R (R (R Z4887 u62 62) u72 72) u126 126),Z1184,Z1184⟩,⟨Z2001,(R Z5832 u103 103),Z2001,Z2001⟩,⟨(R u113 Z2713 113),(R (R Z6834 u4 4) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1214 20),(R Z5106 u78 78),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2049,(R (R Z5962 u4 4) u68 68),Z2049,Z2049⟩,⟨(R Z2784 u126 126),(R (R Z6857 u4 4) u68 68),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4017 u72 72) u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1396,(R Z5287 u103 103),Z1396,Z1396⟩,⟨Z2224,Z6154,Z2224,Z2224⟩,⟨Z2942,Z7204,Z2942,Z2942⟩⟩,⟨⟨(R Z693 u16 16),(R Z4524 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),Z5556,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6572,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3087,Z7674,Z3087,Z3087⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4807 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,(R (R (R Z5715 u62 62) u100 100) u126 126),Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R (R Z6769 u4 4) u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z5149 u78 78) u100 100) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),(R (R Z5996 u4 4) u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6876 u4 4) u68 68),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1423 12),(R (R Z5429 u62 62) u126 126),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u12 Z2246 12),Z6350,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2993 u126 126),Z7330,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4596,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u64 Z1624 64),(R (R Z5584 u62 62) u126 126),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u64 Z2452 64),(R (R Z6714 u4 4) u68 68),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z7769,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z1128,(R (R Z4830 u72 72) u103 103),Z1128,Z1128⟩,⟨Z1946,(R Z5754 u100 100),Z1946,Z1946⟩,⟨(R u113 Z2603 113),(R (R Z6801 u4 4) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3540⟩⟩,⟨⟨⟨Z244,Z3825,Z244,Z244⟩,⟨Z1336,(R Z5173 u78 78),Z1336,Z1336⟩,⟨Z2165,Z6032,Z2165,Z2165⟩,⟨(R u64 Z2854 64),Z6994,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z512,Z4313,Z512,Z512⟩,⟨(R u29 Z1468 29),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6424,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3034,Z7501,Z3034,Z3034⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4703 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,Z5644,Z1712,Z1712⟩,⟨(R u49 Z2502 49),(R (R Z6732 u4 4) u68 68),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3335⟩,⟨⟨Z1154,(R (R (R (R Z4866 u62 62) u72 72) u100 100) u126 126),Z1154,Z1154⟩,⟨Z1972,(R (R (R Z5794 u62 62) u103 103) u126 126),Z1972,Z1972⟩,⟨Z2659,(R (R Z6821 u4 4) u68 68),Z2659,Z2659⟩,Z3594⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),Z3881,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1360,Z5232,Z1360,Z1360⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨Z2885,Z7100,Z2885,Z2885⟩⟩,⟨⟨(R u12 Z568 12),Z4410,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1495 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z6478,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3058 64),Z7606,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4763 u72 72) u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1788,(R Z5672 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2521 113),(R (R Z6751 u4 4) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3433⟩,⟨⟨Z1196,(R (R (R Z4901 u62 62) u72 72) u126 126),Z1196,Z1196⟩,⟨Z2031,(R (R Z5845 u62 62) u126 126),Z2031,Z2031⟩,⟨Z2734,(R (R Z6839 u4 4) u68 68),Z2734,Z2734⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30704 ok30704)
