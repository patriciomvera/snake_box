import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s35666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 1107986672933322766) (lf 57349)) (node (lf 11611234443) (lf 1135017070347386952) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 810743595673223214) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 891797947900542990) (lf 1892515) (lf 1892515))) (node (node (lf 598025) (lf 3440987) (lf 891813892295540772) (lf 598025)) (node (lf 3288719405) (lf 810742494416699420) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472097464516) (lf 9298077846437966217268) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 891809493645049904) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 10939383836) (lf 1062957276547874884) (lf 46732801187861)) (node (lf 135802102669491) (lf 1080980466318344220) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 8855392024062220468288) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 6493884492663606050824) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 319523) (lf 1008901980485435427) (lf 319523) (lf 319523)) (node (lf 1135012671898681516) (lf 8855446048566051340318) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1827037) (lf 1130481580922486792) (lf 1827037) (lf 1827037)) (node (lf 206716105818216) (lf 7969669056758351577100) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 1597587) (lf 3457325) (lf 9076590799171296296980) (lf 1597587)) (node (lf 90671650296583557193433100) (lf 116559171977294) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964745) (lf 9298023799943902789678) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 882790749048438804) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167620109) (lf 3211625) (lf 9076689887159191650340) (lf 5167620109)) (node (lf 16174686381) (lf 954858784151683100) (lf 16174686381) (lf 16174686381)) (node (lf 6510207049) (lf 7379562420672666271798) (lf 6510207049) (lf 6510207049)) (node (lf 68726792233005) (lf 138003206307928) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84023517546408279781031942) (lf 138551552344092) (lf 9076689904751377694788) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 9297933719155262193694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215052822) (lf 7896161336625625464904) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662515) (lf 6493992579054663139336) (lf 16443662515) (lf 16443662515))) (node (node (lf 12148056197) (lf 1080962874132160564) (lf 12148056197) (lf 12148056197)) (node (lf 12819292319) (lf 7822230229749414133804) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 972862740790706184) (lf 6510321749) (lf 6510321749)) (node (lf 16980484317) (lf 8781442889593360089100) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 7305649325995941199894) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 963886874261880899) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502125705) (lf 8855392014166615818286) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 882795697320525860) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 3391869) (lf 882806693846089776) (lf 96217938911371)) (node (lf 11363716799950764785684) (lf 100060793061404) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16309199059) (lf 8855355989767643299894) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 1130534361507938372) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972860937) (lf 1080950779504255006) (lf 9076861052532334362712) (lf 5972860937)) (node (lf 1548467) (lf 7822239229252087496734) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061472918) (lf 8855392030659290234956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 7305793433487435923464) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100617059360903) (lf 900827140743299136) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 7896071249239915102252) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 1130493675819008012) (lf 1826911) (lf 1826911)) (node (lf 16107962560) (lf 9076861010750892507148) (lf 16107962560) (lf 16107962560)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 6494001601647080685604) (lf 2617434119)) (node (lf 97318524510351) (lf 1135030259721961539) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 864790089736650804) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 882796796832153638) (lf 16577781927) (lf 16577781927))) (node (node (lf 401421) (lf 94568939094044) (lf 8707836077074692112432) (lf 401421)) (node (lf 9002857885867424759956) (lf 1008916274136809500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 900825483825446976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090799) (lf 1130534362850115672) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 85837127663780156267462668) (lf 963864884028997667) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 918821190637289502) (lf 4362575925) (lf 4362575925)) (node (lf 794713) (lf 1135039055815114830) (lf 794713) (lf 794713)) (node (lf 974903) (lf 828740406157099020) (lf 974903) (lf 974903))) (node (node (lf 15637880997) (lf 918844286085726280) (lf 15637880997) (lf 15637880997)) (node (lf 112713432342661) (lf 963864884029276204) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 1130533258238197772) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375377) (lf 8560027918612425900046) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 7969669061156398088212) (lf 1138821)) (node (lf 15771984011) (lf 112163272900684) (lf 15771984011) (lf 15771984011)) (node (lf 1035937878814244998) (lf 7379517380278345973806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 1130531059349127182) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3375457) (lf 1098979475154960420) (lf 1138699)) (node (lf 4362477613) (lf 918828887084204060) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 1080962874132250676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 1044931880975925296) (lf 16040943787) (lf 16040943787))) (node (node (lf 116558232961156) (lf 116553870237724) (lf 1107994372333289542) (lf 116558232961156)) (node (lf 101717107859607) (lf 1135024762163740700) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 9298167925027583557696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194349) (lf 9076428662987640897544) (lf 16175194349) (lf 16175194349))) (node (node (lf 1368227) (lf 1080959579020197934) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 7379481350381815316524) (lf 4362592287) (lf 4362592287)) (node (lf 1810587) (lf 738675560167014408) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 828752500785184780) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1062950677062189076) (lf 1409359877)) (node (lf 90673421238059478307602444) (lf 117658683621454) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 4899512329) (lf 9298059828740921819182) (lf 4899512329) (lf 4899512329)) (node (lf 15638241477) (lf 1130500273559961622) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 3309933) (lf 8707908128071660404772) (lf 112711552835717)) (node (lf 3691421747) (lf 1135002771930857500) (lf 3691421747) (lf 3691421747)) (node (lf 6510190665) (lf 8855301946572114755638) (lf 6510190665) (lf 6510190665)) (node (lf 132507057873069) (lf 138004682702958) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488007) (lf 783715955963707422) (lf 9076843027138708570180) (lf 100615985488007)) (node (lf 12416639157) (lf 7822203200455068467230) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 8265105225299742343240) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 6494001586253917896712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125906229436549) (lf 900827140072210486) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702576) (lf 9297969755648862617644) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 1062934733338279944) (lf 6241820749) (lf 6241820749)) (node (lf 210014640652382) (lf 891813890684928012) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 828759098526138390) (lf 11074183301)) (node (lf 1433647) (lf 1080980466318344259) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 9298122879135705120814) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 972867689868099620) (lf 7449927719) (lf 7449927719))) (node (node (lf 95667109314694) (lf 3506557) (lf 1062950678941237296) (lf 95667109314694)) (node (lf 134702322573477) (lf 1135007169977434140) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 1008906378532208694) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368015970476) (lf 1130522267014070342) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 153937533648904) (lf 783720904101576748) (lf 9076870070726705397868) (lf 153937533648904)) (node (lf 1564851) (lf 9297978755151535980574) (lf 1564851) (lf 1564851)) (node (lf 5973401685) (lf 8855446073854818779212) (lf 5973401685) (lf 5973401685)) (node (lf 139104664330421) (lf 8781532959386884407304) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416508069) (lf 105564055650368) (lf 12416508069) (lf 12416508069)) (node (lf 1614019) (lf 900814488709169196) (lf 1614019) (lf 1614019)) (node (lf 6510338079) (lf 101164465217548) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 828743704826249230) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3375445) (lf 9002758795676143108132) (lf 10134560903)) (node (lf 131403384971407) (lf 1135039060579942512) (lf 131403384971407) (lf 131403384971407)) (node (lf 7315497035) (lf 7527172400960118521908) (lf 7315497035) (lf 7315497035)) (node (lf 7584161865) (lf 1044926383417786406) (lf 7584161865) (lf 7584161865))) (node (node (lf 12013707411) (lf 98966985670684) (lf 8707908134668730171440) (lf 12013707411)) (node (lf 1499191) (lf 954875276826345500) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 8855337980866691924032) (lf 119311307530437) (lf 119311307530437)) (node (lf 1080995317913796782) (lf 1130533264412213352) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960982613777399822) (lf 1008900880973979692) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 9298077834343338311710) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 8855446078252865290324) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805995245751) (lf 5534689831825006821388) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15637815433) (lf 109964249645128) (lf 15637815433) (lf 15637815433)) (node (lf 117111747289221) (lf 8265096202707324796972) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843417) (lf 698140415144149006) (lf 1843417) (lf 1843417)) (node (lf 3375385) (lf 9076536752677232869390) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 9002749779680795328532) (lf 1138823)) (node (lf 59926672416811) (lf 1008918477656555596) (lf 59926672416811) (lf 59926672416811)) (node (lf 4899528773) (lf 8264961095818015064110) (lf 4899528773) (lf 4899528773)) (node (lf 1876069) (lf 1130537656418992142) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3514795) (lf 8560172045895129923620) (lf 11476770955)) (node (lf 11216124835161333678124) (lf 1008900880973791260) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5302181903) (lf 8855392017465150701620) (lf 5302181903) (lf 5302181903)) (node (lf 68726792478797) (lf 1071953478740197424) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1237015) (lf 123156241842204) (lf 1099005864776204392) (lf 1237015)) (node (lf 135801968418983) (lf 6715389548831227346974) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 8265060189303468556360) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175177905) (lf 828740405888663560) (lf 16175177905) (lf 16175177905))) (node (node (lf 10773132750418740527108) (lf 1135014320159031342) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516151) (lf 8264925065921484406828) (lf 516151) (lf 516151)) (node (lf 1826971) (lf 792718755695558664) (lf 1826971) (lf 1826971)) (node (lf 1711436585663037532) (lf 9076536751577721241612) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 9002893894868871446548) (lf 2483134469)) (node (lf 97318390243469) (lf 123151745400899) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047159881) (lf 8855355985369596788782) (lf 7047159881) (lf 7047159881)) (node (lf 15906676901) (lf 1071941933532561430) (lf 15906676901) (lf 15906676901))) (node (node (lf 112161729912970) (lf 3375481) (lf 7305703377987562766374) (lf 112161729912970)) (node (lf 16308936883) (lf 918833285130780700) (lf 16308936883) (lf 16308936883)) (node (lf 794697) (lf 7822320307239519846454) (lf 794697) (lf 794697)) (node (lf 132507057823949) (lf 1130512371275055172) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 819742003734659206) (lf 900806791725080606) (lf 8781623065464292442182) (lf 819742003734659206)) (node (lf 516157) (lf 6715425577628246376478) (lf 516157) (lf 516157)) (node (lf 135804116164759) (lf 9298167929425630068808) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329415221) (lf 7969786148149640167432) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10847144912193109418018) (lf 1008913531129298998) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 175926223011888) (lf 819749695416352812) (lf 175926223011888) (lf 175926223011888)) (node (lf 6241755165) (lf 1098963530357309448) (lf 6241755165) (lf 6241755165)) (node (lf 1720439936224313406) (lf 1098979473544347660) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1105927) (lf 3522881) (lf 891813891356016662) (lf 1105927)) (node (lf 61026184060943) (lf 1008923977362178134) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044945627757707400) (lf 7379517383576880857140) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040927463) (lf 1130533259848810532) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739465) (lf 3408255) (lf 7969876242132420296752) (lf 1006739465)) (node (lf 101716973625493) (lf 954868679756480540) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 8855392018564662329398) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211023) (lf 1130533262130511942) (lf 7584211023) (lf 7584211023))) (node (node (lf 221195) (lf 864785697394393132) (lf 221195) (lf 221195)) (node (lf 1466539) (lf 8855301933377975222302) (lf 1466539) (lf 1466539)) (node (lf 5973401673) (lf 1008922871206674510) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513849524) (lf 8781541966586139164680) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 11879637129) (lf 963875884313002048) (lf 11879637129) (lf 11879637129)) (node (lf 1613893) (lf 9298059827641410191404) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 1130511268005314572) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 8781325797102559870990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 7305703376888051138596) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 900806791724777500) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 8265042163909842763828) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257865) (lf 1071947981182058534) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161436819) (lf 105564055535644) (lf 8781713125362212110384) (lf 14161436819)) (node (lf 65425170161703) (lf 1135019264605519900) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470319253) (lf 8855355995265201438784) (lf 134704470319253) (lf 134704470319253)) (node (lf 1974385) (lf 1130537662727225452) (lf 1974385) (lf 1974385))) (node (node (lf 14966579343) (lf 1135014320024813612) (lf 14966579343) (lf 14966579343)) (node (lf 8389107757) (lf 1080950779504345118) (lf 8389107757) (lf 8389107757)) (node (lf 123159866687688) (lf 9298167937122211463254) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805928128694) (lf 828743704692031500) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1044931881714614408) (lf 963880277192015939) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412670172895966150788) (lf 8855401020266358947884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1130493675953225742) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 7969786151448175050766) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 8560081965106489327636) (lf 1204363)) (node (lf 33538393350157) (lf 1135019267223158860) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286983) (lf 864786791201767470) (lf 5973286983) (lf 5973286983)) (node (lf 7047258149) (lf 1130494775867523092) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3228003) (lf 7969885242734605287460) (lf 13624500363)) (node (lf 12953460911) (lf 864786790262095900) (lf 12953460911) (lf 12953460911)) (node (lf 5302231113) (lf 9298122882434240004148) (lf 5302231113) (lf 5302231113)) (node (lf 68727060930605) (lf 1107982275759226928) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3691241495) (lf 131948912074780) (lf 1108019661100728436) (lf 3691241495)) (node (lf 135801968320663) (lf 7822194193255813709854) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 963880277192065096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679251) (lf 6493929528659879837704) (lf 7852679251) (lf 7852679251))) (node (node (lf 88255274414894044026257412) (lf 963869287243235380) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 7084360466799689891884) (lf 12953575607) (lf 12953575607)) (node (lf 2056395) (lf 882790748243132424) (lf 2056395) (lf 2056395)) (node (lf 14020088509751603462204) (lf 7305703363693911605260) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 6125057705276382412822) (lf 4630814725)) (node (lf 130304812884133) (lf 131954482479182) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125765) (lf 1008901980485697582) (lf 119310502125765) (lf 119310502125765)) (node (lf 9003074085041038983332) (lf 792723704772952100) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3154370575) (lf 3539321) (lf 1107986674543935526) (lf 3154370575)) (node (lf 8929043885775664726162) (lf 1135006070465789980) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 9298059833138968330294) (lf 5839167571) (lf 5839167571)) (node (lf 132507057627309) (lf 1130531062973005892) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870386419851398) (lf 86866653634590) (lf 8707908156658962727000) (lf 963870386419851398)) (node (lf 516139) (lf 8264952079822667284510) (lf 516139) (lf 516139)) (node (lf 9076798002144061571270) (lf 1008918473160114252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 1044936277747367944) (lf 8389566517) (lf 8389566517))) (node (node (lf 11745419399) (lf 1135007169977540662) (lf 11745419399) (lf 11745419399)) (node (lf 12953526449) (lf 7379562415175108132908) (lf 12953526449) (lf 12953526449)) (node (lf 16980386013) (lf 698136016963354636) (lf 16980386013) (lf 16980386013)) (node (lf 16175079617) (lf 9002983962463372509196) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 8560172038198548529174) (lf 4764803079)) (node (lf 91277957943850287122169894) (lf 1080987066810892384) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 8855256909476329340980) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 1130538757407031332) (lf 16577847527) (lf 16577847527))) (node (node (lf 122889) (lf 3539327) (lf 7969885249331675054128) (lf 122889)) (node (lf 134702859460757) (lf 918844280247222300) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995510293) (lf 8855446061760190873654) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449927759) (lf 1130538759688732742) (lf 7449927759) (lf 7449927759))) (node (node (lf 10478020865789331144716) (lf 918841537910636588) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056363) (lf 7896107270340352737310) (lf 2056363) (lf 2056363)) (node (lf 5973385289) (lf 1080981565829988430) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 9076861008551869251592) (lf 2023543) (lf 2023543))) (node (node (lf 12416589989) (lf 1080969474624847936) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115941660810297348) (lf 8265060173910305767468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321375) (lf 1130522263121756172) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 828752500919402510) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 8781442902787499622436) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 963857187447488540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 7822338320538517733428) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145161) (lf 101166882185264) (lf 16175145161) (lf 16175145161))) (node (node (lf 1946329093) (lf 109964249595932) (lf 9076870037741356564528) (lf 1946329093)) (node (lf 11437512784544503578646) (lf 131948912164892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704738771093) (lf 1080969471202017344) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211049) (lf 1130538762775740532) (lf 7584211049) (lf 7584211049))) (node (node (lf 1835166) (lf 918829992434565166) (lf 1835166) (lf 1835166)) (node (lf 16980123837) (lf 8855392005370522796062) (lf 16980123837) (lf 16980123837)) (node (lf 778323) (lf 16845832219) (lf 778323) (lf 778323)) (node (lf 7986913385) (lf 9002677717688710758412) (lf 7986913385) (lf 7986913385))) (node (node (lf 1400875) (lf 1080973869248479299) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 9298239971626505338924) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876131) (lf 1130500273023090702) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 972878684111962126) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 548871) (lf 3440927) (lf 9076861011850404134926) (lf 548871)) (node (lf 15772000427) (lf 112155421147171) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 8264952088618760306734) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 1130512367651176462) (lf 1990891) (lf 1990891))) (node (node (lf 13490004103) (lf 3490139) (lf 972878685588357156) (lf 13490004103)) (node (lf 4362477615) (lf 819749693805658140) (lf 4362477615) (lf 4362477615)) (node (lf 990904631520952460) (lf 954862082686828596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726091) (lf 1130512369932877872) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283283) (lf 5235040284) (lf 972886383511928902) (lf 117110136283283)) (node (lf 105015777091751) (lf 1135023662652096540) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 9298113881832055013440) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194609) (lf 828739306377019400) (lf 7584194609) (lf 7584194609))) (node (node (lf 352291) (lf 1008901984982138926) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 9298239963929923944478) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 698139315229851656) (lf 1810643) (lf 1810643)) (node (lf 206716105818200) (lf 9076473701182937939980) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 882806691967041556) (lf 7158066364012550996100)) (node (lf 90673421184014633310388236) (lf 116553870327875) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 900815588220796974) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1130512368053829652) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167751181) (lf 3309929) (lf 8560262117887677497380) (lf 5167751181)) (node (lf 132504104607917) (lf 963865983540641820) (lf 132504104607917) (lf 132504104607917)) (node (lf 647241) (lf 7527136373262611120182) (lf 647241) (lf 647241)) (node (lf 110016824881924623630630988) (lf 138004280049768) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 100615985488019) (lf 774708756708950046) (lf 8560262135479863541828) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 7084333437505344225310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 8265096218100487585864) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 828752500516749320) (lf 16577880275) (lf 16577880275))) (node (node (lf 15369412773) (lf 1135006073083625524) (lf 15369412773) (lf 15369412773)) (node (lf 12819226783) (lf 7896017206044386557996) (lf 12819226783) (lf 12819226783)) (node (lf 6510321741) (lf 1130522262853320712) (lf 6510321741) (lf 6510321741)) (node (lf 16980484285) (lf 9002803818478277361676) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 7969732112650693017622) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 1008922871206674499) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 9298113871936450363438) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 1130511269615927332) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911367) (lf 3416479) (lf 891813893100847152) (lf 96217938911367)) (node (lf 11363716799950764670996) (lf 963870381587218460) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14295916691) (lf 9298077847537477845046) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167116) (lf 1130537660042870852) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 153933104447496) (lf 1134996726899245086) (lf 9076870059731589120088) (lf 153933104447496)) (node (lf 1548459) (lf 7896026205547059920926) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 9298113888429124780108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134706483601589) (lf 7969876220142187741192) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 127005875364007) (lf 918839888039215168) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 8855301941074556616748) (lf 581699) (lf 581699)) (node (lf 6510338135) (lf 1130494775330652172) (lf 6510338135) (lf 6510338135)) (node (lf 138554573062336) (lf 9076897039547911536652) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 828753601907441700) (lf 4764917767)) (node (lf 131403519221927) (lf 1135030264486920288) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772246155) (lf 7822284277342989189172) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 1130511269750145062) (lf 15503777959) (lf 15503777959))) (node (node (lf 401417) (lf 107213926793244) (lf 8781623053369664536624) (lf 401417)) (node (lf 9002839869819446395028) (lf 1080973869248479260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 7822320312737077985344) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192058031) (lf 1130537661385048152) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302559) (lf 963864889196724268) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 7822338308443889827870) (lf 4362575917) (lf 4362575917)) (node (lf 729161) (lf 8265105231896812109908) (lf 729161) (lf 729161)) (node (lf 7986667575) (lf 7305550241306580729868) (lf 7986667575) (lf 7986667575))) (node (node (lf 15637717129) (lf 918844288233209928) (lf 15637717129) (lf 15637717129)) (node (lf 125908377215173) (lf 1008900880974069804) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321433) (lf 1130534357749841932) (lf 15101321433) (lf 15101321433)) (node (lf 3408145) (lf 8707601871202370748430) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 6493992585651732906004) (lf 1204357)) (node (lf 8633859947400709554314) (lf 954875284275494988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 7527091332868290822190) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 1062934733740933134) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3408225) (lf 1107986674409717796) (lf 1006739467)) (node (lf 62126769446957) (lf 94563234840604) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097415308) (lf 1135006070466002996) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15772246187) (lf 1130531061630828592) (lf 15772246187) (lf 15772246187))) (node (node (lf 116560313360530) (lf 116561319460892) (lf 1044953873154637912) (lf 116560313360530)) (node (lf 135802102669479) (lf 1080987063388209180) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 9298239982621621616704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194345) (lf 5460875831733246869512) (lf 16175194345) (lf 16175194345))) (node (node (lf 1400995) (lf 1080959575597277230) (lf 1400995) (lf 1400995)) (node (lf 532543) (lf 7527055302971760164908) (lf 532543) (lf 532543)) (node (lf 1827027) (lf 1130493675550572552) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 7305649320498383061004) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 1071957876316946452) (lf 2483101701)) (node (lf 97318390292621) (lf 117653516173379) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745221) (lf 918829986730311726) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 138001058545686) (lf 15638241445) (lf 15638241445))) (node (node (lf 94567463469188) (lf 3244399) (lf 8781695104366632828964) (lf 94567463469188)) (node (lf 3557187603) (lf 819754091852234780) (lf 3557187603) (lf 3557187603)) (node (lf 630857) (lf 9298023804341949300790) (lf 630857) (lf 630857)) (node (lf 139104127639757) (lf 138005085356148) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171532423) (lf 783713201077731358) (lf 9076861041537218084932) (lf 118208171532423)) (node (lf 12953526455) (lf 8264925058224903012382) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415255) (lf 8855401035659521736776) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 828759097586614280) (lf 2007157) (lf 2007157))) (node (node (lf 8412526040113556504708) (lf 100066497511478) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 7084369473998944649260) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389369941) (lf 1130533257969762312) (lf 8389369941) (lf 8389369941)) (node (lf 210014640652350) (lf 972878683977744396) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 7969786155846221561878) (lf 13221666949)) (node (lf 26941189349415) (lf 1135023665269669972) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906121) (lf 8855446057362144362542) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798663) (lf 1130522264732368932) (lf 7986798663) (lf 7986798663))) (node (node (lf 95668115988618) (lf 3539325) (lf 1071957878195994672) (lf 95668115988618)) (node (lf 134702322573461) (lf 900825483422728220) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 1080963973643878454) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298226494919463764140) (lf 1044943975603830854) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 153937533632520) (lf 878297596391964716) (lf 9076897092324469669996) (lf 153937533632520)) (node (lf 1564843) (lf 7379562407478526738462) (lf 1564843) (lf 1564843)) (node (lf 6510288983) (lf 9298167931624653324364) (lf 6510288983) (lf 6510288983)) (node (lf 134705544077493) (lf 7969885227341442498568) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11208532105) (lf 105558351306816) (lf 11208532105) (lf 11208532105)) (node (lf 1630403) (lf 7896107278036934131756) (lf 1630403) (lf 1630403)) (node (lf 6376054863) (lf 101165472776204) (lf 6376054863) (lf 6376054863)) (node (lf 3219847) (lf 7969660050658608447502) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 9076545771971115532324) (lf 11208302727)) (node (lf 105015105872015) (lf 774706000279355420) (lf 105015105872015) (lf 105015105872015)) (node (lf 7315497029) (lf 900818886755680308) (lf 7315497029) (lf 7315497029)) (node (lf 13282160193960349040712) (lf 1130531060959739942) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161191059) (lf 100066497314844) (lf 8781695110963702595632) (lf 14161191059)) (node (lf 30239992635415) (lf 963882476215304220) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530389) (lf 9298059838636526469184) (lf 119311307530389) (lf 119311307530389)) (node (lf 131957436268718) (lf 1130534363923857512) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10671546511) (lf 1008913530458210348) (lf 10671546511) (lf 10671546511)) (node (lf 4094074909) (lf 954849988058923038) (lf 4094074909) (lf 4094074909)) (node (lf 123709622493385) (lf 9298167936022699835476) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805189939383) (lf 6051198665889813790732) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15637880969) (lf 954873077803057219) (lf 15637880969) (lf 15637880969)) (node (lf 7822338331541218279556) (lf 8855392013067104190508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 1130485979371716622) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 828759097989267470) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 828753600833699860) (lf 1204359)) (node (lf 24741897609229) (lf 1008918473160097859) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964805) (lf 9297978763947629002798) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 1107970730014720014) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3539297) (lf 8707745998485074772004) (lf 13624254603)) (node (lf 11879702701) (lf 1080958476085461020) (lf 11879702701) (lf 11879702701)) (node (lf 7449731087) (lf 9298113875234985246772) (lf 7449731087) (lf 7449731087)) (node (lf 68726792478765) (lf 1130534360165761072) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2080563219) (lf 123151745310748) (lf 1108013064030961768) (lf 2080563219)) (node (lf 135801968418967) (lf 7084324430306089467934) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 8855355999663247949896) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145137) (lf 7969633025762309292040) (lf 16175145137) (lf 16175145137))) (node (node (lf 10773348927599370608674) (lf 864790095440904244) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4228243487) (lf 8855220876281263800364) (lf 4228243487) (lf 4228243487)) (node (lf 1728715) (lf 1130500272620437512) (lf 1728715) (lf 1728715)) (node (lf 1711436585663037500) (lf 6494001588452941152268) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 9002983966861419020308) (lf 4630618117)) (node (lf 130304007577765) (lf 123158389325902) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973286921) (lf 9298077843139431333934) (lf 5973286921) (lf 5973286921)) (node (lf 16443547845) (lf 1130537656955863062) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891447050372) (lf 3408249) (lf 7969786164642314584102) (lf 918828891447050372)) (node (lf 12282388627) (lf 98961281417244) (lf 12282388627) (lf 12282388627)) (node (lf 925769) (lf 7896107283534492270646) (lf 925769) (lf 925769)) (node (lf 132507057823917) (lf 972885282054144068) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963857191810515078) (lf 900827138461597726) (lf 9076770970644182138950) (lf 963857191810515078)) (node (lf 499763) (lf 7379508364282998194206) (lf 499763) (lf 499763)) (node (lf 135804653068487) (lf 9298239987019668127816) (lf 135804653068487) (lf 135804653068487)) (node (lf 64329148440629) (lf 882806691161735176) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10847144907794593103878) (lf 1080963977066709046) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575609) (lf 7822239236948668891180) (lf 12953575609) (lf 12953575609)) (node (lf 8389369885) (lf 1130537656016338952) (lf 8389369885) (lf 8389369885)) (node (lf 16980517089) (lf 1107986672799105036) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 972878684648833046) (lf 1006706695)) (node (lf 61026049810471) (lf 1080981565829988419) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262138234951729288) (lf 7822239241346715402292) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 1130534359360454692) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288457229) (lf 3441023) (lf 8560172052492199690288) (lf 3288457229)) (node (lf 134702591025317) (lf 963875879145439260) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 8265105215404137693238) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584210991) (lf 1071965573368102982) (lf 7584210991) (lf 7584210991))) (node (node (lf 1302683) (lf 900814494413422636) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 7527172388865490616350) (lf 1466523) (lf 1466523)) (node (lf 729175) (lf 1080980466318344270) (lf 729175) (lf 729175)) (node (lf 1103514964915290292) (lf 8560262102494514708488) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12416508041) (lf 963875879145463872) (lf 12416508041) (lf 12416508041)) (node (lf 97926681115943860034904130) (lf 918828887218683948) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6375989279) (lf 891797947766325260) (lf 6375989279) (lf 6375989279)) (node (lf 3416479) (lf 9076473702282449567758) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 7969786163542802956324) (lf 13355835527)) (node (lf 8781505959783715651750) (lf 918821190502694940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871749) (lf 8855337974269622157364) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388489) (lf 1130534359494672422) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7748434236364146507923) (lf 105557613084700) (lf 9003074054247129382960) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 116553870327836) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237781) (lf 9298077853035035983936) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946281) (lf 1108015258624950299) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8191210140077751713934) (lf 864786796906020910) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107741) (lf 1134993975838097438) (lf 8389107741) (lf 8389107741)) (node (lf 123159866671304) (lf 9298239994716249522262) (lf 123159866671304) (lf 123159866671304)) (node (lf 1112522164304265398) (lf 7231790286609372577804) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1044936279761125512) (lf 963880284506996808) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1630279) (lf 9298122878036193493036) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 747682759824424974) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 8560081961807954444302) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335435) (lf 3326247) (lf 8707655917696434176020) (lf 1335435)) (node (lf 59926672416781) (lf 1135019264605519939) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047028807) (lf 7822284274044454305838) (lf 7047028807) (lf 7047028807)) (node (lf 7852630117) (lf 792718756500865044) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 8560181053094384680996) (lf 7453250302387237781643)) (node (lf 16174686383) (lf 900815587817930780) (lf 16174686383) (lf 16174686383)) (node (lf 6510207053) (lf 8855446060660679245876) (lf 6510207053) (lf 6510207053)) (node (lf 62129722466349) (lf 1130538758212337712) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5838725143) (lf 131954482479132) (lf 7969885260326791331908) (lf 5838725143)) (node (lf 7010591510958326464662) (lf 7895981169550786134046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 1008916274136858696) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896947) (lf 828744803935240200) (lf 7986896947) (lf 7986896947))) (node (node (lf 12148121765) (lf 1008905283517022260) (lf 12148121765) (lf 12148121765)) (node (lf 12953575599) (lf 7379508371979579588652) (lf 12953575599) (lf 12953575599)) (node (lf 1663131) (lf 1130511267736879112) (lf 1663131) (lf 1663131)) (node (lf 16980549869) (lf 7969786150348663422988) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 6493992586751244533782) (lf 9463472261)) (node (lf 130303739076749) (lf 138549404860494) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 1080959575597367342) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 1130500274499485732) (lf 1892455) (lf 1892455))) (node (node (lf 5301854223) (lf 3187075) (lf 7969885243834116915238) (lf 5301854223)) (node (lf 1482805) (lf 864791188308672540) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 918834384776822838) (lf 5704933395) (lf 5704933395)) (node (lf 139104127590605) (lf 1062957274601717828) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675913) (lf 954849988058832926) (lf 8781695132953935151192) (lf 1543675913)) (node (lf 417835) (lf 8855247890182446678046) (lf 417835) (lf 417835)) (node (lf 8191327264458147414166) (lf 1080976068271784012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852433461) (lf 1062950676256882696) (lf 7852433461) (lf 7852433461))) (node (node (lf 15503581351) (lf 1135014320695902262) (lf 15503581351) (lf 15503581351)) (node (lf 12953526449) (lf 7527136367765052981292) (lf 12953526449) (lf 12953526449)) (node (lf 14832804045) (lf 1130481581190922252) (lf 14832804045) (lf 14832804045)) (node (lf 16913400032) (lf 9076770938758344933388) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 1543626759) (lf 3293509) (lf 8560181045397803286550) (lf 1543626759)) (node (lf 91277957943850287122169870) (lf 1080987063388209219) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302231115) (lf 9297978767246163886132) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 792724804284579878) (lf 16040911047) (lf 16040911047))) (node (node (lf 401423) (lf 89620801110044) (lf 8560181059691454447664) (lf 401423)) (node (lf 134702322458773) (lf 109956397858844) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 9298167919530025418806) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449927727) (lf 1044953871208480856) (lf 7449927727) (lf 7449927727))) (node (node (lf 10478164980977407000588) (lf 94568939372588) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056347) (lf 8265042151815214858270) (lf 2056347) (lf 2056347)) (node (lf 729173) (lf 1135024762163740750) (lf 729173) (lf 729173)) (node (lf 974963) (lf 5534662810227242549260) (lf 974963) (lf 974963))) (node (node (lf 11879620745) (lf 1080969471201927232) (lf 11879620745) (lf 11879620745)) (node (lf 97926681115943859833552900) (lf 8855355984270085161004) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14967038111) (lf 1044920335097200652) (lf 14967038111) (lf 14967038111)) (node (lf 3383707) (lf 7231862345302922264590) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3539287) (lf 9002803831672416895012) (lf 1122313)) (node (lf 8781505959233624260750) (lf 1008893184392282140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 7896125296833490157620) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461640) (lf 138001058758704) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3557007381) (lf 112161125400604) (lf 9076897059339120836656) (lf 3557007381)) (node (lf 11437512780695877238806) (lf 138546787237916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134705007206597) (lf 1135012667535769664) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856913457) (lf 5239505895649074839560) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15033958558) (lf 95668451000366) (lf 15033958558) (lf 15033958558)) (node (lf 12685058221) (lf 9298113863140357341214) (lf 12685058221) (lf 12685058221)) (node (lf 778267) (lf 698134917183275016) (lf 778267) (lf 778267)) (node (lf 7986913369) (lf 9076464693983683182604) (lf 7986913369) (lf 7986913369))) (node (node (lf 3154485291) (lf 1080973874818842696) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 7084360467899201519662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 138001058480142) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 1044936278150021134) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 6493929535256949604372) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 112161125417036) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575462789314) (lf 8855247898978539700270) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 1130522263255973902) (lf 1925315) (lf 1925315))) (node (node (lf 13490004101) (lf 3539291) (lf 1044936279626416164) (lf 13490004101)) (node (lf 62126769446959) (lf 864785690750451740) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062962225558880396) (lf 963869282075787316) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726059) (lf 972874286937866288) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283269) (lf 13086867484) (lf 1044943977549987910) (lf 117110136283269)) (node (lf 105015777091735) (lf 1008923970718318620) (lf 105015777091735) (lf 105015777091735)) (node (lf 8117540287063797563540) (lf 8855401031261475225664) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584161841) (lf 7231754255613330292744) (lf 7584161841) (lf 7584161841))) (node (node (lf 417827) (lf 1008901980485607470) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 6715398563727063498796) (lf 4362592311) (lf 4362592311)) (node (lf 1810635) (lf 698140414741495816) (lf 1810635) (lf 1810635)) (node (lf 206716105719896) (lf 6125057699778824273932) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 1089541) (lf 3408175) (lf 891813891221798932) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 116561319460942) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286981) (lf 8265042160611307880494) (lf 5973286981) (lf 5973286981)) (node (lf 15906709733) (lf 747682760361295894) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3178861) (lf 8707836070477622345764) (lf 42334217805837)) (node (lf 1080969475564880044) (lf 1008901980485435420) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 794703) (lf 864791189248278582) (lf 794703) (lf 794703)) (node (lf 110016382146554406048989228) (lf 129754721378412) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171532435) (lf 774706001822973982) (lf 8707836088069808390212) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 7379481342685233922078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 8855392028460266979400) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880243) (lf 7231862342004387381256) (lf 16577880243) (lf 16577880243))) (node (node (lf 99517413499013) (lf 864791194952532022) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 8264952087519248678956) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 1044920334828765192) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 9076590794773249785868) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 9076536757075279380502) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1008922877850550356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 8265105211006091182126) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 891802896575283236) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206178758790) (lf 3441021) (lf 972878686393663536) (lf 783713206178758790)) (node (lf 101716973740181) (lf 1008906378532012060) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 954863182198456374) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167084) (lf 1130538759554515012) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1261056275651919880) (lf 1134993975838007326) (lf 8781713156148537688168) (lf 1261056275651919880)) (node (lf 1548443) (lf 8264961087021922041886) (lf 1548443) (lf 1548443)) (node (lf 1777753) (lf 8855401037858544992332) (lf 1777753) (lf 1777753)) (node (lf 139104664461525) (lf 8560172030501967134728) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8486322024707295297670) (lf 918839882200670272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 9298023798844391161900) (lf 614467) (lf 614467)) (node (lf 6510338127) (lf 792718755963994124) (lf 6510338127) (lf 6510338127)) (node (lf 3162371) (lf 6051198666989325418510) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 7305658340891777351716) (lf 4765048839)) (node (lf 131403519221903) (lf 1135039058432458864) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053954476615417994) (lf 8855301945472603127860) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9076870068535266164902) (lf 1130512369261789222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225005487863463944) (lf 95668450738204) (lf 9002983982254581809200) (lf 1225005487863463944)) (node (lf 9002857884217955877012) (lf 1135017065582231580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 7896107289032050409536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 131957436268774) (lf 1130538760896692312) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10551816850382935736334) (lf 1008900880973791267) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 7896125284738862252062) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509781) (lf 8855401042256591503444) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986896951) (lf 7969633027961332547596) (lf 7986896951) (lf 7986896951))) (node (node (lf 12416589961) (lf 109962102161480) (lf 12416589961) (lf 12416589961)) (node (lf 125907571875973) (lf 1080958476085739564) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843423) (lf 1130537656284774412) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 8781388847497343172622) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 828752501322055700) (lf 1335429)) (node (lf 1417261) (lf 963882481382768716) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 819750794927980590) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1597603) (lf 1071941932995690510) (lf 1597603) (lf 1597603))) (node (node (lf 80396297311661228071944203) (lf 3440993) (lf 7305793448880598712356) (lf 80396297311661228071944203)) (node (lf 7583703085) (lf 954857684640038940) (lf 7583703085) (lf 7583703085)) (node (lf 5302214727) (lf 7896161325630509187124) (lf 5302214727) (lf 5302214727)) (node (lf 9224444023324234301610) (lf 1062946279485440048) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087049461892) (lf 117658683621404) (lf 1098997068683182168) (lf 954862087049461892)) (node (lf 135802102669463) (lf 1135030259721961500) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834291348) (lf 918844280381472840) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175194289) (lf 6051171642093026263048) (lf 16175194289) (lf 16175194289))) (node (node (lf 1466531) (lf 1080971124630487086) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 7822203208151649861676) (lf 4228309039) (lf 4228309039)) (node (lf 1827019) (lf 747682759421771784) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 7969732107153134878732) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 1098979474081218580) (lf 4630585349)) (node (lf 95119232770189) (lf 117660831105102) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 7896125293534955274286) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 891797948437413910) (lf 16443613413) (lf 16443613413))) (node (node (lf 112159649513604) (lf 3482023) (lf 9076861023945032040484) (lf 112159649513604)) (node (lf 12282405043) (lf 864790088797028380) (lf 12282405043) (lf 12282405043)) (node (lf 794701) (lf 7527172402059630149686) (lf 794701) (lf 794701)) (node (lf 139104127639725) (lf 138005219573878) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782210711) (lf 810734798842003486) (lf 8560262136579375169606) (lf 118209782210711)) (node (lf 12953526453) (lf 8855220868584682405918) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164807) (lf 9298122893429356281928) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566579) (lf 7231916385199915925512) (lf 8389566579) (lf 8389566579))) (node (node (lf 1368103) (lf 954863187500105782) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 7379517379178834346028) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820701) (lf 1071941932593037320) (lf 6241820701) (lf 6241820701)) (node (lf 210014640521278) (lf 1044936278015803404) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 8781442895090918227990) (lf 13221798021)) (node (lf 26941189316623) (lf 1135023662652096579) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874296258756) (lf 9298167915131978907694) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986798631) (lf 1130531060825522212) (lf 7986798631) (lf 7986798631))) (node (node (lf 95668115988614) (lf 3359103) (lf 1107986675215024176) (lf 95668115988614)) (node (lf 103916265447573) (lf 918839882200645660) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 1135007169977630774) (lf 1744981) (lf 1744981)) (node (lf 9298240007367613317292) (lf 1130531063107223622) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 237595) (lf 810742501865848876) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 864777995108745246) (lf 1564827) (lf 1564827)) (node (lf 6510288983) (lf 9298239989218691383372) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513980628) (lf 8560181037701221892104) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 15637733541) (lf 954868685058244672) (lf 15637733541) (lf 15637733541)) (node (lf 1663171) (lf 8265042159511796252716) (lf 1663171) (lf 1663171)) (node (lf 778327) (lf 138001058463756) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 6051207674188580175886) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 828759099465662500) (lf 13355786375)) (node (lf 131403384938639) (lf 810734797835190300) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167947789) (lf 7822320306140008218676) (lf 5167947789) (lf 5167947789)) (node (lf 132506789404873) (lf 1062940781927301158) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013723795) (lf 100060054863900) (lf 9003056039848619868208) (lf 12013723795)) (node (lf 65424633258007) (lf 1008918473160097820) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319301) (lf 918839882334961728) (lf 134704470319301) (lf 134704470319301)) (node (lf 131957436235950) (lf 1130537662458789992) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12819095703) (lf 1080958479508570156) (lf 12819095703) (lf 12819095703)) (node (lf 8389107765) (lf 963857187447881758) (lf 8389107765) (lf 8389107765)) (node (lf 123159866687700) (lf 9298239993616737894484) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805928259798) (lf 6124985642184786214924) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 828759099600830600) (lf 954873085252239432) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412634141899923931268) (lf 9298113870836938735660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 738668406630473742) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 7231916388498450808846) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 828759098391920660) (lf 1335431)) (node (lf 26941055082509) (lf 1008918479804039244) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 7379562416274619760686) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 738675560972320788) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3162467) (lf 9002893903664964468772) (lf 11476787339)) (node (lf 106114751783085) (lf 1135001672419213340) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028197523471) (lf 8265105214304626065460) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722662957) (lf 1098975076504469552) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 3691175955) (lf 123158389325852) (lf 1108015263054217324) (lf 3691175955)) (node (lf 105015642742935) (lf 7379472335485979164702) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 9298077857433082495048) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367919587504) (lf 6493920521460625080328) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10773348923200854310916) (lf 918841538447507508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 516143) (lf 9297942734051098345516) (lf 516143) (lf 516143)) (node (lf 2056403) (lf 101165472743432) (lf 2056403) (lf 2056403)) (node (lf 1711436585662906428) (lf 828753600296828940) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 9076861015148939018260) (lf 2483200005)) (node (lf 130304007577741) (lf 131952334995534) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028745) (lf 954858784151945262) (lf 7047028745) (lf 7047028745)) (node (lf 16443547813) (lf 1107970730551590934) (lf 16443547813) (lf 16443547813))) (node (node (lf 112161729912964) (lf 3424633) (lf 9002803832771928522790) (lf 112161729912964)) (node (lf 16308953267) (lf 1008905279020367900) (lf 16308953267) (lf 16308953267)) (node (lf 925793) (lf 8265042165009354391606) (lf 925793) (lf 925793)) (node (lf 139104396091597) (lf 1130522266879852612) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870386419851410) (lf 918821190502998046) (lf 9076843028238220197958) (lf 963870386419851410)) (node (lf 499755) (lf 7822230222052832739358) (lf 499755) (lf 499755)) (node (lf 122609976533143) (lf 954875276826361932) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 891813890416492552) (lf 8389566565) (lf 8389566565))) (node (node (lf 10847144912192639614982) (lf 1080963973643788342) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581247) (lf 7896026213243641315372) (lf 1581247) (lf 1581247)) (node (lf 15101305045) (lf 1107970729612066824) (lf 15101305045) (lf 15101305045)) (node (lf 16980517057) (lf 8560262104693537964044) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1062950677196406806) (lf 1543577607)) (node (lf 61026049777679) (lf 1135024764781297750) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258696) (lf 7896026217641687826484) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257863) (lf 1098968479434702884) (lf 15638257863) (lf 15638257863))) (node (node (lf 122893) (lf 3473791) (lf 8781532981377116962864) (lf 122893)) (node (lf 134702591025301) (lf 1080969471201902620) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 8855401025763917086774) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449960527) (lf 1130534361642156102) (lf 7449960527) (lf 7449960527))) (node (node (lf 1269907) (lf 900814488306475052) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 900806792127774750) (lf 2056371) (lf 2056371)) (node (lf 6510288981) (lf 1135023662652096590) (lf 6510288981) (lf 6510288981)) (node (lf 9298262528114529304756) (lf 8707836055084459556872) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15637880999) (lf 1008911880586788928) (lf 15637880999) (lf 15637880999)) (node (lf 97926090784102505085681668) (lf 7822338316140471222316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778271) (lf 1130512367516958732) (lf 778271) (lf 778271)) (node (lf 3449251) (lf 6125057700878335901710) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 8560081973902582349860) (lf 11208417415)) (node (lf 8781442908838841073806) (lf 86866653331484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 112713566560397) (lf 9298059832039456702516) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 1130537658029604902) (lf 16175145189) (lf 16175145189))) (node (node (lf 1220629) (lf 109962102112284) (lf 9076861030542101807152) (lf 1220629)) (node (lf 11437260579116744491030) (lf 117653516173340) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134704738771141) (lf 954868679756595264) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211053) (lf 1130537662861443182) (lf 7584211053) (lf 7584211053))) (node (node (lf 15101075615) (lf 900815593925050414) (lf 15101075615) (lf 15101075615)) (node (lf 12953559221) (lf 7896161313535881281566) (lf 12953559221) (lf 12953559221)) (node (lf 778333) (lf 9298240000213807661152) (lf 778333) (lf 778333)) (node (lf 135805122822326) (lf 7969660049559096819724) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1044936280432230536) (lf 1008916274136809539) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 47834058006599) (lf 8855446056262632734764) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 1130494775464869902) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 8707655914397899292686) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597579) (lf 3375405) (lf 8781442893991406600212) (lf 1597579)) (node (lf 33538124849165) (lf 1135019269370642508) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528713) (lf 7896071250339426730030) (lf 4899528713) (lf 4899528713)) (node (lf 7315693637) (lf 1130500273425743892) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3342691) (lf 8707755005684329529380) (lf 1155085)) (node (lf 132504104607919) (lf 918829986595848220) (lf 132504104607919) (lf 132504104607919)) (node (lf 7583948877) (lf 9298167918430513791028) (lf 7583948877) (lf 7583948877)) (node (lf 68726792429645) (lf 138001864130628) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5838921751) (lf 138549404860444) (lf 8560181070686570725444) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 8264916051025648255006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1080973869248528456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 7969669054559328321544) (lf 16577896691) (lf 16577896691))) (node (node (lf 11611185285) (lf 1008905279020490804) (lf 11611185285) (lf 11611185285)) (node (lf 12953575583) (lf 7527082324569524437036) (lf 12953575583) (lf 12953575583)) (node (lf 9224371956932425629850) (lf 891797947497889800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980549853) (lf 8560081960708442816524) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 828752501456273430) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 138546787237955) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 1135002771931119662) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 101166076878884) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301985295) (lf 3219847) (lf 9076770953051996094502) (lf 5301985295)) (node (lf 64324987297813) (lf 900819985864507420) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839151123) (lf 7896125297933001785398) (lf 5839151123) (lf 5839151123)) (node (lf 139104127590573) (lf 1130533261996294212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5972877333) (lf 963857187447791646) (lf 9076843038133824847960) (lf 5972877333)) (node (lf 11584834534455200006170) (lf 9297969747952281223198) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9076798002144061571222) (lf 1135019264605536332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329169461) (lf 1098979473275912200) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282290311) (lf 900825489529700416) (lf 12282290311) (lf 12282290311)) (node (lf 1581241) (lf 864785691690139692) (lf 1581241) (lf 1581241)) (node (lf 16980353237) (lf 1130484879725854732) (lf 16980353237) (lf 16980353237)) (node (lf 16913400000) (lf 9003056020057410568204) (lf 16913400000) (lf 16913400000)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 9076770944255903072278) (lf 2617368583)) (node (lf 91277957943850287122137102) (lf 1080987068958376032) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7181279307) (lf 7379562419573154644020) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 1130500274633703462) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288440841) (lf 86865915133980) (lf 8707755012281399296048) (lf 3288440841)) (node (lf 6936804533563976614036) (lf 954873077803057180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 9298239977124063477814) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449731119) (lf 1130531064315183192) (lf 7449731119) (lf 7449731119))) (node (node (lf 10478164998020038606868) (lf 107213927071788) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 8855337962174994251806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288969) (lf 1080987063388209230) (lf 6510288969) (lf 6510288969)) (node (lf 974951) (lf 6051171644292049518604) (lf 974951) (lf 974951))) (node (node (lf 15637815461) (lf 1135012670153392192) (lf 15637815461) (lf 15637815461)) (node (lf 117111747322053) (lf 9298077842039919706156) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 1130531059214909452) (lf 1843297) (lf 1843297)) (node (lf 3358987) (lf 7305649321597894688782) (lf 3358987) (lf 3358987)))) (node (node (node (lf 73735) (lf 3359067) (lf 9076590807967389319204) (lf 73735)) (node (lf 1450033) (lf 1080950779503951900) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 8265060178308352278580) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 882802294390292528) (lf 7449976939) (lf 7449976939))) (node (node (lf 5704491029) (lf 112155286855708) (lf 891820490707484740) (lf 5704491029)) (node (lf 11437512784544503480342) (lf 963886874261880860) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510330671253) (lf 7896161332227578953792) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584210993) (lf 5460866824533992112136) (lf 7584210993) (lf 7584210993))) (node (node (lf 1835200) (lf 963865983540641827) (lf 1835200) (lf 1835200)) (node (lf 16980091061) (lf 8855401012569777553438) (lf 16980091061) (lf 16980091061)) (node (lf 680011) (lf 1130480481410842632) (lf 680011) (lf 680011)) (node (lf 7986815065) (lf 6493929530858903093260) (lf 7986815065) (lf 7986815065))) (node (node (lf 7181033515) (lf 1135017068199903304) (lf 7181033515) (lf 7181033515)) (node (lf 98531217821732469624815622) (lf 7379508373079091216430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 882790748645785614) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 1071957875914293262) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 1106053) (lf 3490079) (lf 828744804740546580) (lf 1106053)) (node (lf 15772016811) (lf 112155421147203) (lf 15772016811) (lf 15772016811)) (node (lf 963880284776317062) (lf 7084369475098456277038) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 1044920335231418382) (lf 1925283) (lf 1925283))) (node (node (lf 109960357789828) (lf 3318163) (lf 1062950678135930916) (lf 109960357789828)) (node (lf 7583703087) (lf 900814488306286620) (lf 7583703087) (lf 7583703087)) (node (lf 1062970472097464460) (lf 1008905279020580916) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943819) (lf 1130522265537675312) (lf 16040943819) (lf 16040943819))) (node (node (lf 98966046916740) (lf 116559171977244) (lf 1071965575314260038) (lf 98966046916740)) (node (lf 135802505339063) (lf 1080981565829988380) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 9298122889031309770816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 7969624018563054534664) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1351843) (lf 1008913530592428078) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 7084333445201925619756) (lf 4362592303) (lf 4362592303)) (node (lf 2056413) (lf 1130485978969063432) (lf 2056413) (lf 2056413)) (node (lf 206715971502168) (lf 6493992581253686394892) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 872488965) (lf 3457327) (lf 972878684514615316) (lf 872488965)) (node (lf 90673421238057828838834188) (lf 117653516173347) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028805) (lf 8855337970971087274030) (lf 7047028805) (lf 7047028805)) (node (lf 16443580645) (lf 792718756635082774) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835723) (lf 3244397) (lf 9076770951952484466724) (lf 112711552835723)) (node (lf 1466419) (lf 1080959575597105180) (lf 1466419) (lf 1466419)) (node (lf 925775) (lf 7896071254737473241142) (lf 925775) (lf 925775)) (node (lf 132507057873101) (lf 138004548485228) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145171) (lf 878296495940796446) (lf 8781695121958818873412) (lf 118209782145171)) (node (lf 106115288719541) (lf 783713201815928862) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 9298113886230101524552) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 7305649318299359805448) (lf 16309182643) (lf 16309182643))) (node (node (lf 125906229502117) (lf 900819985864613942) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 8855247897879028072492) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321693) (lf 1130531058946473992) (lf 6510321693) (lf 6510321693)) (node (lf 7986864191) (lf 882806691430170636) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 7969741119849947774998) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 1080980466318344227) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502109321) (lf 8855401021365870575662) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 1130512369127571492) (lf 7449927751) (lf 7449927751))) (node (node (lf 86871016292486) (lf 3473789) (lf 1044936280431722544) (lf 86871016292486)) (node (lf 99517816152213) (lf 1080963973643681820) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 963870381587415094) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 972886381565771846) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 153937533648916) (lf 783720896249823267) (lf 9076861061328427384936) (lf 153937533648916)) (node (lf 2056381) (lf 8855256897381701435422) (lf 2056381) (lf 2056381)) (node (lf 5973401685) (lf 9298122895628379537484) (lf 5973401685) (lf 5973401685)) (node (lf 139104664461493) (lf 8707745983091911983112) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11879637157) (lf 105558351282211) (lf 11879637157) (lf 11879637157)) (node (lf 680003) (lf 7527172396562072010796) (lf 680003) (lf 680003)) (node (lf 794719) (lf 1130500272888872972) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 6493920524759159963662) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 7969741127546529169444) (lf 9597689991)) (node (lf 96218744414351) (lf 1135039055815114819) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 9298023803242437673012) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1130522264866586662) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 107214061027356) (lf 9076770958549554233392) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 112155421147164) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 8265042170506912530496) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1080995317913796782) (lf 1062977065811017832) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960982613777399830) (lf 1008900885470511148) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 8855355976573503766558) (lf 8389140541) (lf 8389140541)) (node (lf 119311441764553) (lf 9298122900026426048596) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986667575) (lf 9076437672385918910476) (lf 7986667575) (lf 7986667575))) (node (node (lf 15637881009) (lf 109956397858883) (lf 15637881009) (lf 15637881009)) (node (lf 125908377247941) (lf 1135001672419491884) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843421) (lf 1130538755796418572) (lf 1843421) (lf 1843421)) (node (lf 3162391) (lf 9002749776382260445198) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 7305649324896429572116) (lf 1597573)) (node (lf 26941055131685) (lf 963882476215304259) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 7896026214343152943150) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1130534357884059662) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3490145) (lf 7969876235535350530084) (lf 9597722763)) (node (lf 7583834161) (lf 963864884028997660) (lf 7583834161) (lf 7583834161)) (node (lf 7449731143) (lf 8265096207105371308084) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 1130533260654116912) (lf 1941613) (lf 1941613))) (node (node (lf 116560313360516) (lf 117653516083228) (lf 1108004267937939544) (lf 116560313360516)) (node (lf 100617327796375) (lf 6420241643651337650206) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 7822338331533634011208) (lf 1761367) (lf 1761367)) (node (lf 16175177961) (lf 6493893499862860808200) (lf 16175177961) (lf 16175177961))) (node (node (lf 1351717) (lf 1135002774548742190) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 7895990184446622285868) (lf 4228309023) (lf 4228309023)) (node (lf 2056415) (lf 1130494775062216712) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 9002749775282748817420) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1107986673335975956) (lf 1409392645)) (node (lf 130303739125925) (lf 123156241842254) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 8265060175009817395246) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 972862741730230294) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891447050372) (lf 3252619) (lf 828759099599880230) (lf 918828891447050372)) (node (lf 12148170899) (lf 900818886352863260) (lf 12148170899) (lf 12148170899)) (node (lf 925773) (lf 900819986267308086) (lf 925773) (lf 925773)) (node (lf 130307900154029) (lf 891820488761327684) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145159) (lf 900809546275553310) (lf 8707836089169320017990) (lf 118209782145159)) (node (lf 105565532897460) (lf 9297942726354516951070) (lf 105565532897460) (lf 105565532897460)) (node (lf 118211661586583) (lf 8855446071655795523656) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852679253) (lf 7305703361494888349704) (lf 7852679253) (lf 7852679253))) (node (node (lf 56628540203047) (lf 963877534855512118) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223028272) (lf 7527091331768779194412) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369933) (lf 1130534357481406472) (lf 8389369933) (lf 8389369933)) (node (lf 210014103650366) (lf 1062950676525318156) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 7231862348606289805445) (lf 3506497) (lf 9076590800270807924758) (lf 7231862348606289805445)) (node (lf 61026184060967) (lf 1135023667417153620) (lf 61026184060967) (lf 61026184060967)) (node (lf 972888033719779464) (lf 9298239972726016966702) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 6912794663) (lf 1062939682415673380) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206178758790) (lf 3383707) (lf 7305793455477668479024) (lf 783713206178758790)) (node (lf 134702859493557) (lf 105558351282204) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135158341) (lf 8265096208204882935862) (lf 64327135158341) (lf 64327135158341)) (node (lf 1957999) (lf 1062958374113345606) (lf 1957999) (lf 1957999))) (node (node (lf 253979) (lf 819749701120606252) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 7822284265248361283614) (lf 2056383) (lf 2056383)) (node (lf 5973401673) (lf 963886874261880910) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513980596) (lf 8707754990291166740488) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12416589991) (lf 954868679756505152) (lf 12416589991) (lf 12416589991)) (node (lf 1728707) (lf 8855337969871575646252) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 882790748511567884) (lf 6376054815) (lf 6376054815)) (node (lf 3326211) (lf 6493929531958414721038) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3490133) (lf 7231916400593078714404) (lf 10134610055)) (node (lf 131404458745999) (lf 819741997224149020) (lf 131404458745999) (lf 131404458745999)) (node (lf 7315496973) (lf 7896107282434980642868) (lf 7315496973) (lf 7315496973)) (node (lf 16175145191) (lf 1130533259983028262) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161207443) (lf 107214597963804) (lf 9076843016143592292400) (lf 14161207443)) (node (lf 34638307581975) (lf 1080976068271767580) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 7896125303430559924288) (lf 117112149942421) (lf 117112149942421)) (node (lf 131407344877742) (lf 1130534364192292972) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12819095695) (lf 1135001675037114412) (lf 12819095695) (lf 12819095695)) (node (lf 4094009373) (lf 1008893184392675358) (lf 4094009373) (lf 4094009373)) (node (lf 119311374647496) (lf 8855446079352376918102) (lf 119311374647496) (lf 119311374647496)) (node (lf 135805928259766) (lf 6493920523659648335884) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1044936280432230564) (lf 963880282359513160) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670170696942895236) (lf 8265105209906579554348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 738675560569667598) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 7305703364793423233038) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 7969786154746709934100) (lf 1597575)) (node (lf 59926672416805) (lf 1080976068271767619) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 7527136368864564609070) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 1130493676355878932) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3195235) (lf 9076680879959936892964) (lf 13624270987)) (node (lf 132503030849709) (lf 819750793317302300) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644899552838074382) (lf 8855401024664405458996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930637) (lf 1130537658700693552) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080563207) (lf 131952334995484) (lf 1108016362565845102) (lf 2080563207)) (node (lf 135802505322663) (lf 7527046288075924013086) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 954873077803106376) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 828743704423596040) (lf 7986913395) (lf 7986913395))) (node (node (lf 10773348927598900822020) (lf 954862087988478004) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 516127) (lf 6715425585324827770924) (lf 516127) (lf 516127)) (node (lf 1728667) (lf 138001058430984) (lf 1728667) (lf 1728667)) (node (lf 1711436585126035516) (lf 828759097855049740) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 9076897043945958047764) (lf 4630683653)) (node (lf 103915460010125) (lf 131948912164931) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745161) (lf 963865983540903982) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 1130494776941264932) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3449251) (lf 972878685722574886) (lf 1171471)) (node (lf 16308920467) (lf 1080962874132037660) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 8855337975369133785142) (lf 1728595) (lf 1728595)) (node (lf 139104396091565) (lf 1044942876092203076) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870385950048390) (lf 89620801503262) (lf 9076861042636729712710) (lf 963870385950048390)) (node (lf 516147) (lf 7896017198347805163550) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 963882476215320652) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566549) (lf 972878683709308936) (lf 8389566549) (lf 8389566549))) (node (node (lf 12282355879) (lf 1135007172595253302) (lf 12282355879) (lf 12282355879)) (node (lf 1581245) (lf 8264961094718503436332) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 1130538755527983112) (lf 15101305037) (lf 15101305037)) (node (lf 16980385985) (lf 8707836057283482812428) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 7305793441184017317910) (lf 2617319431)) (node (lf 91276186993368266130636814) (lf 1135024762163740739) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044953874296242312) (lf 8264961099116549947444) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638257831) (lf 1130537657895387172) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288457225) (lf 3506559) (lf 9002893910262034235440) (lf 3288457225)) (node (lf 103915996881045) (lf 1135012667535654940) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 9298122883533751631926) (lf 64327403610133) (lf 64327403610133)) (node (lf 7449960495) (lf 1130537660177088582) (lf 7449960495) (lf 7449960495))) (node (node (lf 1269899) (lf 918828892922937388) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 7822320294045380313118) (lf 1400987) (lf 1400987)) (node (lf 6510288981) (lf 1008923970718318670) (lf 6510288981) (lf 6510288981)) (node (lf 1135041811574325428) (lf 9076770936559321677832) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 15637733513) (lf 1008911876090257472) (lf 15637733513) (lf 15637733513)) (node (lf 97926681079912863791333380) (lf 7896125292435443646508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321431) (lf 972862741059141644) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 6493992582353198022670) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 8707655926492527198244) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 954849988058529820) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871693) (lf 918833285265195060) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241481) (lf 1130538757541249062) (lf 15638241481) (lf 15638241481))) (node (node (lf 1946329107) (lf 109955995164700) (lf 9003083061446384140336) (lf 1946329107)) (node (lf 11437512784544503578662) (lf 123151745400860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 963875879145553984) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946225) (lf 1130538762373087342) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1573022) (lf 900827139535339566) (lf 1573022) (lf 1573022)) (node (lf 12953559213) (lf 8265096195010743402526) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 137997836312584) (lf 761939) (lf 761939)) (node (lf 1112522164304265398) (lf 8559955859918876213260) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1044936280432214152) (lf 1008916280780783688) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98531217821735768226848834) (lf 9298167914032467279916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876163) (lf 792718756098211854) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 891813890819145742) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335443) (lf 3391789) (lf 9002803822876323872788) (lf 1335443)) (node (lf 59926403915789) (lf 116553870327843) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 8855301942174068244526) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 138001058529300) (lf 7315693605) (lf 7315693605))) (node (node (lf 3020136461) (lf 3178857) (lf 9002902910864219226148) (lf 3020136461)) (node (lf 12953460909) (lf 95662746484764) (lf 12953460909) (lf 12953460909)) (node (lf 647245) (lf 9298239976024551850036) (lf 647245) (lf 647245)) (node (lf 68726792429613) (lf 138001998348358) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 47832447049751) (lf 138546787147804) (lf 8707755023276515573828) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 8855211861385427648542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511405016791359471638) (lf 1135017065582280776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443662547) (lf 9076473698983914684424) (lf 16443662547) (lf 16443662547))) (node (node (lf 15369347237) (lf 1008913530995081268) (lf 15369347237) (lf 15369347237)) (node (lf 12819292335) (lf 810742496161595436) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 1130512367248523272) (lf 1810525) (lf 1810525)) (node (lf 16980549821) (lf 8707655913298387664908) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 11074084997) (lf 3473723) (lf 7231862349700968775702) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 138551552344142) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906183) (lf 8265096203806836424750) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 138001058660388) (lf 7986815079) (lf 7986815079))) (node (node (lf 43433863667727) (lf 3375485) (lf 9076861025044543668262) (lf 43433863667727)) (node (lf 11363464594523139899412) (lf 918834384642424860) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14430150867) (lf 8265060179407863906358) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 1071964473856475204) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5972877321) (lf 1008913529518686238) (lf 8781713147352444665944) (lf 5972877321)) (node (lf 1564861) (lf 7379517371482252951582) (lf 1564861) (lf 1564861)) (node (lf 9076770979996205891734) (lf 8265096220299510841420) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664576213) (lf 1107986672530669576) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15503646887) (lf 900825483422752832) (lf 15503646887) (lf 15503646887)) (node (lf 1581233) (lf 7822284272944942678060) (lf 1581233) (lf 1581233)) (node (lf 16980353229) (lf 738675560435449868) (lf 16980353229) (lf 16980353229)) (node (lf 16913268928) (lf 9076842996352382992396) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 9076861016248450646038) (lf 4764852231)) (node (lf 91277957943849737030778894) (lf 1135030262339436640) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15772262603) (lf 7527136372163099492404) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 138001058676774) (lf 16577781959) (lf 16577781959))) (node (node (lf 106505) (lf 107212987154460) (lf 8560262124484747264048) (lf 106505)) (node (lf 9002857885867424759972) (lf 963880277192015900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 7527172407557188288576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 110620845065368920025317422) (lf 1130533263338471512) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10478164998020038606860) (lf 954857689941966892) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 9298059819944828796958) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 1135030259721961550) (lf 6510288969) (lf 6510288969)) (node (lf 974935) (lf 6493893502061884063756) (lf 974935) (lf 974935))) (node (node (lf 12416491657) (lf 1135012667535679552) (lf 12416491657) (lf 12416491657)) (node (lf 125907840344261) (lf 954857684640317484) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338137) (lf 1062934733606715404) (lf 6510338137) (lf 6510338137)) (node (lf 3490059) (lf 7969732108252646506510) (lf 3490059) (lf 3490059)))) (node (node (node (lf 73733) (lf 3391835) (lf 882806693040783396) (lf 73733)) (node (lf 35737416622125) (lf 783720896249823260) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629901) (lf 8855355988668131672116) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960491) (lf 1130511270421233712) (lf 7449960491) (lf 7449960491))) (node (node (lf 5704687637) (lf 112163272884252) (lf 972885284000301124) (lf 5704687637)) (node (lf 101717107957927) (lf 1008922871206674460) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206549) (lf 8265096213702441074752) (lf 134705007206549) (lf 134705007206549)) (node (lf 7584194665) (lf 5534653800828964536328) (lf 7584194665) (lf 7584194665))) (node (node (lf 303139) (lf 963865988708352046) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 9298122870339612098590) (lf 16980091053) (lf 16980091053)) (node (lf 12765570287955020955674) (lf 698136016694919176) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 7852597337) (lf 828744804203675660) (lf 7852597337) (lf 7852597337))) (node (node (lf 11745468587) (lf 1135017065582231619) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821735768159698950) (lf 7527082325669036064814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 1130511268139532302) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 1098979473678565390) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p35666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x162c2a0520980f24822971c4bf0a794b8638e86330c1d4b7e26a83d8a4eb18cc27a9274a2f70f248bd52dd80864a7a96dc2f31f414b661dc8176a5af192c28b83fc8647197c036840a86430c841a48322a5ab00ec9594fa183023e82969c52908154b46005800702614b3e00381329f43190c03081b4880b0f2c20242e780e61022171c1a1020a04e6173834105c504d609c801302691d5e07381068ea33e7437c8fa08d9b1d5c2fa87508d931b342f986c8a59b16dc24548c78b5e028c92686a1044a231c410c8ad10414b2e39c873b1a054b2631b81aa89df13bc2ce52c7811e02aa962c71d0e9d4b0e38e86330e9d07161d083a303894b061cf831aa57f182c01152bd81ce04ca7ffcfab1f5a1dfc7d84ffb9ff23fec3bf8ffea577129c25a84af1a7145e68bc825aa573028c57652af8596041a40fd2af103d06560bf8031043e065295bc71d23714ad604780c4a567023c05752b1811e008a3bac7890f7d1dc63b885fd0ee94abe46188d0a55b0624955c6610389043e1cd810ea5530324100808f0489210e46c833d10a6210a953c2f9254b234c41bc8b7106d4a8e11f8247040202b2950c76f0eda0c6429d529f811e02b294ec15701594a6e2608728a533023c0635241a482431a94bc18b0402008a94ac2490dd14a4e00a860ea523193c947c3c307f5446688c877f221d4a361e1806507f94a2e156835ca5131dec885528780960422942c1890cba183a784c0e101c63c22941c66b03664a068b1889e919b23344678868a47b004c91e527f886a106c6cf527d83fe09c293dc4a51a3949e626e9277918a21b645b886ca4eb0f24223804107dd1c8e307878b0e461672460c38707511f4e46087d324e7222c2f0527186ca0eaa937c8c5116b1e0c3eac7d5116949b61b38792a4d70f041eb4f73806200e47b943f787860fda934c8bb10bd499e0bf8194a4cb01a4043526383de07dc0dc8086a4c309c4374525f8ca219ea92dc78b24b549761e08617084e0f5a92dc71f0b3949660ff8095018902d60738108816302c400480b4a497492c2f052578b760f742415255829e0e3c08c8166a4a7053c1c980bf02d148ce1c39232a4a31d1439f860ea49f1d7c3d4524d86e21a843cb524b875a49264478891109d043e0ff829504ed042e085800b021d1f2e00c80130bb6031a3e4c0050f961f22923c68708c9103603b840ca48b1ebc921d15f11111fb645b87ec881b0f2c29b865f08194906862877d219913ee30c819489db13b427d859ca47f025413380c4a47b0064063523b856a0d7291cc5bb090d48de156831ca46305ac91880c4a46b012c086523386ce0eb2918c019026548be2f4817aa45b039c09b522b8792061c0268022a45312fc2ce4e0d9c1e38342ce5227901a2282912c637009a0fb242dc88710b5488e0b5813100320312406c8bd101948860b580caa43f1c743b9521d85760cba90dc655242d4866074835ca2ef039c02482db0219204e0b591768fa31f44409409b82ae026a203c3cb080d485e1e58408a42b1e6c3e152138cb6198c139520987964822908d1d31bed483e0ce8022a40316cc2d38bf68fff48043ff520d8d9e09da8bbc0c7003204c2433d17710cd482e34086e4a413198c204520783120712902c0ed0261480e0738130a403233c44451ff83fe09da8fec5bb0a0947ee32f91f9879610328fbc3cb0cc610328fac1890cc607128f9c6b9090947c625f850a914f22bc45351ef82ea2d9a8f6c71d0e9947ae8f58d750d722fda8f5c6b50d822fd28f4c5b70905479e45e885690e7233c43951e58fea222a8f1c8c3103d47868b5888a90f3224443c51df8faa21da8eec85b110e20428edc5bf091147661bb91a8a3af20bc45b87f6a3ab215c45e88a0a3a7054c0ab80c6a3a30e2c1ca8c14a2af17bc8ab88a4a39f1ce41b68794a39b196437251cb83fe09ca8e4c6530cf5471e0ff86bf033e08fa8e2c6270e9e17f433d51c38be21dba8e0c5fd0c061b928dfc5f10be61b928dec7d7119146ee04e868f235146e632c876ea36f0e5c59f51b5820a0fa4286518986de46228d9d15f117d46c62e886d10f51467e1b5919ea35f0c941a8827aa35b062c0c6835ca35717441c586d1234f469c1d551a983fe090a8d3d1510f5d45563689154a34b0a3c1448bcea34711842ce51a18f120dfc36087a4a33f16cc39c8794a33b45fc1d5519b90921fd646187f4a33345fc1d45197833646561bd823ca3270d9c1b18bd0905b230c4165191879a0f3c2ce518f8a8e12e4270518d851e0eb28c5c0f50e56141a8c4c5b30d321e5a8c3c2ad230546161b3836515c9460e0ff837b06b946060a685b302b945fe8b588488fb71f6c439851ca2fb16cc3ca517b8c660fba8b1c8bb10291bb68a883ae8dd71bac2fd86ec819b02ec8b140cb81960044066485187521f663ec8850912b17443d747c78f8e22542f75179a2e61eba8bbc8ad11a945d612d917391aa209e45688269047233c411517181ce008a8b7c4bf0a0d45b60d081f2a2d7230c460516980ce031a8b3c84722cb233c3ff51638ba6053c36883970f5e05a48b0c8d7100f2244403515f919e23328aec09d0485456e0ff829322b30dec11f5157917622528aac38b0ba21ebc8a9c3ad22a3233446788468faf1f5c3fd43b18fea230c3f143af87620cc41d7514f88be12028a6c385075d) (ReplayFast.packedGroup 6 0xba484892e127163f847ee8f5d1fb61904994885523ce458c450930727023f5438281d11fad4e2e970806924ca010401d800b026e0ba48488f8b09224df47c2c0db01aa3e1c0e88f849f1703547c552e180d2101a940d1d52701491e9409380a123101c970909b084e42322f1c431084a4242274c56f0b6a37c46f784e9248e178c2ce5247812611d4923509da702185c01b88a123ce4d5a832d09b1fba419483892310c864e148b1889f0cd64e04309908d264a42729c4c2e924594e1e320928ea70b017412693838c8606ca9c0c6170cd54dfe32d840aa1571c1437e90aaa6fb4a449b4d2f3260d4d0e38e84d0a65311b492e52e18836104484852dfa6ee3f7c839906725af193c1269289a5124a42854c7050e0642a2957d3790c9e4aae1269288a54312442478fe4a447488c84c841b21454a26432881b0365493e92790990822423a927c42508324232918d0710e0a426a911c4310832426a8e3c663081546d632a840a90bf019442f44cba322132a467c6612541231e021936887f7190c1fd48c38c8e4aaa45dc371118d22de0379222915b01bc918481380de204a44ec6f72685226e1e492e091330194994489187864b5a074c0e9255d223e3bc928889f705fc27d48878b9a493a442c5bb236905760a6815c82cb053c0b24169829e05a20c9c17f032506660bf8198832305fc0c8419782fe065a0afc14d02bd05860a6816082b305340ac415b829a056a1e9c3c107a50f561e083d487b70f041ed4167829e059a1fec3c307f906ce0c081b2836306040d848838526471a1fcc3c307f10ffe1e183fe90a710ac96f480990a620223fec8530ff91fc642987f0907f224441f47c591221f12437c891111d2116448886e8fdf22443f747cf908a1f3a3e6c8870f99218e44388628fcb22b43f2482f916e20ba41ec8c310791f7646187dc9083233c420408d919e0232419c8cf1065001645d80048bdf22742f74881913617ba43fc8990bdd15fe442857e90fb22042bf484190fa15fa41fc8830afd20f643f857e867b210419e47df907e0cf23eec83d067902363ee808c8f8b1f7c04640058f8a00123e6c7cd00091f3e3e78004a5cb1e6c31692e4a6f7180c36253798c9e0194248928ea673017c99c530780ca4c1a97ec42125f90b9e1e582e6838b06240e252c9830e4b2294dc78b2535065630f8194a52301949484f73806a3dca923c3cd248d494e2e99252a47f01c491f40f382aa03ca394c78b0e51082e0c5820a88cb0f3423241ab830e06aa1f5c3c907d50fc61e483f08d1b1e34346440b8796102a15cc18d057105ce0a981728f4b1e243d2517d86e645f21f6c3c907d94d2632f9348a3eb01e48fa5225879248928d0c5bf23414dde02f80651fa94dd61a8834b06394dce25f8538a6e30b643ab536f8a6e091e32f830d243d09061208343048d4db621e9216a45f0ef4917536b80da485a96fc03725bd4da6083801901554d9e32d9216864711041e5852706454d9634086c2a6c705b409853258c5e4c92941c39f230d1fee3fd833d1122210240dc845103522f601e926490ef118424342ff85fe0d7242fc1810c820f0c12781b31036211443283fd0a1e1dc242bc067010d136600480c889a319643b643fb8302093c37d928287b34a0433543d7806e0f0c450889f117a22ec42b885f07ae0f641fe83fb09b213442e5845b0afe21dc28e52e9a5d219aa9b0c095019121ae461886aa6bf1e6c3a752df8782185c96f535da3360e9a265d25b0b3a03bc26544fd877e05f2277c4fd09dd4d6e0c0825503654d661dd85e902f94d5e1e083d8a6ab3e849a9c2e90ee106d60c081b4a6030df41ae52ab83024ce412a9300863301d40c4831925554d4638e876ea69f010c08352e783024b9a43bc877116e22029a6c07323f14d2e30b863d0df619aa40ac8bb102a3e8298ec71d0c664c72991c3dd0ad948561de9214a3ef01e48fb45338a664c8a969c07725a513ae275859ca6930f2c03b853708154d1e2dd8506a68b0e940bb48af8e1619ea455c8af11554d0e10d861d08e24cb29a0c40f010d4c163149304a67f0814138533d8082021a982c4f7260920ee467883b06794c5e32a9316a6771c743b653398c8e12549475337807a021a204c3cb0caa110c204450d89f215ca284c5090b06143299ac37704790fbe1e483eea667164c2c68538a66317d43b6532f8076021a3f3c8bb0fcd4c961e4804726490b1616682c506b94cb633e86a4a5a719541e5843f25a54cae2ff860100454ca61e182f325ae4c1c979d2f310c54c9e0b59298a64b11f41f6447b88f611d42ce53178c524c5a991c52d0b394c8612480c8a63f010c05652fd80b24bf218bc311062e0d7244bc8bd112e17ba98ec50105aa1d4a98dc08f019108ae0218091045602aa98cc79b0d994c5e21d867aa62b0f0401683d8a6271944374531185d204da987c20d0d8d4c161e49304a61b1fd4400530b840e0d72984c02d0a814c160259304a60f060432781b4a60b11141f753038492033a980c86325e606ca97fc04301694bf61e1864b0a220ff23e1c2a10f854bee2f487bea5f317a42b652f78bd215c297ad1e710c14bce4438818a5e3163424052ef8cb246e430186e6a5db08d423e80aea5d7180c37752e9a4d2227a973c24f03654b96362858b8c061d322a0c3c10c42134c1ec453f8a7e)) (q (ReplayFast.packedGroup 6 0x19c84750a18c46499c8ee9356a13f103c7f190f5212a42fc88a81df03d642b48a38031042a186432184fb101a2284382866aa1373f8c06990f4a12f42fc84ac1d32229424e0f59114a11f021c01e813d206910260368408a10310f4840508d80da486a844c0390c3219ac45091e7101a49ac9338467041a4b52843c0670df21c148a49085a1ea420e132931aa10344ac801848b21ea3f8e0f291148917190c7f14485890a1614245507fa2c641a49838019262141ae3278065049e123c94450698c9e01948b19067a64206ca832c6b90e29418e13690458cba481a821d0430a264112820c0230246031281fd2810add3f9e1d0831e9ebb132439280f289e71904450889f23ce49a492e849f251d13ae27984ea84573d74832822a9ebb08ac0e98fe71eb940f63428fd4a073178441e888aa01f1c1437c90789fcf07441154fe5855a0b727f0c2070c1d3f7e07980229fbb14041f84fd98bf61b0a7eac09104153f3685190409f8b140c0864e3d88d649726f6c5dd02f1230e03492bc89d3196c8fc423585aa140a115c4e9081e08ac22181e903d6418c7ec906d102a4202115c22b046a3f8406d907490bf16d4282481580ba4aba123c5b50b3908d611581ef09d2103c11a82471faa3f5c03086430e0a20547ee88991fd2217c7ef84471fb64e0444f916326a9217e2a2877f089a3f9c98e813d1f8920562078441087a3f7c7ed877d0efe185c7f48fe707f64d0c7f2424789d208ac0f78235102a40fc274840f0c86091c42f93850e0a20648b18863113e4de49c09099088e423242fc40f10bd091e20785450efa1dfc226824711864e1440c886326f2427c98e813d201d20562078441087a2054833877d0efe41ac834865f26752056321903d0c861df43bf8e3d102a4e148b1889f270219ac84b90950c22184c32f921f0e3a424c194935e902b190c837907d20f64e0432f921f113e0ba440a485fa0e2124444c937d26a6091a1ebc3bd02f908d611581ef09d2020c2078235207237b47e68fd51fae3f74321870526ee217c7ef84471fb6185c9c0889f22c649a498383fd05d21d8c91683d71f89217e3be877f1fd23f9c186934310be3f9281cc4e9045607bc11a840f273640e481fc0db20c140e62078643207240fc248923120e242649c2844722c6423444f9380a07f103c81c805d010640fc174922d01b641c4839900b26f2111c430906f23ce185c01b9357099a4be281fc643081e06d49be91632462426444f84472702423281cc77d0efe091c06d88c380ba41c483d88c3268641e2123c05d21424abc83e42358106103c220843d207208d47e68fdf0efa1dfc7f482471fcd40e681c90670efa1dfc835824720d108d63218235207b41cc8478fe3a70a1c1492342358c8601743be877f046a185c71e866b1142227c8f3916310a64e140da900b271240ea71ec6f90e0a41e483e934320f508d681f9097048e4252115c1e51fb208ac274823503ca418a11ac1e5081e08d4840849111324df49a9908a846b020c220908323f64e3a115c1e51fb2079481e81e509d2020c042840f1fc608ac71e908520c6426c840907f09224de430b937d10c249a417491e7113e04dc9c0801901ce1bfc8069087006e08d49358467015d38f61158fe303ca13a484281e501060214207908120c61244320937926fa49a4174889f026e006497690870c261bfc335422b9fc607942748083010a110421e9063210a38f471f908300ba4b7c07392bd026e0e849c7877f062642249b8822b06b94b7e8428643210641fc806939910a6197c42a877f22c642240da871d05d21dca96bc5b709013f8e0f280d51f1113a62748fe320cb074c7ec4fe389d2074c0e88f5d81b641b22f1c10301e515be019932889d313a42b781eb1fb115be27485e30ade3d727c2c62126ad3d760f58f5d0922418c02f92d720d93d760f5938d210115be0f484e9a0ca3e147e68fd50bc63f8496f8fd70e0a4e447ee864303de3f8c95080e1093e3d7401d8087002615bc7ef84e90ae115be09e8fc5020e0b549d244e989d215bc7ed84cd0c2e4e048ea83d2a74b1dfc7f34fe38e0a4e447ee8643252203849348f5d113e4e043358fdb0c264c947f152e1823a0ff296fd06503ca3f62832d3910bc63e149d292df0922419497052dfa736016c06d907520e24184461937d113241e4174907d0cb2487c83d877f25ee4b7a9cdd04109224e6a9d2d3911f0a07949d293a7092242029d3c1e50bc6346408e908126fa418a9d2c1e520794e8e12681b2a7170cfc1925223808218a41f645e3a5ee178a84dc6430c9e426a2f1c5e3272207ac91145e38bc64e2a9d0c86302360ffa2f1c5e3273f01049cec06d010d411628b90a6a087410c2889044a73740e402e904125ae40ea9ccd38f21054e5e329933aa72b4bd41fe524f8b7646d628285930905428e28985152141178e927806d236a178c847842721454e4e1f683eb0c66141a9c8c06d080d4e3e845877d21094e3603691b4a717420420c9082a35f118404d4e459c8a391c2ce5091873e46ba7c5c35106493e160349091236a07a40f58f851f1612447ec4f8b9fba036c8384f85a122075c9328069001604dc174938b236a00ec7c5937d1f0a3f527c5cf8b1fb94e2e0349091236a499402092f7249d4b8606d80d51f0d4246932803b008200940058069026e) (q (ReplayFast.packedGroup 6 0x57aa05c41108523cd2a04c1b704e9501e0de8320a80b1a0c23242798c6a06aa13ac279069609d2a01c6b5090150060db8320a7ff1d6418e53fd836e4fee9ba8272a7f3234c3d653f78dba096a9fac3a927e745443d6508590760bdc0fc9084a7e31ce439d8d26a7df07ec14088baa7db131c07953eb872e17543d7538d81ea4e3285fc36f217e1cf43fe88cb27b54fa62d78796a7cf083c15f53e58ebe49be937917ca7c71e0c8b887aca41b02dc90653e1a2be44aa9efc6d30f554f760db8272a1eb171c87a53db8d4216bc3cc524d8b5e49329ecc33705814f5e25c85470a394f5636787aea7a715e427053d183824b029e7c6b30d52183a9e6c38b275317349d453cb87161eb29d5c5d127554f2646592e8a78f0db439e8794a78b21e428e48cd8972151c3af84e1119a1eb29e1c5d3072e4eaa9e0c19b05b94efe32b867aa77b1b4c3d753bb855a0b829dcc58d090d0fbe31783eea33346643ca53b7837a0c6a9dac5d52255420e2d5878321061e529d9c3a922fe1e5a9d8c593090d4a9617c92a50f594ebe41b880290e31ff443853ad8fb222e29d5c6d10f5d4ea63af87aca74f0dcc2d9868f0f2d4e960cd939927371e6c11f539983360b7a9c8c4bf0a754e3e95282f6a71b1cac17053898ec232ca9bec0f502714dde0388022a6e31cdc39c8c6ca6cf01dc9014b25872a0e5c592535f872e1eb49acd16102d14d5636e87aea6a703ec0ae532986a208fa993c5ab0e6e1e52980c5d122554ba639b917ca5bf03d428251b3a3661e5295ec78322e31f5446944dd90da13728a3c39b04ed45063b387aca26f047417c512b872243d63b087aca17f0da42d480a5215b04040b05085835a09ca841c7d5118941fe801814290f321e446b50638cbe4daa82fc4650b39400e3fa87ea9f8304443ac831e9eb306dc1384ef38c46426a3efc4432719139603791708773193c0d9421d8ea61d34156930080b7210443484e480a744ac029805b2159084e038906280b7016c7ac92df2579014e801805b031e014c03881f303e2400c037905f00b63d6409f93592281014e02d8f59228e421489b84230c82016480180531f82037410e90bf0426202c8b19269260e0ff4287811d20fe417a10ec05b1eb20374974405380b6063c8018053011e420c0f8826d0191084e8a3805b1eb200ac27d8213043a083430c819700a6400c87a8265031e02dc3678ef3035a190c0f987df22c6227c33586f107720a923efc64300ae4e0c0da82a9071a096c41387dea10b400c039805300b63d6406f80e3210a3f02988c07326cd3e1626d8f84a007400c02d80d91eb14bd641d881d0449487690e8196a5234bd494845258c6e149297cc35d25db1c8415c52e78c32426a8a4c637009a0fc288ac8490755425e344820aa06b186431e86fb2102426a292c04d07dd014e02d8f5900a6037c7e045238a4a148c2ce4053a256451c02d8f59086a40d402d8f5900a20154029905f264e400a81ac05b1eb24af4895914725f242b430c931125ce44dc8a4863d00b63d6437c80d90cd6400c450889f00e620348b184fb032e083415d88c7206a425c88a92ed2569425e02d8f590276425a97cc04525f14c8612a9382a623016c7ac8025005642b497cc05b1eb20364071900321ea08c496352ed839e09249c190bea5d343d40e79114a5cf016c7ac8059229244ac8a390a10c32038c85690f525bf076488a50a18c7a1be424790a0a257016c7ac912b257b038c87a52af8c924b9a955c6270cf54a0603b921aa48f188c935523188be1a328eac2ad063d44ae0f39114a12f05ac82f509382d63f8e037929880b7016c8ea8fe3226e01b4220932e9fc744547f1864121253f8e88a8fe3212707ac8a34fe39fc643d484b909300d6019c85f9003270a458c44f921ea127475401d8087212e475402d8fe321ea103c223912b243e424c44f90bf22c6019440a81b32006092498d44d989b2021a90fc705083619aa8eacfc11fc6038487a514b882220523f3c7e710154286974928ea12b49ac8ea866aa0d3019c0479068a127109c7f190f50e0a40fc7e09381113e49a484a9093251d426e018821524cd425e02d86170c2a44ac93a914aa127017c84950959fc643d438286410922424e8019089039642b2847c37b2351420640688a10cd5419e42e87d1032d016e8a0805b20ce44dc84d90812126451a843c0650c9e4b9a840d0ad222a186420f864100d23f8c87a81d3217e019438288150cd6400c44f926920fe143c1fe506780b601a48a08fe321ea419c0128041007e00f401d912b215a40d47e084d5042a420410a90872436451a843c42b2141420620790a0a0cf016c8a0906720060f2c0348fe321ea425485f9265081e10f4221912b228e185c32187050cd640fc4508fc123ce023c8448853215a40d40c39170a0cf016c05b92650886451c840909680b7423c7e0803b00b644dc0369067228e110c043506780b644dc0369067211e3f0401d9095217e021c840c40f2101016e82f90672006450484b805b1fc643d432792ab213d419e8478fc120be450490f9097081e426c8569067226e10f4221912b228e421c3219088a0cf018404780670a26193c1fe88651036419a90fd08f1f8247ee033932ea13f144c20c83fc915f1944457509b83be4452847d05f2282426c801909f211d428e01f8086a11f) (ReplayFast.packedGroup 6 0x8fc746c59b0b12055c05880ab1c17011c2404da9a88e377c2cd81550b12055c022944d288e377c6d48e0b289e036c746544f808a055ca274da9a88e377c02281571b523a34a27c231015536a603380e31b51513691584812539511ea2380df1b51511e06a94471c1540fe32486f9084e40faa25c5d502d1033e03980cea893184c335544780ce474aa22c5b306e61e5aa21d16707555106703841b1c0150fe24984911da54ed62d98796a747054c0bb530f8ffa232c3cb4dc58baa4ed48b092549b730bcc6074d7b892a30da244cdb9091237140718d7a9b8b03842444db98912013c03380db01c236e2244c04f1b8a122406a8df68913019c2444ef3833a021a76dc0390c464c3c7794eb79d6e3b6c20a842b1d8d3ade7578eb7083e3aca76dcecb08263b6a995c3bd02ed4c3e8ee926aa57f10f4988404f809e474c95f80db1b713b3e1ab834d1d9d482e383920aa57f0384027525f8c4a1c1c92f522f847a1b22773c94b0cf53b3e13980ce9d2b054c0bc4e8583aa365213cc04904f139b66ce84151b31393e21a84271b31386e233930e9bb7180c3654dd38e121964905423580b20ff205fc6812509013e73c804f017e3a240aa8153046a04c4186877d1d3108d60278e271ba6386c2a28ddb02aa16242cb8109046a041a70dce27017e3a24027877d1d3204f470d931d0efe3a526e9c04f1c4e374c01e8ddb827a386a6e9ce27027e3642027c0bf1d12013c6e98ddb086a36426edc041084e39f26e9c0bf1d12013c6df80251b8a166c2c48dd3008200fc01e8e7d1c72386c241856f08da21743e8819701f6021456c4dd3891237126dfc6170c3239f40268e38809f013c742495982aa055c30492be809f02fc0ab8155009e008c0c3818902a648bc0f7404f817e3a246e2804f0b360d5c1a2858907920f2c2fb86051cfa120c740842708da278c22889590de21b1c11e81df1cf125662b791e7114219042139380929705540ab932a924f17ec36540bf9b8a02fc24448ff8fa217ba05fc1eb1cf1013e05f88ff1b8a013c73e80410913037c6c8404f91fe371474680bf0c3a11c4027821f1c7200fc0248d911c3612240a08e84891300fc6c88025091249ac42a91630092386c01f8d9102aa054c09d8e271cf24b4409981c905d214a472d93071d011226207842f082e376c744404f8b12166c1e8848911fe37147468471017e0d141ab8243009e012473c89271c360b4c4a58b9c924f386c1e885890b2e3a542858926809f16242cd83d1091223fc6e28e8d08e2187405f8025068a0d5c1218e391b7e013c73c8dd3020a0b545ea87a512b23a526edd21b1d01374e238861d021613341ed885d0fa206526dfce391512009401e8e1b01f60664408885b1b7e0f6a47fc8ff1bbe034c8e98e0a9b7f03f454448ff817e374c07080251af6010401f8dcf11fe36fc7278ddb03d6372a727c4fb1022216c71e4dd381ba474c06b8db892bb11c4217926a92b31cdc5ee494b81f62a22493c4db17a922a6454885b24d5248e02b92ae91ff23fca218dde91ff085410d8e4e819f055c0a980ce817f0d141ab82430b3605542c4815702a6249c7468dc511fe38e410f894b09120f2401181890c02248c72d8ecf032a3a04405864f00ca458c0d98249019e256c05f8df6929738e410f846f12b923fe6e28e8d068a0d5c121859b02aa16240ab81872456008c2448e7d08e2256404f88fe924f39b42cd81550b12055c4938217043636fc0c3922b004612241e58dd312962824248943e924f0d141ab8243288239b477385890b3612248e98926a6070e241d5495d82aa055c4ab89590045252e237846b1b9d249e1ab8155069a055c0a982711296249c011895b12464c0c4ab492782a625744ac8927260702fc6fe84711b713b9e1a283570486166c0aa858902ae0f24011895b090e127c4ab4e6d82aa055c6ef8e6d0046061c72782151bbe0d141ab82430b361624773848712ad3b9e05088e09d9f485c75dc43d087607c2736c34506ae090ca208e6d1bbe055c0a983c907963aec76780330c9e01947738e4f042a188c933930310153b9ea228ee703c603746d45303a2c64e8c98154459cda0f2c76783c91d76511442d856ea88b0194327815702a620649c2930383664c0c70554418b3605542c481570312008c1e484892882377ca228e4f03923a92a22c215288951062c4859b079212241e59441042e187c4ac846f1b9e374c01c94471bb61c0432084152103420427d54478b12166c1e48489042e256423781d51b955106a20821b288b256405088e2a88351046df494b82aa055c4a589490045510e10b8dbea88307246e5543fa3a636e2052c0a502bd50f635386b10c1d50ee1e783cb0a7550e6317862d0a0550de8ce8796a86b0e1417a83ab106e212aa19c78d0d0e1672a18c18b031209c2a17c5a726a550b61f08456a85704940958022a8531ad42df84bf0ace0f74a088503229e4942a13c53f0a8612fc2b95425897e159c282427985b609e2a11c20504ed50861e483cd0901507e3a087470c1d50762e390f524861782a0bc1fb017a505aa0dc5fd0be21d4aa0cc457089e19548fc541785020e5436e9178a82b169ca0650f5872243d2a09c5a7281a47942f054118cda503e200844c8fff164c2c6853c84531ffc2f0422384520cd4111540985365022a06c36f013e)))) (q (q (ReplayFast.packedGroup 6 0x13c0a992990b12013c7208da925261254207929d08fa36fc0ab80ab041a119c717859b1bdd162624a840f1c82033c6d485910b2e01b4035806700d214ec244929d252611f42c4822a892b122472080cf1b5216442cb815701564a4c992820d092a252c028806d00d6019c034853b0456162475b86510ca6396ca1f8d7a8b13055c055820d253a119c6d492931b7e166c6fe44959b52390499284950b12021a2cdc62328991626720929d1b52055c05586af041a4a4ca2a80cf00a201b403580671d6e498472d8dbe892b39046d481570156083499281d703d64dac593805124be019c72d8e78819f033c24a806d08822c9a067c495079600a46d484891b221624207843f087236946cc87050c2e033c6ef8025008601146c18d891b2a36c4316859b11424d2c3358dad0c7e1a04942871d1b69166e8f3880d24ba3854233820d0161033e21c8d99087e36946c88705081e3634321848b270235fc44f807322c6166c32d80cf23f2092429481b300c236122cdc0731d9d16262c48029091236a499284950b36393c6d2459b8912189432a8e4928aa19ea2c4c029091212546d485891b4a511c7248d7f1b220f2c1ab834d1bbe3634138824d24be36b42498c228b1300a46d48489264a36646c884950cce1c142c48617000e37cc450934b0cd636b431f937f0a4e36d22c4c489079636a46ef8de8892b162401486e9102a36a424493251cda366430b8d9d0c82364424a921f1142227c934859b1be720348f38617004a010c02293571b06515c6c4459b805212246d4859b00a24a3c2488d7f00e237a694981f08b37166c2488e211afd16263748589164d166e0aa815713ca27a40114589902a1ba40338df70b12036c70045898dd220546fb834d00d60d5c03382710b22166c0348da90b12165c7038df31bd2106c83588991c263832703c6e9102a036c6fbc34d00d60d5c033827102a63a046fb841b0922308c05c8b54902b125476580291b4a3a243748b2700ce205406d9440964f4cbc02746e9892a103c5938e1b088e39043748e891d9620548e980db1c0d205603580671cd220547034e41800e00ec02746e98dd236a40ab945909111ba6244840f1b520d5c2c8834d0b2e055c05580ad041a119c3578dbf1c820144035806700d2396c13886e90a8608ac30c944d1bfb3abc73088151bf939060ab80ad08ce02ac1068e410c2e51348e98dee9c83474c7174e2780ca48426dfce391cfa00e46df4e1b892a36a42448e4108a136567c282bd20cd2c9e5938495091236a4228804728a92c9e2448da90076515224acda90e1e00a424a844b088a36646ce8d91081e36a43128b271b1a516c34086511b2a07846c480391c4e202c42a8e151c36491a713c64f00ca458c94a81b29b2b00a42258d94964f00a424a844b1d0912566d4862528ba4efc6d4925f09122c9c0038157092a083405544959b522c9c00380290c4a517424a80511c4e4c940338e5b9ce236a40ab80ab0476396a738c59b0b2216242cb8e711d7e3b4c8a58e0c9cb737bc7178e151016458c95780db1be538be06d8dfc9bdf036c6f74e27805236a4244932528b5385601c862324cd2c9e0148da90c4a517424a804f264a2c9c01d945a964f36a4a2e86251dcd12561ab834d04e636447408e5b1c2a1254027803b1dcd125674080651d22054c03380691bee38bc713849504aa20649d08b26a8bb1c3c6d4545b9b3a36b46cc8d8d082241aaa2ac1570156514e35c80aca88f01cc710526186ae0d34930529382ae5162014c0e30051482e36080aa9d33005c9494e158c8e193c7384dbf9b52055c05680ab08ce083411d8e390c46511a014ce1528a63a0420e80291b7e194c74c894a9b7f00a41ab834d02a636fc06c8df700e2482ca2a4e999d3203646fb807100de396c44c8e26a8ab09cc06554539b7e01cc06c8df6a5133884027520ba41636a2908c64f25113926003921a805301ec6d484890052103c9928e4f1c9139560c38045004500a60148e4981c63a22720c04708fa4a72710c153253100a60148e15800e038c6dfc0d9242100a601484891b7e36a40ab80e30156514c8ee94549b7f4a7424440299b7e0f2c244807b1b52055c012802d005600a46ef8e210c5e11f499283f1016610e411d8e491c2a14043bf8e549c4339047108631047606ac16881f49b7f12240718dbea8b308ec055545781fe065a6dfcdbf1d015156233847d24ba39f2a29cda9041a08ec27d8e389b7f01646d4815728a636a40ab8dbf015a02ac233847d041a08ec73e925d1c7221743e884fa9b7f190402380451b7e39f471c94550162083427d880b102249a442d928f093e49aaa2ac0471cfa36fc320846724d6215427992692702129c9475453804a00b40158e7d1c7211f411d80b2a5c3458c93492e1260d384e7098e318cb238c2a28c61724d538d61248e318d021c243734e2f8c924abc0d982551bed38b63cd8e2587761ef26bdc59106ae0d3413d85970a7638bc6f48e251c5a38c471a851104aa35eaa1fc5910222165c2a1834d06ae09c46fb8e811cb63a4474c943f04aa145c61b46e98cb21ba2a27c03d0211045608a87c8a89b00e4a23d24710ba1f449334ea586ae0d140ab80ad0162011411f4ddf82aa055c0c48079004536a66d494471bbe0d5c1a28ea528994b6601d80ac9d4b054c96c8ea4a89b) (ReplayFast.packedGroup 6 0x342601d823c8a1b531468483bd0a19531e0ff8271239602dc36794c728954d7e0d38da08a1b14340bc40d19f363cc40688ff0a117438c86f86f321c114363dd94c51a120e74845819b06f60ab416e8e7d053e4d7c0fb86791a62143404085631e6d4d7e52f8a6302a60ab49db819b06f60b7407a8e7d0e5601ec01e80870cf207bc0df94cf252e048c081831f1ad61d642ad878326be052aa67c23f06ba1e2c9e7508b9a120a7c1ce837b02a6066c5318a5f211607fc11f94cd8f763b3c3548deea117336c14f819b041a0aec62687bb0ec2533484581f71e7e19e40408d30a1174334845870b03ae445c12790b8a117422c86681ef222647d430c9109032620344508eaea99b066ca6694cb83ee532c0f754cd833619bc387876f0e3a3682a65c06b255941160359044a9931b4c98494c7a2c24faa9dbc129276d53161d287bea987173474854c18746460a767c6b31d9d097636e825ca97f04b418f54bda32e0d4416e54bb8102158c0a554b98baa4952a5bc5af08de1e5a12ec0bd04b91c1e1cf81ff06f6066c19481b7047e472c38381eea96b0e141d553af81ea4ebaa59c761182152c66c4940d17b152be2e88be2a95b2c746fb8b76a9572a44a54ce8915ed4f7e3b093de86770cec3d554a78d9e4192a52c5d11871528e2e887aca94306ec139549f9bee35aaa4ec7590d9e1ec2a4dc19b05420902a4cc49f1ab94d769ae8d88a61b4c34916549783420b72a4acbf51bee35a2a49c79b027152461b28d88a6ab17449aa548fa60230e2a46c3892459522e8e988d8a913100c29f54879c4252168b081669f8338847e08166a8e71fd41449472a907063c09c520da7d64834a255481813a51fe3cb947da37a3652a3dd16b0fea16cc6ca8797013a1a3c84753b98b024ee2a3cc78d04060d725b7cb6f28954c262ea9308a8ef2fd48338b0aa8eb0ac416e547390920eb2a38cb9120ce2a92a37c09d24710cee19d825305ed51b61c98168a8d705541579182a8d316cc1b9946502b94fa606193e8a1071cdc2ad9082a8cf01c40645465a37a45f2a31c8210ff151861ee9424a8bf1a840518f9ea8bb0914388823ca8b71d3417054598b56463aa2bc3dd090951568b38168a89b0dec1a882c70479512608e8146a88f07e41ae544187be497aa1fc35106860d5c7f0541786a20d0c16f53e98182008a52ec96712d6183a52cca5914ba183a9edc5af0b662bb29e3c2af00454efe1bd9183235a0ac430753bd8b760f7488c8502a61f0dc42d9930f20cd4ebe39582e4a743081401141b98372030c13a420b88be1184105532388a24c8c22a5399840a09ea9c6c04708ad3f868d68fe106b94e0e02292c6a6ff0e148ce8d9ca6ef466c1d74851851221429afc7f111714d4e9d782faa653066c0f8532185620d72984c0b902d14b261f1874b0c713e167c282e4901f229c407529586ba46b4101860e96df2dbc61c80bb16552dbe05c80bd16dd4a4e8b383a6a513011c1f85261803204da92fc457089a01b48fc524781aa096a921c3dd090148ce04a820aa45b02ec2e98168a4470a0c91944c18982140a90fc203246148461c2919ca3a71f641d551c7a2fa03d43958508a36f0e240b448bb8fea3622428c367249a22ec465833910a1452e1d0835ca2830dec0cd82a11b520b9288cc5930901443634b93e8a143068c0fb509f81564b1c10285a8a0cf16cca064fe787be18e27eed1890b6646f4a064f8586a20912111c18f04453d661568fe69dcf066c0fb4ecf86f60a5c0d38ecb83fe08fa763c6e10dc6183a17ec41505f90f6620d83d89c5b1c447164ebf8c86512275bc41b21413abe320921e8917109c2454e91872a4ef26f4c2971bd13a262e894169d0b17549af4e8186d64d4a73ec37b2731018e031909e8f8b015c990415182a21f12046c151011902961b780a49c4317547104e078722381a6cac3731b2939e601c9246877301941dc4e718b564f1a736c42d261139a601b8f849cc30dc49ed489180c6224272dd1190ef21df48864d858c6236126bfc6331afd377e1e58dde9cab1124911407980f2471a727c04d259139261cb916522be175471081670eb2044429e40a58b620292720c5b10756466c0524e358b4e0dac2b085e123ca50ba717c1bd00ce07c2710c3970f59386e1b985b30fea45ac0ae938d22f9384e2d580fd06e60572706c1b72581381e2e691409c0317341c5875f27e60eba6fec36305120e9a6fbc5ad281936262d88d889be7171c2f04def9bd2183c3c582b1230537a60dd86e32395375e2e185a70bc136fe6ec8dd70b3936d62e7811b02cd36c61c891b69b5b178492187ac8b530e7c7ac445b88b616a42bf4da986a20d040cd823e9b4b09cc13b808f26ed36861bd932905bd36761b393269b2b16cc0af4d919596028466f4d8d80e24ab26c4c0a102bd3616022823b03550cde23984790b390bf6320802d0c2e156c2a9939526ad0bee17e833705f5360e02b93829aff012c7ee4d7b80d248b2593c5630ac2154c694494b82aa055c72a48158a4e1dc2374c681092b196c37243d980ca4282067c3dd08ad01461ec81b2805300a424a8d9100a2036c6bf40518052125494480731b3a033c6d0806f1b0a01c46c6864f00a236446d4841920d6427c44c8dad10ca36d440d86591c6a0ee22c4c5891d8e109475745898822106475944958b12)) (q (ReplayFast.packedGroup 6 0xe5405e93f6800b4ffc0d38259073a00145488aa5050207ec1ca821d0f6a5204585825b104e23549ef94c30f562b145828759055a52fa10ec7e1154900169ff87490e56069c15d80050976087414081fb0f6a15f4a0694950aea1b4c1ca91751d2115f604f836f03f60a043f987f90fee208c3f2882110da039411282210056020430f81971022216c3a3857d0d2a35a22bec5ad0af91d1e2358e788d2b0e54369825a8afb03f42ad84e6843b2fa41ca85ad01fa156c3da950d17ea1b4c10e93a5066a096c412882710d6235427085791d2112ee0d380bd14f61ed46ae8d510da60e5488b85ad01fa37dc10ec7f30fee457c43693d30f5d00169ff8259073a054c3a387410e921e2439581a7057626044c28b91187e16b407e8df70ab61fcc3fb915f0fda21b4a6684e10bb615e4a7e8173016e1ed4625828d000a07e419c821d29661eb2046c5bb0901001604f836f0b5a03f46fb855b0ff21fdc3f2882110da0394112822109c200ac03e8695032e15f425d880b011a0012a84c2ad19b552ae07e93c8a7ff54249ff81a7295553fe2ed812d02e54ffea8493ff0e5651947448d5ea95b197c3b753ff834e2fdc1ca81a70e5645f445f8b6fa2be2d169aa8be294f702f45f14259aa1e2dbc0fd82810e92069c1ca87b5168a0ab41cc94ff14f652b45c087f30da6457c41182590f5606b49ff4b45872a53fc53d94ad17022d143f99511a2be4f7aa7fd51129fe1fcc1c9949496df543c3a48c3f154a37dc3f9916516560e5c5b7550f834e2c745c887b52a1d545e330876eaa2b1f5c46b5513835a095aa88c3931615543e1c98bf4aa1b0a1c1408bf4a8cb5194833550ba8c60882a84c72b034e541a3c8c7fd0f210ec604f83b0aa0f3134552946528e154165fb809f1619540e06f8f10aa031fcc1ca94ffa2ca4c22a7ec111028d53ee2ad8d68a9f315e443584e0834f069c0be54f7a3360eaaa7ac1ff052608faa79c65103dd400e801814aa74b16b49d254e98cda1c52a69c78109ae1e12a67c55b0fda052aa64c5ad06ca4e9607e815ca22f156c6a84da180ce01ac138479d86a20b2411f42518ec21e0a0d3c1a706f60a7c196819b04a20e6c0ff93a5232e08fc15886bd0d821e6c09c92dd263e09dc138801d017d09461bd81a7053e0cb40cd87b50f12533c12882ad1cfa0b749d287490e821d1c3ce879b06ae062c101824125fe3d7c18f81bf0c1e29643b6898723220e542ed94c9127d09460d3837b053e0cb4a67819b0f6a1e2474a91ad1b421af435686c10f3639f4a0b81390562465c02192dd263e004400e860f29a652f4956865704a233642578cbe84a353cc6258761219a445c12890009b43069c3c4837b299e0a7c1968e95235a066c3da8da91b42090416e94790e921d043a3809d01ea010c08480210026183ca6994bd255a195ca748c1119b20a1c36990caa9d307dc03d94e929e71d8486691130df6445aa74cd691616156c2d6814b2006056aa69c1ef03da19c404354cf873a05e29efc38d27bd533661f8aa5188a531e07e918e9a1317fc30286e4834b0dec0d28d08a97b197437354878dd6432aa42c7590222521aa40cb0b0da62a92a3fc0a102b551ee1b98d88a5631d7c742527786e646020d3c7bf076a069c3df4cd3872e1754a4293ea834f0ef40d381788a1b1d7c66941a786f6069c14a9277031207fc28681530336520411f891529994a8e1cb94c6a4ef069c14a91cb065a066c0f791738e161eea7e8c37328f53d7e156831a9aff0ef43df41a78f7e0ef40d347e3813a534a3e1c3730b6651fa3ccd4651b291e46465879884bf514c11e425d917e457c70341a782f214343e1837b2902066ca74818902a62454552825d055a06fc73e947905ba1cac07a825f03ee069c307871d0e860c7c97f8aff025a09042d58b050d1e463c93b879084bf0deca40818902a624540cd82ad1cfa06fc0de81ad00f6075ca5e808704be1f8c1438b0b299e4a5c091831f02e61c742ed876c8fc73fac3f0c0bd15ed097e1bd8153055a51e448a80b702d60c7c3ac871d0c1e18b49648241047e4a8c57f809d03f21f841438b0b20ca1b3c1ca825f22e61eaa3f0c0e50fc21f8c411916b04ae0cc4993425d954a066c0d68ac5071a35fc0fb8657240e01c403a81730bb62bdc58280bd0dba097408e82871fa21c2c5854d7f954a47d40c481ad03ae01ac82292070bfa17c46bf8af7017a1b747fe4d7fa97a021c552891503360dec7af8e7d05ba4ac41438b0b20ca1d346bf84f908994ac65528ac5071a097457b4f5f86a20abc95891969e1f3c3c06f8f5e834f0dec0d354f19e1e035478054e9a9d205e2a40c19b06f60dcca408e7d05ba1cac07a917d237a4602a40c5b306e60d446d491970d1e5202a76c069026153a63e1819b03da52f40f7837b02a653b473e82dd28f2189ca7480170026005408487430f7653be337860ea9db36a4a75c70f0f7553a604386790f75539e92c92b5048553963b08e84a97b066c1bd803d007652f2a71c5db0ee1069e0d3862705bd5386329876ea7930dcc8c087fd2791537e00480c4876336541d880e4a9bb201c46b8e20a9b7173c1cb8e07023e52121c9c39329915366438918ea9af0e549d454d58dba357283fc37320fe4602163c2c706b9097612e917326a9534e3eb8d94a9a301a409b47c3853e1f0aa62c83705f5) (q (ReplayFast.packedGroup 6 0x176c30482b122fe0b8416f82050092182c13488d490873ecc3bc8fac8d2b1a5410c8375000a084424481791f6230440b588431abe297c5318cdb161a17441b783910ec21eb446887f504b6056417180f527d20abc1704843800a12246088375108607e41a8818b282e099c17081a10e6e3d9c7bf89151b922bfa7bfc371029a419c3f98f951efe0bac177883a9ecf26c46678dc982064fa2421c005073609cc42192470ef24c3c7d68217039a3e22608c39b06ea50c413b827528460d441ac941705c201240dc81bb0346304430489b10ede1d847d94c1180463f8407380eb02e6538c394484389120dd491480048d2b069c5fb8bb7152248041b983910ec21a5436787ab11a21fd4070815e8d2b069c1ba800507362fdc5db876107222a441b9920104320bb43f9815d01ea0b84153835117c609cc2e881ad271e44aa176c2ed176d08661ba800507360844244872b0d2a4ae410c8709256e014c10b821b1f22379c16480db06ba09a47b342198e561a540d3884304360864a82809f0f262b1457b88bf0ba24f82421c0050e561a540bc92b904221224608816b24c607e41338dc919b62c346af8391029a0dbc2e88f951efe210c3d64dc9a8ca0dc45628af7072217446e48f951efe44ac421c2eb1085498e1ba9229873645fc13981bb0ede3eca608c00507361cac34a92b9286209dc13a8207037630442fa862d03461dbc02982171f2130466088a630c1e1c747d94c118e5651941b889152106183c3a18afe8d2b069c5fb8bb7152245f445f82eda2be52bc8954211834e02c404e8375000a0e6c6088fe9258e02aca18801d02ae0814a1186cf22fe3f9c34a828d1aea3364585947706e20e440a6930f0fe61f5c108915f067a1eac15382ed05c20d746fd80f501ae41fa34acbf7176e2a445fa8d9507221a527f3c70b0e123b1c0d18fe724c545fe3c59320963b2c745f180bb22fd3fa602180450271304604e8375000a0e6c0d3872b23020a3491492b927ee30449db803b258e02ac74a943104ee004400c801d0e161c2404392c9056246e4029821701b63fa2964c39b06ea0d7416e878b02124b2476353f786a2081405593d38086525a9dbc0b106ea0e6c60881f703da1c3c33786750e16062413b9231258e003c02194750c1d30461cd8375030e0b2431a81a1258e02ac13b801d02ae304476352b9a48e51943b08cdaa48f1d8456252299aea5194585518197ee1e64548517fa9ca2eda8bad4951615455e2dd922887af0f5c54880a117b1425e04a90969e1f53c406c8f0e9ac7156c6b143d7813e4ae2002c3d70009452e38e91c30e9944de3b19136a22f21e428c503d898e16727fac0f502953f0639587490f06156c5f44f9f86c60eb2718c7ed028d311639580f5231d30fe5088a15004530be2e687671c0e152425c811d27892cae2ea8397165530463c5835c965745948af8fc094f70b7431a82e093030e849db4965855a452a46ad42b02e51ec61b893268bdf200c3f68142897b235c3d842f783de07dc035920683fb082c1ae41459fea087c7eb4005800a12f203fc5bf00fd0016002817c80ff1ad43d24005829a01fc1be8005034e25944c0950d0bde0dbc04f81fb028a07f417b45ef80fe069c4b289812a1a0df43c4800517ea0e4c58e8a7b0f4a30441df839d02a61b4c1ca8b2b176e0ab41ae81f90bde235441392469823069c5fa807f07262c74369950d06fa1e241df839d02a62cac5db82ad06ba40f47cb4b2b8ec2433471890ca94f716fc0588bd901420efc7cb498180fe069c5c8896518960a34002837d013e1e245958153073a30fc15882ad18221d841df8b91051a260453d8987130630bc35d86ab0c1e4334718865321961be48634c3fa88e0bda617cb91051a02c47cb4b2b92ca312c59580cd18712dbe46b88071b692d168af8e2094f71e942df80b1077e3e7a4c0c68f0d361e942df8c2e92cb1ed403f4825a8c6089240ec1ad06391f3e1df90c480ff01fc25ec1a7152252a4552433b87160eb203fc17d00fe1eea0d7c3bf202901fe03f8375029a00140d381af17ee54141b7828103f60bdc15381452a122fdc0fd838d107505161b787f3103a05640a2822085ef0dbc16f82e1031e03d425e41af80fe0dd40a6800506e606bc04f828103f6419c3f987f9104208840c782df03fb0a9c1ca883a835f01fc1ba8005035e0ab4170837301ea46043f9915f034e0e545a241af834e1bc403f8375000a2edc1c681a712ca25a42d98373029a1d843e7918128f603d417082a7067622fc8be87970e6a1cb45a288d111a61f7441b81fd05ee1a940d7915686770e348af8833067620ea3e7c38d16de1fca34ac7f322be17be9d58be2897b542c0ac414581ea520a03fc375000a069c6268b9128e20dc404f87f30ff21fdc3fe915f10e620844658179073a541c98793270e6a1cb4349948f18220ab416f818f00fe088419c94a50d2901fe61f8005055a0b8408182df009203d40a987ed130e260c0d393b70046209461c807f258e02546e6835c80ff17440448985130253fc62285530ebe221c36c85ef14f604440a2851d00fe01f425e87ce94f70ab40a98173063e3d7c2c7831701223d82412c7ed016e035ca7f8c450fc3154c0a54695a7521eb46228759297d15f602392c68977176c0b94005800a05f212dd067293d09668bf917c843b) (ReplayFast.packedGroup 6 0x472a8d3c38b234d53ee2648728a86b0aa4a1a54f18f160adc1ae54e38c02181c37254d58032002c056520da2ca457c90654cd80164a7aa5fc5cd0ba2355aa59c361290152c6141935d86ca4d72a57c0ff15fd52a698591bd1ce15296a7b8e808e631cc444b549f830e06240f754998be61bba865c3bd2195333e0808ccea92f06740548240a90f0a1ca435495a92a312c3688c38a92b1b4ca6a548f819205ca19ec11d0679520e159831ea7ef4fdc423548187160eaaa3bc84728eb457c9d453ffa2ca4ffaa38d19b02b1518e32a860ea89712e426f5447800e0322a18c3a129fd508e38e941b0edd039603d80e4a12306dc84853ff908e37f29fdc39f036e0a6419593ff100e235c71093eb0eb21b3c9fd53ff86560a641cb85d52402059c05b811105eb4ffc2d44165871e20cc8b282f502ca06b405b8270a7ff0d447064e319c621fda84bc289075d099613282a484d309a484b538f85324a9a9bad38f26414a9e0db9375280205ac2d4433d87221d9c9538e06841f083c19e53f7a2ca4802595d16522be2cac1a8920ca7c307fc8dd88d1100248329e8c553029622e63f888b90f0941fe07d907ea76f18ac12053a18d1e12129c7c7fd1196467a9becf97118e40529acc3e70c714c862d98e80a6170dac2d6810102b94b7e42494b4a59312fc96451bb86e616cc3fa916b237548361cb920ca5931d6429e42f985522344469882d106e1f5416082f9027a1e0a95cc03d020d4436a3d91bd2219491e2f8874ea37736548dd8796a3030e449d551758fee20bc15f4fe98c4e1d3a7e0c09d0909333e8eb82c0976f23243eb8e808f2316cc1b987911b292d1600d800d015922d61e783c90a0514363b0850c90872d14423481f87164eaa164d15f279506e632e86e4800b05f41de8004834f001c0844005800a06e40d383bf055a05e458e837d07363a541088789235a0b2440f8e0d036e3fa240fc37d001e507c3a0c2e100920b7a164c2ad03863d7c18e816b0cb209d20d7c8170eb6225a0d3c3bf03723a548c08005073605e40d781a706a20ac415782c90f424ae41be8789235a1aec355874102e2089c8c881a10c1e04e40dd803d03d91d0613882771a124a12113c17123224fa20d3c1af037200141cd837d0f12069c1ae82df03f24fdc0c782c90d1e089c3a0828d1f2e027c2538af68e83069c2538be2844f2fd466c8b0b1aba0e443b0809f06de17443d6881f044d0b261be87a50b7e4ae20d7c1b9000a0e6c1be8789235a069c39587490f361d041a882cb059222d45db828d108606bc058926f1f824adc66790cc9f8309cc91881bb283d1d060dc87410e921cac1be8789000a069c1ae93f7116a2edc1468f97013e491c57b90cd0da246e48654bb7976e2f8c1c88761275645c47e048b599b245d4a7d8761116a1fda95cd2bb29323522937c01d001e02aa931c5d5072e059a914c37d0e9216f43d25201872e512a8c0c7b50371333e3b0924701fa333a8b4c3e9020a47f243dc7fd10f544462078e78a1930eac8b394b89fd30c740b5812d02463fa430586010ed93fa67f3876d0c124e848bf4fe78bfe19649cc80229fc315dc28e41b983721efa7efc49301c93ece20084549f2b1cac9be41b9877e06e27c8c62d0d9506e60dc87be9f130e148a687610ba24fca7bfc38b0ba20eac8a8912a83730ef40dc4f6784e609d410291689d1b159c25f8c1187ba47f258ec12927a125ae31686c4835306a409c48d5831606241394843a19241b410f8f968d2b4fac1cb85d526b10bb6033929885b718c4362425b837609d20dcc1b902f9086636787a884231e3498541b98f763dfc3dd817902a6086410881a70372336ca828b0d06de1d841c88e7b1f2e433405887710bb6357c2e887ad11a21fd412d8159097e16ec07a859d08ea50942518d3083730dd4002839b02f2054c10c8211034e06e438582db11aa1a54176809f1086519234ac37527ee3fa44b542eda48e433216dc72b256e4ae486641b984320dc40028179042206e416d8911122a491c73d908305da2bfa16dc005034e027c16d86951fd24b1a16dc3750736054c58e8c10837300140bc81b904320dc41cd82110e564ae4a328911122a420c8668aff0ee21c7425f876f037619bc139827503de0d44102816b05b606847ef4be9897e159c5e6c5bb07ba140a58ed3f704ed25ae1cd83750e1202c496380ab1d1a50c400e917f1fcd1a5604f8f96843308643dd43d78252048c0114219800a0dd40d38a9117ee08641568e1b11a20f5a176c2e302a60e6c0dc8bcd1ecd08660d38bb717ee2a441b9920112ce25ac002839b06ea08443b08b1d02a6086484190cd0e562fa43b888d5097e0bb43f9815d296203d42dd813905c2142c1a882af009a1a5258ec1a7163908460be87bb04223dfe1ba800507360ab474a81791f120b8416f80491efe1b8c4c081b71c1a0c740b5812d016a16a43b683590c123d9a7bfc2ad1efd3e260db8e0d1efe0c74096934287af05e47068f7f025a1b3c4438bee84332a449008bf7230208641eb4f7f9c1a05aca04421184221eea7b3c39b06ea46b4170835d02064e826e4ce5b22212f361a882af0d2b4fa413b421986e6420c5f485bb22fa49bc46485450aa6158c3eb8bef179a057425f83dd25bd0846108848906ea00141cd821901c21a5438581791f62210c46ac7712372))))) (q (q (q (ReplayFast.packedGroup 6 0xba4afc87771d6214ac30b93571d92133442985411c4645dc76b560d8396077cb03800103b639ec83588a123ce0d641a7960d04e61964afc8e6328a21964afc8e631cca017c6fa80690f1a1e2c0c3816b2532031c3728dc3003a3b1c23886311cdd5836732805f244237d2b05d38500ca380ab04ce9f00ca397ab03d60706aa0d3c0e581df063a204ab03c1cb03b6077cafe8e7b22c6397c9c28dfaac0b196c37756038efa3a82afec1df03b657f473d56018df23a4aaffc6f91d06196c74955fd913e077c0e581e320d63a8aafdc6590ddd57e63c6878b030e0f2431b860eabe3186c269846b07a541ae3c6859906b6163c2c3818720d60f2cafc86370e4657c2afcc78d1cbe3a74321934b27023aa43788494abeb3bbc9a58ebca0d741acafa8e9f1d3a185c75755f78c82190c73255f58f1a1e2c0c383c90c6e183c32c95f1abe257ce3be8eacabe33a8475692752bdf1de4755506b9d3e3aa48358e5e9c4f093c71355ed8c2e185476155eb80ca0142af4c05d049a01427c6c2171f195766328865d03e101463218050897b17541ca92530dba201c25e528d81fa38c49d248a987161694aec489d8c9e4a32019c471006622a444e4199807206629f9c38b0b9a4fccac955e78b6a140aaf2cf2d08263cba2c2c5930b0a140aaf1c5d72721578625884ad1a25577e2dd8502834f004c0d355dda3ba0f6a8b7c5b50aca45ba7c2c37b03363e129d0c88b0fea45ac6ca9445013a4e82aedc2a906794fde9fb83aeabb30d9c6f991d3a3a6224aaebc3a52ab95616ac29480abab1aac91847458d761d143d255d3872e4ea2ae8c3610755573e2e1854b0bc157361b5815cab970e546d6538f86564e3aa3fc5b128fd1c1e14b870685fb016417e55a186ca5682a5fc5c7297d4f6e2d293daa6ab0e549aa542f86d650baa7dc2b729f557261ab80290d1e0d141214da591aa3692466c5cd119941060379040980f0e4460355bb86ca56eaa78c15529e14d7e313935ea48b171c92285e0ab8f3d0c2138f52ab8b0dc43ca55c380320422ae0c5a50b4e2482adfc36f02bd56f619f831eab430dbcad055bba9ee057aadcd15f21e956de3fa8e12ab6b46f492655b38fea365404e837b04860d4470d515d9c3636541a8915ca4e30e24938546d817251b2ad8c0db1e1d3bee07180e11df53c4e00880070155034e331860e81a303440698f1301ba3d92944c47d251156be06d80e31e25034e06980d71e0d56b62c985850a0d56ae1be87a4ab53006400580aeab4f03ac0845595830e5652ad2d14908a1568e2d285a715c956861b98bc4ab3f47d40fa45e38986178aacec08102914a6e158929a92cb054c4b24e4186de3902acdc6b72451566604e959786ca057aacac18b047d564e1b3833aab231a3c014558f85062e2aac6d58d150a0a0c53f558d85120a0454c458b8c5a162c365558b8c4e18ac16f558981c23c1aac3c32d0f7d56168a893caab0747843ca505d8ec64172422c845109d56062d385a30b422ba2abfc761158555f678180e11e551e761bd879caaf70df4a0f87a49b5b171c6d64ddb8bea376aab3c1872acd55e60508a6aaaef0a24141894881674f4c05945e3855e178aabac5f90c0e1b2a493c5f1124d55ce3a582deaae316942d385a315e14a6e3a1929aaadf50e4365556d8c5e1c5294ac37b252955ae2d285a70b422c0aab4c7f502bd559e0c481eca51318bc944556586920cfc1725563807a0b922e4c36506c60d9c54a42298b9208a40b355618146027c539545587125152aaac6330e992c4eaaa8b12aabf0d441a182e4aabb17740be555b80de01c47af53c781422a12591d1ad278e0d72589cb1305022c8aaacc5fd0be21d328ccc3672331555e6ce8367233955561448283161d554e7cd821f20e5350e2d285a30b42350aa2dc2e10e3a29ee53d945aaaa3412c798813b202d553e8628f2b02824052930c01124c15536052919b1f3d551e1c5915327513f867f091ceaa17054caa38172a76b0dcc3fa916b1b2a4ed404e950a999f1cec667554b8b623a02aa4c4bf1c91209e3958826aa7306fc0fa551b8c6a1d3a6b5d51b1ad63272a8dc7392a7148fe91f8316818b546c062860ea9bf019ca6f80869fdf144c7f7554786ba03b618980ecaa8b00ec94f54478012511aaa1c7210ea555060048007018d031674c801d018903b6076953f8e4a0ae2856c36b0b5a42b28b8d1710f09059608c8164a6130e5498454af81f652baa9ec76b0a7d54ee2ed92e296570e7c59555398e6e323a2f7c5ef02cd54de1b082c0aa6b0e940bd5533898a1672391c65f0e4554c67c58272aa5f1d643c1552d807e4992a4cc5f1293152162d791ce96df17f4975482781ea0b0240ec39716de4ea2402c39f036e0e5c2ea8e0d290a0c7212bc801100a1f7441382a7103a095aa95d1bf26c954a69bb8e80aa0f0674a8355278d9e53f2a92c37f06b9548e04b9238aa43067c120551f8c661d4aa77c67529dd547611e86810c621b0a667c36b199e4c2aa8dc01b002a0312a8cc09708c9543e00c80130191463e39d918eaa1b17cc3a74d6b8e7635aaa85c68f048151262a99448aa131c843a751d7a3ae3a028bac35d031e0a9c1b580fb22ea3a02886c3732219541e054823caa0b1c9c26382b8a7c30a541cd837727c143261cb90c8a9ff0a4c0db839f254553f614981b7073e) (ReplayFast.packedGroup 6 0x38642178e7f1d0e39b474b442fabda190c22e802d085e4d5c9c0934b12ee156c3788ee11d921ba476f445d9d861dfc75a438d8c2e10bc98a4151822a458c44f895d0c86009c0ec8e1902a257e412586130c2a3a5c76b8ef101ba10e49928de4849710d433587052bfd05460138e19022a458c44f881723ce25740ec95ed086a190c33581510e0a39fa0a8c6430cd600b42579450822b257421a80270f161e244c68057004e07644ae89a91c3a4abc9c28643036a0ba46c182491c4e045477a8e111cea3b5c45b8c0f1c65045601381d912ba26a470e80571c4e037445091e7113e57b46c1824b255e4e1432181b505d20e340c087790efe388c1e0802d28a24c54734872f0f8e117408a88d70f5504563f78151022a051a713d5ed0c8619ac1438d829c471e2c76291b91d8138763218057036a0ba43c58e191d2e1de43bf8e9b1d0e1dbc40a89af1d0538663c58789131926a64ae802703b21e342cc878b06b6163c2c38789030e0f2431b80e313521c8c74d8779131a3a5a4d4d5f900ae3a0c4d789a91d2d26be30a87791d36196475b8e92935318dc3c5878905a61d5428084f51c3a0504743498d85a6546a4bbc7011d7d257601381e110a6369c0ec86f381c63a2a29bc3bd0ee910de32d8ecc84f31e2c3b6876f0a1e0ba4119d369113908c63c6878b0796518a0eece6702823862013c02710a60d3c1aa8d971cbe08c474e95f903ba3a7c11986550cb60c7475681f51d463aa437995f90cb63aa432a8ea30c76015c13c843689e71e243bc96031d5613d4aac4437abf21954751843709e507761188e9d2bf2214c6cb83f30a6e3a8c0ee866f0ca6194473d8ead20d6206443192fd0f8b418c750453784623a74afc863b10a6365c72f8057004e199c21181f50f8a13cc44f916324d206cc9bc82491bf601bc98d80df1b9913ce75f8ea70e2226ba118ce5f10a608c474f853703ea3a8c30b88531b2e105c327802d00ae1f14279866a8f8b1bc44d786ff1d4d14de4298d9704623a7c20b8e5f06b20d3c0c381dd0c5639ec29b866f0ce219441398ea9049e389c3bbc6d1184d14de73d8e5f0f1a0d643c5834f0c1e14dc1398ea9049e389c4bb86d10cf2263229bc70b1a1108c63c6878b030e0f2c1188ea30c56518a118ce5f004e214c6cb82331d5a19341aa834f063a0f2c333842f03ea08c432d8ea90a6e4e04379c6f10de626bc753453780ae09e644f916303661f141248e2284631e343c581870c1e068c11842338f1614dc32f876c804f214c3c5834f06aa0c6c4d481dd1b2e397c7518e2b0c86009c756823304f23a744ae8c0f1d3e197c09f87770a4e3a824aec78b27021bc44d791b912ba3a9a607c64300ae4b8444f4279abf21964754858f030e0f242c3878d0b320d6c31b87231d3e214c6cb81dd1d461e2c3c48c0f1d5609e40cd951a981f18541ec42799c9e0d1c3c4835504f204fc75084f528b508ce21784231d3a3a7c32f95f8804f214c6cb8e2b1352077475180270ef23aac13c813b1c3d08c63c587890ef2546c7554027935207747518e5f1c564b6c40b91e710a6365c150823304623a9c6e680271d3a303c21bc40f086e149475084f52bdd303e3098e5f1c564b6c8b1889f0eb2190c702866b181e25763798ea8804f009c309895c98ab13d43a649af8f1a1e244d74c0f8f1a12524d7c23305b526a61aa834f0636214c2c7859503ea22b44d486510caa150c7568359069e09cc1aa831b1cf6397c7158e9f1d520bcc28b8c0e9353061c1aa834f0636214c0fa862b115a1e343c595f90c1e07d462a858f0b2a0f2c2a18355069e0c6ca7089a92a5a26bc6db8ed9082e3b124d7c9af2bf70bcc715552d9b1e399420b8e62a9c319e483149af8ebe26ba831c7890bd21eea702ce5f1c563a7c44c8eac98ab365c715813f1d4126a62c785950796150c1aa834f063626a44f987671d5922b63c594e090a7072c0ef8853081e22b47028c5520c654b2afbc431084e3ad2a96d52d06aa0d3c18d858f0b2a57c629d8770aa5b0c8c20d8e9ea0d7397c7549609255d3f1627c874c98ab38144568853081e077c0e58fc520d6315474f84151d3931562c785950a86149493a84f71d5a0d1c1aa82e1069e0c6c72f8e2b1d3e387c179851718aa03ec561506ba0d657cc7644c0f849e303a8bbc41b084e3ac2835c41f1d413f16429806d081e428a73ac78d2c093816429840f2a59214e42988ad83c6077c7514853abfa458c0ef81db0f1a39ec4298e050c8638ac03092db03664abc7548ead049257ea429c1cb03b6077c73d906b1142479c429863b0c8622b4afb485383b6077cafe8e7b22c6214c7029385036606d412482e903be388e45b8dfa9c0b072c0ef8e5e915b0d541a781cb03be22b418e83cb007e1e343c585870b2a061cafc860f1cc618d40d18e751cd238646bd80e70a523f12456c3cb0f1a16641ad858f0b0e061c32f83230e4657e473386310c6a398c73795f11ce9214e0e581db03be57f473d906b1142479c8b1878d0b321e2c1ad858f0b0e061c000960710a60f2c32f83230a6e1c8cafc87770c6a0ba44568e671cc6150473a48ada70a06c412488ad1c0a37fc2a08e1090a7581c00081cb03b6077cafe8e7b20d622848f391630f1a5834032960b10a6388c12795fb1da9388e0d882e9116d214e1ac878b069e092413981b10cb2)) (q (ReplayFast.packedGroup 6 0x18243c785f70e9a0dcc1e48737264e23243eb8d9501c21e0426a871321c91e0638990d68bbf003c00e8da3015a0f2450580a11bce373c2f288b889b70f241e5844d0bbe136c45987eb0cce113c03d94ab148a1e0407a92770286052c3fe81110aa6232c528917d28761cac2c088b48f030f2c1e483cf0a12141439585810f021e1c3ac85530a7229424cac5df07920f2c226844f0f1e17dc010800f0c1207ac0f18995000a278c3a781072952142452249958f1e17dc010800f0c1227cc084874d0272368c6078a0b29522652607d10d093e28e24f1c005133d22e61e48dd11171136e1e487f522d6278c4fb92771b2a45f4a22809d0d1e12145058a1509b6135c75a8eb313db179445cc5e72321177e1e485df13da222c3fa916b13c627dc6ca9445013a1a3c2428e131415177e1e483cb089a199c22783cf0b82177c516943b0a7204443ac807b11720522516c5c50b8628b24fbc3730fea45aca5b8d9493db16cc2b085e093c71fd48b591c724ed22ee6c189f7117616cc70c888b13d2171424d85e113c6303c2ab89ec9c330dcc1e487f522d63654a22809d296e1a3c24289e29bcf11b423587c29bbb46f4a2244db8fea45ac93b84db22f927ce1e483cf0b6a27cc6c285049b07360c4f18da38b6e35e26c2c72b01ea51a26c1c8bb06e636243fe88cb22fa1cac4f9932713d927ce1e483cf2bcd22ee1b985451b06278c45d8d890fea222c6eb85e913ed22ee2a28d8313c636141b985b313e6368c4fb85e11176222a6c2cddd13e6368c6c24ddd8b9627a26d1c565295627b26c1cd831af216dc6c2c9f70b8a27a26c1c5b3079235e42db89f7274217826bcc3cd07925084241868f18d302743e144d589a61354a344c0f879a0f241e785bb0a060234241872b0d1e02743c848a9891e22a24d7c03b27190c0e873851720950bfe18182fe93531a043428276931b186433549778c5a1e6c962495d88da3b6a454c41125221d1a448c6191d5d216601c935690ab197c44d4853880214e240cd6032be63b9240bc373233a511240aced51dee144477047f19d063a6c2888e868f8b037c6ee45378bd214da3b2c5dd0f751cbe248848f1c1d1c8ea8a93548a571e2429546f38ac222a2374c4931c0518de6d987790efe36dc08a8da28c631e341ac834f0dca1bac32e82708bdb197437745eb80be12449c3452b877e1ef2279c5111ced133e3c5866106161dba238c765112d098e3c68263297911763bd8e9688b73b1402984711bcd10be36e86d31a390d6e20e84111b350bf620e84191b45037676684111d7102fe05f842508223b2205fceb108323ad2013c027017e103c904845c817f037401381c9030e02fc31a835a817f0bf401381c9038e07340c380bf085e117433180d32bf2184437986ff0cd622848f3845b1d39117606e802703923a7a22dc02d1c7910be01381c9085e18c4753442f81ba009c0e4818706b73a7c069c78d0f160f2c06940bf85fa037401381c9038e0734429878d0f16061c31d95f9085e02fc7668ee9079618c430740bf804e07340e381c901ba0bf431d95f910a6061c21780bf0f1a1e2c31e8ea70c62183c1e584511daa1c244fd40bf81ba009c0e3878d0b320d6c2c78587030e02fc382863f1d063a6c74783cb0c621c8a05fc0dd004e071c0e6878b1d163b3477486fd079618c405f8eea885f10bc38186ff1d1510be2cc85870d1e120431d878d0f163a74235842f2142183c1e5845113c510be2cc85870d1e12042f585ed005a11ac9358859114e1a8c75587370e72161c2ca8c7918d21d74281856707f63ab217ec0270392214c6cb40dd804e072442980dd1b2d09e632e878d09221bbc1368d8081bb009c0e680dd03923a8a11ac7052c01037601380dd2bf219840e484f31d59037621180270392071c11a8e7b1d3a3aac30b82790342066c757802d1142479ca28846701ba035c6e692b31bf50b6e29583fa84f31e2c3c4951a846b009c0e48e9d004e072413c8423005a0bf41c694511cd2133c16d889f0846190402c9269251e08d42e5850f07f635e4756845b11221fc40a343fb8f16076216dc64127021bc43e24279884619043c5885524d208d43bc850f1d5a0766330876c822b1e2c13c402790a604546c7802703b2038c72e41518f1652b208ac151113e458c429802703b204546c9895d1c3236cc3bc877f1b6e368c16d82e9061a3e846c342db8f1620548dc8d9f210e36ba0a8c853004e076408a8d9312ba190c3c6859906b6163c2c3818702a2366c1e486370e0a38646d986150ef219ac6db872324fd092e2188da282a3214c01381d9022a364c4ae864302a236cc3bf8da30f161de46db824b082a367c13cc65f0a4e1db2125c78b0f124e049a586f11b5e1ef419591b882a338640134115804e38644ae811522c6227c0a88423004e07644d4824b12ee0374321878d0f1257b433586f104f21de46f282db1de109e64ae811522c6227c0a884230c8619ac3788057004e07644d4824b07f625dc40c80dd10c622742878279085e1dc432c83292bea36146f1442f8f1a1e240298de705b708ec16d42798f1a1b9413c8ef68497108c02b8e191d2e1de44d782791d35054608a9163113e205c8f3895d0c86009c0ec878b0f120544217898d2bf218dc1e4878d0b320d6c2c78587030e092c30a8ed71dc61c8c3be8ef8885f) (q (ReplayFast.packedGroup 6 0x1d7c9e5400f801e22e2477c5dd0f810d6e1c585c70b4a264200ec5a71be6492400b400f8bba003c0be401786ca5202007c017001e0d6c00e45f7873217da473c327246d0f2e2e38e9087930e6c14a91ca86b7005c00783c907961ed4477835b0ac2171c2f0888922be24149aa94fd11cd23be00b95c1001d0d6eae08561283a23bc1ad89ba91c703d40ae45ff86624eaa2fbc32723a916261cb8db489bf0efc1de81f6879b152ca0943c9936217fc00b800f079a0f249378483090a495c2fb859f0b7e1a3c2e384df0aaa178444587f522d6238c2c48920936317fc4f489b08bef0f341e484830bee1212471c797288a0dc447149e993d2005c258800e93d31ed44f44dcf8b8e504a17fc26705fd17fe00b85ff001d368e0138e4b1c86134c72b4d09804e07da61fc7d30f2d29161ac8a4494d3106c21a8f408dd31ba476a4a63868e0d64013823c933f0e2cadd43cb879622e600780178bd2005a1e5c3cb0bfd1b1e7e282dc8abb185c01c9094879734241e5855c8c0b1ebc8a895928abb15741ad88b88bef18142fb899f0d8d2966ab4888a948b009c11f4a3f81fa51fa516c02706b20d1c14a823e93c70a5451649b18c0a17dc1e683c924de120c242899f8b7e1b124cac38906ca46324c8c3672495261e1b094b4803b12d400e48e791ce0d6c4c8493f896a578248ad3a501fa400a114c54d023608a2482c90506b628fa485d1e5285d22e625289048c1316ec28545ff895a265224dc0fb028d0f3e2d6918e879716fc24d4227a61621c4270402182961fb442583aa801f24540be86090bee17fc302893f14b2003c113898713c6267c1b5890b0796008419589b105520b04a88882a80430f241e7872b0e721cec5318a691489003e45c8a630f6a18242fb85ff0c0a2964113898713c6242c010800f0dce1b4c527c107205524fe45c87b514c5183635b8eca879700840078106844f278c485860d0bfe0f2c010800f0c120f3c1de835b14c61e2452782e9036e4fec49f8153271e041c3b690250a1e50c42ed812d2026089c29d82330b7a103c2b94a4f921617fc010800f0c1226c43b78761020e40ba4f1c2bb13c5242e07a890a8f0f4eb43c34a098716293a485c915121603ec4cf8c3f141127ee1ba89fa987f0f241e7874914d316f42854a4f86c228e6a3b9480943b36a473e4a01a33605724fdc2ad064e0b824f9c2ad064e0e6418d49ed833604e2485c0fd148915762528a3e89bf293c1ad890a89530e2c6d6401d894a28e200bc01d13e6005a24dc3cd0792500a00ec0170952280200bc49b0b72003c1e683c9003a005c26f920b0905005e2ff849b0f1215742fb83cb079219ec22781e913da005c007929d009d27061b291549237440c28a905091bf0a548ec449b92362704254849b143a127451f449b89361ef40ba88df019a241248dc4a914d2126c48d49c1938229a46d1891a938327046d184a7147d2706253890491f3009c7288ee91dde378481a8e8e8abb0f241e5844d095215744e088f90f6e30fa2aec4a90aba27ec500c8f909361ecc5004d998bae14e22aec4a90ab930fe24d8a0093d328041ad88f88abb1bc44f486050bfe1b4440f86e511b21f642ae89ed0f123bac50087052b2515761e581530aba3b4a181c30321b1303e2eb853a94674374838821f1f3128b61cd927c94130d6c5314971a1b610ac8674933842e3852254cc0f0951105620a90d0901f08547db4417a1a2105c86c44a989520f2c1e4880f1e8610447a5480f87960f2420e84292235162607e83cd07924e940ad836f013a47cc4b8455d93d224cc248848f0d29137e2db942086b7126c1ad85e907960f2426f858913d9137e1e583c9017d0d6e1ad849b0a8a157426f44a988660f2c1e48dce86b7126c20785ff0bee0f2c1ad84291bce10442138c0f1e9a19ec45786f10e261c3c7a88f2f1e9e18742548f270072085c933880f265912a61e58429084e10447a681e128151266174876e86b7126c20783cb07920d6c24c911d086a28b47a0449987960f241ad849b081e17fc2fb84990cf63d0438980e3219d0d6e24d841b083a103c1e4835b145a3d121adc49b1bba107420785b30bfe17dc1e4867b115e1c3c24c835b1b323d242478c3f013a36543fa888b1466103c25485e10b82464450485bb0ae530fe1e48f47090a3c142378a08893317dc20785ff0cf61c3c00b83c9265e121424c8a09095228ca24cc021002e003c00e8499094230fa6eec41d0792303c7a14dcf884a10647a04d839bba49da6bcc2ad06f64f02607c40f14590296ada80a494a30a3c1d74a2d802e003c0434a25830606143ee4a15852e423a505c0bb240127ce1e583c90cf2113245dc1070a1122e69ba89e2916b0ab41938e1a8f0356dc44545df877a56ca26fc5b30f1e17dc30483c913c60014a5491cf0e9e291446485090fae135607a9276893722ec26a849b295622d224dc49b09aa52ac3c044d5893652ac26a85df1489135626a849b06e615ac26f88c90fae362226fc5b3239e278a26dc7f710da137a24dc4d50a8a16cc45c849b13ee222c26d85672956289245cc4d50b6627cc44594ab117127ce8b5944507921fd46ca809d0d1e12144cac4a5141122e62a285e109b617142b38a24916b13542b58da314151e065228a150b7635e226dca2d0bc1135626d83cb079211344ca89f30bbe) (ReplayFast.packedGroup 6 0x382222ec1b9267a085221bc41b1c0509e62c385952725085613e81b9049e06bc013848b042a10dc13c90a91c9a39446c58e47086a2f3c3098eaf0e2a227c0f892690bd615046f8427984fa009c22e927f0c3207c426988a1113e203493484fb000200ac6cf8eb7270e09e46d744d38e0a22444c6875d099e3b6221bc21504fa093c3c687890c5e4c9436286cb0e1210dc3e28da6886f003c21b86f104fa009c3c5927f12a62f24a1e81f10c7606ec4c68b8911421b7440692e71bc510de0138436842b009c2699325042a10de6c580df1b81085610a843689a7038c26945418f1a13ce32e826d0ddd134e0138d8b042e36aa245c1af04fa009c90481f085fb009c24582fd1ca1122e10b82151bc110de0718d7c849f009c1ac8347047a4c9452241b9835e06e475c824f086e11760718da6886f0d6413e8347004e08f41068e4d0c4600e40e98e6b24ce202c21b8e191d9910de934841126f241a4704424f835e06e475c88a9035e06e475c80271c9a188c01c84370f1a1e2c2c387890b2a14dc76e824f0d96119c73c885d0fa2065c15d874f1dda140c26982bb0f161e243aa8d270e723bb2127c1af1dba009c72686230072161c3c485950c5a50e4776854110ba1f449f88196837310dc13e802706b216641a385870f12093c0dc845d0e12122c241922e89174cbc033863088bb109c279845d0076074c0438e7300ce122c70744f389e618f42138705004e157472b85370efe392a2aec0270f161e24316874d0e9e133416a909d1c2d13ce31e84270c2e1c143c6878912ba15744c684671142227c4068e15041a1b2c31684f3211218e406d8e108c7300e4406819723ce21640bf83c10f121cf43998d1f0daa1f1a279c617007220340cb91e710b21cec6f2445d804e394c4ae8de2837306bc21b824f084e1c143c6845d01c613cc6d78709037113ce0138d8b0072185c3c687890c7a4d2c2ae88a108ce479c40688591c2a065c10686cb0c5a1cec6d9445d84fa009c0f8424f8e0a009c721824f042a374422e84f31cc6009c7218619007618e4af488571bfd18e601d939d22ed117607181d31b35093e279835904fa0d1c013824f047a390c30c87050076117476081d31cc60f649ce8eb088bb1c2437581d31cc6009c721861904fa0d641a7824904e24c4475891772bd5093e382845d1b3618e413e8359069e2f3c38481d31d82398c139824f171111760138e43086a00ac5e784fb0e12203476088a10c7a263221bc27d035e009c1ac8599068e161c3c4823f090210dc7218eb91d7a1c140bf861f042e19345e88bc712aa1a442378dd108ba07c46cd84cf00563b1427d863f0eb623fa22ec1d308b9193675c86398a6e57da22ed2d51cc657a46ff44378b0e166424081af004e117440a8639134e003c21b870104fa009c3c6878b08d6109c689864d13c21c5472b860f0cb21de472c4437801e009c1ac827d068e08fc3c6878b1c9a085c2358703178e2f6c4ab84110e2a10dc30749a7801e161c2cc8481004e0d6413e8347047e1e343c5863b0c1e269c726821708d6255a4d3c42708d6278240ac1af08ba161c2cc8481004e0d6413e8347047e269c40a863f0c86109c2358bc7042e39642678e36934f009c1ac827d068e08fc0d78e4d042e11ac5e388a9884a14dc76e4815884e1c0430e864d08d6009c3c4866b212a228401b91e71c2e0f4c16a84cd0d991936380861d0072085c840445d804e1e247288ee90e0a00e4311842708ba19349c088a123ce203442c8197099a0aec366464d8c7e190c02984cf1cdd11760078ee9004e1e343c586391de2117431d86430c1e0624737445d804e39443118039270222848f3880d10b21cec0cb41af83aa06ba17ec21b1b8108c605f85950b0e140c01385990b1e39146d192a11a2d06be3c68359069e1e2417e81af0caa4c4438586e70f7a0a6413841af8a6e009c1ac8347069e1e240f581e71c7a09cc11f81af08ba36bc7708eef1cca10cc381895304622f3a22ec0270dfa038c6c78d8b1b56093c10b8b93129208c20d7c1e703d6009c7438e5d1c763a4c6c98e8f0c92015c219867d0c3e19349a48e9b08ba1d840c081b5134e06ba22ec1e70f161e241948fe908b91936743813f1c5108c633a823089e7038c6cd42fd8a6e0bf2217ce5d1d1e3a4c4548e7e85fb1e2417e870b1c650bf6713864d03d6079c3c4858f06b238f440a834f04e6165429c82fd0f7a10bc3bb832b065a13ca40ac02706b20d1c11f85950b1e14e47498daf1dc22054732842117951dde3bb86dd0da2311a3bbcc370da63562279c7f107ea1ddc12784f31ccd1dde60695db180110be217877718450bf600785950b1e14e43c6878b0cde19d417e860f13de27944ba86dd102939960138e53042e3bba326ce271cca3b6432680271c8e1e343c481eb03ce367c741802b00ae38f4768861f042e499c405916303664abc1248ed50e164c4a71ec70f1c670ef43de4e278b1e16544568e23061a14dc29d4e238f16194c3b6473d8072479c40688590e7a065a70ec76117593866036932e8d8f009c3c583470f120d5431386c71fd1379e25f85650a05056e07e815a9bbb488c8b393089b6b003c121823f011e483a4f4c35106860b724ddc6c90c5e120a4d8cf3508363ce24a5c00f1296013a4c8c00b259d24869aa916124a524161b294b49173)))) (q (q (ReplayFast.packedGroup 6 0x1c44243802706aa0d1c16e82a1036200940cb818102fd06c62c38595004e0d541a382dd069e1e2413c92650a0a3dcc18d81b1032e57ec0bf80bf1d5908ce001806103ba06e4118870d0e221bc472f80270466394c7288df10c260952119cdfb0c3209547544231abee0104932834f06aa08c20dcc003004e06e403041dd80c2000c29581dc84630c6c40c858f0b2a0544af841dd804e06e633381ee83031e2c2c387890b2a1d3c36686330a0902fe36692c30a09018603080bf0e2614aa05fc06100061e343c580bf0302418c0dac00f2ace53ba0c0c7890f16000c0da8fe9004e0d642cc83470b0e16540c086290c4a140c11f8481021602c40bf811517522e84a558a808303003c013878d0f1606020dac00f004e1e343c5834706aa562c0c0d5670c1e195c0f6417f804e38fc75582bd1c3d045601382fd1c76371c10f8e8e817f01840eb800302fe06d41ac8347004e045411e878d0b321e2c1a785870f120d542ca81b9063a1d649a48e23025a077438588af0c6217e4314958b030202dc05f8e8516be29c459994a916ad07760bf8003036a06e41aa834f063a388c093812d2692194c0348359068e009c08a823d0f1a16642c3878904e648840ee85f9032a121c72a80bf125e25d449089e483bb003c1ac859901360d1c013823d00061e343c5878906aa008c30780410c4e1894ac580bf0462077417e8b9b17a24dd454341dd885e3a0a0dcc0690b1e165445692810a7204dc0058086836b04540138599068e161c1aa85950bd2418c36385730e1e0b7c2438e550a1600f43ab417f8006163c1a783550b2a05fc97b81d7063622b4846854282ff000c2c7834f06aa16540bf88ad1c460c6c904853a82ff075c2ca858f0a7a1f7c001817f00ce021c02080bf1c0906c66288abd175a32b465890bf197105fe2c785950a7a000c0bf41af890e065638786c48303003c7f485030c523954307866f0d8a121a08ac58f069e0d542ca803b03ae021c036806900ce0c6c08a853b115a05fe1a78355063638ac1ac834f04e23ab46fd8ea11cf6397c28a824d1b7104562c792f70bd222b4a13406180063a8a028cb470d322d22018c5c51c69000e01381b90496000c30c8613086e38ec7168e508007000c0dc817f035e08cc08a824b00620144174802700c20604450889f101a49a41de81b1032a39620d8c02702a21dc4287889d1c8e0656015921c8303190c3c4866b0de21ef41dd960080c31d84018405180c239ca018c003049604540d781b902fe08cc013878900623a4c7298e730776190c02b81b522c61ef444f86f1131900c6001824b022a06e401387890c7a014402b81b50062458c71d889f07761be475f87bd0e223942028c24b0c7a000c08a817f0372009c3c685990b0e1e2471b8e5d0c3200ac37c898d114220340cb84fb057608340288dc3032a093c737405182fe01440014061804e38dc015863d0df22634450880d09f6083430c81970576037c6e180518a6e231c0ee40318c7a06d48b1889f0df22632001c00f046a092c08a81af037205fc11980271b26363c6d78d8b1aee0eec0c086430df218644c683d91142227c6cf91e7101a458c12a8d8100e600c404e808f00a2000c0008061032e13ec6c38369041a4d246db82630362094c1788249256a0a940968711081636ac30087472082011c6cd42f199421e9c36b83a9112e211c38d883a84c70da4001818105e20aa4238867f0cfa4bd2028c0271b16190c4c688a1101a00c4039889f22c6186402881b504920ba40a892b51b6e4b6c0b58d868063009c6c5878d0b32161c3c48d7d0062065427d8dab041a093e38889bb0d8908d61258115035e06e40bf8233049e07940138e5d1c763a4c6fc82350c32095612a805d00a1093e0f28067004e397471d8643046a263404388a1008200ec8f38e7f0ade371a125c1b9035e3a2c13181af03723a2c1dd87890f7a06bc0dc8e8b01b2382438882a10f8a16642c392c71c1602c208ac1af037204547458537071904560dc81af022a092c2188e86822b04540f2824f08ba10d42138d9a849f49fc21a8636822b093c21381151cfe3a6c22e87791d2d11763c587890c663152119c45d1d1608cc2188498846711747458e5d0f16122c74184d30466143c26885370fe1134e22e8e8b0f160ba48dc8e9b0efa126629b8e868917009c71d8e5d0c861e341ac878b069e4c4432d82711bf21b9c02e86f10a6e2634743889f0efa458c74d8499036911763c483bb0e1a1ef221bc0270c32185472b438d84963b74219826383ca369a125c1e5086a092a0bfc1b9035e05fc1c6870d04c50e3674585371d0e1df42678e9a82ff06e40d7817f071a5804745438d82fe1bc43c48e2482ff06bc0dc81cf1d163a4c0bf8e83004e38ec30c81d31d6e01646c9417f804e38ec0bf8e931d1618f430c843703121e2406981d3131a364c450880d071a00ac0cb8e7f0c6618bc74b8e8f0e2a19f469989f90e610e360138e3b131a228440691e70c321e2401c909508d63a3c1c681970c5a13349f88e9681bb45dc06e4437886e48240f2927f1b4e10747664437a412093e745841b1d0508562d995ba837306e410a933d086e06e410a827d049e0d642c7834f00d601b4034806702e609c422e80db1c0637ac1de88991d0a2c4a22ec0db1be910de0d7821508ba01b403380db086e) (q (ReplayFast.packedGroup 6 0x61c19682df05ba065439580f5135204544b7946911c127863b089b693770cb4a4f498d876e26324d3c9a7043e086c83d49a9801a006c05549a79f1e085c7d1498d83160634027835c92ff25d44d1873b149525d639c8737132d25ae39c891c92bb109c84a49558b662edca22404f801a005400d80ab009d24be0c5818d06ee5654ac8835c91ff1b041bf959491f30fd481248d5873a0de48d6425f86ee00340c5818700360a8c12f9594919f03ec48348ad85120a3c4b648a992da28d47448988913b4ed496f489782c605da448c08703e11f461c587d11ce121a607e80ff11d121769ff922c90af410c7e6909890330daca5248158a7214ec3ac811125491f4646587d92ba1183614b860c8f4f180400a92170a7d1dd64a6873912dd1d565068e0113851646a2a83ae8b1f06dc91b44379e1e56c477d4353896a12945f2403380660dd41a98437278106962c885970a7217a474a403380660e6c8c181a51b510af61988a58834b163c1cd803306ea46b421b823b027218b40d286a904f1069621b858f047604e43cd87650b1e10dc0d282bd0476524a15ec39b006636a48c141a5873600cc8c18da90b1e0e6c0ff8375006610dca35823b027218b40d280a701521abc1d482bd05e23684aec41a5886e163c11d81390c5a1cac3478755013a0e6c0199183054e4a0c0ff837522fe51ac36185fb0d0226a415e80b7034a011c77392ab0e9a00140ba85e7284a1dd43c887a729ca207456147a794f20cf453747758eea2e0c2578b688eeb539440e8cd68eab1ee4002458f83fe465a280c6c10f7510de0ff803306ea0e6c21b944d2b920d7221bc1ff086e066c8ac4437886e0e6c0ff8043006651ac15e8709237d10de1cd80330d1e00a40ff837522fe010ca3582bd04761a04178823329e500ce1ba83550f121e2c01382df00662914316874d06ea0d5401382dd07360d64019823d27a60b7c522862d01ea1cac001878d0f161e2427c850102060af43ad82330f7605d4059843728d24a8c4a14437a546236a059c1f3086e1944226403386ea0d5401382dd01ea0b7c395878d06b216643c5878907361e9c0ba87b912d600cc3a681050a02040c0468775022a02cc54984af151102cea348b2117ba48343f9947e80671e341aa8375004e0b7c3c4839b0f4e1ee44b585e902ea0b7407a872b0006103c1ac85990b1e161c2ca86110c66562c3a584570902021405981ef036e02d408a914b0a7a1d54906881510d21b3c3e888f928d200cc5f6854717e51d563aa8a6a902b483466988690fa251a408d8bf28fa32a3454a9459151d1e9e3c487bb06ea0d5401382dd05be1e2c3c487a7007a04143a6958b03ed1e9e1cd837506aa009c16e82df0f16163c3c487a70206039c0bc874d02e6562c31681ef04da1c523d3c39b06b21f440bc87a70fe309dc46a82fc8fa30dd41aa802705ba0b7c3a581088f8b158400240339d0e376475a80331dc11e9e013878d0f1608cc38581ee8eeb018415e823304e11d6e0138359148a08f438482bc8eab2c849e48b18816702cc9e995c28e8f004400380ac8e7b38c493b4733a886059a398c5b507ba47a42b585930a091c4e2d880a12b751c362d5883c8d970e24141929328d91b1e10395d48cff189c8f6464d898e049429e463b8a9a375a31cc38b0c6f4ea4318d151002d1236246848f107a23443d4460fa9a2002c93245ed813e2094a0a45c586ce4eca2aec365013e51ccadf45378ab64a32295c3651402005a27dc38b09cb0d842d994a489a71fd48b5927723161e52268c36529ee4e92113c5ad0202089a24cc22f04720d72245c6530e4a07ca007c08f0086003a238c28926ee503222ec0fb26ee056222dc073080d10de340865b03e510be92d84ed0ea9102e2d085e087b30d9c9bf43d78bae4dca007c00f09c90eee00792948763003cabd43a9801e2c8a1c6c00f07ad0bf600793e885e3003c9df42db801e50fa15ec00f1b4909e60078dee84c7003c9e74255801e3b1a129c00f2855093e0079428849b003ca1e424b801e507a11ac00f252d08ce00792848463003c92841f3801e183a011c00f00450776036936c837326244b9897f051e38020bfc5a50b8e36b42f083312b0503762d285c7187d018602192c68007000c03080dd0cce009c0ee81ee81bb077403086670006009c0fb806b03ba03740f9800300c205fc2c7834f037217a404381790012523a0dcc23305b601ac90481b902d6537a0dcc1b91cf63aa401386fb046a2284118880d1c8e4b9c9978dd4846b009c4c68e3e8463009c450889f101a49a499c8df125ce4cbc6dd41dd83ba05fa06ec061241203740e8927e81bb018406e823084671e342f64231800601843338d0883e7000c030817f0cce009c0ee81f700c205fc0ee80dd00d617a49978573001e0d641a38027047a01ac0c4878d0b321e2c2c38595266e021c0dd81b70082183c3b784830a1618b408a8e1d08b62f1a06ec06b2412199c99e80dc83bb17a41df8774837318fc31e8ef68363457c9aa417f82fe018400181b10f16163c2ca88cf103106c6904817f80c2199c001802703e6018400180270b32161c3c4807b03ba06e413e8711054208c411980b723f6121c0bf8dc11ca211bc68a8bc707622b620bfc1dd037208cc00180610462019c99b91fb1cbe190c3788619131a228440685870b32) (ReplayFast.packedGroup 6 0x18dc0dc85f9001a007c30588db8e9e041c8b788a910d2292c2d6852a919f16b42ae48a992ea21a4a344899a92228622c7c3290b1d216640f935513111f5e16f8d8505b91e9e1c583650b661e9a3e2c38b06ca06340c385b304b24ebc29547a784b23e54295463783720e2c3d3863714a91e9e1c58365031a061c2d9863904b214ac395873901ea2664172837b08e2258a3cfc5b308e106e648e8367071606e451c890c83730e2c3cf891d06ce175c0dc8565097e0eac423915f1c92236c3d3812d2a761d643d685d112011e9e48e836707160eac423915f11d64c0448041b9871606e216cc00d003e0f74608858505b2041a3cfc91d0de624423c8c36724221e523b9d1e12b9d1d8eaa4884684b309641d5434d8ac25072164c5530ec61e0a10fc0f522dd083e2ba88e28373241caab891c828b171c3d7404f90b206540dc88cf041e05140bb821f01ea013c300800d003e182c00d876f01560424164836305120d3447583af0d8b027ca38440b813e05621a6c28906c616d416a818b0ec2551c7d28e9b013e028c16285e9121a23ec1a6816d0ffe121a164c94f11c20e141b28761075614ac42385750591087e0ca817c835f155c2054145809e06bc3c488cf06fa46b41c1818d030e0b943a4820f037205144a789ad1bfa21243fa94c911d5051602781af0f12233c1be91ad031a061c172872b028a083c0ca86c50ec2087a362d5770eea0e8c3d9817a843f1e0c9d683ae835f051410781b9032a1804006860b003606bc10f896f136e0a240be80ab123a027c7cd85650ee629543b18fa4843f083c0dc821f129e0a241d788490fea419c475421f841e06e40d7820f06ce52d442587ed109245ac3fa8385028a06540c4800d002a061c00d817d0156087c144924d20ce23ec398808711ea07c4040959d0cce25ac794421f801a006c05588e10e26255c39889530946256a0d7c1af129e25bc1ec895e835f0a249bb821e828b083c46781b9035e1f143c8814505120ebc42487f50f66087e3d38df711d60f6448e4145919e06bc3c88195009e083c0c681870eea0ebc42487f5043e1e241be82e5235a1e6c30386010dca06543ba8859001a061c00d80ab02ee05bc1d18437115207ac3a880d50289087e0ca87750c0e17e4006860b030e006c3a686c501561e7c10f84d70f4f241c8338a4a8f23156c4af4755889e07ac22642ef8c0217e40c4800d002a061c043867b03e106be46787c50a8a083c467800d031a061c00d85b505de0b94ad6850922de0df43c8875501560a240d783dd2aea517c2a98a0c835f181c2fc8189001a00540c3808707da06bc0f842ef8b6a15140dc804f0c0217e40068015003e182c17780870fae175c25f850507da000c3b7847b0f4e10dc0b581308faf154c2b189ee8eab154c52a42ef919e1d2442c82cf0e5616d42a2820f0372013c0ca800d00360bbc3c882890fae16548d683831bfa21248b580ab0e621d54aa68e6112391f5e10782890372007c4678015026e18043058773081e1d240ca8189001a061c00d850518223aec057957514661d540518f931efa22647d247918aa6258a177c5b50c020624305818705de5092107c859119e06e40ca89512aba275410785450ab6154c2b189cd13a226f425f87d722de304439587491386277405186a10f2223c23ebc4bf0b6a18040c4860b030e0b5428182ef9d761dbc1eb420f832a55744ea8951001a007c00d820f015623c44a48108841f06544d28951031200340c3801b129a273405588f1029a0dbc04f80fd251a37dc7b58f6d1ede0bbc17587d7041d25360ca955d13aa2544006801b015623c44a4c09f134a180400680150c161dbc3b08fbb1f4a15ac0438f08919f06e442c8195065d06e642c8329037206544c98951009e00340c5801f031a006c0be80ab11e205dc083809f01f625b41d08f6f06ba1dd43d983808f3f269c87941b994b221641948949131a25341d08a01009e0654006818b003e06340c3801b0f821ef42f485e70f1202ac083835d0f3e1e8c10f886922de56b40dc8487070e1d54389849f1201087e8058f6f043e406a434c869119e265a4a6c98d0742280402781950bf2003400f860b003605f43d985e90bce02ac083874f070246b42ca89a91d2e141c4ba4949929a0d844c683a1140225241c383a7108e457c0c4818d1c02258c09683250eb24f2c2ba881911c1296642c8329131a0e840c4818b031a16a4139816b0d9e0c943ac8a0107160ebc8a887aa940306240c59577051209cc4a686cf12b60d844ddc5d1234d26360ca817692d70bcc474485992d6559ca4f81950312003400a8187010e19e4225844908861dd486090c320da42bc86286230c9e01942ad8553272a21624b5d567001a00549a048e987564eb43c248ad9086005a3bac8ad13b20a344a84195876a06521a6c5bb069e0d3425f8de70bae0cda0cac9bb131a06543ba85f90c161e243a7800d003602ac08a868f261e23a44b58e9701c237924ddc98d032a1dd400185f90c161e243a78599001a006c055891d022a027caba8de524ae25fa4d4c789134624744b6c09f01f636f23bac1950bf2182c4c687890e9e181c3ba8e9713521ee4362896d0e063bc24d4c195131a1e244b78003129a259c3dd85a50b8e19e48e7949f117e0cac8af912b129d06564dd898d068e1e2430385f9031a))) (q (ReplayFast.packedGroup 6 0x2bc0ca82ef081e0314027820d001a007c1adc01b015a005408384670b6e1e9c1bb83b32b2a235423e85950a1621a20cac0af009e062c0ca40c5815e013c30085f90312062c0c381ef0cf6112c22480c5032b06548cb835a818b18042fc80af0312061c0f7867b081e03145a285f90c161d3c057804f041a003400f8467117621a2062c6010bf202bc0c4818703de19ec2078245009e0834303818b0c1645643618467002a1e9c0ba8033018a22647eb859b1fd923c61ca917890b31ce44c947a784f623c447d827b13ba02bc0c581870f4e465c8ac868f10b123ee47d89dc90d317e4305874f001a007c083818710d225fc808859b20610656057818b030e4cd40ca41b9837223c2057c0af0536256a4b1c0f50a0d256e1df827b0f79254605d85d30b211e9e00a88f112a227647ee89dc815f0efc13d80af0f790d6e00a89dd13264dd447840af854202bc1df895112e63a244e440af815e09ec00a87a6815f09ec4b3827d04f6177405783bf054a1c442d284a512f6256c1c393ef2332258c25889e528ae1cdc51040af801a006c0578967071616948cc872b094a0d6c25885570a9a27945108be91451259e2528a3a92c7281425286070c0217e43058a5f130629749f78a1092bf212c1d74957a366574a4aac6970b5e0e2c2e24953897e159429e494f8bae4b224a6c3a3120125260cf94f492873624a0a8bdc926f16fc3d2431583ea00fc0f7430f862a0c3c1ae492f85664fb2494c297235104de0058007026d2476813813b1e6d22e62dd92428933009c24c415b8b5a056a1e7c5c71171040608083ce922f054ca60448b831a122a1ebc56507ad19362ed864c91cf0e6447349118b6a379a486c0430ead17ae20d85ea8e8b16fc3a241998c460662483c62725890b6e1a582da91eb0d1c52240d38312034a472c6af243d1f160138e3a84f33b3c13c47c38cc23f9a3bac36128691ca6312935e85b70d6416d460d856a1ca216cd1d30bc109163ba818b031a09f416c824506ee565434780290c1a0ed4480460d8c1a263c12f828714c9183613e818b030e0ddc11e809d2b2a1a3c3e188e504be0a1c48b424585b21dd40c5818704fa1834aca824122b20dfc04e824511ea27743e288f091eb091404e82830372263c3e2c5b31b2a1ff446591ce8c1b0b643ba860d11ea0a0c3e2898892031e24a9248f58d1e1adc35c88f5050625e247fc0a10f8523d61c58283131e23a61b385af286d183634788e9013a09ec30689dc91d31a3c3ba818b030e09f411e837f06f6277447889551325216604e860d8f8623c216cc60d0eea062c0c3827d11d20b6442c89dd11ea1ff446594450d1e456447dd375132523d62d9818b030e3654740809d232a264a42cc1890792097ca7142d98f12216416c48e98eea181c300818911d20f2412f86e491d323c4306c60d0ee90b660c382d88c1b0e940c388e905b30dfc30682d891d30e9400a817c91c34ed488a48db8716205a46ac92f032922a61bf860c9133226405e80bb125122664bd80b9126d21661cd8295125d1f16147828712e51e9e4b38a2f1d12260a3bac27d009d09ee13d8774867f16b4080852a84f709ec19f81788eeb09ec0be46f387161c4a31bc2d5065d0d161be896485b3003400d827d068a1dd447f80ac84f71edc3d98789001a062c0c6801b02ee054c13d80ab015a0dfc47f835d04fa0e0c1d183a10c6e0b6451a89c912f626ac1b283ad22a24f7a16cc2d906ca0eb4423915f10b10b6625389d884f71ecc3db827b13b2129c4e4427b8f660d143db863706ca0e2c1d6884722be538c0bb81890316063416c85d1103e21643d683a304f61d643b0816b064a26ca16cc7b3068a1edc31b836507160eb4423915f275221243fa86f302ee054c2f485e50b721e245028a292992288425f859d0f4e0b644f247a7801a007c39883dd020e1d242c246f38d8a12bc4ec46c5a6ee524231bc8f1122e2404376881e88470d9422e43458316061c13e83450eea0dfc11e43458316061c1bc823d03290cfe0a9878911a90b6625984a314690b3605c8590848b264c00a899b0de6268a00ac5e903720b3400a8245030e1e9a122c0150c6e06e42fc800d003e182c4544015859a18dc0dc818d030e0e2c16c801505ba03d419f83650316061c1d588490fea22640ac809d048a08f435c827d14764554532433f87160d944b786c5075500560dc8637059a0b641c583650312063419f837b12de00541d589b7108e3d7c18e915f025a1d64710894285b317e4006801f0c161d3c08389a322de03ec4bf902c802b0d1c1a2863707160b342eb81b906ca180400a94b51c8213444258a1914961fb42db84bf0b3a0b6490b89fd272214e42b181110eb223a40a4842322050b3631b81b90bf2003400f860b11b64d140dc863711c20e2c00b84d110921fd4166875913c2292c167c12d2a750b363e2906706f60b34167916f12bd23860dc863711c20e2c1b283ab04b2212439587f524ee03d48b78e1306ca0eac423915f144223ae2e893ca91c3238431b81b90bf2003400f860b071613444758a4b0e9e041c8b748eb8bae0d941d584d1108e292c25f853d11d604b47248942843f1cac10f48eb936e1c4c50c88eb1f1228ea475c187051e0a241418a6512de263c35c915a91531d3c083916f1151238e1d287bc91c31804305876f0652) (q (ReplayFast.packedGroup 6 0x2844cf44dd8be611921e1c7d914a10f0607f8020876303d426e420f8aa6216202dc57f00b6247c3d988091231016e2bf805b041e25141d8836500b60f0a107c3c10762083c2dc87b30f861f8c1b2887d0aa6005c44c8a5290fb0a3c43e489990921fd4434487d86ca0e2c8aa83ad10921fd44348553145521a61ee946117d203d43cd8fc102b11f0e1d883650ab621a2107c3b107821f0c2bf86f3041e286a43cc1e703ca115a107c5b707620d9443c89b9002e18e42ad8761108e212452b8a4d22be1fd4a30820f279521e61d880170c72156c4238a57149a457c096953b0eb223ac51e485987161cca1e1c7b310b10f061d8838b0afe1ccc00b884722be0f0452b87b314a6207c51543c18762005c423915f07161c4c2bf87c310f216d41b283a502ee0f0450d946101ea0bf406f80208783054c25f85d70b6a0ec43c487b30b3a0f0450b881f140d0f061e083c307ba2fa422f911b0802013a43cc3b1107a0d9452687b310d11f0e1d885450ad215ac3e1838b0e6620f452042278e76089a41ec3c1078e16b407e84db29911f0e1d8838b0ad215144878733878e0f0c2e6875f222e4ea22bfc57f0a8a15ac39983b10f862422399c56b0ad215141d8883d0e662902434ca49051e4554511485992820a3c8aa893885e70f74179872b277a16143478c6924ad20f62d9883c90ab0a0c460483d871605341e383c50b9a20f42d7c8d1275115fe2bf83b107160d9c51c457f87620e2c2bf890f0e26555c40b85b3133e283c520868f013a515a2bfc3b1071615fc2d78855295605341e383c5002e211c42085d1144521561d89557121116be2d985ab121115fe2eb83b107160d9c2bf85750b660eac423915f22564f2c3ac92e30b5e016c46e457f87620e2c1b38731075621248b587950e5612fc266857f093e240a398c38b06ce14ac10f82588a371cac3cb868f27790ece43893a48763016c1d9851b076205d44a243b1876205d439847338b660f041e392e90e6e49e2398c05b07821cc449d856b077a0efc3dc894126ea12bc7ee892d126a24941ee803305e624ac3958287122243442a9893c8e63016c2d9814d078e0f1470987f31082174449c45af825a23b228dc3b313be272c47985d10a36127c4e2451b8b660f1c1e2814d10821fcc23383730b6636540ae809d01ea03f439843b38f6e0ecc4e544dd8e9245ba1d9c7b70f66129c4ed43b180b605d446e405b80b61ecc3db8397076202ec25389db124248b4742898b22ca1d643b08847136a52cc1cf858f13410ec602d87b3146e1edc4e585e90bca240c2ea8397029e0f1c1e28995108e45948af884102ce38849d485ad02221d6451592e31445016e02d83b30762295a1d9c05b147a016c1d989df0f72033453343b38bae016c2f4891f072e134400b87631499016e2ea88970f72137442a814f00b60ecc48443b18786154c1d8851a876724642f485af103a044448785d725c61d641d98e208b9f211c42c44dd90aa13742e788f306ce1c361c487328b9f137442a87b9123216be66986d11205137642a85e9027a04ec2e783bd0bd204f408d811101ea053c2d789d30e1a13744e7470d8bae45bc25f92e30e5639243ac88b10f0516be2f4814f078e0f141b39303108e21248af88410e1a167c2d7887910d251844874879a2ca282c5114869941e253c9e54731939e1cc44e2485986ce4c0a42ac5e9029e0f1c1e285b306e6210441e87f3108e22fc4009277274a1e5407a872b10aa498c08d9303139e45bc4e94855a4c604f409d83bd0b9f0f041e1910321fe10f479b451b829e0f1c1e285cf0aa620f443a851a80b70f041e383c50b561cdc02d43b3829e23441d985b31013129c48147e38fc6127c2538a168fc7281c2578a368aff23f45e6890882d3053c1e383c50afe20243fe816901aa057a3e1c3c1078e1cdc2d592791b391e9e3958be887630ec443c95d289bb16ac1e083c7078a1cdc26e887c8a370f1c1e1811b0a351b0e2ed939089cf0dd494544e389c615dc27346ab8d5602f405c8b708d5730ec05d8b2c8c17197c0ee46078542067c33a81f68c0307cc0b945f986524eea2cdc1ff06820acc11f8929008a007a225c2a10336532a1d9c3c5078e20f21d8c5770aea0e363af851886b70d8407d82fda9ee0562179c5bb28d245f407a88c90fc646d2177c6ab004509ee14985a884f309b4047946684c70e7c14c832b27f908661cc82991c1a50040db83510eb20864139425f800a31c212ac2f30a2e42ea129d15f103d003e316868300450036006800e81670034059424f801a36d2126c00d10a9092e00683b0848b00341c64231801a1f0a0f9c00d05f906e60068278832b0034131418d801a09520c5c00d04a50626006824e830f003412640c5801a092a057c00d1135013e0068230804700340f9401f801a008a00dc13d2091005609e81411e31003600680af009e06240c5818d030e00541bb95950d1e00a41da83bd120253ac0f7401582fa003613d80af009e031412f85f90c16006c3a78245002a27744c98859015e003400f81b9020e03ec80f401b818a02bc027800d0316061c00d915928a6465a062c0af009e083430085f90312003400f860b030e065406281ed03e219ec20782ef0e9e0d6a177c189030e02bc06281ed002a0eca062c015018a0bbc1d9c32d0f4d0bbe2fc860b0e9e) (ReplayFast.packedGroup 6 0x549c5a14979a2ca25fc1cf920c874f0d9c1d3828f16fa432448fd4ff19a90e9e1d385b312f654a41c48293123d25566ac922d16f9094e1c3886704a60e8c0a9892b071616cc40c89290ba215fc63d870712f115fe2d9857e92570d9c57a85d10f2e469ca938ac2923f0d9c9ae83ad18f63f44424425390ce247c1d3838b2b264d744238d4504a634da48fc28f0e6b35143798b06874f2bac4aa8b06870f219c1c383a7171e1e7c55143a7a446211c424915f0fea247c8338982870f0e9c43383870de208342338367125625f461b8aa3071617448d38259102e1b5436c87350e5a1a9635288a7914e016a495c6b92446211c424915f0fea260c2d99597013a4d54a4d892a93074d5457a4387874e219c1c3891292cf52ec68c438786ce0e1c62391ab186d21fe8aa8d4e870f21fc2d98283070e488c2e2919910921a3c39587f52b2e49dc04e80f5130625a47c28966930721fc91188490fea49dc07a85b32b2e0274a648283070e466439585c50d1e16dc24389830bd256b24c1cd650966348243fcaf5094e2c1a1d3c3a710cd016e02d887e9103016c44047c780b61f1a3e6c05b0f991f2602d87c892df2bac4288a8e874f25bc1b38983185a0e9c69b498391ba127c61b496f92de2baa4bcc797197925be24f8af4927b03d47c24867922625bc3dc88669263282c5f0491fa6aa2f82433c91312f2219c49848b58ac619a43c2486782ea219c5be893d06ea371466a88b50789219e0ba8fdd10ce247c58d4867a7c20ddc14a91bb11a22db44c1930110cd260e9ba8b36923f033448f49678b663a047098c8c926324c44bc891302ea032c3758777130a25a44b38982930b1ddc375898512cf259c1de8ffc930b2df42598b58930752ac5ba493192261ee4498486790ce2d0a4bfd4b91416331a498c979122625fc0ba897b27c20e5c498930d123d25fe4bc891312fe260c0ba897a93074c241c9880113ee35124bfcc47221a30b24bdcb7d221a2d92112c1fb050208924bcc9130f722c1c4ba8a79019a2bd24bac175122525be4b7891292e70e8c0b9496f95a625aca558cfd19ee128c4b48ce492db0e8c0a986b906f607fc14b8ecf142a45fc47a80a9031a51ac3f8496b99de127c67b49698ad60bca4b3c0b9017630da4adc44d0cbe497a4a9c6790e29253e1b383a7870e0a0c1d381b1108d250635c945692730acc0f94935804e0b92489c91302f924ae61b8c85070e2062494c297190a0dec0dc819b0d5253d2489c9131ae22c1400293751929247e49c8af4922724d4494894112260a5448f4913922624aa4a0c93512520a7448f4931a0ce51ec5eb491f8b4a250425289310b8e15841bb891e928b171c4964941894a2bd249ed375192d24ee1ee85712b5924e66ac8fdd17c124d649489350f7524262528908916b2c1c45a8cd4926b1294256893515ea30dc2b0805b072a0dcc10685c70de21694ae585e1248a037444586db0dae45ac3ca861b0e2e4cb44528a270f8d24d657a89318b8e2f84496c561282524ae25a8bf09227171c4894929894a356a28dc51b0f29249686494ff19ad247e8dd9272923302ec6ad4913896a2c1ca32930f014a504c258872b0d1e35142a285571a564ef46b2490fa376222a422c3271089242625a8d5892072dfc62489211ab523f65bf8c49072635ca12bc397029e4c2405c81fb1d0a1d6412b48fb9b8a335a47bc761168523ce0ca859a8faf0dec0cd82ad0fad23b61c5828522a63a4213fc38b06c64d5413f91528fa71f4c8e74899a64e47840d7484586ea0ab470d83c4900b0ab419488048f2f0d9c895915129690f1e0b18178878b20044688e2124c61d6408885f6841f0f84a0c405b80b6171c42285a7078e0f140a685612071016e02d820f11e6290a107c05b041e275c422814d078e0f1444c8a610b6613ec4ce88ed0f2d226e10282449133016c10789d7108a005c02d88f71426083c4eb88450716211c425915f0fda226c4ce80fb06b6027444c8a5b0d6a515ca5d89f49133016c107889913ad226e02d88f71426083c4eb92290d6a226a47bc8450b62016c0a683c7078a23dc476884691ef016c422820f002e275a433c3270065083e02d8845041e16cc53087b514b6129c518420f878a0f1c422814d10ce21043f9884500b6083a433c05b10cd23ce422814d078e0f142d68005133a4c2c3f988ed90ce2102475c741048923561548cce8f2f21141b985b300b61fcc42388bf2b2e0eac1d78797013a0e1c13e821b0d1e23544c248dd870e52c246ad08f12d1083e740820e90bb0e2442e48c98bb6062c0b948c18406080482f48bb8b0a120a44dca5b1133207c51848678ba228c2271c3610e76138c1d548459206016c2528912892f219c24b47738b4a1dcc8e7483d86524752399c75f0f050f061b083c0841f267402d800482d303fc399405b841e05a44e5805b094626fa404c45f004505a640487b90f6e299c0ba8941123217541cb85b306e605a2404c1750966016c49880cd13cd138e42284e28e671cec271420f841e016c404421fa2d61fd493b821f22f9083e02d873313f21ccc02d838b041e27c43d989ff2aae27ac39888f68e67128c4818563107a288c2598a370f6628f41c587330e6228aa43ec5d712a521663a491a0901312cc25389e68e6316cc39847e38b622062399c54f0e651f0e32f82e68aff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac0bc49c9877a55724e2c179076a12ea4e1c1552431270605489bf814e26f60bc83b5119126e60bc816b2a7526de8fa92ad0a7d26d62ed8173025626d40fa8ef303dd26d62ed8319241214e226cc06709b126ce05e8b6a935b173c35749aba40a51e24d4c5952a0a0d724d3c4c52a0a2696a3c802293470db41b58ad685830aa407d82c0934350440ca47818f0206ba4cec5832231266e32f865308a926660818c1092131d2c4844997a1ea33124cac283154d264e0cd94f4931f16fc12545558aaa2bca4c6cbe91b0a3a324c5c5a70b422b424c4c3e9015212124c2c62b0cf525360ff894c93070d44a2e497f808a4a7a4bec1552079240e48180a7003d0e261c495d092f7090c1208049046925e60379202817302e405d8c3492eb12d4258927a856f0adc9f6496f8d0e54624b5c12f024e007a4b4c19b054245624b3d2cb18ce1cdc6314961855a0c92357c6bf0d5e008a481c903003d25563b587691d3124d60ff8293047919963b58664926312d425284ad1a7524ae11a80730a7d24a6200867108990b1e01382c6924b0e2c1ca8c068c030e8c300491fa8662392484c3e72bbd240e11a91ae91f712c425284ad1a1922ae9049311239522062ed80c1110207ca454c2b306352206263905e90ff0acc48047cd833622a23bbc1ff052e08f239ac459013a026a376c22304a61ed43db845c8d8b066c4f4939b027118162b08d6288bb24244558d6e8447094c0be87b311f6088c22e8b7d071235644aa85d322ca211c58383650c0a22041d64605960e2df43028905123d117611188fb0d8a094c6ac838b0ba21bb44408bf106c62c1c04f8f891f3e09fc66a8847188e0e848af93cb08ba1d642c78c968ddb35642e881530f120dfc8d086c10e562c1c1b286ed0e92325ca5991a710921ddc41683a303fe0d7415380fb2a6d1bb60a98d6512321f341d181ff129253d41ae819b2a85088e47d828f0d8a05f4129887f0dda0d9439a8903013e0d94147838b22aa0eb42ae8847109215d48af87f523c64f2c0ac876101ea331c22e822319091cd61b2828f23421b043a4838b22aa0eb4642884b0fda0d9407d845d12ce027439a487f851e1bb41b2887f12334ddca644903a2aa2f8247ec3dd0ad6113a111c37d24520ab4347879b044523ee68284a719ed1cd61ee92cc8d8b25ac39a896b051e1b1457589c11a6d1b1614786c50ddb1bb44bc459181761642271c55b01fe138a00ec56100390b3614182cc91c30274a4d48ab894e355a2d1c5a70b462baa302cc47160e18145be48a78d7a1ab401148439086241244ec761194d22561cf93dc9103225444043a78c360e9a44ac289051a3412440cbc1051e2fc23e6c7cd183a0a3c62347cd85060a1c68246dfa98a234a302c3650d95120e2fa937a874f229c99643878f9a220219ac7f522b90b96a80947a84a7244c1298483066a09f41c38d73074e31241728d0705122fcc58483650c0a24945bf460596120d9435c838b074625b46ad8c990ba20d6c8d3809d0d9e090483281cd23950b961c382e4874f0e1c6b982830f72341a1c3c28f050e341c6248175070e2dfa19ac253074e341c30282531ab60cd42518d2c866b094c1d38d0712260cd444e8d730716120c36f83ad1ab63e2466b8b0909a2359c2e8884722be1ebc367884d0fca15ac1ee94090186506403d8fdf013a027c44a8484913b094c1d38d071ab6455436fc36516110cd636f82531892356c05e86dd0ba223c419a91a68dbf094c36f8d06912b1ae45f946df84a6244c4ba87b911f918165bf825312324fda241c253074e341c6a386f316110e9e129897516fe240c1c3d3fb11f50b963dc8d7284a7094c1c3886709060e2c30282891f3e212442391650fea419c1d3422384460b92302c3670c0a225442391650dbd15fe2b593bc8907244c2bf85b704a60e1c4338367113a0a2484b8847109221348af87f522d61f94833838b11c22bd44be8f89264e2b0c57e84830ad6128c56f448386ce4c9c57e8af51156030c2518adf07ba506403d8fdf013a515c241868f0b0a1cac93648ab8d9e502244ec46712c20e2c5478017108e21248af916b288a45f45f0861b0ba24eac3d793cb0daa1b649968717114d15fe129857f10cd22561c595932ba20a245d1880516351b7e4988b1a80b71b7c455805a8c0b2ed48648b1a8aff0e2c4b785b30aba15fc5eb42539226219c1c38253074a22540bb839f06ce054ca7e86cf126a1814147889d09f626ec494489d86ce24aa302c5b302a654a444e896d190a0e2c2e88604926b0d9c4bd489d871616cca948367075a4664424872b0fea532493b80f5113a325c1bd9283055a24d244ec36710fe25a4001928322aa321244ac867074a05dc44e86cf10ce0e1c129838b06ce2254147892b12da25ec2d98819137632124bdc9bb15e922561c38253113a1b3c433838b06ce0eb4423915f12f625b44be85b310322254642497d912a2bd2495c9bb1ab123864bc8b06913b219c1d2817710ce0e1c129838b06ce0e8c4be827d051e472c44e906512560734470489d86ce3354583889d0b6620640cd8c9692fb0e1c12983a310ce0e2c1b3897b075a0a5c4249065239607349da892a92f7238c4334979903e2bd22e7c78b24750e9e53c922d15e9094e4338253070e0e9c14b81ff12f625e42e7497b86ce2db42e88797234e) (ReplayFast.packedGroup 6 0x8d44ee808f047a465c4d484992a7e14f44f8854280df004406585dd2aba2724008806f00e23a5414f837702d606942b386791372274426f81f52a1e511c11a8027062e26da0d2c01102d655742ed89c90bba01bc03886070f6a3a5425f829f06ee06942dd86b9123e525ca8789dd00e64e44a13854512aa12c4ad189fe834b00440b5955d1392177403780710c0e3a541da829f06ee0694a879447253e0c3a0d2d55d0bba2724008806f136a01c2068c73928d101c60d280cb1d2a12fc14f83770bb605ac038856717d226e429d871d0cbe543ca2380730d5e2772038c07101a227d4a1341a581963a5425f83b5053e0ddc2ed816b05ee159c29d89b900e6543ca2389dd046a4a7c11e91970932041c4bb953f0a1210ec0d242f782d6176c74a83b5053e0ddc03881a501a227e43dd40d1800603443dd41a582d60ed414f837709be07d40ce819f037e4a7c45e407193be0694a13406f802255744e485dd0d560a7c1bb8e9505ee1ae447a949711f601bc0bc80710cf2274477389dd021624ba038c377053e0bdc35c88f51d2a23ec03794970c0e543c4ee807113a22604457832111ca122a47dc2f7053e23ec2b9867920ca084c0fa48fb916e0a7c17b86b9292e0ddc06585db2a1e277403989d10a7e14ec33786c5898a1dba2c6c10b1eb90bde065858d05ee0a7c1bb812d2a1e511c3dd86eb0d8223944ee807113a2260419086770915163617b8179053e04b43dd86c1292e163217bc0cb053e0bdc50388b71d2a0ed41bb85db2a1e042447d89f10f76468436292ed28364d444808543046a269c33b89d091f71eec8d086c5284624ac4e742f78ae60bda355c6ab002255741da89c9053e0ddc2ee8e951262181c33c89d109be07d401388fb00de06fc50285cf06ba0654159824e91f7557435589310cf2272414f81f523ea26fa45eca050b9e090c3b2c8a70f751aae0018011139255742ee8e95127e1aac3038377053e01bca2383b5253e543c187c30f13a207d411a81bf049e173c0ca430f8e1e19bc502824280df01bc0b5925929ce0c3c38781f48d5755744ba893e8ccb066c4f4919685ef277c45b853f034b36340fa865313090046aae85dd0022069417b8083010a240c00c89bc85ef557414f81a505ee1ae4a4b80110bba27ba17bc5dd13ca069400886ab139255742ee80030b7612fc14f83771d2a2704332859d08c227144de88bd033a2624a8383e90a161b0435f89e9238a1d3c2fe82f6863312fc47d8319010d199628093b88897100433241a5834a1aac2ee955d139200443b2844b0ace26d63da957113ad25ee32f93508897279c4e2829f097e25ec33c844b010a3a541da837702f226f409282010eae273c4da444b8336112c0f791f50a71273e0c092f8936b19e425f85070a12161c21e89eb089614e24bdc3b5053e27bc25f819d007605e4120870f13691d9600886ab139255742ee876512f6279c2b38e950b7a1e2425f829f0b3a273c4f7d2651389273e0048041007a273c232850b0bf64aaa4bdd55d0eca1774355801112f6279e2ed81789357080404d497b897e16f447d8319010e25ec29e93910cbe10f49a8850292f73a542de84bf0f12167418c88fb076a0ddc4bd8093119226ac232497b897e16f447d8087053e0ddc4bd843d13cd25ee2de84bf284a140c073879b12f523ee020803d0a090c66034806d2721004600885dd2aba0a7c4e08436802317744f28010834b17744f240d18b7a1da43b588a7130a1e9418b8203009d004635584bf2aba0ed44e4829f06ee177447d8567140e27bc3da86070cf2137c0fa8ee7004e47d40d293910a7e26dc2c092c50022141c98f80d0834b47d425f831900ea069429c920713fa16042fe92030e9e141a4f7ca07076a0a7c1bb8437253a1eec3c485bd0dd6283498f874713de0064100819b04760d7497687a4941b16f42b384bf0a0e14143cd8a0d08aa19c4027935104064ccc3464a0da3ea4c5c0fa4a07853e001c0ce89ee81a315840684a0586a2080c18f8a018ed2008a306c4c50c1927f62ed8125046a27aa4f7c4df03da19c490346abaaba177435589fd13dd163614f87bb234216fc360917b0902453c2c9858d13ea150c3b4876b00464aac0cf84de93ff12c4252941d195d277e8fa89de93fb0a7c2b989c1086e111c24286b9053e10dc2238501090927c621f89f093f30c8418f8657039a0d4415a88a7047d27d690489de93df17744f289ee93070c8418f81cb130527c6220959e93df1aacaae89310f6a350c2a289ee937f569426f46abaaba177435589f1053e1ae4a4b89bf053e1ae4a4b8377048608044de49f18bba2794aae86ab0f6a350c2b089ef894a12b4a0e8cba92eb1ed46a189d68d5755742ee8931138224c44ba955d076a272414f84370106021448189d50ac212d43558ff893d7542c4d4853893cf0ed414f8377137a05e4100809b0bb6465c2cc950b26652796a18817893c3049c49749df930a19540fa460d8ed218324c2c1f5130a07b2457c1f503da18ac45749dd846a093a4edc4a5095a31dc57393751a7902fe05f850693b314fc26291b893af12b42588561283a32b24bfc8df12fe08fa4eac0190016543c46449d38f161abc47a49d180e2019c0fa49cf8012067423285fb05ed1fc644181ff03ea07dc13681bb033a1fc447294f1004527362f88fd89397)) (q (ReplayFast.packedGroup 6 0x21fe0ff839f10fd196e32d920904e9245e22b8655089d1f6e088887c8cbb0dec4f545a3941a3a022bbc5770fb512a62548ab101fe2ba2254c0fb01fa31e21e7c54d0b8e0e443b383cf0aee36b200ec4a9003a23ba254c9c5095a007425485a30a9a171c32e89170aee169c1e78abe922f12b4ae7888922be1d7c8d8897e8cbb330432e8aee8b4732f42d1834c895312a400e84ad096a2bbc2d3863b11161fd47408c7f15de18ec444915f0b8e27244d494d7186112a64e2801d095a351457585a30b8e158471a85e118f622248af83cb185a26a4a098bd6879f381c08e89e6858f15843e9401d895a2714163801d0b4e168cab89581071612a4acd89d729160f3a254ca091561007616384ad138a00742548aea803b0074163c4ad058e169cab887b515991dce50787f2858f12b46f68a110ee60b1c3c495cf1112222c8af87f50f6a2b344e794d7055a305c48b940d17750b1e3b995cf1112222c8af87f522d60b1c5668cf329ae3654a228c17013a1a3c50a906717750b1eae7888922be15340a9839d06ea250c5788e070ebe535c0bf8abf153a1cac39b82ad064e27ec57482df163a1d0408182c7040a007a4a1d5cf111622248af854d22d61fd470393a929ae0cc40ae815f01ea02744d38cc3186626a44a149a781ba45f4347872b13f6302c50a9067175d1dce3b995cf11161fd43da89db15991dceae788891116457c3fa916b0ee63a0464094d706e6269c62f477395e21dcc55849a79d02057c6408bff013a511434788df20ce269a508c4ad138a33bc4e284ad15d6171c2b0941d1c6a178465e8c7b11160ab419383751c361ed46a34a0f90e64f5a506c0fb1c61281e08e876727ad27fe39582c093fb091430049f986523d7a4fac37b12c927c61938fe493df0ab4194819b05ba311473e49ed86a20d0c170489b913625924f5c19b126912a62a6875f0951279e3b393c493cb1cac73e4229872e08a24efc75f2b95276e7408c5e93af0d8c1b28a88939f0d3465149c995de24b45ed49c58022171c25684a517a624b457349a7934e2a224e0c153286204b44dfc4e704ce27ca4dcc96f137211924dec88922be0866195821884b70a6c371825a8d432c7c3508b829373081c13949b5836e3e2c2d4410f804e043a4d4c32700651fee0a687fb2819269e7408b9c934b04b40bc49a38eb2261609685f693070cb44f6497f869a32ea4bac0a32af1252e1de83208d37252c23241a98e9604140d446978d2e1a6c590495d8142028c53f4955a6aa2be24a5c68b06b924fe57c86dd154d23ce1b1836717b9095628a825485af22bc47942c186d60b02163c2d7058d05a62ad816890cf1e3c43344e78732139a49cc361134524c600886ec925f10f49cf427b83fe09ea2c7c39f0b1d00ce14a8032902b0cb4366475b87222052217c633085d12362e8848c869f0d3c3ad46818c2e257212cc36504b102ce34080b283730a6c0dc45ed86de17b216cc5a506ce0b62495c361234d0cd61bd8334907b0e84096883c9203207c55348fb81fa318a479c8f3183e0a345c348f3850e0a045e148bd8da633e2457c28f05060a245c948ab83de428c0fa410f83fe043a441c56725c50cd68b583348fe3195429c47a180820fc219ad3a706691dde97983b88ecb3fc406c8f308d8b4b0ca1243018ed21dac18046ad8d8a14fa32ec5a7069916fe33a802287ff193c1ff43c9a372196497541c18732173a087c1c1115e252c1ae4011aaba00442ee810f0a02237c51683c901520e6c0ff83771d2a27040bc893906b90f26087955d0022177428088df052a07fc1bb823f07360ef44e081790792072c0e687f08793043caae8011052a07fc2ee850107360ddc11f88df01520ef474a89c1006605e4061816b0bb626a451681f3138653c42df83c9110606322dfc7bb234216fc31a8753123e3a3401188ab010e509c8e481bb03e9043e2ee955d0022043c14a88bd03fe0ddc1cd85cf02f20ef4a18812d0f420bdc0ca876485ef070c17b410f8bba043c0bc423b9b624eaa087d55d06ee004414a88bd03fe0e6c1de8033135217742ed865d021e0f24060816b11e60d543d086ad0f761acc354870f0eee4b6411d84de8eef0e6c0ff83770eee06740f994f11bd2008a3d0c29503fe0ddc4bf46ad8f421ab482f48f3873607fc1bb890106ba1eec3c58a2d0d66545c06985428cbb55742ed837700220a5445e81ff07360ef401989a90bba19744b788fb06aa1674479870912fd23ce3dd91c10f4223ca47dc39b03fe240447d86e30f751976aae85db00220a5445e839b077a00cc4f181730cba049447d82b923821ed44ed48fb873607fc1bb821106ba1b943848a2c91e70ae4a6688de8a031ae428048bd805212243478ea4915f0ad40e188f2914f07044f146ab8e762dea180c3011349160631293b689171004329853e88771604978430f898a0cda0d2c097280901c62fa91c280df507460640118022032c2ee8e95002201bc033955d076a272414f837702d6069403884d9010a543c064823513ba023c2e781950ed6260a0d2c01102d655742ee8e9500de019c1da89c9053e0ddc03881a52a1e032411a89dd011e08f42e787bb0396229c17bc76b064106960ce803b047a09041a8831b0f7606fc35e8a0480e300440b585db0bba3a5403780672aba0ed44e4829f06ee1364042950f0192) (q (ReplayFast.packedGroup 6 0x143c2ee817d07460ef43b8929b034605ac2f181f3020a06a40d0818d13d209cc0dd818702fd068e1ba825b0b42061c356827104ee1b84119874b03464d62356c3510dae0b6a2e1c4a515f516861ba870b228e09d41a882070cae562c01141858b4205ac15d81450022143c0a985dd02fa0ef40c282ad137e4b041fd8f58830b0aec0a285dd02fa07f43da801112da170c0c246a3831a09dc12d82da8b4317740fe82bb028a168414e817c8b4307f415d814512da00442ee817d077a168417a85c30bba05f43da81858ac255ac0c285e08b4300442e1850f0ac207f42ee817d0f6a55ac2f082bb028a25b41718185894a06122c3c6710cee008a0fec5dd03fa1f021a9d08b06a61bdc37d913886a744fc380913a85c70a641968375055a4e3c0db85a904ea08149a188ea83fb0aec0a2832d00660d4a008d55d0d46139c00889c50bb6557415d81450d460a741d1815303fa030406182310006455c22f832d02d6178c0f9810503420b8c4f4874b0e860634a50802283fb271400885bb2aba1a8c15d814506ea176c1d1815303fa000c8ab846108be232408283e923e21d2c3a1825b0045004615d81452aba004435189c50d5a161c2d046adaaba1a8c00894310b4312942b087b52ad606146f945878f6a0dd41568327130a04b44e082f70ed2516c2c38599030e018424342318ace3a342a585a083fb12fc1d184bb024a04ac2ed81530ace07f45f4854b121208443a180230462214a351c93106a715841a945dfa41222aa2d0c103003d0d4e2e38352874f1ab429d418591161fd4444915f132e16841d38df70309155610291ae8a9712fc8b4411f823e4172273c7b504a50e9e560855528390b2e4908af884171a8c57c41fd9d1a0b2c5f4417fa462008a0a2cded00df01bc0a28a2880df0514aae806f028a28aa037c01d0bba1ed403789130b8605fc2a68aa90b4e18eca09854b11162e5419887f50d7223840af417f8b4a17743da806f1226573c44581fd0d720a8c2ef854d079e1d7c54b817f055a0c9c4f241fd8b4a573c445916b0fea15342e181fd24ee45f407a872b13f6504c3fd41fd8b4a573c44687ed111645ac2a68375073a054c53f820b06e257141e780dd0e562a5c34782ad13f607f407a88b929762a6a037c7b5073a054c2ed801100de2aa44a28b94841729fc5508371074d01be2d2801106ea1dcc393898d0ac2000c8ab820b09ce129403747fb869a2e12393c4a50e4d1dce2d285c714fe0dc42b0834d1132037454b8aa10d1e0ab42dd84bf03fa167445c80028e4f2a7c51c8c34895b12b463f43cd8bfa491a1e5c5c3079a2e9a15cc727057105160a295d70ee624c41e58395096a1fec55b43cb92620e5444e84a5072a15343da87fb0795227655687fb8b4e152a3b9c1450b8e12943b947c79572504c5d44773956624b45cf445d8bba0d4c2e1845c8e37041c74646738ce65102285c4870b26142a36dc77327490b8619682e08daf068cab9450b8b7624ec285435386a6504c51046a39aa652ac6b0461f8dba22f228cc75f1139123624685188a97152c5114221a6aa08821d3c5c7113105160a295d7074e187c3da8a208c3f0e9c2ee801d00fe158430f8223072a129467a875f0b4236b230fc5dd003a01fc0088561094a0e542e38bbd19ea07ec14085a1035e572c1a688890eb2329441183a1055a50c409680b72a260c921d3c3a7094a2b3a1d3c61f074e094a1e5c75f0796572a30fc4a50ac22bec2d2834d2b96268c56045eda2562b021d3c4a5072a0e9cae783cb8b4a2bea1d3d475111108861e58af883fb16640fe4185869a2ec20a2c4a5003a169caeb8a3d0b8e05143da85612826572c5de875f1261051623385dd074e153449889130db607ec1b783950b8e1bc42d39415013e0a043fd87f30ff217b40c2915f10421eb40a282210c8a1c6c36b861f0f8e2294351877b28c91b6e5f385570abe29045ef43a7872a1bc42d392452b961b5c36d89df1262171c2d385e1111645ac3fa941314320dcc3ca8717074d277e2d389de874f171c2d385e1111645ac922814d06e603743ca8a25074d28f62b083950b8e169c92285e11b9e28f2520c98d179128f6369888917ca457ca6b89308d4b186c3524a3b895a320251cc5c70f0101fe1be807e946f146c54d4a358bc6040c077934694671dfc8774a318246178a517c201235d28ae2528c0080ff1d2403f87c0945312d42528c3a944f16942d38ab894471d7c6d64a21896a129457c4a1b80764b1a50ccbe7282a2bea3c1c7390f0622c4459887322d63f82404c68f28dd0f9e242923907ce202250bca112b8d284e1a0938a87030e041ae4a11884a10c42198f44941f039c9434015aaa20054802813f1e29283600381068c0b154c30241b5804606d4a9c4a0781fa16b4a6c49eb8b9a281a32dc65b242d0da61b4882d27ce1f72438c39722ca457c9009263016e0444a04949d10e115de07d8577028d151e2a985468aef168c2bb87e893cf1bac86549db823214da4ebc45f009d273e3a48be89393081c8e649b58d76263a438c39f1369151e3af92bd29ad040685688710201089e25c8547044d060e0c18185107523c614388f0934f452475d497f8b6a141a269c37309a5116e22d84049293151ca2540c5837e0312421c76110851af61bf86bd0c4e1e924a1c37f0d7a252222dc45b0cb5) (ReplayFast.packedGroup 6 0x12b41bb83472b9207fc8cb827b12de08e406081f3048a284c286810b01d6091e0b8824702f912c60ce8085096108e608794fd052608dc256837702ed067e08794fd052608dc0cf86510b0219ea0cfc10f046e53f414984ad0aae09ec0db819f047238bc448419f8526043c1209225033e08dca7e84ad0aae0ddcae481ff232e09ec1a3896f036e05dc0be8171018207cc1228a13258a143408580eb09d6579a2abd4fd021e0a4c11b819d2a5609022a6c549122912c625882408a1b19647ae89e10ed908dea7e87090526043c120819d073e57240ff94fd046e06342e783771bd2129413d896f0f7e05dc0f985d9099212d62f3859c846f1acca90410f821e0ddc3de94fd021e08dc13d808f052606dc96c870b03e108561c58214821f09ec047829303fe12d4087823f008a02b2087c68f0d6600a408744b5852653f413d81b703fe023c3a394d5253e4b64127819d09634d9431281f0895b07fca8e91a8894b1e2c3c6802289430a8435c949688bb537493143cf879e2cd439b8b3c879f1ce4355405180a22c421e5cdc90e56223c72d9112869b285c50884350852448a17acf2b01be3e5a16cc0d91fd50af606d80e31e210a66670849f19bd0976863877f218908a612e8794800b0044002422185022eea06ec0110a1900c630f84a4803b1ccc45888b322be20b49ec87ac802300442e38229125a0884aae83a501ba219c11485c70f02007401882991742263415e40dd8452171c1108781003a0dcc01882990a9a18eca0980dd11162e8434787f51b2a0274a2b82bd89622e6a110c5c70062557411082990f6a15843e3422985321b7a018d55d05b20af414c955d044200c43da8a27126228ec11483cf0d722cf41638c5a85b30a64aae822100621ed45138931003a08a41e786b914da2aac163ca2d05b1088614c82f50442171c163834d096a12b45d3941309621dcc2a282f2869b0b1c110955d057b24c42a6845c84430a6411084b5193d08862b082c72aba0af41e585c70b4e0a6401885dd282617842508889069a457c5cb89a504410f2e14c84b507950af6aae83790b8e0b1c2d3803112620a5400e86c10a9a1d7c8d485e11b5a027415e42f5858e0bd42e382990f021fea17ac29905ea155c3fd42f5858e169c2e38299006217742f088891116457c3fa886b003a55742d2855f12620f3c17a455f8b4e171c2f0888b0fea22248af8299282623c45d0855f173d16966498c9f1916157e2ff93a485eb468417a872b10e2314a250d41317450b1e14c84b5156d0a662b08299058d11760188931052a0ddc4878dd68533169c2e38298858f0b1c2d285c70fa50b1e2e185c708ba557416385c70f6a157cadc84a08abf12d456344a191121c8a22ec5c7058e55743da955d0b8e00c4250845d1bda12d4583812d137a1c8a22ec50f08b9128601885dd003a0bd63c486c102f20b660a9839f03fe0ddc46f835d0152029c15981f3114e007a163c5a70533242c2f0422184322e5a0e1cb79103e2daa0d7ce8d104e2fa20c4c29906560bd2087c1ff073e173c0c6806f852e07fc1cf85cf111a070c0878195047d00c62e38031044237b40378e35058e2aa2018c22100621ed45144031803a08846f6806f0b8e00c41b0838b2966212442787f522d621bca1781af1542062455485a505b215142af8a36831308846f6806f006252cc42487f5285e171c427886f035e2a84423915f0d1a2a7c00e87270312128454d4031844237b40378c1900622a62252cc1f0da23062110c6dd04421ed46f684a500de171c71a82c715f508862e38ded00de08842b087238bc2169c51042219112222c8af87f5285e088236ec4a5003a171c6f6806f11de224c36e84b10ac217842d385a5159e2b6c2e1818914122bd236ec5c7112606bc1ca89130e460d8440c91a70dba2bca391ccf50e462b42489c5c7112606bc2d3898b12262bca449c8891116224c8af87f50fb24d54a1794b3159d1c8e391942e92271b7449542c78b4a171c16349018c8a016a429c853011e548a47dc28f05122faa478c011094a3222475c1ff052a0ddc46f95c9135923861de902c917b061c24348a5a78e2eea44ec75f2afd22664d98b28826701a4099488d852e472a440c3412b7921fe47d876781f603fc56847278e4e2a6236bc7670dad0d3e14b834e90e316b4a63486982aa21fa15cc153129905160a28c0281e303c415c4853814e28ba412c5bd10d10c1e0a9888086030c1c180480f869628122cdc2970b350d3e1a3834e8ff712d46484773896a31ca10dc7732aa6086c7c64773a14a203c8704765853621c23a7c62d0e9d1d0e2538cec8e4f05145048aa28e032acc9d58ab68a0f16ec283850909860fa430046fba4ae12143cd85848def1b4c47846df894a2aca346c22112022a7a16dc2db0d191b5e36f8e0684af0a0412b46ad855a38322f1c73715a116864ba9561162d160e0e1896085c70dbc41295be84ef130c4cc425b8be217cc4da40118bba00440bc40d79f92035c80a41b983fe25a435481b8840f0d441a1817e83fb107489641a99eae3c7428b8f4a834756bc3b241858b064ec20bfc03f2ac50046008801c820b081c13b407f83960b7a008c5dd030a07f415d814500220a7403f4011820a0ab4008850f057605142ee817d077a38340b582e280ff01fc3df4105830a07f415d81450022)))) (q (q (ReplayFast.packedGroup 6 0xefc0218436817b00942d2803f82fa001408f80fb06d6223c01f88d10fea037c0ac403f8b9a535c10c85c6804b16944478005023e0dac2a6859101f605f41df8179007e009405e87eb0fea0564aa5809f0ec61c9c2808852817b1f8444740258b4a001408f824f01f60dac2a68025048a08b400982b31c1a171c31d80c9017a26b43758ffc845b041c00f808300da18ec47c855680930914454801e807f093c2d28005023e03ec447836b0a9a05f41df802502f20edc1da8f2b1b2e3c5c3ab81070032004c15989c3085a0c6c70686610b8e1f4c01f81f7045a3c0c050933b0f7646843b1403f8eb2199c9e84025804a00fc7958f17009601240218f331e460d04781403f804a00ec01e803f00823dc480a900d20460d0605086232bba426a127c3bd0f8101361df839f065606dc4f7834106a20acc139817913964a9c32c80c303e6374c18a824f22e61c2c8df86e523921a1c04281ed009a4e0c02491db137a27024f7c9cb065638324efc29723fd07f64ef81fd13de3d2a521d213242d230646084270836415a520d00f20e928f61e6933a94771ce439d8d6c939309c44e4827483df43b437c90f6835719648b981ef062a06ac4b593308deb43a437a90ea8147028c04f86dc947328e40a0813d1dfd28e67b4813f1df91926324935a94430b5c510401ba18a006c80a4a379f363dbc09e8f7c914b2814452809f15991d9e43f8767155928be488804b22dd28b65728acb0fa22b7241fc11f01f620fa515c32d05b928a60f881f70616363220ad0df082a43622dfc66f0b7d289e513841b082244a2513d121084e44d2511d10320a204fc79a40ed8aca0f5c076939094430a9400a4a198ec224b2470c6cd11c1285e26285db0316007c7ae8542942303f43fd4a058142028c16746bb8aea5612177c6bb05dd27961948d788d7f1afc4f249ef93be106c7a949e587be4b324efc1fd086210647a641fd886a10cc0fe48d7a17642f428b90468d7b16e435e43ef87de109c53448c1a0b6104482c446da20211b47d743ef87de10a42088f4c87df3d1420e911c86af0d5c46043eb87de0fac8bd89368b4f1cc467885a723de235c6e28cc091af169c3988cf102ea2d9c46b8d4d0ec6211457748d78b4e1cc43db8cf08ec71cc4678811f0b4e1edc6a6937515dd1cc657783b18e6235342d388d70bae0e2c00b84d1108e35048af85650ec62d9c4ef93cb0aea206429583b1023d277e2d387590ec221f40968cc08e63235c2d394ab0e62350246bc6391a891d8e31c80170ec63512462d3270e6e23144368870907f047c07f8b008f070dec4f745a38ebe56122bbc5770aea168a086c4bf098e0432216c2452906007a210c6d10c3d105e20b95e51e61105e20b842d0842433a39ad3a919ed1c8e46887f511ae05342d6883f0e6a05822e4c5cd0ebe154c3c142cf93be29ac39189e5150a0e2c54585d1140a2a542e485e90f2e2a0c1d59557108e2a348af93cd27962a3c3ac82ce940b1c8c3d98a9315162794542838b07874eac1e188d893f71d644f4c565059d27964ef8a6b02ea1c8a4efc9df1526033454546ad86521ab24efc16302ee1ee4391495d92ba027c54e49c5894a16724e0d055205204ec79d49bf9e36414c0a09006937b237c34587b70d9e1a2c05b8175137a1a5434bc69714e62c5c7ee8b68937b1a54350c6a116cd26d608d811d168d26ce1aa802705b91f4e14382810e4d1db639c85468d174aec31d849f0b4d160e38186fd0e0a4512265c78906fa25941d085d902a616e415686030bf61a14345876d2b5648a42658329063d08e61cf876b0b05047e3e9811f167626cc55b83650472327c1c580170c7213444248c970e2632443fa8c7f104a31cc2518c88936705d463242398f1e047c59d87d302ea1ef208fc11f0471004600894ae935b0044a4a49a5802235aa12fc01104bd268e00891ea933300445c84997802231324c5c0111ae926160088d4a92eb0044586494d802234e24a2c011158924ee0088c569263004465f492d802232d2495c01119b5244e0088d22921f004469f490b80222dda478c01119fd23be0088bee914f00446ab4893802234a2448c0111609223e0088d6e911700446b8488980222d6a437c011167121ae0088b8090cf0044673484f80222e92413c01118f91fee0088c8e8fb7004464a47d38022326a3e3c01119391e060088bf68ee700445f1473380222f62393c01117e91c8e0088a908dbf004457046dd80222bb2355c01115691a360088afe8ca300446af463b8022357230fc01115ed17fe0088d508bc3004466445dd80222a922e3c0111895170e0088c388b4f00446a445a580222c2a2c8c0111ad116060088cd88ac30044643455f802234c22abc0111a5d13ae0088d1a897b004468844b1802231c2166c0111849047e55b811f059a00443db8c9a823f004455b8397191248b440087f5096203f464881631936325c2a9875f097a128c6028c7327f615ac62c8771026a047a258c011193649dc3db8c9e895b0dbc20542cd8022327c64d829329563242149c3970baa087c46888011c42059c3ac87da84730a4c2ea8c65059a08e4602828929fe2e9a149cdc518b108e62ea8c650b22322211bc011158a1ecc0088ac50f6e2aec1c58ac7051e0ebc423915f27562b020cfc56b0a11043e0db94fd0526043c11b819f0962) (ReplayFast.packedGroup 6 0x2b8a142c1c5103a2b7a0e2c1ad15ca1b7c3db82e314e20714571828515960ebc423915f27862b6a142c1ad15ca1b7c14287b715950a166e2815d038a2b8c142828b05e22a6a171c1ad15ca1b7c0ba8acb05c60a3c3d98ae285c706b457282e306fa1b7c0ba8acb0716054c3c483af108e457c56d85d11f124d543d6815d15361d641d0812d28623d6417f896085c71b7c0ba8acb07162abcae8884722be0714571881f15b5071636f81ad0f662b920d6c1c5035a29c457180cd15b506b636f81ad0f722b2a0e2c6df035a05d456541ad835a1e3c8c295850ba22b6a0d6c1ad0ec205720d6c1ad14e20b8c3c782fb038a2a6a17dc94f15b5071636f812d074246141d281b715b627e42e88aaf2b0a28b43ac85652a7506b66ee8a9b035a0714144815d05e353fc54341adab26211c8b281ac85c71e3c8c28adf0b9a0b8c1788a710d96536c54d94ff02b90bc61788ad9093e2b6a178c2f115c60b8c56f8adb129e2a6c4b68a09155d0bc63c7918523562b6a171cadf059e0a243af93f2839f17342d141c58f1e461486441ada91a2b6a0aec15d194224b40d687b7197106b655e81ad167e16cc0ae8ca11b6232bc9168921100230243fa93e1281a2eb20d6c15d194205d4496415d87162af40d68cb906ce0eac42487f50b66139423882592b76205c0ae8c51175a1cac04e868f127906b649687b3196e0a3c1c583af108e457c9d58cae820b0ce4171407583a60fb40ea830900ea188c90381cf035a115c082859906b2129431783df07ca23d40e28131247a0bc20e2c125031607cc058809a820b4cac17d830903aa074c0d6845507860fb4297853508ae107c08289af015a024c25a410587da06b40e981d508ae115429a852f06120f0c17d841f00ea188c90381c5039e1174004816b020a12d222ec30900ea188c0e783ed03a6481c09281f3086d107e1f085b708f60cdc43b818a8787054c9688dde85f70c240d7410588ca1a1c08242f1ab5210da0d6c1d303aa12749048309035e0fb420f8309035a0f5c0ba85c0835b0c2403a8623240e107c0e283c3035a04443ac845d05f620d441b87f511a6212c3ac815302ea133c482832f0ede01c430182f107222ee43d685752819117620f83c3039e0c243ac81d302d605d421b8ca1013a0d9435d899e883f0f0c184807507da06b4088850b0eb2107c22e8b3e883f0bec41c8837100e212c93183bd120a2d2a1e1c30900ea0fb40d681110786142c3ac8a71157a17549a9925487870fb418481ad0222170c1e18005083d0f0e2ed8abd15962b6c2e883c30bfe12fc571875b066646aa311c1d307da07541848075035a3ecc331866103fa142c2ed8539097e0ef42e045c382ea1b7a2e0c5c10786338c6708acb094e33a43d994ab19d50f0e1c585c3157a2b6c2ff83c315c517fe3d991851efd170e1c5836509a232c47bf8d168b8313ac433891304be1f441b091ab02c9142e088813101de14e42e085d7111224b492a8803106e286417d449da41207f220fc92d10ce1dd425843eda3ee075418481ad0222107c0e9845507da1dc428585c30939142e28588928b8707540e98455083e0c240d68111026a154c1f68cb315be0bec41b884b002e05d4672450b8dae24b224ec1d31eae073c07190e6883f07540e981fc87db1d7c9c440afa2f618cc05784ed08be0fb2209c3f3082a104c20f90d286db0e8c35142f9a6ea17720d7c1af128a001449d937502ca129c2f041af82fa0be40d7836c873b176c2b3888317d225ec361436d800a0db40b2837329561fec1c78561260223443fa8d89104e2634251825e871f0014a5587fb06e616cc1c887db275204742a9822911a21cf439587f522d603d46c48d95288a209c04e868f0b76142a1b6c0050553129c2b041af82f20be40d795db0dd906be46a82a906d61d841c8814d073a03ec9ba8165094e17fc0d793df0f561eb42e183bf0d9e15d40ae87f3106642120d7c0fb06d6234446987f5105a1fb4aa594bb129a06bc27542f9800a1aac1c7839106da18ec30f85d10f5a23448af82f90e7220b445881650c3e0aa41c88623093a22d417c86dd0dbe1cec0d7868c8c77576c4484623a302187a1b6c0050d560db40b284a70c3d171e1ba89f08b4b0134a184591873a50c44ea86eb288e0ef4527458180e613a22abca3b023d15362ea870c871f1d844a2436989d6219c7bf892c86833fac0b59048849f1744ac2422d874623220b2c16502f9026604c835c82f7154c88740a3940a028c3994165804a1ed449589750ec20e4400287c701f60dac15495db111619442e887ad11a2234c17c87f5105a1fb40b2947f130905963e389a5297606bc2af40bda3ae0b0201fc38f029e20ec0fc8164804b00fc01285810c7617441c887c10b4a0dac07d80bd0eb21eb446887f5105a4c84aa581590582262c2d3809f0e560de44d18936817b1f0401f80250b020efc31d85d1072216941b580fb029a0aa43b087bb0f5a0ef446882f9219a1fd41b4872b2a961c9c8d085a6807f001408f4025804a05ec012886b007e4fec2e34025817a0094a18804d02f902f62d283a1000a047c12780fb004a50c44ea94470dd626b4527403f924218ea012c5a5049e001408f80fb004a02f401f80d7800a1d5c0be83bf02f205ac06b40bd82f200942d2824f017a05f403d8005023e03ec1df816b01ae)) (q (ReplayFast.packedGroup 6 0x1ce408b4229825a50c436187c32a7500762a9875f0b9a007208bc03f0116045c0c7c18f19d5045e153823b011600fc43380ed0b6a06b4001917d117e045c67285d7097e5194a3482f1177203d45a5836922de14140a983e909da247c230824d03164e4208bc1ad007e45f445f915f000616cc1b9808b0452255ca6b815d169630540a9946526ea045c5dc42a781da00fc0458867035a15142b293e519c908ee045803f1b221e640d640ed81da00fc045818f90ce1ecc674803f0116129c6704167811600fc2f4886682270e4417f40ed807e022c675803f0116338ca5581ac807f059c0ba81670f6e0bdc11d811302ce06b419c836b26423a0498580fb0b62349c0ac8d15013a12b45e8837705f630a41cd829503fe237c244823d031e126415382bf105620c401f87ef02ba0b3447585d7242603b217dc113035a0ce4990823b05f6059a19cc1ad02260bdc63a8d950476059c04f8b9b0f7231cc1c993e117f90bee3dc83931a650bde11d82f7035a21140b387b70f720ce469942f785f608ee0b3823b0f722d7211dc3a516be06b40898d95013a49dc07a932116663f7458a832d053e1992089c1670f6e0bdc3fe88cb0fe6457c0b383b107860f1408981ad0f722ccc5ae9189162a2d5411d93ab13522c92089c2f70fe645943fa8167035a1624149811318dd0f161d882f70fea06b41e194ab16ae044c63643c387620bdc3fa8c7502262d7a1d8c17502cd0e963db8166859b059c0d68d2d0aa6126c08d82cc85ef0bdc3fe88cb0fe6457c0b381ad0f6e467c699817516be4f0c68f42f78f72059a166c17516bd097ea6a934e82cf059c0d687b50abe4dd412f41139b8a044a0b3c1ad04be03ec0d783c711120cac0b382cd271e01342d2875903122c9c44981110aed059e002802504920a1c36985910ae22c9c3e74117a5063172089c3c502b9022e0458113022e2f22089c11302ce022c8c9824e82271d64089808b022e2f242e8894f171206b43cb84fb02ba163c5cd411782260e2c6fe88490fea419c0d6411382ce022c8c9838b05ee0e945e88289075a211c424916522be1fd49d482231a3e1744a468f8927962d7c0ae8759025a21f46938df70359022e08b8167076231d40458b5f0baa06b48c286cb1852210c089408b835a059c1d883c31a2a054c08b8c75011634cc46e8c29074606e21e1c11702ce0ec463a808b1a6625b48c28c2910aa211c8af93551a3d0ec60d683b102ba16cc1b3838b05ee0e943cb82590a56555c7bf85cd0e5603d4111916f1a2d0ec61b0801707160bdc1d288471092457c8b593a922fa088c10f937086c30ca43eb4117874a05dc1d881ad071657444238167011634cc17b8361074a20641ad87e309a2167c2ba8117013a349cac286b90eb221dc4c481cf0446062c43e43b1871613940d64381874a0b060e7822282cf059c1b281ac82cf022c160816716ba17546e286cb02ba309c68e808b10ba53fc5e742c185820bdc0d6808b07161ecc38983b0858306b4045838b05ee0b043d98d1d0702134469243818ba20bdc1d287b3011621646398a091efe561411189fb02b90b0617b82c10f660e021c3c63904450e06045838b05ee0e945e791a51a3a17447c48dfd02ba211c8af93a90f5a27ec11142c1835a022c1c58167179e233c69241678f660bda045c38b011606b40b38017108e21248af87f527560b041b2800307160bdc1d28b55179237dca06809f1a2e15d40ac87ad01ea1d641b4875f04450da62ec815322ae12fc2b2887d08c247f41f4818a858306b4160838b002e211c8af93ab109245ac3fa8d1f1b2a49dca22917d013a03d4347872b1f0a13ec63542c1871606b400b884722be4eac424882d0fea059c1d2837f0d824ea411182c1000e02a40ce893525522d54611943127be0572160c2f70d820dfc0d6800316aa0b0468b83eb0b5a566424242c182a6175c8d0872b06fe455c3a288590e7e118422f8c6b0046062c160887d0ed605720b3c36506d217541c59271108e45948af91b702ce38849f580b702221d643679091108605721b4c5d511da0a3c8aa8c228673033468f408b851e0ebc42388490fea06b41c5935d022e022a17bc38b074a097c1b095d1108e457ca9a8a090672224c2ed84eb06d24d542e8812d28620b343d682f705ce1d64a134339874a0014258832f06c21f0450494b31126211c8af833911120e8409684eb0ba226ec9aa95850d9e0b343ac81b7053654c219cd1650baa4c243b282cc85ff1d8412893e3116615d4a7c42fb9b8a0572178c5d5072e45948af92630f5a574c088875910fa088a089c15d000607fc4fa934481170e2c1b294912b2e12f417887b30116044c1d642f1a922005c42487d911b234541788e131a1d0bc668a84bd07160e9410f93a90445045e25e915f035a0e942ba85ad1a1e4f2c3ac875f0ec2088c0ae85d7097e159443e8e49025a2d4a089c8490fea06b4a4895970f661cc4045836522aa3432045c28f01420ec2017c36707160eac423915f27d617548b291b70e1a21248b587f524ee51148be8d950c361cb401788ad022e044c045875d0cfa0e1a171ca0515d2027c5ea428b94723dd2142cf631eb6144c7b240118022284435541c5882625c420a40f181e20e020d6c1ad15ca1b7c0e28adf050a29c40ba8acb141238041418aaf05120a3c54d8a870f9a) (q (ReplayFast.packedGroup 6 0x535c37641a991ea45d411f4137854607fc0b8406f835204dc037817d072a00140a281ff077e05c20d4c06f000a06a209bc06f000a04dc0d4c391127505c602685a8826f001442781a90f8e419c3f9915f02e21584037817d072e17441ca886f028a0efc1958219271e06dc0269409026e16a20d4c1710f6a05f20d0c4a7004901be002817d00de1f1c3da817082ff4e3c0db804d139101be0378171800a0aa4012406f800a05c4427806f0ac2127c41386b902fe23443fa8d9524ee027400894570323128c01f417fa6aa05120b8c00500de0514833828103f61fcc411821d0ac101be002817d077e05c41bb806f2376234401293ab0ac101be0b8817d000a0f1c43785610ba207fc1bb83bf02a646ec46887af0d9e451c060806f035d05c6002884f20ce1fcc8af817d0ac217443d787ad0d9e1d6413181ae826f08140d5412b87460a5c0db94fd04f6043c06180c102d61ae4a4b859b064a143430040dd81f603f45d0405381ba101a015c6f1054e00ac2ec82f6805704ac029847d0d7200ac01f83a302e23c4c09b9419143605ca0b8c2a700a61ad497d412b854e014c23e847708fe1ad4015803f02a6176c07694110ad21efa076c6b10256061a029c02b007e014c07691f702e20a7406e807313c63c4a0b8c05301da47dc015803f07460bec2ec817102e6030c2c0888d258e17a450d820e82e30e8c09b8077102613a44ef40ed80a600ac01f8679054e1004201817d0b6e15a44d780ed125e1204230801f0156062c326896d073a16343b740ed805600fc2b485b702a603b422b815108ea14ca076c4010bb6054c2db85690c9a26bc22b860107be11d429789c481bb13a4a7491f880a700ac01f829b0cf21c54371805302e203740bf83bd01d905fe2ed856902d60e9a0b8c5db005600fc33c829b02a606bc2db8569089a0f7c23a836d02571294a9940dd8bb603041368315031607cc1ce83a7098e15a42a180050b1a46e2029c29b005600fc33c87150256037402985d90dc619e414d83a302a605cc2f4817f24be19cc11d89d308f60db426494d080a700ac01f812b01ba1bc414d86790e2a1bb43b8824904da014c0b885110a2e17a40b5905282e305ac2f4891a80a7014c88990b90c2657ac88440dd8de200fc14d86790e2a1dc412480dd219a4424889805301b6184c80095eb04da42e2095c12b053600ac01f86790e2a1b8c3708171065e25b44c795870bb205fe1d1813702e609b450d938303e104de9308137015505c63b881750f6a0cb440a80dd021626940089036825700ac01f86790de20f74226856b02ca1e3c6bf408d861e061a015c1af0bd206bc046817507460cbc3d985d9053604ac061840f02d600ac0b8921b24120b9c521865f06a20d0c43e864d2ab207cc0d0817f03e105c61d1853f074e4e4429d86e30ca606ecaac84c704e607f410381f2805704ac0d7816b011a05d41d1832f0f660aec0a981b90536030c2078249080e094c3b8817103d607540f0870f0e16215c2a881a911ae0714181802b0afa086c0c8880b22c6248c1dc9130838b1dc420b80e3035105c63b88253081e07f403d8a1b010e4cdc0e98041249e071451388c1113a146412a85152b4224541448bb281db0014197408d811a0a6c09580c3081e021c9978041090a05c4076870f01c23eb420d8fa881db430c20890c0811b0a6c095816b01da07b42f4808c83db030c2078171a436177a076c29b081e04ac00286f102ca1e3c0618275057e0a64076877101ba038c79f40ed8256030c14d817104ea103c00286f102ca1e3c15f80ed0c5205ac060815303da195c25283a7260a15cc25f83e908f60cdc50b83e683db18a400283a30cde07b41d38e4f24564c148e582b703190afe06183a302a64c4490d845b05ce290c38a865f079a0d6423984790a460f2a13ac40f04ea486c90481f481db03b44d8412b8256103c37882bf02ea1ed414e816504a6116c06e877105fe178430f95db071d0bfe207857107ea2c9c89942bf8256103c14d83a302a60afc19781b9000a17640b99261026e02ac9328436857f04ac207829b08b60e8c17d85d902e6183c15f42fb8de20bde0b2878f0f7d04ae14d812a859b036406a8f0284eb502c799841d21f904ae1d184bb022209d4095840f0cb6103c15f932f059a0bc606d80e11ec10b367cb80d506810afe15e829884eb09d419782a782ea06ba13ac3a3097604ac207865b000a0a9c15f81d50e1609d215fc5e903f90a9e1d184bb0256103c043932f03a6010413a870909090a66795841d218508ee22a81fd007d06b61449546831f11b42358fa682cf054c2ce809702e5057e22883ef007d057629085790a3d045e1da83b706b903b621a841d220902365118419083a3cda045c5bb0b660dcc3fa916b09a6057ca228593101100fe045803f19c200fc04582a7011600fc14c823b011600fc433800301da1ecc6758167022e1cac2da81ad02ba02746ca87f322be21cc1788b4b02a617640c791570b3a02342778ce5096e17343af8553275214748e881110a0d063e23a858482bb022c01f818f18ba059c08b872b01da221451a823b10ce06b43d98ceb0b6616d49dc8877030a338426985d111a244ac0bb935502ba27f460a423b807e022c43387b319d606b4347930f11fe2ee435c8cde831f00fc045823b031d0a9e2538ce88477) (ReplayFast.packedGroup 6 0x4ec805804b246a04343e5854287733c8406c8fd687630be42238f21022e41d42b3900f004a1c54944832381be3e1a188c2f9088e3c8421c9071022e41d42b684f709ea402c83d813b0c2a40ec790805920ea07c406c8eb706123f5c109907885f30c4408b907505f23c82188c11720ea0d34181906f20e249d4191907b0ef241f208bd06d022e07ac79041178bd20fa483883170ce20fb4222906f005a016401280d9095e129c0028fd7022e0e7443091e707620ee430e8621099a41dc98c907a822f1f1471c864b0c8e193c83e907920c209b410987c10dce0c44344811687db0fa48388679062d0fae96e83ea87d34b4c81d843f08120fa21f5c13b20150fa67908357027641bc982900a860b0c1416243e787d20f9c2d3828f075e211c1f483e70b4e457c40f8bd287d32f541c584d1059d0f9e39987b311e62f74399838b039e0eac5eb884907cb087c16742fd86ca0bf219ac8c728ae042a192ce890c3d070e03786aa8067242c0e18b4f07d20f945bd81c3169e29dc1928b19053e4dd459a832d066a0d8401988d116824f7c59443e583862d3c3db890a864b070c5a7890b07ce070c5a7890b07ca0fa20e1c32516f20a3c0e183ae875b0ca4a0b432587d60a6c48587b316f60d9c1d683af108e457c7008b7516d626ec7c485d10d9e2d049e5839f036e502444a87592a820d44102896b06490fae48587b307d50eb653b8289075a2c621f5cb7b1652253c5b541c3908e457c0e143e98f722de21f3c7b716f50f967ee8a76875b0d9448583ad0f662de48d58b6a875b0eb43798b62875b0eb413e83e507160fa431883e687d31ae45bd809d0506365459487fd03fe232c4b483cf22f90f9e35c848504822dac29285d10f5e1b3c4a943ad87ca2dec2d98367071615748cc83ad0b8a2c6442388490d1e457c3fa8d9516d602749aa8b29142a0f3a1f2cb7916f60a3c1b3915516d50f5630682ee86e30dcc1b882ce87a726649aa877286f72bccaab8afa84870dec12143c79f363df42898f98815f175c0579390878b103c33543c3881e0f4a1ddc40f26ad0ee620783d48763103c93543a5881e0ff21cec40f251d0e3e20783f686ef103c1fc403f885600fa1b6c4ab007d0da62b1803e86bb12cc01f4357885200fa1a6c427007d0d06219803e8673153c01f4317883a00fa181c41b007d0bfe20c803e85f7104401f42f9886a00fa17bc431007d0bd6334803e8353484c0d441ad86c606b216cd0ab148101261d08048859b0d641ab42cb8996001215fc3a10859092e1ba8a2a838316f40e0405d80ba19220dac1b504950af61a389b2856b06d4ad5420f8b9a1232003c007041d0aa604b89b8854f12941dd401380262832057c5b50bae21f425f916f0cbe141490b8007015d0a8e7f88fef1f9d0a76212803e8533156401f4297932a2b5213dc69b0b390206040803e84eb1a5c350425592ba28145c5423fa6520cba119c60d0ed2496c3ff846112d507362c181cd0de907760c293b9090e14f422f8a00839b1be437f90f0838f0af416c8f2a80c3482421c81c90cc607740e381cd0466018484982bd047e553a030c233013a482421c81c90cc607740e3825500c23caa12ac0e3218a04fc824423fa5fe24341ee8ee7016108ce0e4866303ba071c10ec21d05e908beaa7821d81c655f2030d2090872072433181dd057a3c0c11783dd2126071410e8060845f4b7484981c4843b066c085421b859a540c7b042078512563a101cf1501b63c2a0fec787296507ee37580310a32450a0f6caa7059629f20f0c48b281d07164df891d027a04fc78b41c18e7e13020dec34d08ae00fa0dac5b9000906c62c984c71356007a0d4d1f7269a09c20cec06f01f6028c058832b1ee20cac1cc806f06d603ec05181590fee1fb405880052976372c6e68fb1007e05e427f84f909e21ed47d5855304a6176c096888302ce167426e92c481af01bc07d80a3016200140be810b077a3dc2029c05301ae05e209bc2f9132d014e0bc87b500de03ec0028053021626944704053826e1ed40379375132e1ae4151839906d603ec0028651033a00fc1ee9457292e267421d809d014e056412287f700a605cc3f6814b2a1e151408391fc833b01bc07d94bb03621fa2029c0d70d72054c1518377073201ec040803f292e06740d485f50b9e0ad4195819d0d720a8c40786791302014c99141a985461ae447a815306ee0e6419586790c0e07d401181bd0406090c18b80a70859067615185fd0be217ec3369065046619644a540d782a60a8c1bb806f01f60674ae687f70fda035c35486b70d6607140d481c1032a52ec01f81e1029601ec19581b483c315142a98253080254f20e2c0d70d6e01bc07d819d2b9a1fdc3f68111025a094c0d5c553093506a606b822f035201ec040803f0cf2137a0d4c20101ae1adc03780fb033a57343fb87ed026e0e640a5854500de03ec00285530ab6071412940d780de03ec0ce95cd0fee1fb409b815305460ddc1cc800501ae06ac08881a90402052c2a285530ab6139c0e2c5db13aa50c4a2380c9015a041c03980671dfa4e44050890e833b16cc2d8819c835701bc07d907f02861fac3fa954b033b1ed44c240d7810200fc33c807b05460cac0fa81bf09be06743da8607026e054c03780fb01ae0ddc1cc806f26ea26144cb85b12a9606a43f9880f22be))))) (q (q (q (ReplayFast.packedGroup 6 0xcac46387b500aa013406d8fc885cf027c106937c833b0674037840a857f0e54a5f93550f5a1d7c4534165a80e0afa008c01102ca1f02008c165000a042c00882e70c0a15b41de902685cf16944d686eb077a40aa0b2c17d0f6a05f4002832b02c909ee72a956d0f41026604c827a85333e5c06a8fea80df01bc0ce4221840e088210bc5b710ed07a638a81cd004900e61ae803883672644932406580ca0ffa006c3230cea19dc006803986da169a006c6750646009431486270cee17c40c8800d00724dac20289111aa60a6404082168073003431486750646009433b80390366079c0f483631e6506ce86782ff0365085e2f48f42836717a48684039801a19dc1918675032218943148025090a18ac06d80e3007206cc5f282171e4a47ec7ed41b3864619d413e86250c52009433b8191090a0274315862723422be46b083731b2a4ed43fe87eb11964c9c8cf8d53023e2444394832904a6332c08e81b28073447c17f85e92249003631286290cea0c8c01286770322121431586270be2184414e835705f6003406d82e700720ce49b585e9225d0b9e1c7936b05ce3c3201cc09d08ce00e410b893317ca20448d0885b15f235841ed947d25d10e3e2f49098801b19dc17d83570c4a18a433a83230c4e17c41c78357032200949b584051222354c1ce81e70bd200321cec39d023e1cec79e439d856a358439b8f3c871f0e3c0f381e91e690e3e79781eb21850d8e18b83410bd2446a19cc29d06ae17a47aa432587ce2eea191c67706b90c462ad8cf4861345ac92683e4860b17a40de42f99b2a565c2d68c42813302642ce416181fa27ac43d816085d31d849fa418f88da11bc0c74283977e23145e0428186ca0d8c167427981fa03fc536422b960603ec109cc9301fa2ae206ec0dd059d003600690d106ae3cc20eac2f506721e12037c0fb00dd06ce19c8081029106760be81af02f204361df832b021a1ed4012842102fe521c2ee417f8f6a0e640bf410d86560e644ba87bb033a1774026800528620624355810d112106764ba861f04920c9424f82cf0dba128400286ab0e7205942a3889113aa1c6c0c841138ab6044a0b2c6cd0022042c4d2902c828b45f4a2290670d490506156858f036e226c3a08085272e45b209fc79b133904de24784911ff9035e2dd88ba817b1bc406b80050386059409b93db0179035e00281c301ae06743da8739130a127c32841378bc2127c49840bd8e7202f2077c0ef29d9045e2da86c522dd043608885c8818f03847dd4067811e032401580c680c711f438781bc80bb08140ff80aa80b301641448283171901665df82811835015e56a82871531015609b8144806f00943e9828d133100b609f8f7c801b0d0414e8f2c8003000483980371e420d0401b8f21000241cc0a0900b20da015c838800d20fa1df43bd92fd20ea41ec43281d5077a206c830863705d24c1a006c057006e3c84000907320da0504805800d20ea114c3bf8116801b015402b9071005a000483980371e4204fc81d906d03aa418432783a510ca206c1868141201619e40d9824925de41e406f805d1f0e00347eb4057806e3c8471c87c5000241cc0a0900b027e40ec836807700ce0c8a02ac0371e420004839805500ae016481d906120e241b40ea90750efa018a033c0e70086243400f8091058a0c149b14063881a41f201bc10d20da00dc033844920ea00048398063061a1df483e4063806e019c08682e920da10f4838844920ea190400090732076018c432881b03a64c1c830410d806e019c21e9071000241cc109900b027a40ec22490750c820434432881b20da01d483080650efe1df483d907d256e41e40d9805d049222dc7eb4213a0da00dc033844920ea0004839877f0efa41ec98e907c822f4c7483d4067806e0004839906f00ce110c83a86170efe1df4836907b20fa4dbc0e9903b20c2190c09e900b05aa25dc83b846b0dfe0f1445091e707861334085410d805a00dc1c783a50922123c0328fd720f24184136922080cf000401b875520d900de0009073006e0bfc838403f8bae455a01bd36b00da0004839865520ea00fc99e906e805b00042a99072800317a48368037021a41bc17c800120e21104790802d022e41d430b80671142479c2b7925d07763e1c23384cd05f2110479083eb207614a42b64067806e0004838811720ea0434837861705f2019c83e85270b02403c83c863d0789019e08b9075021a41bc30b82f90c7e0f143bc86f10dfe41ec90a9076806f0be4000907108820ee2000c10d20de045c1f9815f006e08ac033811720ea190430b82f9010a084c18488a1113e479c8b1856f1f0e023c00f80011d6e41e4a878279049206cc83040018ade3e1c000925d08ce5512184c11720ea190430b82f9078a129c1ce806520c2074c83642138c82185c430886323ce228c1e284af0ada13341e14037821a045c1f9815f20de0be483a850f0ace020c0428213061221848f3856f1f0e023c00f87cb006d0c2632083a5071e000424f84a70d0100de26382f9022e41d432083f30c2e218443191e711460f1416c86ff095e41dc92e80372016039c6e985428427045c83a86410c2e0be47eb85eb000a2184431810b23ce228c80583c5006e12bc92e410da0da0be42238f210872045c188856707620ee40f8826d042628a418483292076) (ReplayFast.packedGroup 6 0x96440b8bdf190603d4395868f2281046615b802281730d9c1c583ab108e457c8b29557053e06bc0c9811107fe04649008e491c424fac05b84bf0eb21b3c662909101710ffe1c5955706ce0eac1ff884883270d9c1c583ab1092064c1ffc033043e29d21fbccf519f652ac56743f587ea281404f8af087eb28145ee42e585ca22920c6c4c503190a7619c829c87cb01541fa43d9810608ea1e3c4931fed0f16ad08914854702c41718059146d0a2e5548a9715320f645504285858a042a06ac43701aa10f407080db0509035621b843d078e0354151404d94720a2c0268f068773093424343b18716555a178c4a502ad065e0cb922707890b9614081ce84870ebc42587ed109245ac423915f07161e3c1bd8339097e090c2ba85ed0f5a1d641ed4243a332146c395836901023fd41dc420b95ce23a457d419d859a25a2017c0a105ce0c14567802f169a0bc40a98ced19f64dd4a55947b014a27dc47f8c6119ea1ff45de88d10d1e232c8be872b05420c5447a8183097e0db41d882cd0b3a040c12180930e8e007a0c1c2230e6a381ca6b8383194a461c60c402f81421bc40c18a0319da00bc69e4183872e060c3898cfa830716c41cb85d5029e0dcca3d82e511fe27dc3f987fd0d2211a434e88d10306232c42087af0f5a45f438c890081430f941fb8af907ee082c2d385b101420b1c4cf819c87ef12bc1f2820b07fe2d840ba819d051e00e41c58e0104460c8c1fb8365123234d425f840519760ba42ba88190a5631dc07a8749077110160a9829905e21e2425f859d06ca0e2ca1883db2a321d643419585245215d440c8c7687ff082c1fec16307f30b1c0bb43e5893e0f921fbc4af15cd082e1fb84af07f20fdc24f8d6116e22be41b98d890fe64594105858904a5082e1fb849f1ac22be41fc8b710526082a1fcc3f902ea06741fb849f15f252443fa88491ac22374428890518762f940878cca87f312bc1fb420b87ee127c257820a87ef169c471819d02ea129c69e8b6115ce3f745e9839327c230aa0b9c2f102e508ae25c80fd02b616b426d421384f200ca03cc9b519aa04645be406d80da1f7c03c88aa81ff084c15d80ff04550fd619c81bc817302e444c4199a22247740cc43ef8502469a1abc4bf2b4d0c6637c870521a90c5e86986fd224d0bee17391c8853b0d0418a831882cb0a740b240a381460c5c7a182fb1e950c5e18b835722350fb64ec83c285b72554553418d8046063416d43eb8682164c34384950a750bfe382870322710bde05580b101260eea14ec2f705fe0a7488e43e99786027c56a43e7854201821f2c4a70b4d055e1268157234506760ce87430b4d0676257849f19f101561a0819d00aa1fc21a6c62d23d907de25f83c083eb0f4c305839c80c307d403081f6861f08ec0de878906820c0c1f0840305de2564187430389163eca0b2c16522360c0c891416585f60d34896400582ca0012091c12300090f6e4f4800480a7014c00243d78afe001210bc21700090f5635e800486130c2400243d3abc600121e1cc0f00090f0642f8004807f00fc0024117822e0012057c0af00090eee96b8004877325fc00243b1945e00121d2c6bf0009067e0cf800485270a4c002421f843e00121cec87d00090e3e1eb800486f32444002436da2de00121b1d1e900090d062eb80048673159400243358ad60012191c56900090c562da8004860b1ecc00242f18bb20012173c7b900090b1e3db800482eb05d400242bf8bce001214fc5e500090a662dc8004849b16dc0024225800a25ac09142199b3200120fec32d0f7907a63c687891f21070e1828004835f17a400241ab84e6160413841a191fa00120cec00d0cf5064e1b3854c8313042c4f0417f83e247d411d417d85e20a620bccf1f01b603847e982ed1f0500160bc8005035d00b606f80e3005a3e6a0b8c07b01c600520b3c0d901c63f1a0b2c097011e47a20a4c62f0f4104ee47887b31a0204a62538cf48247131c607410d82ae055400f40bda5ca0f52051c34105fe0a747a0406fa2160c0c8814055801a4722029c487030a12143ff845f049a303a027c55b07161cec27183c103fa0f4403d86670379013609d8f80806f04641b48148804b18640c9401181824e62002c17d065600941df8005009a06dc0b887b52812062410281290246007c8b98314800b00dc0be8025021a02f401b817d004a0efc19580a3000a00443da8055009e014c33c88b907ba0cd40f4859308be18241e686ee80a701bc593808102961fa48af82be809f16ec1d084bf025a50c44ea9447020e3a3426c804f06aa1e2c3c68027063e16fc514404fa86204b42ed83a102a616740b3845f02ca007c3b485bf13a100de0be802500a60432012c68b02fa1eec1bc8037053e00442de80a30f4a009419582c7292e214c375824502ca23940278653039900de0be87bb09fa05fc01b89ad13cd028e0be810d044a06740be810d000a070c1b581ab014606843789375134506860d08772835706740be8005021a070c03781590fe61fdc3fe915f0fda232c173919f0f021ed4002817d038604340d588ef0b4a0f4a0d5c0250356530c2e6811104322662173c17d021a089602985010d1506760be810d06de1a3c04f819d0ff2208411283bf00de0014106832b05ce0a34012832302fa0ce43da805486730cac02682f08647)) (q (ReplayFast.packedGroup 6 0x6bc226800f135e02b404982e727460afc05880750a6605dca18830504be0cbc0fb809b8d9a0f2a03ac0b90f16106c47a400f853e0b9c0bb9431057e02e403a80850106003c0d8809b078e0b348cb832f02f9026e14f80b905ce05dc03a8083010a003c0d881af060a10f429c853b024a240c11a8149232e041c05f4075a86206bc17380b90cf208ec0de8061065e026c09b81f100ea10940bf413785a60b441b6914881db06bc1d18425119201d499f409b853e02e433c81af037a105c17393a305f610740c983df011a008c38a8217045a2dba007c29f05ce05dca1893a3035e0afc18280b9010a08140078209087a0f74138870908e603b4aac8137065e077c04d80b506ad026eab2955f01362322138c1af017219e438a83b907924cca104c29f001e02e417381772862081449280850042020c12a81af082212141b1868f0b261184464818b003e0d2429e80f326a203d45f4820904e23a2416742719b0609c4145c30505ce3a245e24271860a0bf404f80e112322fb2104c30505ce02646c18c131efe308204cc30505ce0a2a007c20501720b9c0bb802104aa50c40d783050cf209c438a89271bb61dbc32682f10132026c2c987ff08c6003c1c881110411095618282e72b420dc41408ad684130b9c1708e89017219e417381af060a09540bc828b0a6e016204cc29f05ce4e8c0d782bf017219e41a8834b06860d6410481730132008c297862f089909c614f80b9010a50c417393a3035e0afc1e4864d05e209c404d8351068608241a5835901321bbc25f85f107e21042138c1af0172118c99984010ddd081605c808505ce05dc1d188c9040a09c40e9817c868b1e241a244279eba53ea212c29f12e510861d08172883f56247984047853e011c23d80ac80530a7c1dd868f0051107622f86a707710fd61fa83b111490516a3d8144829b15240a6428386e60a0a0a0c329028102f618280bc83bb09340ee40f18b2a03c205fc315017d014e126805282c316b40b04391862a55ba174c39105d1106e19189a083eb0ce40fa422b8a9208aa20cc24d11790c0e1918302844b00641124229867208a20f0c32303c1105e1918fb2882b0c8c49444138cf24192208c32328210bee33c942c801b003417d40118746004213bc33504ed103e19a8c10881b09348a7440b8042354a203c02117c910160108cca87ff008457c43f7804235820fbc33903ed0f4e19c83d2878f1ae424241fb8ee207ea078c59701e10ece7448020807302e401c43ad83a227ca18bc6c111710b8624f832481a32b3407d80d119e508861be8789075a2592103c221040e305a0bcc3171f3904d6281819f09864ae208dc71100c101e61ba82e080a31bb409a82c7023a046c537855316924dd4598805101ea4f94395817905ce01e20bccfdd13062c42028cb4926ea2cc46c194690d1e1cac1df832d143a0b9c0284135877e1dc409a904f01c605e21d5c3f506e2420c171418d8b2606321bdd16b0fea45f4396814486830bcca2b86b9178905ee1118771113a05ea0b2c177250e1804510413da1c6407409e904c808301040b242f589760d241a593ed235e0bc60428083003d08c60588f1306460d0417b88c7097e0684118890908020bc202ac4bf067202041b482f5053a01547a940cf866a033a1abc357078501963bb8064866f0a0c5e24029805203b209bc021026e0f1c883425186ca09420cbc619032d0c660108cf8862f3e6c3bf8fa2829345240a4824085ef010cae180aa85db0ecc438420f89860f020b2c1af02c905360a684b9274a16b443d820e854f1d7c8414259868208ca128c3731a15090e87190f70ef643e210ad0db09223fca105c29f066d080e18c8316833b0934011845f1179055e14f8156808b121402282f6832712941ef80028147113c0514183802a0384026416782ce080a0aec32d021502e60c88020815f3fec1768ffe80ef01dc11d408b8c06543202dc93f0da21b4c54f402f939a0a9c3644021860a0b9c37881af053e008405781530dda02e44e38cfb159e0fdc3af855326ea3184017808b05e6234443a8003110e535c7038183183232945de8a31261e5194349869f0e561cb402d88850c8e1804088815c8173008418286ed039e18e41b38afa815f088c057881d169902be40e81cf06ce2dca010c2e702ee064c05c81af057e06740c9829f060a0b9c1c58153097e000c114829d06d2082c57d80810e260d940108f371a7a03d41978157015e152c0c5420b86d20e2c25f836707562124425821f0faa2b0412880810e56258c010419d83260c141c5837b002e13444248d550fea09649ba85b3042a236c2ae92770e56320c04e868f127a2f7a0c9c30505ce0fdc173830519f60a7c0d784bf0326054c5679375043e31843f5819d131a152c1b480030102055c0c58ff5015d06761738acf057e0c1467d829f19da029447f8bbd0d1e06720c9c2e7169a0b9c1828cfb05262b3a05cc30501720e2c0c98d5509a20dea0c9c30501720e2c0d784bf15f6005c42487f50e2634f460880f505fa12b404e894117cd02e61b382bf053e0c141c583ab109245ac0c984bf043e02e41058ae70d1e0c24a4282cd12d22aca05cc1af01720d9c1c583ab1092064c10f916b0486146c13e82890aea0b3c33c94a7234d064e1b3838b075621243fa9557060a0dec833937524ee) (q (ReplayFast.packedGroup 6 0x212414d82a1043e0c24167827f15390166000827d075e21241b382a1004e05aca188021006a087c18480291efe2afa01ac27d075e21248b58367006a1e543fa884722be0a6c15086f10ba20fbc12793550c8a1b5438b8099028a11c44a3403585360a842d985ab059e09fc55040298e220a840d780b90cf222e4a2b8461135e02aa013c2e702ed002e23082f0800b0ec40194001853e001425f800b00020b9c9d180b902ee05ac1e98883080205449a8876f048e2fa43019518800b002c000800f035e0afc17380b90042204c0138067006a016403d8061080210f40148005090a1ffc178868f030e1d6439293ed01ea01d40468d831576178c0898ad0811b0c141738ad71a06156c1e2407584aa093a030c29f0172016404280350002003c0058813004202dc0d7830507da048c1d3853f003e5564330875900c201d47428033011a06bc05c867904ba156c872408d835e02e433c80e1015d01d6060807480c3008405b806100eb09541738925060a1744a51958511a21fd48b58063264e4e9456b4063860a0b9c5688bbf20ce340a030c1df05ce0cbc03d802100223d9c1c1956501ea3a14a518033299e234a02cc29f006a0004007800b004e019c40982e7274606bc05c8679082e08ec0de806105f6064c1ef832f011a067438a8217030a2dbc158826f04d2007c16280f2806b009c000800f0016019c20e8813035e0b9c05c867908260f1c27983ed257e08fc1f34027801600044098021001e0b9c9d181af057e0c1405c8679004e0164049950f288e26dc0478095006a03c4084806300ea465c299832f0135018e17381af019628dc24f820680b30a7c00080270016204c0d782bf05ce02e433c80590e121b8c370826d07da018c0788071037a14f40428595060e05da02cc00b0002204c17393a3035e02e433c871501da100402c81bd023603c43179289065e099c13584a5058a060a02cc0b901da100433c87150002009c0058305010a10f402c92b31bb6162c3b78091012e02fc0d780b90cf2037485a824302f2435c81f90ec81bb02e433c80dd01c23ef206ec1af0efa03847dc40bfa1f603847e14097835e02e433c8097017e28cc87340bf835e02e433c877b0ef2437a04bc1af017219e404b877b0ef203847da409781c206bc05c86791f7e1dfc7dd4091817206bc33c81d30795016614f82e727460afc0ca80752a65009e05c867912de069438a400b80b200040058091012600240478097037e037400c800f244200d40848027098a14b405f80cb032a277412081c91101032e0d7830505ce0fd415140bf80160004049800900b202440478097037e037401a80270a5a131400c80cb021248840d7804d03a63d6405f8f70804f0a7c000800b0126006402c800902124884048808f012e06fc06e82e7274606bc15f83050b3a14f41aa83470f16009c531830b05ba0a8c05f83f51ee1016614f8001001602440498009011e025c0df80dd05ce4e8c15f80b90cf212fc02c859d00ea0de42a081e90e29037614f82e7274606bc15f82330831025e000800b019600040058093012a023c00c800901220b9c9d181af057e0c1405c867902d605bc4fc8107012e165425f84c50d9a037405f80350a660c8450980f1037a077c11e82a307ea3dec7bb87791ef103c64d380b8806b06bc05c8679089a00d411d40ed835e02e433c844d04f608ea06ec0b90cf2085c20c8709089502fe17387670002024c00c8009020e023c0d78305017212a407f818310a200d406e841b0482077c0c74097853e00040058093003200240b7816b13f2041c047809105ce4e8c0d782bf060a02e42ce853b0a7a1e2c0c08a6308021d6408b841907560a8c6df8dbd09ae3792049c00f0191024600780970191002e000800f036e024c04b800b0122007a005c29f0126164c22c81b7073e000405b81af017219e40058225024e0fcc200853d00420aa43ac8769030e1c5436780ad8ba2125c3d44093853e06dc1cf8001035e0afc17380b90cf2024c005822512fa10041ac8027004209cc75d81f10e1200a403a9545022a0b82049c1b70002003c173809103e605da048c1af017219e40048085037a48ac0f84063853e0b9c9d182bf031a271202cc29f05ce4e8c15f80b907c612fc4e2400f835e02e433c840307b1000614f82e7274606bc05c867902ee50c400789af0042000411d81bd00c20cbc076817f124a009c16982d1033604dc23d8be90156018c25b852f01221c5436780590029000614f80b905ce05dc0d78679001e26bc9d182bf060a02fc00080b1015a535404980f107461094076834f037216742178531079503c614f800f035e02e433c89af000202b404980bf087a0b9c0bb802128624e8c15f8035097e0e3c2ce83c90e5e1ba201ac3f1293209ea000c0b9010602fc21e82e702ee06bc33c800f135e0084a18830500560f7423e89250e2a0fb41e48b6f208a05b4092818b25fe0864aaa8903012212dc07882bb079602e433c87150d9e077c02c80b90cf200040a48035042a02e437881970c82190c8584149835e02e433c9021202e1df480c405984aa0b9c02c958d0ba21ebc07e8722817f02e417381770cf2003ca1882bf082202fc015802908ee117c3778714817f0a7c05c8679035e003c4d782e727460afc05880ad0402024c03a859d098a106c4b480b90cf2) (ReplayFast.packedGroup 6 0x1a641b8878f103a06c412988bf00aa49343c987a715cd06c68af9165103a498c710825302221d641ce41ad82c605dc01b83ff035a0e4c54f41ad852a0e6c01b8dc5254606dc56041a9814a1e3c03040a587fa02920c3c3d110f102960308037058e2bea01bc3fd006e225c1fb81ad1b8a06c201bc1a9112e061c9ba81c9080e026c83380a50fee01d43f68005010200dc42284048393061c1fe81a91fba44345e9800500aa207412941bf8102052a0d4c897030e0ff40df81c906de37dc3f987fd11964ba44ed8ccd07320cac1df8257165606a20e4d4ab17cd06fe2058bdf1fba35520dcc5870d5e10320c3c897058e06e41fb881d2956061c37641b9858e06b41638dc527c206c69fd8ccc835b0e4c0d441ab8336092a0d4cc3d103a52ac61b82931869061e149840a80af061c02b41a5959e027c5de4187851e061a025c24d0216096c02582ef0046117c2068137250d012e1918401009610520c9c52f02ae062a025ca0f00960d5a0b2c463013101de03b81bd0476105c1f0852f0326055c00f407780d201da000c001053e059202ac00100a900be000802e833b0004128419780020b6a0cac00107d1063e00083ea81430004050418d800207f202bc00100ad061e0008296830b00040f64183800207ea0c0c0010aad05fe000883e82f3000413a405b8002016a018c001006105b600088fa82a30004380414d853e220a0a4c001115d051600082d6826f0a7c4be412b8002120a08fc29f0c01046e0008264822f0a7c23d4115853e14f2087c001237d04260008a4681ff000437240f380021b22078c001158d03b60008cdc81cb000465440e18002340206ec00117d503460008cd0819700046b640c78002310205fc001160102f60008d64817300045c140b180022d42057c001183d026e000811e81330a7c2ce409780022f0a04ac00117f1024e0008ad48123000453e408f80020a92046c0010dd501d600085a680cf000462740638002342a030c0010f7901661188e8c809b000425f829d07c900fe2f8862724bd00d605480a7003e062ca44402b803e240c047821680530f743c48be9082a275c01f40278f1246841bf928303fe173ca0d951f0ea60f5492f40258f22205cadd88490e561a3c04e87f509aa3e12010c37d055a1e2411c9283042202f40da400f864604bca444005866a0bca000c00500020d9c00740018042001400086ed060a282431c8ab88043001401080050716000437685cd0aa6073c3af81ad27c60ccc395833d004a0ca41568e7d059d00961828ac880430d94007c0010701001600086ed060a0b9c002800f0042535c1ca88d111a61fd441b8ad7004a319c0138cf31b1251fc19980f5226e2794655402780420b9c182802518ce000437680b915ae0014a6b88d10fea003c0d786790d72526c04e80a702b6340c1ee827705e206f2012c2e700420c1400086ed01722b5c00294d711a21fd4007820d035e24e4aa580fb0a8e4b2c6798159013a0d02010c00f054202e401084130d9e0014124800105ce00940cd802706c24ed4492851911a21eaa013c00f00421ae417380b9004e1cac1eb85e2804f000437685470009009600280010dda0b9c012876d1559009601081af060a0b9c05c82f312ce21fca344021801e0a8400280010dda0b9c1ca876d0042317c0128aac80430004376800529ae234400782a105ce066c9da80211599009600086ed0b9a02e433c83731b1223fc3f9868f22be4f5438a400f800a000437681af060a0b9c05c800f178a535c46887f504aa0b3c19b8d9505e60b92007c3b3000b0004376830505ce00140078b8718420a8454c937517f6066c1b093b5124a16ba007c00500021bb40d7830505ce02e42a9800f178a0b3c14182f3064a008624f8020801f0a6c00081af05ce02e433c86f1001e1dc428c90e7227a0a44414880d004e0aec0cd8025214d009e0008771035e0b9c197910e801f0a7c0ff829b000206bc18282e7017219e41cf81b7021e1c1c0d5844d02ee0f74085812a800b008410680010dda06bc18282e70172009c12a800518422a6424f82a7182e0bcc60d400587460a6c106825500021bb40d7830505ce02e433c875f000a2b5c04f8553001e00a44d7909f005500a618282e700021bb40d780b90cf23eec4ad814d07ba340a007c30505ce127c679400580021bb43af85cb041a06bc18282e7093e001417280b101a2154c7dd8c5f0ee20ca47d5400580021bb43af829b041a09540d780b90cf2154c153800507ba06f4226895b010a06a4873805d018d001610682e7017219e40318ad10fe64c3c8af868f0f521b3c38a4001806a003c010800500020a6c1738a99093e52ac60b8029183500d60078021000a0004150935511a21fd48b583b3059e087c9748062801f0084002800105360a8418282e705163082002c021000209f41d788490fea211c8af80050542003c12a829b060a093c9aa8f890eb22e545548c1307b6027c17c400f800a000414d82a104fa0c140108951165e09fc5904005853e0d9c00080b900b20084007800511061d641274005804209f44a88004801f000401087110536003c0268029006a50c498d8217012501360008059004209f41d7884d0fca0a6c150830505ce02c40308035286202dca879447021201341fa82e2809b06bc072804c80c30004010827d075e)))) (q (q (ReplayFast.packedGroup 6 0x10940ab8145011a131400d802503d6073200fc061003a4e8c0148005094e007a012c2ef2512105200fc061003a0fe4096812502d60004a27801f02fa0cbc17881df235e085c3cd955e803f018400e83f9024a0004a278005002e00b4096816b0646143c3c4809d007600ac0c581931fe2436480b808900be0ddc07e80f901ee218450f87c88003007403083f90646005c002801f094e0004016802502d604b40d18437013a00aa012c005094e00b401282f7002900b6147828d1779009600284a7005a107c2ad802517be027c780400180c2005c00e801f27460fe41918789011e0e8c01a817304c200040e2810b00960df48bf400180c2005c047801d07f20e8c01a817302361b1c1308303003e4e8c191878910f20a141f083df0232000201bc2f70afa21e40e24035802e007413e8005094e018400f83f9064605ac096812500ee079c10d809d00563cdc06c8ff88057156c1888cc506ca267c2ba82e8804b0a3c1468bbe803f0164026401d86ba001200bc00506ba018436091a10f120c8c1fc93a30052004400b8485133a10341dd80a70152062c3ff83c303c21c7420181b50ede06240154017a7460c8c1f08017014e045c26382f080230dfc01483f906461b048d08789001e0f8400b81172b4e004200bc053042e062a008c3df07c20c8c05381170316131c2628303038a00d4180876e801f0fe419186c123421e24242840d0146245c0de80a70152100c0c981b507aa007c08582b70ea50016002800f002e004400e80cb0f3e037200ec5ad29921ff44658d9d08e2025200bc00f000a0384a558062802300440078005002e026c366810b030205fc9ba801d0196156c11390330646088a00bc00f000a01740ce80cb0b660d840688385004a52d2008c00f033a00143f587ed0fea212c9d2801701c1003e0058005002200dc05880e10b5a03f400787eb0fea28fc74093a500ea026c19891a10e562334089822301660392007c0370022001407085ad001e234c3fb815b1d02027404d865d06324d54057400f806e001407080fd0ab600442d6886d23be01f404b8223003a051c088800e8167066c0a9837f07420ab409689f9044251e4062409793d61e0c072400f802200dc00280e101fa156c2d680970e564684007409786461f5443684e1096e54bc08a407d801621b44178005006e038407e855b0022083404d814b028e0dac667822711aa1cec0b4807d05560b0c09087e71c2900de0088005006e026c19f800b02fe026c14c803302a618e400b838b0a5602f4423884b0e260d6c2ba915f0fda01d404e93cb003a468436083a50ec20c8c242875301a20f8412c40378022001402e837f002e0e2c423871322be01d4360819b29ea031c9aa840a8023002c002803706ca004404d805d006603740b684710aea18e4ac282e9017a1d6441e80d080bb16b407e852a8023004419f80dc806f00140708195012e156c07e815b06de1fcc3fb915f0fda21b448a8537003a01ec08880370dda0c8c059805d0136042c0b49027030e05c2059c08f028a005417b8f9a80bb1ab418c930101c900de00280e102b61fcc8af810102c2535c04d80e50d5a02ba00ec369037d001600280608023027c1448422800b00dc04d801d0022001402e80750b6211c424f840680bb013404e838b06b501361ee83350df5001601b8177000a0e8400e8335009a01d41ee86c113120c5c4ce846107820914083817310d2543a026c037013603ec00885b10a5500de0028177003a00440308345006e00e63a482b50d0a0cd41ee8859110a035c02e8fd4800b004401b801d00220d941ee8005296a212442587f50fda1f5401c86ed104a018201cd449059203d4395819e800b00740028039002203b44e7838680734e8c00e83350022026c9ba803907ba0134076863900521bb2026c385130e0d6c424809d105a27fc06b4039802200de3798074803b00e4008836506d202040bb93a30582000e001829d067212fc114801d1e6e082c19792290319007619c804c802300440c883188023002c19a80b102a6003c00283dd00c6070418c80290dda007442c92290e92096c04b80b305de035c4428e89015602bc0dd8010803b0f7419a809b06d603ec00e872b2342035c463819e801f01d424f83188017058c0bb803703220334005814900e9002e06680f1006e02ec0a78467072e282c34a86d90daa20040058373144a0dea005c03701764ac437683bf077a3a143ac94e500160b1c066816301da003c033c21d2532071a005c2c7019a03c401b80bb0212002c505869512423a14a72868f10021b3c3ac916b288a03b413180668213064401b400b819a03c401b807b058e02ec2e9839714164ac474288010dda1d643fa800b013603ec9ba930b0bde032c088814c801700dc066849f00ea0b1c0c2810904ee002c45c4185806e03c450588010fea02eca728921058e0334a558df701da019c4d48094821300dc0788a0b100202ec34a86d50db20334084837b0195052624f803681e300dc05d8163019a061434a94e51d0a1b3c07887590292098c0494149806e03345059165108e02eca7280f10d2a1b3c0b1818529fa0522066c0cd006d05261d781490712201404d40a5835e40ca01bc03707fe06a40d680a5006e0b3c0d88af30f6222fc8af85d5072617b49fd8a9e8363029401b81ad059e) (q (ReplayFast.packedGroup 6 0x400884bf071e0e74042892f03ee0ef41da936701ce4ae4074831d12d61d2c06981570141004600183f90016004400180330ab6001c19180010d9a005429f811508861c7c3a683bf021e18b41a98004802b002c0008375000600cc2ad8007064601a4077920524060864196824b0356110c0028a7b03b6490409582fe8023000400686cd0bee239c093944f0396171a007c2c70d99001e00083bf000d00361638000800f000c0008007053a00240018007053a06cc1b48001065601b40078321035e0034037400f80d6075c020808680130144005875f11ed001e00082c70016000c019835d000b002c0018091295602e2001c175000302840bb8153000e000c03080290012000c0038061000a03d419a817707ba00041118553003e052c0a3944900f6044411b81a1122e4d342104003800e0da40bb81530102003c001822300023804147819107fd003e003800101260154111875f03aa22c48af91b1159d001e03080a1000e00260008093094e2b3a003c1af02ee0004003836901020d7405f804f0716026c008884b0fda00540a54007800e06bc0bb80010012005452888470716457c9d58af3009e054400787590ec220f411b401582ee00041ff817f07160044423915f2946065c3ac87610b1e08da008c3af1bfa09f402b82cf0d8246843ce82b8801f212c3ea884722be1eac37c94d28013088c004801d108d002611181af274605dc0008a51075e02fc0078c2f046d001e0d793a302ee002411185530022069c0858015000e005c03d814b003f1fa400ed15f2799005e3c482990132117c0009419041606d415a899b05aa3d640bd400781d6569ca278006802b069c05a8a0f007a5062008c0090446154c0d78177002204440b581471f961fb406d895e802300241118553035e4e8c0bb80012012047411b8e01001f0e8402b8289004e0b3a004c1af274605dc3c480010012003c00b83a3084a030c0608011002a0dfc36091a103fe0ae4029872100760ea44a18752802b0b3c140802505120cec80b838b108e156c8af80bf27562bca008c177084a06bc9d18001038a004418182cf0512005408d86c7006e079c43c830f07be06d40ee832e802f4e8c0008057011a016c09e902b011e0794008400f835e05dc0008111025a04940b58237070a003c03d81430fda212ca5a914d14a257441af828100ae026c3608992801f059c03b81e71f92036478b4009835e4e8c0bb80010012003c0928a0f25fe513c0de8017086d003e00081af02ee4e8c0d3810b003a08dc1c2842500ae016c1d7884722be007c1f0803d0086003c0478436803f569c08a87590f5500263c48009034e042c00e823702de007a004c0092b4e055a00fc10b06fa069c3c480c9003e45fc025401f870a06bc0fc826704c207fc1678281051237f4174884910963e242bd87dd0fda2bcc2ad814705d642ca00ec3a1068a04b4a18802126c1000601a8000800b0cd41ee840f027e1422000c0a1003e01ec00e80010446154c030800500b20dac07d822702961fac3fa8159013a013409d4005803a028400f80010446154c030800502ee00ac018804900720ad434784a719ea16b40ad87f322be2ef439a802d020900e60308001003e028400e81770446154c018802b000a1cac01c81288093018400082230aa6007400f80a102ee00c401591a102761cac01cca0702b500c619a83dd007221643a4804d068a286c0cf8d7b084a060a015c061003a028404e804d013e0274030837d003a00041118789000a05dc0248bbf0b9a00ac6178111175610841a280b703f21bdc0188b8680930284000822300c24684024813a80b3016400240498e5601241764059894e318201ac001070d007e0008223006a073c0508035003e0004111855300b216b407e84b9274a1fcc3fb887310da25241e8815f07e617341c64059803a007c0678129000900d61b2801f014200d4024809d03860074000822300c20f441ee822b0275012603091a10e5600741b283310002088c026813b0b5a03f44664035803a0dbc1b2836b06be0ccc19881770002088c030878917324ea44698837226e2eac1a2803105963f540479233086d007e00e800100c2028400f8335034201341ee865523f207040dc8f12803f05dc0008223000a18e400f812880630504356401f8002088c113866700c200142e68c2f003e3184652834503f200ac0888421016e1bdc3568c1880571d7c2e693d70db6477c19893f8803f1d7c2a991712361000600080a0802f079c10d40018a1e01843c48005002e007419183f927460004014801f04fa023c0f281d1010a0924012816b025a062c0c98555013a129c01590b700ca440a012c3a3010a020c0e881e50646109408f8a1b04c20304091864d0092100421e876f090a1e8ca78401f80c200749d1800100520c8c00b8005003e009402c80b700624e8c01483f90646119c3c48299010a047c09b81230c9a11640c783f3080210f42048759090a1e6c177842702160aec01a802d0da202b201ac75103de027c101825d0332077c16c4031800a0514046950f289e28dc09e809f0062129c01a4059804a007c030801d2746000401483f90646005c0028425028a023417a803d06ae10243a884a7013e069401ac05d17bd009600f8061003a4e8c000802907f20c8c00b8789000a0bdc01d8a1b0156) (ReplayFast.packedGroup 4 0xcd418a8083010a0434000800d00060ed41df83bd076e00540088107026a006415983dd263e0c7c18d81f50dda03541fd923e802b00240fa837880230ab403f89f2801f002c00080030066156c00682c7079e09e4819400d8016003c003801500221c740018001065a003400e874b003e006408182af04ee4b640d580f3002d007e25f83150106021408682f1003e008c2528164803f10043b5813107a500760058011001a47b431a8001001e000c0038015069a19fc03885c70be6556407f80330ab602141918005016a0eb41a9400f80020b1c0058015000e0c8c0008011001e0f3438e84bf010a00741e0876f06560e64483808b01fe1d3c001875701d20c6c0e881cd012202e49ba809a802b004400a800d1479007616392c2802b002c0038015066a0004008877107321c7400182c7055a1d2c19381d913e604cc461801902aa130c107827703560af40178047002f16840bc8fae802b000400887710e3a003c00a81d913e500560008011001e0dd43b8871d00060c4c461830d058e29ea008c003000200440048399002a005c09988c305660cac18e81cb0b8e003a00bc0150002000c00880090bee003a00ac0010006004400480150bee001c19a8399077a0b1c18f950907c600fa00ac007000604cc46184c3081e0282008c0070006))) (q (ReplayFast.packedGroup 3 0x1400a810a800f00041968375000a001c00b8323002a021400682c7289e02d4ad382af0246004408a8e7d05be100449780a10ede04ac02240058016001c00b832300060054019808300020034163800f000a0dd403c85f9065a04e44f68349056248140cd81db03c6072c00d83cb051a0a1c8dc8273161d005e0058003002a00cc2ad8001001a0b1c00b8019079e029400580010006003400b8019002a084a00cc3750bf2002200bc0010006005400688c3002e042c1ba80110011005e00a815d000100560068007002a067c1ee80a0802b001c041800d0006005446180e724060de430683e3087a007c1c74015800e) (q (ReplayFast.packedGroup 2 0xef4001800a800f00041df83bd00060b1c00780070aa6094c005812f08060f4a003c001076a0efc1de81af001a000c00281a32ab64a64003841e801f00041da83bf077a06bc0068003000a0da404081a3083e556c94c400d800600041de83bf0026002e0028066800f00140d1929901be038c7cd4005800e) (ReplayFast.packedGroup 1 0x41de8003000a00041df81af038a08bc0e381751fc5000e00181a70015000e00083bf077a000c00280070012002c0e3897900e60f4a005c001077e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35666 : (runProg 6 (evenMask 217) (s35666,get4 s35666 0) p35666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h63 h64 h72 h76 h78 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R Z7126 u28 28),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),Z4584,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,(R Z5513 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2514 113),Z6134,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3737,(R Z7513 u28 28),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u8 Z1204 8),(R Z5089 u78 78),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1971 u104 104),Z5623,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2708 113),Z6458,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,(R (R Z4158 u78 78) u103 103),(R Z7692 u28 28),Z478⟩,⟨Z1390,(R Z5174 u78 78),Z1390,Z1390⟩,⟨Z2182,Z5734,Z2182,Z2182⟩,⟨Z2853,Z6719,Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4401,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1552 u78 78),Z5303,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2313 109),Z5960,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z6925,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z7236,(R u65 Z32 65)⟩,⟨Z1116,(R Z4622 u103 103),Z1116,Z1116⟩,⟨Z1827,Z5540,Z1827,Z1827⟩,⟨(R u49 Z2530 49),Z6194,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3794,Z7537,(R u8 Z262 8)⟩,⟨(R u84 Z1240 84),(R Z5108 u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u40 Z2035 40),Z5653,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2754,(R Z6508 u28 28),Z2754,Z2754⟩⟩,⟨⟨Z538,(R Z4184 u78 78),Z7739,Z538⟩,⟨Z1410,Z5220,Z1410,Z1410⟩,⟨Z2214,Z5768,Z2214,Z2214⟩,⟨(R u113 Z2928 113),Z6794,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z923 84),Z4455,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1591 93),Z5436,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2330 45),Z6002,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3198 128),Z6978,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,Z7311,(R u65 Z65 65)⟩,⟨Z1144,Z4651,Z1144,Z1144⟩,⟨Z1853,Z5568,Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z6362,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,Z3874,(R Z7633 u28 28),Z340⟩,⟨(R Z1330 u28 28),(R (R Z5130 u78 78) u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2115 109),Z5676,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,Z6556,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z580 12),Z4239,Z7825,(R u12 Z580 12)⟩,⟨(R u93 Z1485 93),Z5251,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2240,Z5798,Z2240,Z2240⟩,⟨Z2979,Z6839,Z2979,Z2979⟩⟩,⟨⟨Z979,Z4516,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5458,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,Z6048,Z2382,Z2382⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),Z7029,(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,Z7489,(R u1 Z102 1)⟩,⟨Z1177,Z4703,Z1177,Z1177⟩,⟨(R u109 Z1906 109),(R Z5600 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),Z6410,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R Z4130 u78 78),Z7668,(R u40 (R u8 Z369 8) 40)⟩,⟨Z1356,(R Z5152 u78 78),Z1356,Z1356⟩,⟨Z2159,(R Z5709 u103 103),Z2159,Z2159⟩,⟨Z2817,Z6640,Z2817,Z2817⟩⟩,⟨⟨Z696,Z4345,Z696,Z696⟩,⟨(R u29 Z1501 29),(R Z5277 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5833 u103 103),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6890 u28 28),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u84 Z1030 84),Z4554,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1751,(R Z5482 u103 103),Z1751,Z1751⟩,⟨(R (R Z2458 u16 16) u64 64),Z6084,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3392,Z7089,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,Z7181,(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),(R Z4592 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1814 u103 103),Z5522,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),Z6148,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3758,(R Z7519 u28 28),Z194⟩,⟨(R u8 Z1215 8),(R Z5093 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1975,(R Z5628 u103 103),Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6470,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4163 u78 78),(R Z7703 u28 28),(R (R Z507 u76 76) u78 78)⟩,⟨Z1394,(R Z5181 u78 78),Z1394,Z1394⟩,⟨Z2186,Z5745,Z2186,Z2186⟩,⟨(R u128 Z2868 128),Z6729,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4406,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),Z5421,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2317 109),Z5974,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6948 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R Z7243 u28 28),(R u1 Z37 1)⟩,⟨Z1121,(R Z4626 u103 103),Z1121,Z1121⟩,⟨(R u40 Z1831 40),Z5549,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2551 113),Z6248,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z292,Z3816,Z7552,Z292⟩,⟨(R u29 Z1255 29),(R Z5113 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2041 40),Z5659,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2764,(R Z6520 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z555,Z4198,Z7757,Z555⟩,⟨(R u84 Z1441 84),Z5228,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2224,Z5774,Z2224,Z2224⟩,⟨Z2942,Z6806,Z2942,Z2942⟩⟩,⟨⟨Z929,Z4476,Z929,Z929⟩,⟨(R (R Z1628 u28 28) u64 64),Z5441,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u45 Z2334 45),Z6010,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6983 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R Z7332 u28 28),(R u65 Z69 65)⟩,⟨Z1148,Z4659,Z1148,Z1148⟩,⟨Z1860,Z5575,Z1860,Z1860⟩,⟨(R u49 Z2588 49),Z6374,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3878,(R Z7638 u28 28),(R (R Z349 u72 72) u103 103)⟩,⟨Z1342,(R Z5136 u78 78),Z1342,Z1342⟩,⟨(R u109 Z2128 109),(R Z5682 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2784,Z6576,Z2784,Z2784⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4314,Z7844,(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1489 93),Z5256,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2246 12),Z5807,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2991,Z6844,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4522 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5465 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2386 45),(R Z6057 u28 28),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3319,(R Z7042 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,Z7498,(R u65 Z116 65)⟩,⟨Z1190,Z4716,Z1190,Z1190⟩,⟨(R u40 Z1927 40),Z5608,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u60 Z2645 60),Z6426,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4138 u78 78),Z7673,(R u65 Z440 65)⟩,⟨Z1360,(R Z5158 u78 78),Z1360,Z1360⟩,⟨Z2164,Z5713,Z2164,Z2164⟩,⟨(R Z2836 u103 103),Z6656,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z748 u16 16),Z4351,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z5283,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2273,Z5843,Z2273,Z2273⟩,⟨Z3041,Z6901,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4560 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1756,Z5489,Z1756,Z1756⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6106,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3432,Z7093,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,Z7212,(R u65 Z24 65)⟩,⟨Z1099,Z4602,Z1099,Z1099⟩,⟨(R u40 Z1819 40),Z5527,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2522,Z6160,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7525,(R u65 Z226 65)⟩,⟨(R Z1223 u20 20),(R Z5097 u78 78),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u40 Z1984 40),Z5634,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2742,Z6478,Z2742,Z2742⟩⟩,⟨⟨Z512,(R Z4170 u78 78),(R Z7720 u28 28),Z512⟩,⟨Z1401,Z5210,Z1401,Z1401⟩,⟨Z2197,Z5756,Z2197,Z2197⟩,⟨(R u128 Z2881 128),(R Z6737 u28 28),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R Z904 u20 20),Z4416,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5426,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2321 109),Z5982,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3179 u61 61) u64 64),Z6957,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,Z7254,(R u1 Z41 1)⟩,⟨Z1133,(R Z4631 u103 103),Z1133,Z1133⟩,⟨(R u40 Z1835 40),Z5555,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2555 113),Z6278,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3858,Z7569,(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1287 93),(R Z5118 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 (R u8 Z2048 8) 40),Z5665,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2772,Z6536,Z2772,Z2772⟩⟩,⟨⟨(R Z559 u76 76),Z4215,Z7778,(R Z559 u76 76)⟩,⟨(R u29 Z1468 29),Z5235,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2231,Z5781,Z2231,Z2231⟩,⟨Z2953,Z6822,Z2953,Z2953⟩⟩,⟨⟨(R Z958 u20 20),Z4496,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5446 u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2338 45),Z6018,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6989 u28 28),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R Z7344 u28 28),Z88⟩,⟨Z1158,Z4676,Z1158,Z1158⟩,⟨(R Z1867 u104 104),Z5588,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2602 113),Z6384,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3882,Z7645,(R u8 Z354 8)⟩,⟨Z1347,(R Z5141 u78 78),Z1347,Z1347⟩,⟨Z2145,Z5689,Z2145,Z2145⟩,⟨(R u63 Z2795 63),Z6584,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4326,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),Z5264,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2251 12),(R Z5818 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2995 u124 124),Z6852,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u84 Z1021 84),Z4530,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6064,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3328,Z7064,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,Z7503,(R u65 Z126 65)⟩,⟨Z1195,(R Z5063 u78 78),Z1195,Z1195⟩,⟨Z1943,Z5612,Z1943,Z1943⟩,⟨(R u84 Z2664 84),Z6434,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4146 u78 78),Z7678,(R u65 Z452 65)⟩,⟨Z1378,(R Z5163 u78 78),Z1378,Z1378⟩,⟨Z2172,Z5721,Z2172,Z2172⟩,⟨Z2840,Z6680,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z759 80),Z4364,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1509 29),(R Z5288 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5855,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6906 u28 28),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1038 84),Z4567,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1763,Z5495,Z1763,Z1763⟩,⟨(R u113 Z2506 113),Z6116,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3439,Z7111,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,Z7232,(R u65 Z28 65)⟩,⟨Z1109,Z4614,Z1109,Z1109⟩,⟨(R u40 Z1823 40),(R Z5534 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2526 49),Z6184,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,Z7532,(R u65 Z239 65)⟩,⟨(R u84 Z1232 84),(R Z5104 u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u40 Z2031 40),Z5641,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2749,Z6486,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z518 12),(R Z4175 u78 78),(R Z7730 u28 28),(R u12 Z518 12)⟩,⟨Z1406,Z5215,Z1406,Z1406⟩,⟨Z2210,(R Z5762 u103 103),Z2210,Z2210⟩,⟨(R u49 Z2901 49),Z6767,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z908,Z4446,Z908,Z908⟩,⟨(R u93 Z1580 93),Z5432,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2325 109),Z5990,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3183 u61 61),Z6973,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,Z7307,(R u1 Z45 1)⟩,⟨Z1139,(R Z4636 u103 103),Z1139,Z1139⟩,⟨Z1846,(R Z5561 u103 103),Z1846,Z1846⟩,⟨Z2574,Z6354,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z308 8),Z3864,(R Z7586 u28 28),(R u8 Z308 8)⟩,⟨Z1304,(R Z5125 u78 78),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z5670,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2776,Z6548,Z2776,Z2776⟩⟩,⟨⟨(R Z563 u76 76),(R Z4223 u103 103),Z7818,(R Z563 u76 76)⟩,⟨(R u29 Z1474 29),Z5242,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2236,(R Z5791 u103 103),Z2236,Z2236⟩,⟨(R u60 Z2959 60),(R Z6833 u28 28),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u84 Z968 84),Z4507,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u80 Z1649 80),Z5454,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2358 109),Z6030,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3310 128),Z7019,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,Z7356,(R u1 Z92 1)⟩,⟨Z1170,Z4694,Z1170,Z1170⟩,⟨Z1871,Z5594,Z1871,Z1871⟩,⟨(R u113 Z2612 113),Z6396,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z3886,Z7653,(R u40 (R u8 Z360 8) 40)⟩,⟨Z1352,(R Z5148 u78 78),Z1352,Z1352⟩,⟨Z2154,Z5698,Z2154,Z2154⟩,⟨(R u63 Z2804 63),Z6596,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z692 u16 16),Z4336,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1497 93),Z5271,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2257 12),(R Z5824 u103 103),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2999,Z6876,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1026 84),Z4538,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1736,Z5476,Z1736,Z1736⟩,⟨(R u109 Z2412 109),Z6076,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3339,(R Z7084 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,Z7508,(R u65 Z130 65)⟩,⟨Z1199,(R Z5067 u78 78),Z1199,Z1199⟩,⟨Z1967,Z5618,Z1967,Z1967⟩,⟨(R u84 Z2673 84),(R Z6450 u28 28),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4152 u78 78),Z7683,(R u12 Z470 12)⟩,⟨(R Z1383 u28 28),(R (R Z5168 u78 78) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2178,(R Z5728 u103 103),Z2178,Z2178⟩,⟨(R u40 Z2846 40),Z6704,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4386,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1530 93),Z5294,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2302 45),(R Z5910 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3054 60),Z6914,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z1042,Z4575,Z1042,Z1042⟩,⟨Z1787,Z5504,Z1787,Z1787⟩,⟨(R u113 Z2510 113),Z6124,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,(R Z7121 u28 28),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3463,Z7165,(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),(R Z4589 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,Z5516,Z1800,Z1800⟩,⟨(R u113 Z2515 113),Z6136,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3739,(R Z7515 u28 28),(R u84 Z177 84)⟩,⟨(R u8 Z1209 8),(R Z5090 u78 78),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1972 u104 104),(R Z5625 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2713 113),Z6460,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z495,(R (R Z4159 u78 78) u103 103),(R Z7698 u28 28),Z495⟩,⟨Z1391,(R Z5176 u78 78),Z1391,Z1391⟩,⟨Z2183,Z5736,Z2183,Z2183⟩,⟨(R u40 Z2856 40),(R Z6720 u28 28),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4402,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,Z5308,Z1553,Z1553⟩,⟨(R u109 Z2314 109),Z5962,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z6930,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z7238 u28 28),(R u65 Z34 65)⟩,⟨Z1118,(R Z4623 u103 103),Z1118,Z1118⟩,⟨Z1828,(R Z5543 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z6200,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3799,Z7546,(R u8 Z263 8)⟩,⟨Z1242,(R Z5109 u78 78),Z1242,Z1242⟩,⟨(R u40 (R u8 Z2037 8) 40),Z5654,(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨Z2755,(R Z6512 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z550,Z4194,Z7748,Z550⟩,⟨Z1411,Z5224,Z1411,Z1411⟩,⟨Z2217,Z5769,Z2217,Z2217⟩,⟨(R u113 Z2933 113),(R Z6795 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z924 84),Z4462,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1593 93),Z5437,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2331 45),Z6004,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3199 128),Z6979,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,Z7313,(R u65 Z66 65)⟩,⟨Z1145,Z4655,Z1145,Z1145⟩,⟨Z1854,Z5570,Z1854,Z1854⟩,⟨(R u49 Z2579 49),Z6364,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z343,Z3875,(R Z7634 u28 28),Z343⟩,⟨(R Z1333 u28 28),(R Z5132 u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2116 109),Z5678,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2781,Z6560,Z2781,Z2781⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4246,Z7828,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1486 93),Z5252,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,Z5800,Z2241,Z2241⟩,⟨Z2982,Z6841,Z2982,Z2982⟩⟩,⟨⟨Z980,Z4518,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5460,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2383 45),Z6052,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z7034,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R Z7490 u28 28),(R u1 Z103 1)⟩,⟨Z1181,Z4704,Z1181,Z1181⟩,⟨(R u109 Z1917 109),Z5601,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2617 113),Z6412,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R Z4132 u78 78),Z7669,(R u40 (R u8 Z372 8) 40)⟩,⟨Z1357,(R Z5153 u78 78),Z1357,Z1357⟩,⟨Z2160,Z5710,Z2160,Z2160⟩,⟨Z2820,Z6644,Z2820,Z2820⟩⟩,⟨⟨Z724,Z4346,Z724,Z724⟩,⟨(R u29 Z1502 29),Z5278,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5838,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3009 60),Z6892,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u84 Z1031 84),Z4556,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1752,(R Z5483 u103 103),Z1752,Z1752⟩,⟨(R u128 Z2467 128),Z6088,(R u128 Z2467 128),(R u128 Z2467 128)⟩,⟨Z3393,Z7090,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7203,(R u65 Z21 65)⟩,⟨Z1091,Z4596,Z1091,Z1091⟩,⟨Z1815,Z5523,Z1815,Z1815⟩,⟨(R u113 Z2519 113),Z6150,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R Z7520 u28 28),(R u1 Z195 1)⟩,⟨Z1216,(R (R Z5094 u78 78) u103 103),Z1216,Z1216⟩,⟨(R Z1976 u104 104),(R Z5630 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2726 113),Z6472,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4164 u78 78),(R Z7712 u28 28),(R (R Z508 u76 76) u78 78)⟩,⟨Z1395,(R Z5183 u78 78),Z1395,Z1395⟩,⟨Z2187,Z5748,Z2187,Z2187⟩,⟨(R u128 Z2871 128),Z6731,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4407,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5422,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2318 109),Z5976,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6950,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R Z7244 u28 28),(R u1 Z38 1)⟩,⟨Z1124,(R Z4627 u103 103),Z1124,Z1124⟩,⟨Z1832,(R Z5551 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2552 113),(R Z6252 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3821,Z7553,(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1260 29),(R Z5115 u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 (R u8 Z2043 8) 40),Z5661,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2768,(R Z6524 u28 28),Z2768,Z2768⟩⟩,⟨⟨Z556,Z4199,Z7761,Z556⟩,⟨(R u84 Z1444 84),Z5230,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2225,Z5775,Z2225,Z2225⟩,⟨Z2946,(R Z6818 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z934,(R Z4482 u103 103),Z934,Z934⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5443,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2335 45),Z6012,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6985 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,Z7336,(R u65 Z70 65)⟩,⟨Z1149,Z4666,Z1149,Z1149⟩,⟨Z1864,Z5577,Z1864,Z1864⟩,⟨(R u49 Z2589 49),Z6376,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3879,(R Z7639 u28 28),(R (R Z350 u72 72) u103 103)⟩,⟨Z1343,(R Z5138 u78 78),Z1343,Z1343⟩,⟨Z2133,(R Z5683 u103 103),Z2133,Z2133⟩,⟨Z2785,Z6578,Z2785,Z2785⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4316,Z7846,(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1490 93),Z5258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2248 60),Z5809,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2992,Z6849,Z2992,Z2992⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4523 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5467,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2393 45),(R Z6058 u28 28),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3320,Z7046,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,Z7499,(R u65 Z117 65)⟩,⟨Z1191,(R Z5058 u78 78),Z1191,Z1191⟩,⟨(R u40 Z1936 40),(R Z5609 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2651 u20 20),Z6428,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4142 u78 78),Z7674,(R u65 Z441 65)⟩,⟨Z1374,(R Z5159 u78 78),Z1374,Z1374⟩,⟨Z2166,Z5715,Z2166,Z2166⟩,⟨(R (R Z2837 u103 103) u127 127),Z6660,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z755 80),Z4352,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1506 29),(R Z5285 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2279,Z5845,Z2279,Z2279⟩,⟨Z3045,Z6903,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1035 84),Z4563,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1760,Z5490,Z1760,Z1760⟩,⟨(R u49 Z2490 49),Z6108,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,(R Z7107 u28 28),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R Z7216 u28 28),(R u65 Z25 65)⟩,⟨Z1101,Z4603,Z1101,Z1101⟩,⟨Z1820,Z5530,Z1820,Z1820⟩,⟨(R u49 Z2523 49),Z6162,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,Z7526,(R u65 Z227 65)⟩,⟨(R u84 Z1228 84),(R Z5098 u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u40 Z1987 40),Z5636,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2743,Z6480,Z2743,Z2743⟩⟩,⟨⟨(R u12 Z513 12),(R Z4171 u78 78),(R Z7721 u28 28),(R u12 Z513 12)⟩,⟨Z1402,Z5211,Z1402,Z1402⟩,⟨Z2198,Z5757,Z2198,Z2198⟩,⟨(R u128 Z2884 128),Z6741,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z905 u20 20),Z4426,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1567 29),Z5427,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2322 109),Z5984,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6959,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7275,(R u1 Z42 1)⟩,⟨Z1134,(R Z4632 u103 103),Z1134,Z1134⟩,⟨(R u40 Z1836 40),Z5557,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2556 113),Z6284,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3859,Z7571,(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),(R (R Z5119 u78 78) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 (R u8 Z2049 8) 40),Z5666,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2773,Z6542,Z2773,Z2773⟩⟩,⟨⟨(R Z560 u76 76),Z4216,Z7780,(R Z560 u76 76)⟩,⟨(R u29 Z1469 29),Z5237,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2232,Z5784,Z2232,Z2232⟩,⟨Z2956,(R Z6829 u28 28),Z2956,Z2956⟩⟩,⟨⟨(R Z959 u20 20),Z4498,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1638 80),Z5447,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2339 45),Z6020,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 Z3304 128),(R Z6990 u28 28),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R Z7346 u28 28),(R u1 Z89 1)⟩,⟨Z1161,Z4679,Z1161,Z1161⟩,⟨Z1868,Z5591,Z1868,Z1868⟩,⟨(R u113 Z2603 113),Z6388,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3883,Z7646,(R u8 Z356 8)⟩,⟨Z1348,(R Z5142 u78 78),Z1348,Z1348⟩,⟨Z2150,Z5693,Z2150,Z2150⟩,⟨(R u63 Z2796 63),Z6586,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4330,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),Z5268,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z5819 u103 103),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z2996 u124 124),Z6863,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u84 Z1023 84),Z4531,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1733,(R Z5473 u103 103),Z1733,Z1733⟩,⟨(R u45 Z2397 45),Z6066,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3331,Z7066,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z7505,(R u65 Z127 65)⟩,⟨Z1196,(R Z5064 u78 78),Z1196,Z1196⟩,⟨Z1956,Z5613,Z1956,Z1956⟩,⟨Z2666,Z6436,Z2666,Z2666⟩⟩,⟨⟨Z455,(R Z4147 u78 78),Z7679,Z455⟩,⟨Z1380,(R (R Z5165 u78 78) u103 103),Z1380,Z1380⟩,⟨Z2175,Z5723,Z2175,Z2175⟩,⟨Z2841,Z6681,Z2841,Z2841⟩⟩,⟨⟨Z776,Z4378,Z776,Z776⟩,⟨(R u29 Z1510 29),(R Z5290 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5858,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),Z6907,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u84 Z1039 84),Z4568,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z6118,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,Z7112,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3506,Z7233,(R u65 Z29 65)⟩,⟨Z1111,Z4615,Z1111,Z1111⟩,⟨(R u40 Z1824 40),Z5535,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2527 49),Z6186,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3773,Z7533,Z244⟩,⟨(R u84 Z1234 84),(R Z5105 u78 78),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u40 Z2032 40),Z5643,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2750,Z6488,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z519 12),(R Z4176 u78 78),Z7734,(R u12 Z519 12)⟩,⟨Z1407,Z5216,Z1407,Z1407⟩,⟨Z2211,(R Z5763 u103 103),Z2211,Z2211⟩,⟨(R u49 Z2908 49),(R Z6768 u28 28),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u84 Z920 84),Z4450,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1581 93),Z5433,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2326 109),Z5992,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3195 128),Z6975,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,Z7308,(R u65 Z62 65)⟩,⟨Z1140,(R Z4642 u103 103),Z1140,Z1140⟩,⟨Z1847,(R Z5562 u103 103),Z1847,Z1847⟩,⟨Z2575,Z6356,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z309 8),Z3866,Z7598,(R u8 Z309 8)⟩,⟨Z1307,(R Z5127 u78 78),Z1307,Z1307⟩,⟨(R u45 Z2090 45),(R Z5672 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2777,Z6550,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z567 12),Z4227,Z7819,(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),Z5243,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2237,(R Z5792 u103 103),Z2237,Z2237⟩,⟨(R u60 Z2962 60),(R Z6834 u28 28),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u84 Z969 84),Z4508,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u128 Z1650 128),Z5455,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u109 Z2360 109),Z6032,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),Z7020,(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,Z7364,(R u1 Z99 1)⟩,⟨Z1172,Z4695,Z1172,Z1172⟩,⟨(R u45 Z1873 45),Z5596,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2613 113),Z6402,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z4122 u78 78),Z7654,(R u40 (R u8 Z363 8) 40)⟩,⟨Z1353,(R (R Z5149 u78 78) u103 103),Z1353,Z1353⟩,⟨Z2156,Z5700,Z2156,Z2156⟩,⟨(R u63 Z2805 63),Z6630,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4338 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1498 93),Z5272,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z5826 u103 103),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6885,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u84 Z1027 84),Z4539,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1737,Z5477,Z1737,Z1737⟩,⟨(R u109 Z2421 109),Z6078,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3341,Z7085,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3724,Z7509,Z141⟩,⟨Z1200,(R Z5068 u78 78),Z1200,Z1200⟩,⟨Z1968,Z5619,Z1968,Z1968⟩,⟨(R Z2675 u124 124),(R Z6452 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4154 u78 78),Z7685,(R u12 Z471 12)⟩,⟨(R Z1384 u28 28),(R (R Z5170 u78 78) u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2179,(R Z5730 u103 103),Z2179,Z2179⟩,⟨Z2847,Z6713,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4390 u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1531 93),Z5296,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2305 45),Z5954,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3055 60),Z6915,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u29 Z1044 29),Z4576,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1788,Z5510,Z1788,Z1788⟩,⟨(R u113 Z2511 113),(R Z6128 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,(R Z7122 u28 28),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3464,Z7176,(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R Z4590 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1812 u103 103),Z5517,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),Z6144,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3741,(R Z7516 u28 28),(R u84 Z183 84)⟩,⟨Z1210,(R Z5091 u78 78),Z1210,Z1210⟩,⟨(R Z1973 u104 104),(R Z5626 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2714 113),Z6466,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z505,(R (R Z4160 u78 78) u103 103),(R Z7699 u28 28),Z505⟩,⟨Z1392,(R Z5178 u78 78),Z1392,Z1392⟩,⟨Z2184,Z5739,Z2184,Z2184⟩,⟨(R u40 Z2859 40),Z6721,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4403,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),Z5419,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2315 109),Z5966,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z6946,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R Z7239 u28 28),Z35⟩,⟨Z1119,(R Z4624 u103 103),Z1119,Z1119⟩,⟨(R u40 Z1829 40),Z5546,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2549 113),Z6242,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3810,Z7547,Z267⟩,⟨(R Z1251 u72 72),(R Z5110 u78 78),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u40 (R u8 Z2039 8) 40),(R Z5655 u103 103),(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨Z2757,(R Z6514 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z551,Z4195,Z7749,Z551⟩,⟨Z1412,Z5225,Z1412,Z1412⟩,⟨Z2220,Z5770,Z2220,Z2220⟩,⟨(R u113 Z2934 113),Z6796,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z926,Z4470,Z926,Z926⟩,⟨Z1606,Z5438,Z1606,Z1606⟩,⟨(R u45 Z2332 45),Z6006,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,Z6980,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7318,(R u65 Z67 65)⟩,⟨Z1146,Z4656,Z1146,Z1146⟩,⟨Z1858,Z5572,Z1858,Z1858⟩,⟨(R u49 Z2586 49),Z6366,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3876,(R Z7636 u28 28),(R Z347 u72 72)⟩,⟨Z1336,(R Z5133 u78 78),Z1336,Z1336⟩,⟨(R u109 Z2121 109),(R Z5680 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2782,Z6564,Z2782,Z2782⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4247,Z7833,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1487 93),Z5253,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2242,Z5803,Z2242,Z2242⟩,⟨Z2989,Z6842,Z2989,Z2989⟩⟩,⟨⟨Z988,Z4519,Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5462,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2384 45),Z6054,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3317,Z7039,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z7492,(R u1 Z104 1)⟩,⟨Z1184,Z4714,Z1184,Z1184⟩,⟨(R Z1920 u103 103),Z5604,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2626,Z6416,Z2626,Z2626⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4134 u78 78),Z7670,(R (R u8 Z374 8) u16 16)⟩,⟨Z1358,(R Z5155 u78 78),Z1358,Z1358⟩,⟨Z2161,Z5711,Z2161,Z2161⟩,⟨(R (R Z2834 u103 103) u127 127),Z6648,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z745 u16 16),Z4349,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),Z5279,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2269,Z5839,Z2269,Z2269⟩,⟨(R u63 Z3012 63),Z6894,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4558 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1754,(R Z5484 u103 103),Z1754,Z1754⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6092,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3395,Z7091,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z7204 u28 28),(R u65 Z22 65)⟩,⟨Z1095,Z4598,Z1095,Z1095⟩,⟨(R Z1817 u103 103),(R Z5524 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2520 113),Z6154,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z218,Z3760,Z7522,Z218⟩,⟨(R u8 Z1217 8),(R Z5095 u78 78),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u40 Z1978 40),Z5632,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2731,Z6474,Z2731,Z2731⟩⟩,⟨⟨(R Z509 u76 76),(R Z4166 u78 78),(R Z7715 u28 28),(R Z509 u76 76)⟩,⟨Z1396,(R Z5185 u78 78),Z1396,Z1396⟩,⟨Z2188,(R Z5753 u103 103),Z2188,Z2188⟩,⟨(R u128 Z2875 128),Z6734,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4408,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z5424,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2319 109),Z5978,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6952,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R Z7245 u28 28),(R u1 Z39 1)⟩,⟨Z1127,(R Z4628 u103 103),Z1127,Z1127⟩,⟨Z1833,Z5553,Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6258,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3830,Z7559,(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1281 93),(R Z5116 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 (R u8 Z2045 8) 40),Z5663,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨Z2769,(R Z6528 u28 28),Z2769,Z2769⟩⟩,⟨⟨Z557,Z4203,Z7776,Z557⟩,⟨(R u84 Z1450 84),Z5231,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2229,Z5777,Z2229,Z2229⟩,⟨(R u60 Z2947 60),Z6819,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z936,Z4486,Z936,Z936⟩,⟨(R (R Z1630 u16 16) u64 64),Z5444,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2336 45),Z6014,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6986 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,Z7339,(R u65 Z71 65)⟩,⟨Z1154,Z4667,Z1154,Z1154⟩,⟨(R Z1865 u104 104),Z5579,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2590 49),Z6380,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3880,(R Z7641 u28 28),(R (R Z351 u72 72) u103 103)⟩,⟨Z1345,(R Z5139 u78 78),Z1345,Z1345⟩,⟨Z2136,(R Z5685 u103 103),Z2136,Z2136⟩,⟨Z2786,Z6580,Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4318,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5260 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u12 Z2249 12),Z5812,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2993 u124 124),Z6850,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u84 Z1019 84),Z4526,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5468,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6060 u28 28),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3325,Z7054,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R Z7501 u28 28),(R u65 Z118 65)⟩,⟨Z1193,(R Z5060 u78 78),Z1193,Z1193⟩,⟨(R u40 Z1937 40),Z5610,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2660,Z6430,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z446 65),(R Z4143 u78 78),Z7675,(R u65 Z446 65)⟩,⟨Z1376,(R Z5160 u78 78),Z1376,Z1376⟩,⟨Z2170,(R Z5717 u103 103),Z2170,Z2170⟩,⟨(R (R Z2838 u103 103) u127 127),Z6664,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z756 80),Z4354,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1507 29),(R Z5286 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5848,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6904,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1036 84),Z4564,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1761,Z5492,Z1761,Z1761⟩,⟨(R u49 Z2495 49),Z6113,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3434,Z7108,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R Z7227 u28 28),(R u65 Z26 65)⟩,⟨Z1107,Z4604,Z1107,Z1107⟩,⟨Z1821,Z5532,Z1821,Z1821⟩,⟨(R u49 Z2524 49),Z6178,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7528,(R u65 Z232 65)⟩,⟨Z1229,(R Z5100 u78 78),Z1229,Z1229⟩,⟨Z1996,Z5638,Z1996,Z1996⟩,⟨Z2747,Z6482,Z2747,Z2747⟩⟩,⟨⟨(R u12 Z515 12),(R Z4172 u78 78),(R Z7725 u28 28),(R u12 Z515 12)⟩,⟨Z1403,Z5212,Z1403,Z1403⟩,⟨Z2199,Z5759,Z2199,Z2199⟩,⟨(R Z2889 u104 104),Z6752,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z906 u20 20),Z4436,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5429,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2323 109),(R Z5986 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6960 u28 28),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,Z7285,(R u1 Z43 1)⟩,⟨Z1137,(R Z4634 u103 103),Z1137,Z1137⟩,⟨(R u40 Z1837 40),(R Z5559 u103 103),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2557 113),Z6286,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3860,Z7575,(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1293 93),(R Z5122 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 (R u8 Z2050 8) 40),Z5667,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2774,Z6544,Z2774,Z2774⟩⟩,⟨⟨(R Z561 u76 76),Z4219,Z7785,(R Z561 u76 76)⟩,⟨(R u29 Z1470 29),Z5240,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2233,(R Z5789 u103 103),Z2233,Z2233⟩,⟨(R u60 Z2957 60),(R Z6830 u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z960 u20 20),Z4499,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5448,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2356 109),Z6022,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3305 128),Z7016,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R Z7348 u28 28),(R u1 Z90 1)⟩,⟨Z1167,Z4686,Z1167,Z1167⟩,⟨(R Z1869 u104 104),Z5592,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2604 113),Z6390,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z3884,Z7648,(R u40 (R u8 Z357 8) 40)⟩,⟨Z1349,(R Z5144 u78 78),Z1349,Z1349⟩,⟨Z2151,Z5694,Z2151,Z2151⟩,⟨(R u63 Z2801 63),Z6588,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4331,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5269 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2254 60),(R Z5821 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2997,Z6864,Z2997,Z2997⟩⟩,⟨⟨(R u84 Z1024 84),Z4534,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1734,Z5474,Z1734,Z1734⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6068,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3333,Z7082,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,Z7506,(R u65 Z128 65)⟩,⟨Z1197,(R (R Z5065 u78 78) u103 103),Z1197,Z1197⟩,⟨Z1957,Z5615,Z1957,Z1957⟩,⟨(R u84 Z2667 84),Z6440,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z459,(R Z4150 u78 78),Z7680,Z459⟩,⟨(R Z1381 u28 28),(R (R Z5166 u78 78) u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2176,(R Z5725 u103 103),Z2176,Z2176⟩,⟨(R u40 Z2843 40),Z6692,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u80 Z813 80),Z4382,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1527 93),Z5292,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2297 45),Z5864,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6910,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1040 84),Z4571,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1770,Z5499,Z1770,Z1770⟩,⟨(R u113 Z2508 113),Z6120,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,Z7113,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3527,Z7234,(R u65 Z30 65)⟩,⟨Z1112,Z4616,Z1112,Z1112⟩,⟨(R u40 Z1825 40),Z5536,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2528 49),Z6188,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3774,Z7534,Z247⟩,⟨Z1236,(R Z5106 u78 78),Z1236,Z1236⟩,⟨(R u40 Z2033 40),Z5645,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2751,(R Z6496 u28 28),Z2751,Z2751⟩⟩,⟨⟨(R u12 Z522 12),(R Z4182 u78 78),Z7735,(R u12 Z522 12)⟩,⟨Z1408,Z5217,Z1408,Z1408⟩,⟨Z2212,(R Z5764 u103 103),Z2212,Z2212⟩,⟨(R u113 Z2921 113),Z6772,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z921 84),Z4451,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1582 93),Z5434,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2328 109),Z5994,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3196 128),Z6976,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R Z7309 u28 28),(R u65 Z63 65)⟩,⟨Z1142,(R Z4643 u103 103),Z1142,Z1142⟩,⟨Z1848,(R Z5564 u103 103),Z1848,Z1848⟩,⟨(R u49 Z2576 49),(R Z6358 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3868,Z7616,(R u8 Z310 8)⟩,⟨Z1327,(R Z5128 u78 78),Z1327,Z1327⟩,⟨(R u45 Z2096 45),Z5674,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2778,Z6552,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z569 12),Z4231,Z7821,(R u12 Z569 12)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5245,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2238,(R Z5794 u103 103),Z2238,Z2238⟩,⟨Z2965,(R Z6836 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u84 Z970 84),Z4514,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5456 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2361 109),Z6036,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 (R (R Z3312 u124 124) u127 127) 128),Z7024,(R u128 (R (R Z3312 u124 124) u127 127) 128),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,Z7381,(R u1 Z100 1)⟩,⟨Z1173,Z4696,Z1173,Z1173⟩,⟨(R u45 Z1879 45),Z5598,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2614 113),Z6404,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4123 u78 78),Z7655,(R u8 Z365 8)⟩,⟨Z1354,(R Z5150 u78 78),Z1354,Z1354⟩,⟨Z2157,Z5703,Z2157,Z2157⟩,⟨(R u63 Z2807 63),Z6632,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4340 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),Z5273,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 Z2259 60),(R Z5828 u103 103),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6887,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u84 Z1028 84),Z4546,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1749,Z5479,Z1749,Z1749⟩,⟨Z2435,Z6080,Z2435,Z2435⟩,⟨Z3361,Z7086,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3733,Z7510,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1201,(R Z5069 u78 78),Z1201,Z1201⟩,⟨Z1969,Z5620,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6454,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4155 u78 78),(R Z7688 u28 28),(R u12 Z472 12)⟩,⟨(R Z1385 u28 28),(R Z5172 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2180,Z5732,Z2180,Z2180⟩,⟨(R u40 Z2850 40),Z6714,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4397,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1533 93),Z5299,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2306 45),Z5956,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3060 60),Z6920,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u29 Z1057 29),Z4582,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1789,Z5511,Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6130,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,(R Z7124 u28 28),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R Z7177 u28 28),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R Z4591 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1813 u103 103),Z5521,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),Z6146,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3756,(R Z7517 u28 28),(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1211 8),(R Z5092 u78 78),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1974 u104 104),(R Z5627 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2719 113),Z6468,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4162 u78 78),(R Z7701 u28 28),(R (R Z506 u76 76) u78 78)⟩,⟨Z1393,(R Z5179 u78 78),Z1393,Z1393⟩,⟨Z2185,Z5741,Z2185,Z2185⟩,⟨Z2867,Z6724,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4404,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z5420,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2316 109),Z5968,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z6947,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R Z7241 u28 28),(R u1 Z36 1)⟩,⟨Z1120,(R Z4625 u103 103),Z1120,Z1120⟩,⟨(R u40 Z1830 40),Z5547,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2550 113),Z6246,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z283,Z3813,Z7550,Z283⟩,⟨Z1254,(R Z5111 u78 78),Z1254,Z1254⟩,⟨(R u40 (R u8 Z2040 8) 40),Z5657,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2763,(R Z6516 u28 28),Z2763,Z2763⟩⟩,⟨⟨Z554,Z4196,Z7755,Z554⟩,⟨Z1440,(R Z5227 u103 103),Z1440,Z1440⟩,⟨Z2223,Z5772,Z2223,Z2223⟩,⟨(R u113 Z2939 113),Z6797,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z927,Z4475,Z927,Z927⟩,⟨(R (R Z1627 u16 16) u28 28),Z5439,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u45 Z2333 45),Z6008,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u63 Z3229 63),(R Z6982 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z7325,(R u65 Z68 65)⟩,⟨Z1147,Z4657,Z1147,Z1147⟩,⟨Z1859,Z5573,Z1859,Z1859⟩,⟨(R u49 Z2587 49),Z6368,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3877,(R Z7637 u28 28),(R (R Z348 u72 72) u103 103)⟩,⟨Z1341,(R Z5134 u78 78),Z1341,Z1341⟩,⟨(R u109 Z2122 109),(R Z5681 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2783,Z6574,Z2783,Z2783⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4313,Z7835,(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1488 93),Z5254,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2245 60),Z5805,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2990,Z6843,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4521 u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5464,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6056,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3318,Z7041,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,Z7494,(R u65 Z115 65)⟩,⟨Z1186,Z4715,Z1186,Z1186⟩,⟨Z1924,Z5606,Z1924,Z1924⟩,⟨Z2628,Z6424,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),(R Z4136 u78 78),Z7671,(R u65 Z434 65)⟩,⟨Z1359,(R (R Z5157 u78 78) u103 103),Z1359,Z1359⟩,⟨Z2162,Z5712,Z2162,Z2162⟩,⟨(R Z2835 u127 127),Z6654,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z747 u16 16),Z4350,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),Z5281,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2270,Z5841,Z2270,Z2270⟩,⟨(R u63 Z3018 63),Z6899,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4559 u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1755,(R Z5486 u103 103),Z1755,Z1755⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6096,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3422,Z7092,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,Z7206,(R u65 Z23 65)⟩,⟨Z1096,Z4599,Z1096,Z1096⟩,⟨Z1818,Z5526,Z1818,Z1818⟩,⟨(R u113 Z2521 113),Z6156,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,Z7524,(R u65 Z221 65)⟩,⟨(R u8 Z1221 8),(R Z5096 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u40 Z1983 40),Z5633,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2734,Z6476,Z2734,Z2734⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4167 u78 78),(R Z7716 u28 28),(R (R Z511 u76 76) u78 78)⟩,⟨Z1400,Z5208,Z1400,Z1400⟩,⟨Z2189,Z5754,Z2189,Z2189⟩,⟨(R u128 Z2877 128),Z6736,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z883,Z4414,Z883,Z883⟩,⟨(R u29 Z1565 29),Z5425,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2320 109),Z5980,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,Z6956,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R Z7246 u28 28),(R u1 Z40 1)⟩,⟨Z1128,(R Z4630 u103 103),Z1128,Z1128⟩,⟨Z1834,Z5554,Z1834,Z1834⟩,⟨(R u113 Z2554 113),Z6266,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3854,(R Z7567 u28 28),(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),(R Z5117 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 (R u8 Z2046 8) 40),(R Z5664 u103 103),(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2770,Z6534,Z2770,Z2770⟩⟩,⟨⟨Z558,Z4214,Z7777,Z558⟩,⟨(R (R Z1462 u76 76) u124 124),Z5233,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2230,Z5779,Z2230,Z2230⟩,⟨(R u60 Z2949 60),Z6820,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z954,Z4492,Z954,Z954⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5445,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2337 45),Z6016,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6987 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3618,Z7341,Z87⟩,⟨Z1155,Z4668,Z1155,Z1155⟩,⟨(R Z1866 u104 104),Z5582,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2591 49),Z6382,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3881,Z7643,(R Z352 u103 103)⟩,⟨Z1346,(R (R Z5140 u78 78) u103 103),Z1346,Z1346⟩,⟨Z2144,Z5688,Z2144,Z2144⟩,⟨Z2787,Z6582,Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4322,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),Z5261,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2250 60),(R Z5817 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2994 u124 124),Z6851,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u84 Z1020 84),Z4527,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5469,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2395 45),Z6062,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3327,Z7056,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,Z7502,(R u65 Z125 65)⟩,⟨Z1194,(R Z5061 u78 78),Z1194,Z1194⟩,⟨(R u40 Z1940 40),Z5611,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u84 Z2661 84),Z6432,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4144 u78 78),Z7676,(R u65 Z447 65)⟩,⟨Z1377,(R Z5161 u78 78),Z1377,Z1377⟩,⟨Z2171,Z5719,Z2171,Z2171⟩,⟨(R (R Z2839 u103 103) u127 127),Z6676,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z758 80),Z4362,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1508 29),(R Z5287 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5853,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6905,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u84 Z1037 84),Z4566,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1762,Z5494,Z1762,Z1762⟩,⟨(R u49 Z2505 49),Z6114,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3437,Z7109,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,Z7231,(R u65 Z27 65)⟩,⟨Z1108,Z4607,Z1108,Z1108⟩,⟨Z1822,Z5533,Z1822,Z1822⟩,⟨(R u49 Z2525 49),Z6180,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7529,(R u65 Z233 65)⟩,⟨Z1231,(R Z5103 u78 78),Z1231,Z1231⟩,⟨Z2003,Z5639,Z2003,Z2003⟩,⟨Z2748,Z6484,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z517 12),(R Z4174 u78 78),(R Z7728 u28 28),(R u12 Z517 12)⟩,⟨Z1404,Z5213,Z1404,Z1404⟩,⟨Z2209,(R Z5761 u103 103),Z2209,Z2209⟩,⟨(R u49 Z2895 49),(R Z6753 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z907 u20 20),Z4442,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5431,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2324 109),(R Z5988 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6971 u28 28),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z7290,(R u1 Z44 1)⟩,⟨Z1138,(R Z4635 u103 103),Z1138,Z1138⟩,⟨Z1838,(R Z5560 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z6352,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3861,(R Z7581 u28 28),Z300⟩,⟨(R u93 Z1299 93),(R Z5123 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,Z5668,Z2083,Z2083⟩,⟨Z2775,Z6546,Z2775,Z2775⟩⟩,⟨⟨(R Z562 u76 76),(R Z4222 u103 103),Z7789,(R Z562 u76 76)⟩,⟨(R u29 Z1473 29),Z5241,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,(R Z5790 u103 103),Z2235,Z2235⟩,⟨(R u60 Z2958 60),(R Z6832 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u84 Z967 84),Z4506,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5449,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2357 109),Z6024,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3306 128),Z7017,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7353,(R u1 Z91 1)⟩,⟨Z1169,Z4687,Z1169,Z1169⟩,⟨(R Z1870 u104 104),Z5593,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2605 113),Z6392,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3885,Z7649,(R u8 Z359 8)⟩,⟨Z1350,(R Z5146 u78 78),Z1350,Z1350⟩,⟨Z2152,Z5696,Z2152,Z2152⟩,⟨(R u63 Z2802 63),Z6592,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4334,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5270,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u12 Z2255 12),(R Z5823 u103 103),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2998 u124 124),Z6867,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u84 Z1025 84),Z4535,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1735,Z5475,Z1735,Z1735⟩,⟨(R u109 Z2409 109),Z6074,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,Z7083,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,Z7507,(R u65 Z129 65)⟩,⟨Z1198,(R Z5066 u78 78),Z1198,Z1198⟩,⟨Z1960,(R Z5617 u103 103),Z1960,Z1960⟩,⟨(R u84 Z2670 84),Z6444,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4151 u78 78),Z7682,(R u12 Z460 12)⟩,⟨(R Z1382 u28 28),(R (R Z5167 u78 78) u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2177,(R Z5726 u103 103),Z2177,Z2177⟩,⟨Z2844,Z6696,Z2844,Z2844⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4384,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1528 93),Z5293,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2298 45),Z5874,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3051 u127 127),Z6911,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u84 Z1041 84),Z4572,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1786,Z5501,Z1786,Z1786⟩,⟨(R u113 Z2509 113),Z6122,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,(R Z7119 u28 28),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3528,Z7235,(R u65 Z31 65)⟩,⟨Z1114,(R Z4621 u103 103),Z1114,Z1114⟩,⟨Z1826,Z5538,Z1826,Z1826⟩,⟨(R u49 Z2529 49),(R Z6192 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3793,Z7536,(R u8 Z261 8)⟩,⟨(R u84 Z1238 84),(R (R Z5107 u78 78) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u40 (R u8 Z2034 8) 40),Z5648,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨Z2752,(R Z6500 u28 28),Z2752,Z2752⟩⟩,⟨⟨Z531,(R Z4183 u78 78),Z7736,Z531⟩,⟨Z1409,Z5218,Z1409,Z1409⟩,⟨Z2213,(R Z5766 u103 103),Z2213,Z2213⟩,⟨(R u113 Z2927 113),Z6777,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z922 84),Z4452,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1590 93),(R Z5435 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2329,Z5996,Z2329,Z2329⟩,⟨(R u128 Z3197 128),Z6977,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,Z7310,(R u65 Z64 65)⟩,⟨Z1143,(R Z4644 u103 103),Z1143,Z1143⟩,⟨Z1852,Z5567,Z1852,Z1852⟩,⟨(R u49 Z2577 49),(R Z6360 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z320,Z3873,Z7625,Z320⟩,⟨(R Z1328 u28 28),(R Z5129 u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2110 109),Z5675,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,Z6554,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z574 12),Z4236,Z7823,(R u12 Z574 12)⟩,⟨(R u93 Z1484 93),Z5248,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2239,Z5797,Z2239,Z2239⟩,⟨Z2978,(R Z6837 u28 28),Z2978,Z2978⟩⟩,⟨⟨(R u84 Z971 84),Z4515,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5457,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u109 Z2363 109),Z6046,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),Z7025,(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,Z7390,(R u1 Z101 1)⟩,⟨Z1174,Z4702,Z1174,Z1174⟩,⟨(R u109 Z1905 109),Z5599,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),(R Z6408 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R Z4124 u78 78),Z7667,(R u40 (R u8 Z366 8) 40)⟩,⟨Z1355,(R Z5151 u78 78),Z1355,Z1355⟩,⟨Z2158,Z5708,Z2158,Z2158⟩,⟨Z2810,Z6636,Z2810,Z2810⟩⟩,⟨⟨(R Z695 u16 16),Z4342,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1500,Z5275,Z1500,Z1500⟩,⟨(R u12 Z2260 12),(R Z5830 u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6889,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u84 Z1029 84),Z4547,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1750,(R Z5481 u103 103),Z1750,Z1750⟩,⟨(R u40 Z2440 40),Z6082,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3368,Z7088,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3735,(R Z7512 u28 28),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1203,(R Z5088 u78 78),Z1203,Z1203⟩,⟨Z1970,Z5621,Z1970,Z1970⟩,⟨(R u49 Z2694 49),Z6456,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4156 u78 78),(R Z7690 u28 28),(R u12 Z475 12)⟩,⟨Z1388,(R Z5173 u78 78),Z1388,Z1388⟩,⟨Z2181,Z5733,Z2181,Z2181⟩,⟨(R u40 Z2852 40),Z6715,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4398,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),Z5301,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5958,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u60 Z3066 60),(R Z6921 u28 28),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u93 Z1070 93),Z4583,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1791,Z5512,Z1791,Z1791⟩,⟨(R u113 Z2513 113),Z6132,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,(R Z7125 u28 28),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35666 ok35666)
