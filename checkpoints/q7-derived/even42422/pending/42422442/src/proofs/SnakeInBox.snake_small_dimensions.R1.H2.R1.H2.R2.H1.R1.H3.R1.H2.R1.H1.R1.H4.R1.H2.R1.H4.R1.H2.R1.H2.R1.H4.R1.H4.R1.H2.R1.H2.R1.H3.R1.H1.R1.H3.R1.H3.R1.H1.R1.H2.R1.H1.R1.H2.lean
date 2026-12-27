import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 57349) (lf 57349)) (node (lf 130304007577741) (lf 109961632350236) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 8855392028460266979400) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 127557308317704) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 134702859493557) (lf 963880277192015912) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307530389) (lf 16107159664) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856700463) (lf 7305739397988488773654) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 810733704834072708) (lf 94568939765804) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056381) (lf 123156845821996) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 1130537656955863062) (lf 778333) (lf 778333)) (node (lf 1135041812513849524) (lf 9076689898154307928120) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 29140078370853) (lf 117653516173379) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 98964502855732) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 1130533263338471512) (lf 876645) (lf 876645)) (lf 3522833))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 97318524510351) (lf 954848891365916700) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 112158642389068) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957033566408) (lf 972874285931233292) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 112711552835717) (lf 89620667285532) (lf 112711552835717) (lf 112711552835717)) (node (lf 93694038668630720082395158) (lf 1135030259721961512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 16846028808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 202317723713644) (lf 1044931881579905060) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1543675913) (lf 12080930868) (lf 1543675913) (lf 1543675913)) (node (lf 4094009373) (lf 7527136368864564609070) (lf 4094009373) (lf 4094009373)) (node (lf 2056403) (lf 1130522264866586662) (lf 2056403) (lf 2056403)) (node (lf 135805928128694) (lf 972891882009591878) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 88859811120682653817520134) (lf 14362894422) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 8265042165009354391606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 972854491231649800) (lf 1990891) (lf 1990891)) (lf 3326245))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607917) (lf 918828887084204072) (lf 132504104607917) (lf 132504104607917)) (node (lf 61028197523471) (lf 14227767374) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 972874286065451022) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739465) (lf 107213926793256) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651925142) (lf 810742499382820908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 1130537656284774412) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175145169) (lf 114361021808678) (lf 16175145169) (lf 16175145169))) (node (node (lf 1286173) (lf 954868679756505152) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 95665967972398) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 138005219508342) (lf 14832804045) (lf 14832804045)) (lf 16980484317)) (node (node (lf 57727112241161) (lf 138549404876924) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 8265042170506912530496) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 96768029392904) (lf 6778560549) (lf 6778560549)) (lf 3359031))) (node (node (node (lf 11208417415) (lf 3211639) (lf 11208417415) (lf 11208417415)) (node (lf 31339638464533) (lf 1080962874132037672) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438002440724053245970) (lf 1008922873220038740) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104396091565) (lf 1071953478270435348) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1946329107) (lf 10939777064) (lf 1946329107) (lf 1946329107)) (node (lf 105565532897460) (lf 8855355984270085161004) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288983) (lf 1130511268542185492) (lf 6510288983) (lf 6510288983)) (node (lf 68727329415221) (lf 114362364067908) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 122058542596238) (lf 1135017070347386952) (lf 122058542596238) (lf 122058542596238)) (node (lf 12953575609) (lf 9297978767246163886132) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 1130537660042870852) (lf 1843297) (lf 1843297)) (lf 138554573062336)) (node (node (lf 8633859947400709554314) (lf 783712102304301084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 117660629778496) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986864231) (lf 134152230699016) (lf 7986864231) (lf 7986864231)) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486564) (lf 8855355975473992138780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 8265105225299742343240) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 936826797213990924) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3020005387) (lf 3539327) (lf 3020005387) (lf 3020005387)) (node (lf 134702322458773) (lf 109959619084328) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007239381) (lf 138003205521435) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826438094895) (lf 9076626829067826954262) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954862087519248516) (lf 954870335063883822) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466539) (lf 138550008840236) (lf 1466539) (lf 1466539)) (node (lf 778323) (lf 1130504672546062372) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 1071971072872398904) (lf 2023543) (lf 2023543))) (node (node (lf 99517413499013) (lf 639043) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 117659824472116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 1130533264412213352) (lf 942183) (lf 942183)) (lf 3424537))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 131403519221927) (lf 9298122869240100470812) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 8265105227498765598796) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 7969822179145682452492) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 954848888547205148) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 16912449576) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 138004682096648) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194349) (lf 7969822192339821985828) (lf 16175194349) (lf 16175194349))) (node (node (lf 5972877321) (lf 100066497511478) (lf 5972877321) (lf 5972877321)) (node (lf 12953559213) (lf 8855301942174068244526) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1130537658029604902) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 9076770970644182138950) (lf 2056315) (lf 2056315))) (node (node (lf 127005338427527) (lf 1135030262339436640) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217785703672605851654) (lf 112162400469046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1597603) (lf 1044913185854963720) (lf 1597603) (lf 1597603)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3162479) (lf 1006706695) (lf 1006706695)) (node (lf 131954281685166) (lf 1135001672419213352) (lf 131954281685166) (lf 131954281685166)) (node (lf 12322920488879339913230) (lf 14362001486) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110016824881924623630434348) (lf 8560117990604973473806) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 18253725704) (lf 112161125400616) (lf 18253725704) (lf 18253725704)) (node (lf 1515577) (lf 9297978762848117375020) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1130504671069667342) (lf 118211661586583) (lf 118211661586583)) (node (lf 8892402629997261095088) (lf 8560118003799113007142) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10478164998020038606860) (lf 12885426211) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 8265105211006091182126) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1130522266074546232) (lf 14832738461) (lf 14832738461)) (lf 14093884496544902529118)) (node (node (lf 57728185999369) (lf 900805692213231644) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964745) (lf 7822338327135587500096) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 1044925280483049480) (lf 15638241445) (lf 15638241445)) (lf 3506491))) (node (node (node (lf 73735) (lf 3342711) (lf 73735) (lf 73735)) (node (lf 93089501971846011145191444) (lf 900819985864507432) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 14228111444) (lf 16309215443) (lf 16309215443)) (node (lf 130307497500845) (lf 936856484565254164) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3557007381) (lf 878300894926897196) (lf 3557007381) (lf 3557007381)) (node (lf 12886417588) (lf 954857684640317484) (lf 12886417588) (lf 12886417588)) (node (lf 5973385289) (lf 1130531059751780372) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101522781667380) (lf 127557308907624) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 15101075613) (lf 954875284275494988) (lf 15101075613) (lf 15101075613)) (node (lf 1581245) (lf 8265006135112823734324) (lf 1581245) (lf 1581245)) (node (lf 193520556818524) (lf 1130531063107223622) (lf 193520556818524) (lf 193520556818524)) (lf 3219847)) (node (node (lf 59926403915789) (lf 6715425576528734748700) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 131954281152576) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 972878680487821320) (lf 6912794663) (lf 6912794663)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 963856087936253980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 131954818023496) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960348811304) (lf 792723703766220812) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5167620109) (lf 89620666974236) (lf 5167620109) (lf 5167620109)) (node (lf 9002839869819446395028) (lf 123151745400872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771093) (lf 137998641561608) (lf 134704738771093) (lf 134704738771093)) (node (lf 131957436268774) (lf 1044949472826425366) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12282159251) (lf 1135002774548742190) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 7896017207143898185774) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 1130531060825522212) (lf 1827037) (lf 1827037)) (node (lf 69826975162423) (lf 9076843020541638803512) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 810742502000967812) (lf 1080980471888609364) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713432342661) (lf 131953475846196) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 1130534364192292972) (lf 1925349) (lf 1925349)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3260771) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959783715651750) (lf 1008892086894460956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629901) (lf 963882478899740748) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 792723703900438542) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154239499) (lf 10469531676) (lf 3154239499) (lf 3154239499)) (node (lf 135802505339063) (lf 783720898397323308) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 1130485979237498892) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194289) (lf 972891879727890468) (lf 16175194289) (lf 16175194289))) (node (node (lf 5973155861) (lf 12215148598) (lf 5973155861) (lf 5973155861)) (node (lf 16980091061) (lf 109962840309806) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 138001864065092) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 1108004269548552280) (lf 2056435) (lf 2056435))) (node (node (lf 1035923583015338118) (lf 16107044931) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520135) (lf 8855401025763917086774) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852597349) (lf 114359141564424) (lf 7852597349) (lf 7852597349)) (lf 3391789))) (node (node (node (lf 1543626759) (lf 3342703) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 1008901980485435432) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 1135039055815114830) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057873069) (lf 8781623034677966864398) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 123156241842216) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 8265006130714777223212) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571270) (lf 1130531059349127182) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 882806693846089784) (lf 16577896691) (lf 16577896691))) (node (node (lf 12684861581) (lf 1135012667535679552) (lf 12684861581) (lf 12684861581)) (node (lf 1564847) (lf 123156980039726) (lf 1564847) (lf 1564847)) (node (lf 6510338127) (lf 1130537659237564472) (lf 6510338127) (lf 6510338127)) (lf 16980517057)) (node (node (lf 3154485291) (lf 10469310492) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 954868679756595264) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 972868784883023880) (lf 16443547845) (lf 16443547845)) (lf 3408193))) (node (node (node (lf 4899282953) (lf 3375485) (lf 4899282953) (lf 4899282953)) (node (lf 101716973740197) (lf 1135007169977434152) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 1080981566769725526) (lf 64327403610181) (lf 64327403610181)) (node (lf 8855504637150434525356) (lf 1071971070456479764) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801187861) (lf 107213927071788) (lf 46732801187861) (lf 46732801187861)) (node (lf 516147) (lf 11543363628) (lf 516147) (lf 516147)) (node (lf 119311441764553) (lf 138000521674774) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664576181) (lf 1071975470382039128) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 319523) (lf 13690830915) (lf 319523) (lf 319523)) (node (lf 1581233) (lf 109963242962996) (lf 1581233) (lf 1581233)) (node (lf 1843423) (lf 1130538759688732742) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 97318390292645) (lf 9297969746852769595420) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747652) (lf 1135012667670364224) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257831) (lf 891820483057057800) (lf 15638257831) (lf 15638257831)) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 11142328842320922066958) (lf 85770363322396) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12249124504285601103884) (lf 954875276826361932) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1080992019110461640) (lf 7969741114352389636108) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093899) (lf 864780749122306076) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772698647) (lf 1135023662652096552) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 16845766664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 131957436235950) (lf 8560036937906308562980) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14429642887) (lf 954862087988478004) (lf 14429642887) (lf 14429642887)) (node (lf 8389140541) (lf 7896026214343152943150) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 1130504672680280102) (lf 1827027) (lf 1827027)) (node (lf 135805995245751) (lf 972891881875374148) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526040113556504708) (lf 1135023665269669972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 1135006070600597556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 666609712007053320) (lf 1925351) (lf 1925351)) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 10470015004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 138552156323916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478765) (lf 792724803412082702) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5301985295) (lf 85770363232284) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 8264952087519248678956) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 1130512367516958732) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507057856689) (lf 1098992669294493732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1261056277933637640) (lf 918841539252813888) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1564735) (lf 112161863598126) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 138004279984232) (lf 8389369885) (lf 8389369885)) (lf 14020088513050675347548)) (node (node (lf 22542605918217) (lf 16913031292) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 131953610063926) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693637) (lf 114359275798536) (lf 7315693637) (lf 7315693637)) (lf 3522863))) (node (node (node (lf 4765048839) (lf 3195253) (lf 4765048839) (lf 4765048839)) (node (lf 16308953267) (lf 98961281417256) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430988) (lf 138546921832526) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104396091621) (lf 7969669061156398088212) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 1335336) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 7822320301741961707564) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061472918) (lf 1130493676355878932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16309182643) (lf 1044936280431722552) (lf 16309182643) (lf 16309182643))) (node (node (lf 1564823) (lf 109956397858883) (lf 1564823) (lf 1564823)) (node (lf 1441187619047702584) (lf 138550143057966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523604047) (lf 1130522266879852612) (lf 8523604047) (lf 8523604047)) (lf 16913400000)) (node (node (lf 11611234443) (lf 8264916049926136627228) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 1135012667535769664) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 13960085512) (lf 7449944167) (lf 7449944167)) (lf 3522881))) (node (node (node (lf 11476770955) (lf 3473789) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 105561572507688) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 131956428636256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856897103) (lf 114361021677590) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 99516339626117) (lf 1080971124496269356) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558540946620442) (lf 116559775957036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866687700) (lf 1130522263792844822) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104664330421) (lf 8560172056890246201400) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1368227) (lf 112158642372675) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 9298077846437966217268) (lf 614467) (lf 614467)) (node (lf 15101272273) (lf 138004682899566) (lf 15101272273) (lf 15101272273)) (lf 3547567)) (node (node (lf 103915728511141) (lf 100066027552796) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 1080973869248528456) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 114362497417224) (lf 16577781959) (lf 16577781959)) (lf 3457357))))) (node (node (node (node (node (lf 286725) (lf 3162451) (lf 286725) (lf 286725)) (node (lf 130304812884133) (lf 900805695837372444) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 116561655005256) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227529) (lf 129756331606024) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 909820592747806859) (lf 3441023) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973625493) (lf 1080973869248479272) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 16912466044) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826438324303) (lf 936849887629606934) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954848892909928580) (lf 107213927465004) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564851) (lf 1008900882987483180) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 1130538756467507222) (lf 761939) (lf 761939)) (node (lf 1103514964915290292) (lf 972891881070067768) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88253503491431971867082756) (lf 123156241842254) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 8265096207105371308084) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 1130534362850115672) (lf 942181) (lf 942181)) (lf 3424531))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 131403519221931) (lf 8265105201110486532124) (lf 131403519221931) (lf 131403519221931)) (node (lf 112713566560397) (lf 116561923440716) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 1044931879969292300) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552966797) (lf 85767142006812) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 123153758814248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834291348) (lf 138003205521416) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 202317723713640) (lf 1071953479344177188) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 3825393685) (lf 12080144436) (lf 3825393685) (lf 3825393685)) (node (lf 8389107757) (lf 864786791201767470) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 1130531060959739942) (lf 2056395) (lf 2056395)) (node (lf 1112522164304265398) (lf 1044949476047650886) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88859811120685952352403462) (lf 15033720928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 109963377180726) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 738668406630367240) (lf 1925315) (lf 1925315)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 105564995961004) (lf 954857684640038952) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322920488879339946054) (lf 1135023662652096590) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 110016824881924623630630988) (lf 1044931880103510030) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 149534520999944) (lf 105564055535656) (lf 149534520999944) (lf 149534520999944)) (node (lf 9076626847213796245654) (lf 7527091331768779194412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 1130538755796418572) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175145137) (lf 972874287676063782) (lf 16175145137) (lf 16175145137))) (node (node (lf 10478020865789331144716) (lf 954870336271843392) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341879) (lf 116559910174766) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 1130511270958104632) (lf 16980353237) (lf 16980353237)) (lf 9335178535360133824700)) (node (node (lf 31338833158153) (lf 138551552360572) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 109964048269376) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 828752495148040200) (lf 15906709733) (lf 15906709733)) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864357) (lf 12080021544) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 131955623329876) (lf 14430150867) (lf 14430150867)) (node (lf 132507057627309) (lf 936849887495389204) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704425491) (lf 13087260712) (lf 5704425491) (lf 5704425491)) (node (lf 105565532897460) (lf 112161729380396) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401673) (lf 1130512368053829652) (lf 5973401673) (lf 5973401673)) (node (lf 64329148440629) (lf 114362498285638) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1581213) (lf 109964250038344) (lf 1581213) (lf 1581213)) (node (lf 12953575609) (lf 819754096684089396) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348696) (lf 1130538759554515012) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162371)) (node (node (lf 1417261) (lf 7895990175650529263644) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 963875881829974080) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927751) (lf 882806686598234120) (lf 7449927751) (lf 7449927751)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 112160655638556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710789) (lf 117661166649416) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040680) (lf 5534689831825006821388) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5167489035) (lf 112161125400643) (lf 5167489035) (lf 5167489035)) (node (lf 6936804533563976614036) (lf 954875276826345512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237781) (lf 138005084799003) (lf 121510599237781) (lf 121510599237781)) (node (lf 110620845065368920025317422) (lf 936856484699471894) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 11543756844) (lf 2056371) (lf 2056371)) (node (lf 778315) (lf 1130512369127571492) (lf 778315) (lf 778315)) (node (lf 69826975260759) (lf 1098992670636671032) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229502117) (lf 1597518) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 963869284760207412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942147) (lf 1130534363923857512) (lf 942147) (lf 942147)) (lf 3490073))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 963856090620674076) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 8855401037858544992332) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 1062963870664851468) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828892453707914) (lf 1080949679992627228) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802102669491) (lf 1032232) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254295) (lf 138005084798984) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194345) (lf 8560118002699601379364) (lf 16175194345) (lf 16175194345))) (node (node (lf 5973155863) (lf 100060793167926) (lf 5973155863) (lf 5973155863)) (node (lf 16980123837) (lf 105564793733166) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 101166881374235) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 8707908146763358076998) (lf 1024123) (lf 1024123))) (node (node (lf 127005875298439) (lf 123156242088032) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 9298077847537477845046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 675621309442588680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247))) (node (node (node (lf 1543577607) (lf 3244399) (lf 1543577607) (lf 1543577607)) (node (lf 131954281685164) (lf 819750793317302312) (lf 131954281685164) (lf 131954281685164)) (node (lf 123709085556937) (lf 117656200593486) (lf 123709085556937) (lf 123709085556937)) (node (lf 110016824881924623227781164) (lf 8781532962685419290638) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 18253709320) (lf 112163272884264) (lf 18253709320) (lf 18253709320)) (node (lf 35737953558581) (lf 819749698637578284) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 1130512367651176462) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 9076626837863919976486) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537312397) (lf 12886237248) (lf 10537312397) (lf 10537312397)) (node (lf 1581247) (lf 8855401021365870575662) (lf 1581247) (lf 1581247)) (node (lf 16980353181) (lf 1130531062167699512) (lf 16980353181) (lf 16980353181)) (lf 14093884496544902398014)) (node (node (lf 10920724715757726105608) (lf 954848888546983964) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729259986953) (lf 112163071557696) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 96768163627016) (lf 16443613413) (lf 16443613413)) (lf 3522875))) (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (node (lf 93091568025198314593337380) (lf 1008906378532012072) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1135023662786642004) (lf 14430134419) (lf 14430134419)) (node (lf 139104127393965) (lf 936857584076898324) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704491029) (lf 864785697394393132) (lf 5704491029) (lf 5704491029)) (node (lf 516157) (lf 963864884029276204) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 1130533258775068692) (lf 6510288969) (lf 6510288969)) (node (lf 13724904574675183108148) (lf 130855843790958) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15033958556) (lf 1008918477656555596) (lf 15033958556) (lf 15033958556)) (node (lf 12953526449) (lf 105565196386356) (lf 12953526449) (lf 12953526449)) (node (lf 193520556818520) (lf 1130533262130511942) (lf 193520556818520) (lf 193520556818520)) (lf 3293443)) (node (node (lf 11068316684945203691532) (lf 8264952078723155656732) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668971721) (lf 1080969472141819968) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 1044936275599491080) (lf 16040927463) (lf 16040927463)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 1080949679992717340) (lf 1433647) (lf 1433647)) (node (lf 12249052438445024641036) (lf 9298239987019668127816) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13282160193960214593576) (lf 936838891842076684) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5167751181) (lf 774708756574732316) (lf 5167751181) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 639016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 137998775795720) (lf 134705007206597) (lf 134705007206597)) (node (lf 1080995317913796782) (lf 792724804888477732) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14429642899) (lf 95668451393582) (lf 14429642899) (lf 14429642899)) (node (lf 4362575925) (lf 98967723868206) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 1130534359360454692) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 936857587298123844) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1026919682631049378) (lf 14228414548) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 1080962875072053300) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1130537662727225452) (lf 1990885) (lf 1990885)) (lf 3473693))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 8781442908838841073806) (lf 131951865233436) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 123158993305676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 6789140487533087719438) (lf 1941613) (lf 1941613))) (node (node (lf 5301723147) (lf 13087506460) (lf 5301723147) (lf 5301723147)) (node (lf 101717107859607) (lf 7895990184446622285868) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 1130494775330652172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507191877809) (lf 1044949473765949476) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5973155849) (lf 13087719478) (lf 5973155849) (lf 5973155849)) (node (lf 12684992669) (lf 9298059828740921819182) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 138001998282822) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 1062977069367787624) (lf 2056427) (lf 2056427))) (node (node (lf 1035927981061849222) (lf 16107724912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 963870384271835190) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258181) (lf 972858889278226440) (lf 7047258181) (lf 7047258181)) (lf 3457325))) (node (node (node (lf 4764852231) (lf 3408241) (lf 4764852231) (lf 4764852231)) (node (lf 12148170899) (lf 11677319208) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069898653896) (lf 131949851967566) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127639757) (lf 792716007721582612) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013707411) (lf 123158389325864) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 105564659515436) (lf 4362543159) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 1130537656418992142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662547) (lf 891813893100847160) (lf 16443662547) (lf 16443662547))) (node (node (lf 14832345229) (lf 105564056043584) (lf 14832345229) (lf 14832345229)) (node (lf 1581121) (lf 1008901982499110958) (lf 1581121) (lf 1581121)) (node (lf 8523620447) (lf 1130538758749208632) (lf 8523620447) (lf 8523620447)) (lf 16980385985)) (node (node (lf 3020251147) (lf 1134992876326158364) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745161) (lf 1008911876090347584) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 1044926379994693640) (lf 16443547813) (lf 16443547813)) (lf 3440961))) (node (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 101716973740181) (lf 105558351282216) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 138552827412566) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298226494919463764140) (lf 936838892513165334) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626131) (lf 954857689941966892) (lf 99516339626131) (lf 99516339626131)) (node (lf 516139) (lf 1135001672419491884) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 1130504671606538262) (lf 123709622509769) (lf 123709622509769)) (node (lf 134706483601589) (lf 1108004267401068632) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 352291) (lf 13691805772) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 7896125296833490157620) (lf 1597507) (lf 1597507)) (node (lf 15101305049) (lf 138003206504536) (lf 15101305049) (lf 15101305049)) (lf 3416479)) (node (node (lf 97318390292621) (lf 810733703289798684) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044953874296258756) (lf 7822338331533634011208) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577847527) (lf 114362363183112) (lf 16577847527) (lf 16577847527)) (lf 3162443)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 8265096193911231774748) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082885) (lf 963882476215320652) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957033582820) (lf 828759097855115276) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112711552835723) (lf 864776894858919964) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508519) (lf 14362001448) (lf 65424767508519) (lf 65424767508519)) (node (lf 8117540287063797563540) (lf 138001057775624) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 131407344877742) (lf 828759099465728036) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14429905047) (lf 954870335466537012) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 8264961095818015064110) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 1130511269750145062) (lf 1827019) (lf 1827019)) (node (lf 135805189939383) (lf 1044949475913433156) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368103) (lf 1135023667417153620) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 7527136373262611120182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 675616911396012040) (lf 1990887) (lf 1990887)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3260777) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783085) (lf 1134992876461064220) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 13691240524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 7969741115451901263886) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222795) (lf 107212853723164) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 8855247897879028072492) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 138002669076492) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175177937) (lf 1107999868549251108) (lf 16175177937) (lf 16175177937))) (node (node (lf 1261056277933621256) (lf 105564055650368) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362592311) (lf 9298077843139431333934) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 138004548419692) (lf 15101305045) (lf 15101305045)) (lf 14020088513050675216444)) (node (node (lf 57727112241189) (lf 1335422) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 138550679928886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 972859988789870600) (lf 7315693605) (lf 7315693605)) (lf 3375413))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (node (lf 16308920467) (lf 954862082686615592) (lf 16308920467) (lf 16308920467)) (node (lf 131956429430984) (lf 117661971955796) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057823949) (lf 936838892378947604) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161436819) (lf 548904) (lf 14161436819) (lf 14161436819)) (node (lf 3825639465) (lf 109962706092076) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 1130494775867523092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 1062950678941237304) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1826967) (lf 1080973874818842696) (lf 1826967) (lf 1826967)) (node (lf 175926223028284) (lf 11677974574) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321431) (lf 1130531062973005892) (lf 15101321431) (lf 15101321431)) (lf 16913268928)) (node (node (lf 15772000427) (lf 94568469331996) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125765) (lf 105561572622400) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986815079) (lf 118759067680776) (lf 7986815079) (lf 7986815079)) (lf 3547567))) (node (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 918844280247222312) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974708232082422267924) (lf 138553498501216) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856897071) (lf 972874286602321942) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525670533) (lf 11544059948) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564861) (lf 954857687458938924) (lf 1564861) (lf 1564861)) (node (lf 119311374647496) (lf 1130531059885998102) (lf 119311374647496) (lf 119311374647496)) (node (lf 134705544077493) (lf 936857586492817464) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1400995) (lf 112163273293900) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 963869282075787316) (lf 680003) (lf 680003)) (node (lf 1843417) (lf 138005085552756) (lf 1843417) (lf 1843417)) (lf 3408145)) (node (node (lf 97318390243469) (lf 9297978754052024352796) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 13422411848) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 972886377069330440) (lf 16577781927) (lf 16577781927)) (lf 3490125))))) (node (node (node (node (node (lf 548871) (lf 3375445) (lf 548871) (lf 548871)) (node (lf 130303739076749) (lf 7896125283639350624284) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 9298113886230101524552) (lf 15772246155) (lf 15772246155)) (node (lf 57731139051561) (lf 130855843250184) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 13422362664) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 137998641618964) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438324271) (lf 7969822184643240591382) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954862087519248530) (lf 864786796906020910) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564843) (lf 131952938975276) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 1130494776941264932) (lf 761931) (lf 761931)) (node (lf 9298262528114529304756) (lf 1044949475108126776) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88255274378863047984037892) (lf 639011) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 116560312827956) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 1130537661385048152) (lf 827459) (lf 827459)) (lf 3375385))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 8855401011470265925660) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886871693) (lf 9298113888429124780108) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 1107982274752593932) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 107212853329948) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104703966975552176150) (lf 16107044904) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 138004279394312) (lf 1761367) (lf 1761367)) (node (lf 202317723697256) (lf 1098975077108449316) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 5972877333) (lf 13087703092) (lf 5972877333) (lf 5972877333)) (node (lf 8389107741) (lf 7822284274044454305838) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967398977738) (lf 1130533259983028262) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 135805122822326) (lf 1062963874557165638) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100617059360903) (lf 15033172035) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 900819989488533558) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 96766552817672) (lf 1990851) (lf 1990851)) (lf 3211559))) (node (node (node (lf 882795696851353733) (lf 3244397) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1080969475564880044) (lf 1008900880973791272) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12322848423038629232654) (lf 116556688949326) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 110016824881924623630630956) (lf 936849887092736014) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 149534520999944) (lf 109955994943523) (lf 149534520999944) (lf 149534520999944)) (node (lf 9076653869361651826838) (lf 8264961094718503436332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 1130494775464869902) (lf 135804250415255) (lf 135804250415255)) (node (lf 132506789224625) (lf 1044931881714122790) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10478164980977407000588) (lf 963877535526600768) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341871) (lf 9298113871936450363438) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 1130512370469748792) (lf 14832803997) (lf 14832803997)) (lf 69826975227999)) (node (node (lf 57728185999397) (lf 810733698323644444) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 900825487046672448) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 114360215437320) (lf 16443580645) (lf 16443580645)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3277175) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 1135006070465789992) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 1080980467258097748) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590605) (lf 7969822183543728963604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29139004465171) (lf 783720904101576748) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416630964) (lf 9298077842039919706156) (lf 12416630964) (lf 12416630964)) (node (lf 53332287332425) (lf 138002669142036) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329169461) (lf 972886382975057990) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1843357) (lf 112155421147203) (lf 1843357) (lf 1843357)) (node (lf 12953575601) (lf 7527136372163099492404) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348696) (lf 138002669551686) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3187075)) (node (node (lf 59926403964965) (lf 95667980976156) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013061) (lf 123158187999296) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798663) (lf 891813885987192840) (lf 7986798663) (lf 7986798663)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 9298077833243826683932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 123158724870216) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807456308923179341512744) (lf 7969660049559096819724) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3020005381) (lf 116561319460899) (lf 3020005381) (lf 3020005381)) (node (lf 9002857885867424759972) (lf 1008918473160097832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771141) (lf 137998104625160) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192090799) (lf 936857584211116054) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838659603) (lf 11678277678) (lf 5838659603) (lf 5838659603)) (node (lf 2056363) (lf 1135001672554086444) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 138002669273124) (lf 680011) (lf 680011)) (node (lf 69826975260727) (lf 1107999869891428408) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125905692565637) (lf 138549404860494) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 123157382692916) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 1130537662458789992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 123155772080156) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 117661435084876) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 1071971069919608844) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828892453707908) (lf 1080971123422527516) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015777091751) (lf 138546921832488) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426781003847) (lf 138005219033096) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507192074417) (lf 936856485638996004) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825377289) (lf 954870335600754742) (lf 3825377289) (lf 3825377289)) (node (lf 12685058221) (lf 9298023799943902789678) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 101166881923128) (lf 6510321693) (lf 6510321693)) (node (lf 1040507) (lf 1044953874765250648) (lf 1040507) (lf 1040507))) (node (node (lf 819750800901554310) (lf 16107044899) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 954863182198456374) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 96766955520008) (lf 1876069) (lf 1876069)) (lf 3457321))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 864786790262095912) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 15033172046) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104396091627) (lf 972891878251495438) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 10939383848) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 7527136367765052981292) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976533143) (lf 138002669092878) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852679219) (lf 972891879862108198) (lf 7852679219) (lf 7852679219))) (node (node (lf 12684861589) (lf 12885450816) (lf 12684861589) (lf 12684861589)) (node (lf 12819292335) (lf 117659421818926) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1130533261190987832) (lf 1826911) (lf 1826911)) (lf 14093884496544365527102)) (node (node (lf 10920940896786378440712) (lf 963856087935942684) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57730333745221) (lf 9298077853035035983936) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 828753594659684360) (lf 15906676933) (lf 15906676933)) (lf 3350935))) (node (node (node (lf 335881) (lf 3187075) (lf 335881) (lf 335881)) (node (lf 93091568025198314593337364) (lf 1080963973643681832) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 123159664394326) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167116) (lf 972891878654148628) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5704687637) (lf 900827139401121836) (lf 5704687637) (lf 5704687637)) (node (lf 499755) (lf 1008900880974069804) (lf 499755) (lf 499755)) (node (lf 12691792317210438565960) (lf 1130534358286712852) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13724936101521842143284) (lf 1044953872617767000) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1335331) (lf 1008918479804039244) (lf 1335331) (lf 1335331)) (node (lf 12953526449) (lf 864790092957876276) (lf 12953526449) (lf 12953526449)) (node (lf 193520556802136) (lf 1130534361642156102) (lf 193520556802136) (lf 193520556802136)) (lf 3318163)) (node (node (lf 11068532865973856059428) (lf 8855247889082935050268) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560262142083443769540) (lf 138551351017536) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 1098979471933243400) (lf 16577798375) (lf 16577798375)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 10469621788) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124496039062568972) (lf 138551887888456) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789404873) (lf 792724803277864972) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217805837) (lf 783715955829489692) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 1080980466318344232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 137999715434504) (lf 121510330671253) (lf 121510330671253)) (node (lf 1080995317913796782) (lf 6789149506826970382372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782145171) (lf 918833290969448500) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575917) (lf 7527091332868290822190) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 1130537657895387172) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386390070) (lf 7969885260326791331908) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1026915284114751620) (lf 14227767363) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 138550545711156) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1130537662861443182) (lf 1876163) (lf 1876163)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715651726) (lf 1080949680932519964) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 131955086458956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930667) (lf 936838891976294414) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154239495) (lf 1134992876326379548) (lf 3154239495) (lf 3154239495)) (node (lf 135802102669479) (lf 95669054717996) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 138000521592844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177961) (lf 1062963872275464228) (lf 16175177961) (lf 16175177961))) (node (node (lf 1261038683465875464) (lf 918839888039215168) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 16980091053) (lf 7822338317239982850094) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 16846028976) (lf 8389369933) (lf 8389369933)) (lf 2072701)) (node (node (lf 8486322024707295297670) (lf 16912769148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 123157516910646) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258149) (lf 96767089754120) (lf 7047258149) (lf 7047258149)) (lf 3359023))) (node (node (node (lf 2617434119) (lf 3457393) (lf 2617434119) (lf 2617434119)) (node (lf 16308936883) (lf 819754091852234792) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 16912449614) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127639725) (lf 6789077440436839301140) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161191059) (lf 131948911853603) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 864785694911365164) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 1130538755930636302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 114361558761528) (lf 16443662515) (lf 16443662515))) (node (node (lf 990895282651824268) (lf 105561572532288) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1441187619047702584) (lf 131953073193006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054863) (lf 1130512371275055172) (lf 6376054863) (lf 6376054863)) (lf 16175079617)) (node (node (lf 90068884478223274941366282) (lf 85770363011100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101460469257547055112) (lf 1080969471202017344) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15369543845) (lf 101166881374216) (lf 15369543845) (lf 15369543845)) (lf 3473729))) (node (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025331) (lf 1008911876090232872) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 14362329174) (lf 64327135043605) (lf 64327135043605)) (node (lf 1957999) (lf 828759098526203926) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 954870334929666092) (lf 117108525670547) (lf 117108525670547)) (node (lf 516123) (lf 94566456344620) (lf 516123) (lf 516123)) (node (lf 123709622493385) (lf 1130511268676403222) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664461525) (lf 7305793459875714990136) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 417827) (lf 1135019267223158860) (lf 417827) (lf 417827)) (node (lf 565315) (lf 8855355988668131672116) (lf 565315) (lf 565315)) (node (lf 1843421) (lf 138004280246376) (lf 1843421) (lf 1843421)) (lf 3482023)) (node (node (lf 95119232770189) (lf 7527091322972686172188) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874766045382) (lf 112163608428616) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040911047) (lf 972885277557686280) (lf 16040911047) (lf 16040911047)) (lf 3375437)))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594819598) (lf 116558702215196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323595) (lf 13690847308) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108541542600) (lf 891809492638416908) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049477) (lf 900827138327379996) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508503) (lf 1080987063388209192) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 138001863180296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974385) (lf 114361021792292) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145159) (lf 1008905283517022260) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074909) (lf 100067235512366) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 1130512369261789222) (lf 2056415) (lf 2056415)) (node (lf 135805928259798) (lf 1062963874422947908) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 30239724216359) (lf 14362632278) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 8265006136212335362102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 96766418583560) (lf 1892547) (lf 1892547)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 132503030849709) (lf 810742494416699432) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898083468) (lf 963886874261880910) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 828759097989333006) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222791) (lf 94560953106467) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 98967589650476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 1130522263121756172) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175177905) (lf 828759099599945766) (lf 16175177905) (lf 16175177905))) (node (node (lf 237595) (lf 105558351306816) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 963865983540903982) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 138004682637422) (lf 15101305037) (lf 15101305037)) (lf 14020088513050138345532)) (node (node (lf 31338833174537) (lf 1032259) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 12214845494) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 1107967979624251400) (lf 7852564549) (lf 7852564549)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 963869282075574312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 963886876946251860) (lf 1728595) (lf 1728595)) (node (lf 132507057823917) (lf 828759098391986196) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 945853788350218387) (lf 138549404860456) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543145) (lf 7822338316140471222316) (lf 4362543145) (lf 4362543145)) (node (lf 1777753) (lf 138000521658388) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 1098979475960266808) (lf 2007157) (lf 2007157))) (node (node (lf 1564815) (lf 13422362691) (lf 1564815) (lf 1564815)) (node (lf 175926223028280) (lf 1135002772065714222) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 1130533261996294212) (lf 1843423) (lf 1843423)) (lf 138554573062336)) (node (node (lf 11745452171) (lf 774704906270769180) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 116561118134336) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 127555160834056) (lf 7047274567) (lf 7047274567)) (lf 3178821))) (node (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 109956397858856) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400518164) (lf 15033417824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826572574799) (lf 1098975076168925206) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136348821) (lf 13087637548) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548467) (lf 117659287601196) (lf 1548467) (lf 1548467)) (node (lf 123159866687688) (lf 1130533258909286422) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041812513980628) (lf 7969885253729721565240) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1466531) (lf 116553870327843) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 1008905279020580916) (lf 1614019) (lf 1614019)) (node (lf 1843409) (lf 138005219770486) (lf 1843409) (lf 1843409)) (lf 3457297)) (node (node (lf 130304007577765) (lf 7527136358968959959068) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996939) (lf 109959619133512) (lf 5167996939) (lf 5167996939)) (node (lf 15503777959) (lf 1044943972181000200) (lf 15503777959) (lf 15503777959)) (lf 3359055))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 8265060165114212745244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053954476615417994) (lf 954873080621727816) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129453998121) (lf 1044953867785797640) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1946263563) (lf 3506559) (lf 1946263563) (lf 1946263563)) (node (lf 134702591025301) (lf 1135017065582231592) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237829) (lf 16846028827) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438291503) (lf 9002839852772854530070) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087049461892) (lf 918829992434565166) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056383) (lf 1080958477025542188) (lf 2056383) (lf 2056383)) (node (lf 761883) (lf 138000521789476) (lf 761883) (lf 761883)) (node (lf 1135041811574325428) (lf 1062963873617641528) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 88255274414891845003001860) (lf 1335374) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 8855401024664405458996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 827427) (lf 1130538760896692312) (lf 827427) (lf 827427)) (lf 3408153))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 117658213859356) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 954875279644983372) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 936849886958518284) (lf 15906726091) (lf 15906726091))) (node (node (lf 918820095354028164) (lf 954852741669879836) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407757334) (lf 1135039055815114792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 138004547862536) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107241) (lf 936849888569131044) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825393673) (lf 878307492667850806) (lf 3825393673) (lf 3825393673)) (node (lf 12953559221) (lf 8265006131814288850990) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 1130534359494672422) (lf 6510321749) (lf 6510321749)) (node (lf 1112522164304265398) (lf 8560262136579375169606) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 127005875364007) (lf 15033983072) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630151012359) (lf 8855355989767643299894) (lf 56630151012359) (lf 56630151012359)) (node (lf 1990819) (lf 828740400519954440) (lf 1990819) (lf 1990819)) (lf 3260711))) (node (node (node (lf 1105927) (lf 3260781) (lf 1105927) (lf 1105927)) (node (lf 1080969475564880044) (lf 11543085096) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12322920488879339945998) (lf 1080981565829988430) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110016382146554406048989228) (lf 7969822180245194080270) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 18253725708) (lf 112155286634531) (lf 18253725708) (lf 18253725708)) (node (lf 9076653868811560468630) (lf 100067101294636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 138000521609230) (lf 135804116164807) (lf 135804116164807)) (node (lf 16174948529) (lf 1098975077242667046) (lf 16174948529) (lf 16174948529))) (node (node (lf 10478164998020038606868) (lf 1008911880586788928) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 954858786970566702) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 138002669436984) (lf 16980353229) (lf 16980353229)) (lf 69826975227967)) (node (node (lf 57727112224777) (lf 819740897712603164) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 918839882334961728) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 972867685371379720) (lf 15638241477) (lf 15638241477)) (lf 3391803))) (node (node (node (lf 891803995751956615) (lf 3309943) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 64324987297813) (lf 98964502642728) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 138552693194836) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590573) (lf 9002839851673342902292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1946329093) (lf 810742501865848876) (lf 1946329093) (lf 1946329093)) (node (lf 12886417590) (lf 918828890439909420) (lf 12886417590) (lf 12886417590)) (node (lf 6510288981) (lf 1130522263658627092) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781798484) (lf 118761215885400) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1843393) (lf 112163272900684) (lf 1843393) (lf 1843393)) (node (lf 1581247) (lf 864790089736650804) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348696) (lf 1130522267014070342) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195139)) (node (node (lf 59927477723173) (lf 783712105525526556) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035269) (lf 1008911878103760960) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 114361557778440) (lf 7986798631) (lf 7986798631)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 918820094346887196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59929625468997) (lf 1008916276150272072) (lf 59929625468997) (lf 59929625468997)) (node (lf 13282128667113555558440) (lf 7969669056758351577100) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3020136461) (lf 1335363) (lf 3020136461) (lf 3020136461)) (node (lf 9002857885867424759956) (lf 13690830888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307415701) (lf 137998238859272) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192058031) (lf 972891878788366358) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838921751) (lf 13087653934) (lf 5838921751) (lf 5838921751)) (node (lf 1126004373065187498) (lf 7084360467899201519662) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 104576584825608356753915930) (lf 1130522264732368932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975162455) (lf 9076770962947600744504) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 125906229436549) (lf 10939777102) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 1008905281033994292) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 1130538761970434152) (lf 1892581) (lf 1892581)) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 7010555477762724118670) (lf 9298167905236374257692) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 9298122895628379537484) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 792716007318929422) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 10940022812) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 7084333445201925619756) (lf 105015777091735) (lf 105015777091735)) (node (lf 65427317907527) (lf 1130481581190922252) (lf 65427317907527) (lf 65427317907527)) (node (lf 16175194321) (lf 936857585150640164) (lf 16175194321) (lf 16175194321))) (node (node (lf 5972860937) (lf 1008906383028650038) (lf 5972860937) (lf 5972860937)) (node (lf 12685058205) (lf 864786794422992942) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 138001058758712) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 1071975472529522776) (lf 2072827) (lf 2072827))) (node (node (lf 1035927981531652258) (lf 16107462768) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 1008906378532208694) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 828743699054886920) (lf 7315726437) (lf 7315726437)) (lf 3162411))) (node (node (node (lf 4764803079) (lf 3309935) (lf 4764803079) (lf 4764803079)) (node (lf 3691421747) (lf 900815587817930792) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353741) (lf 16107044942) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057873101) (lf 1062963870799069198) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 82814444134824463330082835) (lf 116561319460904) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825655861) (lf 864785691690139692) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 1130522263255973902) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896947) (lf 1044949473900167206) (lf 7986896947) (lf 7986896947))) (node (node (lf 14832345237) (lf 13087801408) (lf 14832345237) (lf 14832345237)) (node (lf 1564855) (lf 963865986225324078) (lf 1564855) (lf 1564855)) (node (lf 6510338135) (lf 1130534360702631992) (lf 6510338135) (lf 6510338135)) (lf 16980517089)) (node (node (lf 1400875) (lf 1008892084880736284) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 918839885556187200) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 114360349671432) (lf 15906676901) (lf 15906676901)) (lf 3375425))) (node (node (node (lf 598025) (lf 3219847) (lf 598025) (lf 598025)) (node (lf 93091568025198314593222676) (lf 12214255656) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 131955757547606) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167084) (lf 1044949472692207636) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 29139004465157) (lf 918828892922937388) (lf 29139004465157) (lf 29139004465157)) (node (lf 499739) (lf 1080958476085739564) (lf 499739) (lf 499739)) (node (lf 123709622509781) (lf 1130537656821645332) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664576213) (lf 1062968271127281752) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 303139) (lf 1080976068271767619) (lf 303139) (lf 303139)) (node (lf 1581241) (lf 8265042163909842763828) (lf 1581241) (lf 1581241)) (node (lf 15101321425) (lf 1130537660177088582) (lf 15101321425) (lf 15101321425)) (lf 3326211)) (node (node (lf 11068532865973856059404) (lf 98966515908636) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 972891882211819716) (lf 12885934144) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15638257863) (lf 1107986671322202120) (lf 15638257863) (lf 15638257863)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 11142112669538808283150) (lf 1134992876326469660) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249124504285601153036) (lf 13422805064) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132506789388489) (lf 936839991353720844) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293049483) (lf 810737553593761820) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 14227767336) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 137999849668616) (lf 134704470204565) (lf 134704470204565)) (node (lf 131957436268718) (lf 936839992964333604) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 12282159239) (lf 98961281417251) (lf 12282159239) (lf 12282159239)) (node (lf 4362575901) (lf 819750794927980590) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 138000521805862) (lf 2056413) (lf 2056413)) (node (lf 13798700558169410289718) (lf 8560181070686570725444) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1026919682161262724) (lf 14228676692) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 12080627764) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1130538762373087342) (lf 1876131) (lf 1876131)) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715618958) (lf 138548935098396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 9298239989218691383372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478797) (lf 8560027918612425900046) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5301723143) (lf 89620667678748) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669463) (lf 783720901618548780) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 1130504670935449612) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856721) (lf 1071971071530221604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261056277933637652) (lf 918839882200670272) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 16980091037) (lf 7896125293534955274286) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 138003206242392) (lf 6241755165) (lf 6241755165)) (lf 68727329366077)) (node (node (lf 31338833174565) (lf 16912449603) (lf 31338833174565) (lf 31338833174565)) (node (lf 963880284776317062) (lf 1008906380545622070) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852630117) (lf 828744798566531080) (lf 7852630117) (lf 7852630117)) (lf 3457327))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (node (lf 12282388627) (lf 918833285130780712) (lf 12282388627) (lf 12282388627)) (node (lf 131955422757064) (lf 1032270) (lf 131955422757064) (lf 131955422757064)) (node (lf 130307900154029) (lf 936831195797438484) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 131948912074792) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 900814488709169196) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076770979996205891734) (lf 1130485979774369812) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880275) (lf 972878686393663544) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237135) (lf 918844288233209928) (lf 1237135) (lf 1237135)) (node (lf 1441187619047702584) (lf 1080959576537169966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523604055) (lf 138002669535300) (lf 8523604055) (lf 8523604055)) (lf 16913400032)) (node (node (lf 11745468587) (lf 6641602571436743295004) (lf 11745468587) (lf 11745468587)) (node (lf 12101532526851584983048) (lf 12885540928) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1892455) (lf 108863462883336) (lf 1892455) (lf 1892455)) (lf 3506497))) (node (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 12885426216) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 1135024762298269782) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856929839) (lf 882802294054748182) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117110136283283) (lf 1008900885470511148) (lf 117110136283283) (lf 117110136283283)) (node (lf 417835) (lf 8855392013067104190508) (lf 417835) (lf 417835)) (node (lf 1008925627905638600) (lf 138002669158422) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664461493) (lf 936856486981173304) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1351843) (lf 1135019269370642508) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 112162266251316) (lf 581699) (lf 581699)) (node (lf 15101272273) (lf 138004548681836) (lf 15101272273) (lf 15101272273)) (lf 3514795)) (node (node (lf 130303739125925) (lf 8264961085922410414108) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874766045380) (lf 1008916274136858696) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040911015) (lf 1044942872669356040) (lf 16040911015) (lf 16040911015)) (lf 3391821)))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 97318524510375) (lf 9298113862040845713436) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 1135019264605536332) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957033582792) (lf 114361021595660) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 112710479093893) (lf 918823944650850332) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633159703) (lf 15033172008) (lf 65424633159703) (lf 65424633159703)) (node (lf 9002984002601856041108) (lf 138001997414408) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946281) (lf 972874287541846052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870385950048390) (lf 1008913530995081268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107765) (lf 819750798149206062) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 138002669289510) (lf 1728715) (lf 1728715)) (node (lf 135805928259766) (lf 8560262135479863541828) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 88859811084653856798556166) (lf 14362001475) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 105565330604086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 114358604627976) (lf 1892515) (lf 1892515)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607919) (lf 900814488306286632) (lf 132504104607919) (lf 132504104607919)) (node (lf 61028197556239) (lf 1080980466318344270) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722466349) (lf 114361021612046) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95667109314694) (lf 94568939094056) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 9297969755648862617644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881943) (lf 1130531059214909452) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057660081) (lf 882802295128490022) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 221203) (lf 107215269249088) (lf 221203) (lf 221203)) (node (lf 8523358271) (lf 11677581358) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 138005085290612) (lf 16980386013) (lf 16980386013)) (lf 16980549869)) (node (node (lf 57728185999399) (lf 1597566) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 1135007170112225334) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 747687700647411720) (lf 7852564517) (lf 7852564517)) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3162487) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 1008905279020367912) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 123159530176596) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091597) (lf 972874286468104212) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1220629) (lf 138551552344104) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 8265060173910305767468) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401685) (lf 1130504671472320532) (lf 5973401685) (lf 5973401685)) (node (lf 68727329415253) (lf 1107986675215024184) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1826959) (lf 13423370312) (lf 1826959) (lf 1826959)) (node (lf 175926223011896) (lf 100067638165556) (lf 175926223011896) (lf 175926223011896)) (node (lf 1827031) (lf 1130534361507938372) (lf 1827031) (lf 1827031)) (lf 16107962560)) (node (node (lf 15772016811) (lf 7527055294175667142684) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 954868682575216704) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274535) (lf 130853695766536) (lf 7047274535) (lf 7047274535)) (lf 3195205))) (node (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 954873077803057192) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771155) (lf 138554572243056) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826572574767) (lf 1107982275423682582) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283269) (lf 1135001675037114412) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 963864886713696300) (lf 1548459) (lf 1548459)) (node (lf 123159866671304) (lf 1130534358420930582) (lf 123159866671304) (lf 123159866671304)) (node (lf 1135041812513980596) (lf 8560181064089500958776) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1351717) (lf 116561319460942) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 12080234548) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1130531064315183192) (lf 843877) (lf 843877)) (lf 3490065)) (node (node (lf 103915728511117) (lf 105563585773596) (lf 103915728511117) (lf 103915728511117)) (node (lf 99740291179273090748661770) (lf 8265096218100487585864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266164902) (lf 118761215164424) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p28856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4276017905287730f8c1dc508d89f213f423783e92119426e83c82271d6e110471a50858082421284cc5f1212f1b0c30d509582e217a40d050938be23f6a848d06f211f11bc247908d87163ab2844d0891ce6422c15a81271d4d422e2f881b382f206ca844c5f102f20aec0d95087804e00bc0158e5b1d5a123c1be85c7210b0fa41cf50838fda417c0cf5081825239ca83fc1331d4d41f60a580391fe141ee1bb85e5094e0eaa83cc2291fa541de11481b0a0eb1b2c38b503582e240d2823d0470f5541ce0908e5aa0e31314832506f8af613e20ffc1ff03e60c3a836c57b09f941ae0978e5aa0d302c400350679f121faa832c1271ce5418e004801509220a1c083506186d60b9a82fc81b0f51417628d8432a0b741643078eb50b660804756842f015141662d7860ea0af168434d44bf897e12ec29250558cde168437e505386ea16f4238838a89b304cc75844d789ae146426c4fa580ca3e92828c46309a9413e36885d10b554136239838a8fb30df43ec504b8072052c80c5049853e4102823c7cd107e182a822c3bf07b6183c2d98eac858b00b40148e128587179425883aa80eb0b0c18182c480a3014403a8006a08305c4820504389860eea820c5df00aa068281fc37f07690a5602f83b885230a5417e82909f0f01947c3503d85ae1c0238ac5db0b621b2c304883710da217c38a470782ee00ec0c8470185ba2daa2c9c7070b261c0281dc44b0a7a10f281cc72b0a6a024c7f5864103de21e43d9c8570f6540de2ee860ea06b1e8c3f4819f0172402a819c5d5033112162428524a06301dc052502f8222035c14982e2a05b0ac4155830e9c57024c715502b869a0af27a5c21b0e5a3d2a814c093140d409e0688106a04b03f4147502380ee02a2392c72f0eb51c86390859b0e4906d62fd81b4882b0d2420a5021817e076403b820ea03f22243e5c2f90fb61f2a151c2a311061f0e43587c2a03b1c7c38e82bb09a5406e15b84d2a03301dc053501788ca1b6a80ac7eb10b321bc42c501384e60402808c17b03b20092807c29b0341403600b85aaa01717a41d4c377075140261bb80590755216e426885aa00f094418750058082040a801c1790bee16aa800c699106d3ffe0eb822e9ffb35441308cee901321ac40448538e56214a36bc5ab0e621b5c2924ffb8bd6186a7fcc2f90f9e22043e2487390e61dce3b9881f0acd3fde1ba83889feb21b43f4418582de0612369c7310da614927f9c5b3079a183a7f8c0d1020502ae055800b01593f967f285669fdf15041c684349f870cf47e14fed8dea1bbc2d54feb8646190439e4fe9863214ac2a78fe78ad23f961ad8419904a209c3eb441583ae08ec11a4109882a141420c4105820a00340844769800e1da43b34fe38c56101a1dec06307793f862b4874d1fbf21fc40e478990d61e227e6c57909863f321dec37f099e17e41de4fdd8b8e0e627edc1791fb53eae1bf8faa9fb70acc0d94fd98d661a5a7ebc4c107753f5624184930a493f4e0bc85f103613f4615d87229f9f1c5c2c1860e9f9b0f7c27e4fcb84b20c3a7e4c54108713f1e12882be9f8b01040834fc386320d6a7e0c041092e041a7dfc86d106d3cde79b8a0b1f7b024c4ed4fbb81a2047a7dcc4630a493ede2e6842b074121767da860e909321b4424476d8eda21727dac79b10713ece2ea804307391e6e437879a8e471b443914fb184be0b8a7d7c3e11f5b17bc7d44fab89860f7c1dd47a181a60c3a3b8c03f0512041a112c7710f41087e112821f061d0ede1bf83b69f530dfc1dc4fa78bea17f41184fa586fe3e927a4c5cf0ce11ce639587388fff3d243ff4fa58bfa0ee27d1c5fb03653e860a0816a9f3f03ec07a80249f3b075c11a4f9b8a82126a7ccc5f91f2f0dfc1de4f959f0215a27c9c37f0bfa0ef27c8c1790bfa06d27c7c53d089610d27c6c46309411ff644087fc908b218c4224f8b8a7a10d27c4c86f0fbd3e1e2fe81b29f0b211443187e0901722044054f838efe207a3d8c8750f613e067a2881e901f209c407479f8fca206c3cf4f7f8a8e10ea7bec3291ed100163df886b0f21000600280010b660e243078f7b8fbe21bc41c4f418b1a3d04420462183ae08c230fc61f0b1e18827bcc59b0b421a427bbc58f0b221a427bacf3b10f53dce04286331ed1215607f839709451dd63ba88549eb70c847ad4f718e5a156433e87489edf0b1c7b6c30904713dae0bd817d061d3da60eb820c9e7f1cb433e8f3e9ecf100c2924f658e5e0cd433587429e9f1cac7a74f5186763d423d7cf5306b11e3e3e8877f90ea1e3a3bbc7d7018e1d963bb877e83ab1d943d781d49ec709b47b0c7d10f7b21d43de4f5f87020e0c2924f5d81be1b7424e4f5b8a7218f439e4f5984a23d5e0eb832d061d3d5609e8539028d3d4e7a287d09ea3093c1514f4f8a721cea3ecc5d1073d1a6643687a28d2f1a5c2cc86988ef31de43ec47b98ef21ee27a6c72d0ab21d32415c765105616327a5c7b70e993d2642b88848f6f221442b87b68f6b22043da4f4788c61272429c6a10e7a214c7a2c87510e521fe440887e9e870cb41044f4190da20aa79fc33f0ab21d341ad8f3d90fe22043e74f3b8eee1e5279cc13d011e0524063877b8f1e21d43bd4f37811e0244571435f8aa215a21aec35f05d60d722b6c401086515ae2b685010ad53cd6169833b06b9) (ReplayFast.packedGroup 6 0x1340258e971ce642b61598f86a13701ec292508d80be3e5a3b9c773100d41be8448eb9091a41ba1c4c6d10ba20e22844c5b1206d421e6e280510c02048472d906d07e2123c83750858c4e14927c9c0651f2541e602885db07b63ab41ba83bf20f21f9440d883d2089132e2659088a0eb1eac2c687cd1069418e24085249fc30dfc03184cf07753ace2a0849c90c7125c1cf484b8aa63f82421c86f10851f162de84750dd5014674e8eb300a20efc84b47a590c6212a35cce5b024239ca316c48d09f50b162e382c489b3016435c42c5891e4212122c8810f8a0be2111ce73029f3a9c056c1271b8901467598051015a37140318e73215a0f8c84b8e9c815b3acc0288eaf029e3a5c2f48dc509b2011c162805b1c6a3a741118eb1015a04bc3f68e5b10360dac43382e905ce423414382971d763ae4253907484473acc6e2908700a213640a78e971d5e17a41628e9d00b638d40b880471a1a0dac17482e704a20a5c157824504fe0c3c31681a30f561f343f790611d6e1ab411182488c5b3a747598213042a3adc2f586ad0c5a1a52122c5e902e20ddc72d824503461e943d5886f0f9a1f7c3f790611d6e17ac356861b0b5a171c75690630715091610982151d6e17ac356861b048a17141968292815b3ac4757907b20c23aec75b85ed0d5a02b2162c14f09b2019c74e836b017a0b12847c6d10e39418e2e385c521923ab20a7cdc500c239cc85680611ce6136475780470012005484381211cb6418c0a7906585ce0dac74e414f86ee343415a8ebb05861fac43787df20f2040c083814f029a0b7c2bd875f0eb61ad43a144d99d4e371475784d91d4e011c832806100b63a5c71a85e9037a421c1bb812d1cb6030481a8e1310da41f43ee9079a15e423a830c5e308820ea2028c0511b89410e0bc8f868947124427f449f893e144c2514fd78652081a428c37d073d1ae684a85e7052e418475d40738b8a17b430d40519d6601cc2f780510b5a1ae474e4587853206822c2c42f07410ee61be803d1fad0ac62c285830afe12c4161829d0fda42dc38b40739d5e0ac4758813300e50ac685a80739d4e3a74036806b009e01442c385850afe16041b582e705d20a5c4288e1301820ee471a8e97212a1eac3e687ef075642ec14b804f212a1e94437876704a2343484d8121021a3aec72d8007056209fc039830f044202fa428c36b05d20b9c1288297009e34348218e5b024239cc84682b3055e3aec74b81ff20f24254121824b1c6a1eac109869d0d5a1f3475b88512183110434550b580a2049c0968e731cb642bc83e90d2a15f123c24890c11d59423615b82e6a0870dac85782e905ce0d3c139c27f04e60c3a2f3c1710bcd213e3118646858b1b0c12440ad8c36187c2e383ee80a301b40568eaf00a2384c0608e9d1c6a42ec0948eb107c6425a028c2c5015a3abc0288d0d1d3a410c4278eb1026604bc7538e5b06d600e40a580d1215e0b9c1749013055e09fc18750439d763a5c739829f025204840938eb11cb63a9c1f1836b14d20ba41a78273058d213e2f7837f109d15ce2b9848b09fd0b160568eaf0bde0dfc1628fdb1d4e04cc758884f87c6410a1dcc0c11d3a080471a42c59ce602b475785ef06fe04a41dc8eb08403089c7e940ad909e4234013802f00560b147568e5b1d3a10bc0a58201015942360288ebb009e423442785c30be242d2427c06b1d6a014475d804f109e423674b909b1ce64234869509b86ee0a7c161909520bf417c3f6508d80a23aec74e85e5009e41e471a903510da1f748468eb120f604cc3f68ea710360dac3d482e7052e4252846cebb0bca013c1bb90cf1d4e0dac1738297212a1eac3e687ef075612942bd908ca0f343343f6881b0f52425414f90ba909f014475d85e5009e0e8c2f88e9d1fa641e4109909b218e3adc3f686231036213c345869d0c36187c1b885c70ebe15ec1f750cd86ee0b0c85dc1571ce501462f680510b8642d685d8e9c9faf10bc1ce405180a23abc7eb8e9ca14310b421185249faf3f5c75890a1216a3a9a850cfd709b14226263852480a3422474b80511d623a7402681331d4e0dac86682e6a0c3131408f4051a1123a5c75a8e9d0bda4284753805120c142868448e97024e39cc85090d39c26055c0608e34a143421c1bb804d21a2425414b8299214143463d2886f0fbe433e093812d1ce6396c06880390296423c08150cd8bd20ddc14b82b7212a39cc3d584a90f9a1fbc1d550cb842602fa864c4751d713f5e1bf85ed07c63f5a832d0651d4d431e83c909b1d6e178c1d450c5829600e405350c390de1f7c82946b9a166186c75686b90b723ad2860c5bd1d7142fe2108524a17b013c83d50bb8d72186a85cc1571c6920b6437882d0b1942de40d88668edb1db43f2485f90da217a85ac1291ce60adc83050b38bde0f74858c5c70c39425e361861e8713125c1438702855701dc05f4051852e421c2f48171009e0ddc68682b705560ac473981211cb60dac174827f061e42bc70990970b8e3ab420883890fca1f7440d886d0f521d8c3f481a30756084c086800700a201cc05f8e34a15f00e40a5807903e60292856c1291d6142ae2e1861aa01f05c402685e78bce403a854c375005e0e2a853c4a5214b0a5c08f50a38b86428a842c37d2109428e35a861aa14304b47398e5b098a3eea84fc1df061d)) (q (ReplayFast.packedGroup 6 0x18c7d546db8e621b6a0f0c17b03c106c60bc81b0835f05e40d744078702101a0ccc1770331065e0bb8196832705dc0c9419582ee06520d6c17903590e6e1be839a87430df41d046318e6618c21ddc37f077509760be825c88db0e0c236419182ee06423a1c72f0e851eae1928f4e873b0df41ce439986fa0e62024c06100911ea62fc8fe08f4f0184849420180ba08023d1c0651f211e561be8fb28ecf151c7b2472388520e72108c46309a106862ef817100a20682105c20b05fe084235cc69f0c11136628782f909b22062316c5f91f5113ee01a84fa8bcf052c080801b0149161e2fa8fa8892b177424a8fbf206d0ee62e683b88b0b0d347ac44ed8f2a0be426cc8270f9113363e687aa829f06fc0a7449582e20ddc3d187e90342429c1d54481880610e21dac2a9061d0e7e00580be871717cc38e42bba002183215bc50f101a12d20ffc1bf0bce0146800860e809305e415d8fa2805737140368dc500a200ac1e88ead06fa0f4c75883cb1d5e0efc74e81ff091e01041cf85ad0b2e163c2e685d11d6a3ae41da84a50982130c75d8e730bb60124365871710ca21343d3883b2082182c74b869f00ca41dc75b41ff9b8a014401583d31d620f2c75783bf03fe130c83641ff8d7237120dac875100d00ae02885851d2e177c24a837f036a07fc252802b1d623a746e284d91cb6120473984c9099a0e2c75682b710762134408836b02ae38d4709907d029611bc0b5856109d90e2e02883750b6600bc7f9883910de1f7c0ab838b1c6a11bc7e74585892a06d40158eb12102371227dc3750b66413224ac1ff094a00ac7588dc500a2180475783f506ee177402783ab0fda206c41e9089025e3ae472d90371fe616b4756837d0082218a15bc04100a2343430790590b5a16c475a8eb9092e0e847db90be83ff00ac7588dc500a206d424a81ff1d76176c15b80d109f6018c8568fbb1d2e0a5c0b8804d03421eac3e6883f1f8113ee02881ff1d7600ac75886011d5e0fd42538c0a856f3714015906b1d6107fe24a81b51d3a371468682b709b2396c0688fbb0026002402d81591c6a384c0a5901303fe029226cc02b1d6204bc6e24495890239ca242c78f06a912060158eb10252371213ac377216906d6015907f1d61038e369852501b211b2056c37102d5012e24a848480573a746e28051015a00ac25284bd0982130c75d8e730096049c753804910d23a5c0bc80650bfa3e1c0d882ad044e0582024c297053e410c74b402b815a37140248817009202b474e8dc500a206d473982751d76176c26c8e5b0056055c71a836b00a23aec2ed84d91cb6120474b906d02e201441ed90451d5a20e441b83750b6621bc43687df0ece1e8c1c5819f01c641a226cc06300a23eec14b82b31d2e05c40d087ab0f9a20fc3079045215e13ea13ac0ad036a39cc03180491d3a17e415b87231f76047c1b682e3205e15ec197816a84470dd41c541b5815a01440da8e970bbe088c75d90490f561f3441f860f208a16c42d98eb90c5a3ab2111c1b51d2e371405681211cb6014483683db1d5a0dd42d9802f00a242443f2881b0f52410414b8720836b371402480ad06fe3a74686817900ca17f41dd8f8703620f6c09082b50552087c7568e5b1d7600bc0a6907904fe0412024cdc5036a012c02490b91ce506d60288ea7036a3aec2ed80ad044609d42fe8e970bce1eac3e6883f208a2a1213ac0ad00c606d475d837f1b8a0eec09683db1cb63ab4017815720f23f3c71a41b59d3a371413a804d0096012474b8e731c6a089c0da4275815a17e46e28051025a049c72d8e7300c63f8406883db023e055c7568297057638d41ba85b3005e3a5c70981710bbe43440d041f382e206820a7c1710bbe161a056cdc51d5e013c05680510bba0ddc0a784a507561fb440d883d0f523a7468684d921123ae41b684811d2e05c40d0819f052e084c171828104ea055c0ac8e35061e085470981f31d6e1ac412344d99b8a3abc02780ad00a217741bb814f094a0eac3f6881b107a3a7473990891d720db4174828720e5053e757814f1ce6136474b8dc5009e01442ee81571c6a384c2c2883710da40d22c2c051211240dc75c85b31d5a123401e858490cf0cc418744d99d5e02b40a78e731d3a05e415980611fb606b42fb82271d6e38d42208a9289030acc173414f829e3aec7578dc5009e0ddc0288601058612c43f6881b150220f483783f0829f3abc0a780ad056e4192158c17120c20854841414fa10e39ca056cea7029e3a5c0568e731b8a013c02885dd1d3a04b472d82b10026002402d8e35206a384c7df905a8563034402884d90f56055c3e68e35107e384c81b90af20f9053e7538dc5009e01442ee83771d3a05e40a784a507561fb440d883d10ce120475d9089206e3ae42c185b305621c5c7568e73052e123403081ad044e04b471a8e5b1f9f41f470944819b8a053c8388ea6829f3a9c6e28e9d1a1a053c7398061025a396c068815b023e0d3c0ab82b91c6a384c01c81ff029641f4052848b0902426a709c0c11c2506d60308179057606d22c2c37d00a2177481b90590b5a161475a48698bbe05c40d087ab0f9a20fc4348fcea10342b48404fc19fe6183c75685b11d720a1c7e050ad82f242b283fd07f1b8942d625483aa902f013485a81791d2d2036406886b102d42de1b782e8a16b) (ReplayFast.packedGroup 6 0xb027dfc5fd00ca3efa0c9c2850325453e04a8148a29b193c32d85aaa29714a404a814920fe44ba8a4c5cd0b9612628a3c52b0f5e1cf28a2c33b05420d643e187d2a2871ccc3158524a28314b4848513f889a0e441fb513d82260464012513b889a197c2a3846309e20e3488b84990ada3fb289cc5530e5a04f42968762a26f135c26d846309fd44d623184f1093544ce0ee8234a2630df41c08432a25f14a486f512d8de21bdc2d5512b80da032a7a5c1d101723d2a5f1c54f0aa62f8a894c59b0b1e1c0a893c3f707de17bc7cb4f4b868a1a247a551258a5a443a891c52d221e3e0c2b351218aa2447e296910f223b3e0c2b4511b8ad6031c3c0c781105144660aa87d9086d445e30a83ad07d944562e887d910a2444e04f8154a223147c28d84d4a21f0c840478148a21b0d2c3af510b9e3638041e28f22a213189c203510788be137c23c47e98fd21492882c31521c908de02f84da846708dc1828232902b14a44398814a207197c219510188be143a87fcf3d0e9543f62fd81aea1f7074441850f988d6037287bc05d035943763d483bb057d21de86e8876a1eb3b6c39f8edca1e7173c0ca478784361e1c22350b581be42d2878c5350e7943be0d282e4a1db173c0c950eb8f6a086a874c19321cf174c2e78742a1cb07440f750e3830209aa870c5351029437e1fd8416a1bb202423c47f3834a40aa3b5c76b0fe5436e32e86510b55436619f874aa17f156485f50d7863e1b9439d480f901e12d286ac67f0e99434e128828ea1a3146c21c50cf8b9a2142866cf530e79432e28f8438a19317441ce50c790fe1d32860c1b91d8942fe33e874ca17b081c2e78196a1771cfc10450b988c6134a85ac6dd051d42be1fd8446a14f037c14850a580ba009284dc55907f6422284ac6890e99424e3898c6ea12303a40a350898e9a1ffc223508786120822841c349046911fe23f8524a1031c4c3a547b9a0fe104a3c3c7b9100104d63c38134a0ff1fe43c9480f901e221a3e6c7cd10f541f62e98192a0f3101c29247878efe1e1a0c8c03f032141de03183b68f3f00dc2df879f20a5219e38186fd04a2219a26cc45f09b1161e02f85869c2711d470950738baa0f9439150718076065225ec5d5097941be2618f96a06700fc819506b8daa09727dfc5d500863efa834c1b10b0a06ca832c03f0ba60a240cb50638baa010c1d047e980f61fa2830c5a10b221c0a82fc0d10506041a82dc285032d12f60218850896f12f425b8524a0ab089c155504f8af241361b5816aa08b085421e4ff39f1220e47f944f78af213da820c5c707ce1c8a81ec0431f811f6602087d88e4700f43915039829640c281ac039014940ce2e4902f8506065a2dfc2630b7d40760318faca02f17047fb43e18bde0f822dfc5bf030d404e2008630a017094416043e187c20a52800c5fd03613fee360861e9fd715dc22d4fe38ba6065a7dac0370786061c7da90369f573eac41c4fe18b1e3ea27eec58f03293f6e1968f689fa317240ca4fcf8fce08940c34fc18be217247dfc1b30362065c2c281949f7717540cb4fb78baa06527d9c1fb0329068614c81a09f571e6c0c3443d8bbe07040cf4437886e145421e4fa38d323e8c40b801b21493e8e2f480590d32432c0cf4f918cc61b227c3c34f0581122e245906284eb015c13a4f6f8bf63f427b2c5670ec6207a7adc25105153d662fd81b09ea311bc27c4f4f84b2201a79cc1df0b553aee41c86089d73125c1d04eb780f2078275acf7b0c113ac624c81069d5f3ddc7fd46a78bd6170c353861a9d5b16141734ea78b9a0e8274ec5f51f2d053e02a814e9d2f052c0824e738a7a10ca72dc0f701b938d62d8860e9c2716f41114dc585f60b1a686c5ed0c39342e12980dc910317b4847487584ae037241fc83f1d3521be2a086138936147c21a4611906e15fe309857f0c2121b641b86088fb3125c3ec486b8806020a434cd0b0a4921961a68f6e90c721542d9803510723e2411148578bba0ea242ac5b30c19213682f881687173de41c5483f9d4206fc749483d845217dc0d843bb8bfa0eea071cf5f01c520ee2fd901c906b0c8479c45e78072179a0ffc5df03fd0ac62f182b09067178c8604831864640e2417c7330a491c8e1be8722904f0f1c844482586fa413a161c3770585206e1a9903c902b1cac7f548138a8221520a3c13d028d060e0b78182830f05bc0c34149827a05220a1c13d0285051609e8144870f0dd41c3480385963d420d1c17103450eae1bb83aa833f05c40cf474b8e5a1d2a3a4c72d0e911f6e3958f5a8e771cac39d473d8e561cf23a6c72d0e9913ee1e684fa8f2f1f6c3cb47818fb61e023fdc82710491f3641387fa8f17209c3c5476f8f9a1dba3b5c81b0ed51fe642b87f88fe3215c3f847ad90ae1eb23bec8570ef9033e43580ce8f7f21ac3df476390ea1d8a17cc87505f11fde43a87f68a1f220428747c191021f02230c86d08c10ffe43683fe800f21b4003458d906a16323f9c8330b191f1e418858c8f0720bc2c6450f9026143a3b1c8150a1d1186401846087ff1fcc1ff42f98f8e0be2067c783019d001e3b180068ed71dac003476f8ede001a40cc73f0b964152029c05320c1205e02c909490230f2485e429586fe0a52406c1772065201e39890168fdb016480547e987023f8a3f2c37d1fb91f7e0308fda8f93))) (q (q (ReplayFast.packedGroup 6 0x390a944c0b9189946ee8dd87c304a20af40ab8111022e2a7c128832d251237546978ebd1c7a06e4060830f1d3607d470d528984a248e619689a700da372c64c81b7061e48e46e051bb8f8646ea943cf450f5546ee8dd8a51163601b416a8dd4a3772ed48dd8a9ea50b0cb4148828f031248028ddc19d05aa3af26d4c8450c8d0d061a091ce9b4f15148dd4da39b46369c0e28da8a5070c3c2918082a50317ec02e81b0a4ff11b4292527da31a1dec0614135864a04d47aa527b84ee0c3a3e1c3710f85473e5e987b7a39e1edc84a52799e76463293bc32d031203e414547c3a4e62f92152c7c30549421e0c59086a4eb003408f51ff834e08c2346d1ad0d1a1a3c8d3873123fd39067108ddb01823902939c3530eb549c60368a90a4df13a409d526d86a23d5a8d6c65d235949a604e8206a39f1a2493451cd8a8a473a436c35d16a21f543be8a9f00da4734626470d8e1a1c44415886ca4d700240d647a3a1fa1e8c0d6806109ad49a605c821ca4cf0cec1698358a4cb3d543d591f781be47da931c1db0411498612980d10515497e18c873aa4670b7454f47e99db63a6c0f292328c971fa41874649834e40aa2c0c64b0b02192292ec5590e95496e18b833d0a66485c0a3523d8cc6082a882d105062a1ec491e52339a5a34ac919828aa4b3485c8c552578e7e083a92ac73f0521494e182820ea4a30c5c8c5524f975e42562ac9094a38b4714444524d8a26147c21d524b82fa4802924c0af0469491e2088ef6a48b1cf47ba918ca4873d143bf8539231a1cf404286331fb5434628890d0a483198c825523f8e66076c18747658eca03228fdc0a323f548f63e8835aa4770cb4187828b24730624808523787963c1291ac0851f9148ce1268244a463094c7ab522f8a720c949138146a41302f4904522d8d8608ca3e6d0e10f9a472a915c0f9222548a671e90f71d79489e7ba87aaa44b1ecc3c95223889a3e428d7c18920311fa619681f5235d054e0a980a30fd1488637e828e9f0b3e14323521f80c206c290ec0f301f2009290dc2d31769486604887f921bd485e3c7835aa42b0e3421b5025865e40928e5c5350c82472a909c32d061209dc103521181fa05aa907c1cf061d483663c8b01236e28b2905c30905fe3ce2904c0bb00491db63b68e12a40f0a34147803f03291e2e3c587d6958b0b4c562520588760f9421c52038a6a14e4503520184a600928ffc32d1eae3dac12a85aaa3fb15041c691bd09311e5e19185390f2e46e28fdc54902a947e68b58292a3ef1b7414947658eca1f5a8fac23123d608d28f9c1dd047147c601e83f69e733dac79c830ea3df00ec7e851ed807640c28f2c33d23c907360cd81cca3d701740d951e98f1e0d728f3c06d0191479619d8b1aa3c740342d5801f017d478612a830ea3bf0c3c7b581db0b5547760368a9ea3b700f41d051d98036047a8ebc0a302d547561c6843283c301f40f051d384e20c3a8e8c6eb10b61f1a8e7c0fd02a9473605c80c8a397024c86f446588ca12628e4c093018d471e0ed9012a38b1de41ac51c38666028c106483186324384418887d05e647063bc835aa37f0d3c1874fb380763eca8dec51f086546ee19680fd01460552878c63b21e146e629c910ea36f1f6c29c8f75221d46d616e835ca36709dc10746df8dbe20b28d8c20b041e075c12451af82960a2a7c3c2511f0d46b6196823d031646ae0eb8208a353024c89551a78d1a1a3c2d551198a924462425c72d109546161e19184a3070f4c8c151678bbe459a8a3c319228d452e190914a9f6b17047da51158ba2445286ac34521a91ae62ec86b8a2d316c48ae5091809e45a27a5c5591e95411618e9090827f013482240cf827e033a230c37b08c107560b981d487ff0de41ff51a58642453a840c34321014636192918ca0ab017482a5017806e405a0c9c5d30325435e29890d6a13b0f3c84e4e13806a384a7b7c4c51edd468e2e481968587015c16140d384f6034a75cc5d11d713ede0218fb6877701941dd480d808620328d0c5290ad1453e29b914ea33f03ec0aa50b5864a14e43bf8f45028e42d43d5519d8a6203ac1928146a103155c840519b862a0d5288ac3990a9244528ccc533221d462e29b918a9cf33b9c0948e78a32f154c2b351958a9e14b42b35193997a1492168c2d106b94646270856aa31f159c7ef874aa14b08c411a80772149421e19690870519463629c81488097010402590cea31702440a45189895a1d8a215c421085614928c3c5cb22bd46162ee85b3206e00bc41c88371f123fd411182a789be4582152c2a705e20a92069c0d320d510f6026843ca30716cc75a909c9d73010475c46b98b5e1ae271cc0370b82088a718ce311c7206e46d2518189821c828bfc5f50d2145f639f917b8aee1d5a8bcc0091f510aee15d819ea2ef109c33642b180b20ac20c2c0370b820612806c019201945d633680a10cdd45ce2d98ff6a2e30f648b64f959f2a1cf28b7cf810e7945b62138794a2d700ec8b547c5808643ca3b6c76d0f8945ae2e78205032943ce0fe90f2a0b7174c82d5169878a0ea28b3c5af038218328b2c539064a1cf2800c06520011e5e3cb887d0e79458e2f8861aa2c3013c1d5515f8c4a400a8aec5db0c1d456e2e683e5084e0e728acc6b50ce1455e14d8a54a2ab129427c515388220f447fb51518982) (ReplayFast.packedGroup 6 0xcc437c85430e854b563a88e16a5a70e5c07f8f9aa5a3150421d851f0941184634c83bf0c214b3e3638436a437486c5ce82d514e9087e1a682b3043d4b362ce85f323e60092965ca9f10e301b46f3421f844e21c410f4e179c2e1d6a964c3ad07e94b1e0ee809910d5429e36e90a69c2f0dc470b52c5815e493a54ec06d1539385e3ad836f1c2d4b0e278846325830e347cd5283804a48240ee92828fe7045c3f9418f831e0a4270bce170eb54afe8e2874c93ef01b44fb4ac5958a4a746ea52bda57603e40799209226608cc0d48024a57705ec0bc8230a57306943f9805b04654ade76d8e9b03d2386a958c32f239a03f494a4e1782c6385a955ce9b1db24aa60e38dd4a493174421d520d85164a440ca51bb8b9e19ba70bc16b1c2e31ea84fc733213d385e90692b104a246ec9498349064e2a7c92486ab255628b40478b491c2d49268dd92b125260d24193825125521b74516808f0a72385c41a830d24914aa695491baa56b08ac815520d80324832958cc7b23764a4c1a4801925564a9c9588a2ca567118c2788541071a1262958c08f1c36473e8e78a9ea55f045c0888024a55b4a84030822ea5571b74954ce9314594a9e95292a2a3c31cc48f052a5807200ec14852a1a54208d2951d031014a004c0ee9133254308bc2fb81b2a0532c040478a2c9f7315047dc49d9a05227640488adea53f01b44e7529d80da2912915c06d14d51dde3bb835c9c7f376471f80c11c3d40a6047902898c31524197922a946328c40758c60a53711ac2924ac5958a2b4294cc31506b54a5e3c4813692db25ac4b68024a52b4a44838828aa52700645a88b0118fa3d2c62652918516174c14740e382b6038a947c34f057d4a36031811ea37f09448df528b851a173c903520f8a8e197c3a14e17a41e385a944d22503dd49f619f835aa4f30dc472e4e1786420a34147817f01be385c0a15255807a40c2927c55f02c148e67a9835aa44f3d4c3d551e58a8210ca8ddc019160143062af811b02c142262fc871e9d5b17ec38f4e93a44e46e270bd22503d5374e0e28ec49b9b023c93e4dbf83c20c3a6d2cdcd1b7e07146e94b1b8a42145c24d468d8172031a1a0c77b0195072e29981ca803300648dd868d0e5e3ab41a0486d8cc21d7a433c8671d4243046ee434186820064164886c90cf49540e081c71d251ede30a86c88c9706e470b4341a3762f92144c559211109de2998317039703ac0a34019839646ec00c823d0ebd06760d4823880331a34397832d04ee3dac8dd816b0a96072c12486610e861be437886f7033a09444339239247e49dc0ec80f3035600642ce8f5f0362056c91d41aba25a00940d58117247506768dd8289243647941ae87cf10fe192c54f8b5118fa06743db8c4c851329d45ce8b2717ce06741a04277a3760ce41a7835104ee486c1ae87cf10fe0a22325cb1b249e2eda144cb5118fa4254626427794ea2e746d28b268397072c8dd868d0e5e05ac2a582770e7e0cb4144864b0f870c2413c820885130cb4105828902a909de2a5872f065a1d0c944830904ee1f0c1484277865a09dc93c5289865a0c3c0fb828ca46748cc5f241cb869e0c140e5910ca50b03046ea41cba3761a34196866117ca0824106921b02fe021454f835d0faa1eb4942819b00da072a942c35d0faa1df475e8ed501961b040e08ed8a4f308140aa51bb86de46ea92acdc10376372a921c0eb220d46ee346872f23761614346832d23760d2411d875103ae1cbc7ab817d04aa49e40b19255045a17dc0d9801900c2490c0b0915f0a224a141045255865a0d2411d872f2462075c20a91f50b3a4952942c255065a062c13c915f0e8549a6196818924d149e6346872f1eae05f491881d7065a1884117927324ab48240c48207041202848259254a4e716742d18690a4cb00440118102a3772a7c1b891baa4730cb418781f10515473e16a8bb4a3771a34196834b0ea246ec128923f16a2473c9148c7d251a31e2914c5f70d25473e8dd82512476045c0889239251d46ee5a88bb505aa067494492289eab02440a24f3b864a462a6dec3251ea936960ce91cf17cd1a363ad83670d1a1d6a4fbc713021e36f2438c51d02c11a361b7868c8f87052c103468d8f860cb48dd81790eae46b43468251034e161491f8731134e16aa346c7c3047646ec3ab816303ae31ec438868d046921c654f904302f201748f5859d0bf617c463e815702be02ec0eb832d169248c490481890412081c6d286330d76198c042803d250a480c1f886dd226e1ce4438887b10fe3cec8c689f72102288a922c3c31bf1490e0048013065a062c10482070cd2029a920c325248548ee12882bca3771f0c11d86210d1b075c19687570d5208240bb89a70d191f0e93987c317c943f619292648f870dbc3e14e2f810a49e26f7c3250a7249126d2c2092482081a5a9cda5251638f25a4cc991a5e072469c47c396a21f0c5a48a9f0eae1b040368dd896931f0c8dd8b4904a22d4c16085fb0362017454f806d251236925a9c7c323760cb45a4825100c2055c08881b10b3616742c78b5324760c3c808818901fe1bf41464b53993234bc6638d39017207245494b49833643f40d690f700c205842af8e2f14a22c6c5a98b4900da0b543898dee9c5f4a24717528f80da3752717cda51c5e049c914528d80da19fc6ef528b8392)) (q (ReplayFast.packedGroup 6 0x6f4760532f8b8a172414649cb8a5a149c4e547c3865a1f0a996c36f0eb54cae198912d0e85463e2a9918ea6530a6c53753278a8e10ca992c32f24960a3c146817724394c8e2a484329cb7094c72d49d38a5614b44e952478dda029a8efc52b0a5a14a450648078de6201a8edc4e109d6302a244d1490ce511fe244847ea3a70cb48ef4a1f8a5614b42938a1e9e0f491c7834ec98efe0522755cbcb15a646944ff4e999e423cb41e58dfe9d2b17348ed4dc984fa474a6e1c15701b936966e48e951b8606ec0e38da49d2b37240e481bf1b49370e6e181c11d2937266e48e99036e070c6d24e999d9206e46f54dc99d563a640de8dc8a64313ac542531f8ba21bf298ec30905fe0a4a762d31d1d7a3b140e48dcaa63b4c746ee81bf1ba94c760e081bd1db14c6e27384eb18054c662b0816aa477016c02e923aa62f0c5418c88fea62b14ac2948bcca6270cbc900cf6b24020c3a988c7fb0ad13d4e7a9835ca473166c2c786fc9ddf0c6491c925e9d3f3d148704e219dde38840f48e9ea61f139c5ee52918a5614a42938c24a4430554012851301b9397e9838ddb025a397a368c28f0da24a44910530d9cf6376c0908e5ea6171fec2b5530989c2139c62d4e799cf23762983ced71baa04bc72e43d580de0f523b2c76506b9391e2708be09c53391c6f480c11c51476600991d8a1cb025431f90e4a1db3edc8768707086d4c1629b9044a5f71b7497d5303861e0aa411752258ba61bfa724c545093538de00592249b47368c0e48e369c6738cc72481c71b454bf62ac80b925f94c060c08a74a3f70ccc8fd519f8a8a0ccc04e919ea0fb06ec7004a1b81d2286a406c55f20a109b683e90ed0e0e20340c892d083a70c4c136408983a602240f74ab986260c5455c52ff88d2149236bc5f90dad470e33191c2a5fb1a2485750578b36415a97dc0df04d94be6167826ca5ef02740aa52f585b247a482252f3866a0c3a974c54108764ba421c52f18ba21c0a977c5cf0cd94bb603f8406a5d7006c00a80bea5d30e3422d52e78a82149421184a0a5cb1b5437f4005800a4112971c30f02fe0934134c31d01d209a48224f39864a3ce2970c1211ba91b6636c846b04b94b7e19a866b1c361d9a96ec33f257d45161279144985330a40488a22a28b0b2c8a252db8e62096c18752d58036003405352cb801a406292cc31724b109ae12782cb04d5286e0768a1aa57b03c47ba90d6a5730b642429044a54f1b8441640ef821e03ba951c25705814a7e19d833f176d4a7633a8238a52f18cc36e8742a52b1b4438f52938a6e437a942c5ef0b554a0e3408446a4f3117c23b5225801202fa8a7c87f21a943061a790c0a1cb4394912914ea4eb1b44894871ea4e34a5c3c8476f8676466a151c19b054103be1a1871305464202072c0e501de1dba17bc2f703d50ae615c822ea433486443c526583ae3da4919c209043b00ec8d1413581d204d210cc21d05e6086290ac44d242938de0e18e36a3bb4b0428f8feea39f14e48224ff18be247aa078c31d0a6603c40a34f7386760d6276dc3250a721dfc7a28eda9e733cec7ba90f09db746347b9873c8f7f010c7dd42698f221efc134426b86aa3d841354e1b841a082470bc03b1fc52b161c1837d09311bb601d803905151ba65da8c7d0e2631b22c1c6ed0b061ba254ece271bce030472247e9867e42fa0f3c31503d9079670d92851c7906ae96d9275015100660f2875f1fe2385c198872f25260d447b5854b003209440d587430d7a1aec0f3815501f203cc8148e3e83cf052c8fc41aba5260d447f88e1706621cbc00c8251061e077484f8f6b0a96079c0aa828701f203cc4d381aa83cf02140f2923317ca0d743ea877d23ba032a00cce170032079494983511fe2152c19882e7134e079c3a190f50d7a1aa454e830923ea4af40aa41e79c2e269c7f883310e5e4a4c1a88f6b0a961bc437b873f234e079c0aa827b01f203cc79c928320524af40d486c30d8e1fa421c91190a360ec40b085ff02321c823f4d2931fe2385c198872f03ca0d447b586f70de200644d391a70a96079c0aa827b1e724af4363923305ce473a0f3c08503ca48cc5f2835d0faa1df40f3912b1545079e00c8e17066207941738ff1146209e40a5923317ca0d743e7873f067e079c36392ca83cf3b6c74d8ac503ce1fa2915c31503dd473e5808c330126389a7f8c16b03cb0dbc0f246498012040a0f2c1e504a2385c00c929325aa19241a483310e5e0c3c0ee909f1ed628c41b88e17003209442a590f525260d247f850f586624a2c3a14ff19c2e0cc42a5815501e603e41289293134e009489681a5257217cc15f464986e219224eccff12419192612883310692427c3978f6b13b219241988011225a40d6147803f0519276612881a724760afc0ab85f30465192619882510e5e0c3c0ee9035241a192494587430a8e276480f464984a20cc439786f90de21bdc9328ff10c923ce281ad035252940a60af8f5f2411407e22c8e1e953b052c8b5829083cb058c0f24a3182964a520f2d1cf00320dc4949834903ca4a9c8148e1a83cb0dc400c92d51c2e473c6958d2d25260d2419886dd0df243d494e824d04f609e493c8e9b160228c40f381e51baa48ac54e92710686407c85f529d9baa4a7494f808f1c364a8c01c9294a5b7004c00480a8a5b3007c00880a4a5af) (ReplayFast.packedGroup 6 0x211431187830d9632ac832905b193612346488131194508569e085f519521e542048fb703c617549428ca5061a0c048b88723041a329c8dd884e808f0dfc399830d0a461cc428e83070a2e0c2c0bb83751fd616cc1e88fe126c61b5c2d585d70bea2184023806300be0ecc64982c70472323c64b8cad19520a7c10a817116322c5c58f81a30d061c2c83a48619fd60f440bb8fe126c60efc1e68c9702e21cc4399837f0b5617d4654851d0a2e148c36b8cad1942328c2eb85b306ea0c1c1858fcd076e324c16384a5053e32648dd8a6d037e326c9128cab0d961c5c430882d0c461afc6534a6d8d8e29b27f0cfeb079a0f441df8ca10b1b174c2e7858f0b660dd414a8fe1008e018c0328c93192e328c6538cab191e177c8ad8ca90c4608542c68cc7195916360b886cb053e16349f9c4cd03453fae9428feb19494a160bb85c925093fae1e783bf1aea35fc69c86c71fd5456e39985f522b64fc63598690a2a3410c8a883baa7df34bc0938cf0a18734fc69a87c90afe34dc8618838a7a31ccc34e869f0d2234f29d8d3d11a9541be36593b09d63145c29080d120de3ac29b1c7330e620dfc9b153ed8d5e1a429f5c637000620b29b6c4bd091e4db28bbd0590afe1a74399872f1a7645dc69a44c5898a4fa639885fb0e39417e01f905e998f1cc466353e78e624222839c3c31c25331e2fc84c189821c72066c5b307a242a2058c043061a0c04839408b8bbe013421e81711a6216cc9128d3f0c1e16cc017837510723e248b990a91c2610242378cdd007e0a0c08380cd0ed202c40458cc7209632d2912c7310e5e48929f2cf7b2765412666388371fea17541be85df009a07cc39985230a3a145c0bb815719e241240878d4122c21b5c69953e380be02fa912c28524494f861b78724a2b71ccc18683070bea161c117869aa0e741cc8ad820ca7bf04bc674484d8e621c7438f84a5052e21329eec1331afd4f6e2be8d72909b213480452858e661cc41bf92849a071024667c03b03f6408a35fc6bf1a05125639985230a3a145c6b18d5506fe1b5a02dc3cb02661254060805b199d4f66099812d19cd454e02d8494a08f1754398872f27a93f660988c909f47411c8074cc98796013441b86991fea067c1d58213094a3f646a782b11f463322413c5df0b62209c3068d491a8e1a7c8ad8d4c805300a42d79152a7af10447fb53d5891a1bf29e9c04d03fd340e399872f1a054f3e399917ea3771ccc397869d0d3e329c681c1fd23750686026837f0e661cc40bb93c10b5616b49e793d103421c9c26093d28343068468153d38e621474290871f09a94f460938cfaa79f1cc49e78d8f1ab61c9c1e784c11afd4f3e39883d307a2358c6ac84c10e4d4f361e583d11aa94f2e0938ca4a79335fc1e58ca2a78f1cbc2bd8756a78b4f146518d67078a35629e2d3c5193a0f246aa53c587820f3c64f53c385a62fa29e0c7330e6205dc1be85d50b554efe2be8756a77b17742ef8d1ca77735a46ad83c519494ee62d985b11ac14ede25e844b20c54ed62d983c3206d4ece2ef860ea76309943b653af85061c1a15dc5df05754eb65b8818115b50ae618482b8a4e303ac93881caa75719fc42553a9864618f49c353a786523b6a9d2c2851c2d4e8e2008438a74307ec7db539f83f647ba804c5e9201143fe19f855721fe4cda8e2d1c521b1221e2a9888721b14e7629d8498a737060416d8e9aa733147c28a8498a20f150424c4649802a19223b9c5270a9e1dcc8834f478a7613bc7a353978a72158c7c087aaa10b45243368733210903be12780eea72b0c6431e90cd25314e4e33e835f27231a843ba8822a71f4c2c3eb538d86a64c62809c65320254e2e33286f50e8521de86b86e510ed38ce02e8fd29b47368c7195389868a463a7aac5371ea945f635d917ca40714ac9015095868a42528a0c31d2281125602c84949f47016c7d150a5a57642929c3c52b1f29437603190dca70b0e4c23380249ddb3bb46ed81c11d854dde18b9376a10f171484350c78aa6431c2b35383867e0cf419d8b1ea70313ac2738a7ea6670dfc0bc9332a6ff138457e537d851a1f64145537b86461cea9bcc32102914dde2428148a6eb37640dc8ec090a3171c42853739dc237641e28ee2a3cb123c8f253718efe46729b7c5d107414db6246828e8bff01842ff536b9eea43829b4c77f231a0214196820d061242d29b3cb0d1e7627729b2c013001202929b1c5fd0b553bfe2758c169d2b10bc74a4ecf838e06e47674de58a52149c5454de39bc60f0c6f24ef99df20f1477f53619dda376c0e48ed6a6bf3c5499d535d8aa63f9a99dcdf52676381a988c51f0a2a1272443d311110d431e863881ca6b7154c86c53598aa60cfc7f353578ad64d5620c835ca6a7006c00680a8a6a30354081533f82ee4cfa8d7c32d041246bc106534f8a961d0a9a6c1c11a2d4d2e19f884a9eb301747ac5349861209448fa51cd801a094c07b920c9cb70cbc8e64d0d8c3a34342f7913688cf119c72d534780de04e2403c255100d4d161e88f18a687198496b53418a5a20d2428c03d10a13c9e38f84da9e3f0c5c0a44f159e2a3c7c1e28f26a67f05ec104533d9e2a37d499dc3c31bf53c561e583d11e294ce6294852717914cde18c927ca66b173c3395221865e48749259220a66717f48a64f59a1ee3d6480553319bb2)))) (q (q (q (ReplayFast.packedGroup 6 0xada01ac1a320ca00d46a18ce1025a327201ad0650ba6011c398872f0dfa11bc11180cd006a32421c5c5230a3a145c29086bf0d6d015e02b8d850163174c05840578bba068c02384f7071641942e985dd034612bc02387310e5e17946a98d4319be00d437e846f04461f747fa86e71ede4fa467984a500ae0eaa373cd190382326a2f2c1c9037e325c2d6d065195a32447b78123192513de0238d5107160724655438b8c1a1a747f541a3834615dc9f041a3895e0b141d180470e62147428b85211afe35646c385dd244a12646c2917b0346339c7fd858f0e3a406c38f41a387461cc4290851d1076348402c8e1308ea1f7434c8ff50fda4024252838b0e42360c14b81a30d121a0463244af858a0e8c27b83f309ee45c43ca869d0bca0b141bb8047244a205c2578ca5195616cc3048839106e3e247fa9073058632446498ffb20be11bc37344af8f2a45c427b88170bca0b1402384af1ff60a0c2d685cf0f0a4fd441c88371f123fd485482c308de417c0828cfd0052052c65847858506064417482411a7112be3ca917109ee205c91284510bca0b1402385170a4212842578d8d19d2384c3ee8ff522aa4582257c02f009e489416485e5008e1ca42d993f5107220dc7c48ff521523fdc161916110ae14bc1fd84af095a32bc66b9073190a143c3c2813699af1ca46458cef0a1e03b440e85650032297a657c0470382335c7098d011a5234fc3ef82b300c217dc35f858f035a36546578d9299af07040238cd719b633743ef82b300c217dc35f858f035a33b46758caf9f66089c0298029195d205e91284510d3a179416280471ab632749dc8609106e3fd48b084a51ea2011c91282c51ab64ee42f2869d0c1220dc7fa82c319ea32748b084a50d3220e442c8d610d96114428b85210dd6097c40b84a109f1205e7fd858f0fbe0b9468d82970382205a27bd1710f2a1a742f282c5008e145c290932d244a3dec6ad93b90c1220dc7fa82c319ea32748b084f709423fec2c787df1a3607045424f7ba44a1794023906d278a16cc7bd846f20be4f7c65593f5106e3fd49e653f58d3a4fae0238608a79b17949e653df88de16cc34e85e508ea182441b8ff519224f368b084f7894a13da7bdd3c50b661a7483692250bca0ddc02385170a421b9c7fd84a127be32ac6488eb51c251b9e2d980470b1e173c3ef86e71956364c69490a91ef6459a373c5b30d96182441c8f8910b2033411183870dce4fac65353c5858a41b491285e506ee011c28b85211b1a32942de86cb278a1f749e693df09423fec2c785cf0fbe362469181711056188c3578d8aa7bf01b453f53cd88de11d482f8ce8a78b16f40238e13215233a4237905ea0db147438485210746136c836532d8f2a45ee3638d368d6f36047d986b6a2e31e542f28709058a0e8c1bb80470a3a14848b8917b1afe13446a485b307e64cb49cfc1c919454cb66bf869d0c1220e44628a8915021c2c41686bb0d5e36043118d82a2f745ec914c2c50f2a1b1c69c517ba2e21e54162917b0d8e2d228bdc0470d8e15dc64c85e50d3a215441b8ff510723e248b080cd094a3d428b8c7950d8e34c283ac72f06de15f43ae504f83f610ea820c733045248a2817cca70d7e32627fdc03f205d35366a681c9194d3fae397917a8d8b070469442c59ff60fac2e486c51fd602c42908517093214741d1870909a234c469b82c51a7d403e0998d369fd717243628d410bda3f86360861a8d8b1b143ca4b1f837a403a3cac72f277d02c6398872f20ca02c235bc41123250b1623884a718b502c658d86fc808f0efc02380b1058a1e549e28b1f0d6e32841e28d56963f0efc1628795008e02c49e286b71ac92c6653685230a2e1afc9cf843a858b02c402383bf058a12f49e286b714db148c28b8b18858b148c28b82c514da2c6621a916b086529b602382c5278a02c435bc72f0af21b043ab42c58d6e02c401f91a3061640cc83290250b92065402383bf061a0c041628a6d22da10a410680ad8afa02b2536cb191ac91ade05883bf0602145c397830b0a42187c35b91ef043a07ec5369041163e1274147857b26592c7e023848d1a662c6665083c91ae529b605883bf0c3e1adc8b585230a2e1b0421946b78a46145c5368fb7086a1adc21d4a6d861a148c18085170cc610e4362820c816329b402383bf06020c2c9dd8ca51ad23edc3df8795097a0f246d393c91aea02c4246848f209e0a3a536c047162e0efc3ca886114da2c6464f83c70af2328a58cc3cb07a615e46b34b17a79a327c1e18c9c94db011c43083bf06020c2c58b8c9f078e0f0c6518a6d19392c5e0238861077e0c0418583d107960f4c6aa8d6714db3edc3df84bd0162369c246848f02d60dac147486199420f2c6b240b181623eda423cd571ae60f046b2404780de011a302c5230a2e1f149d084388c0741949ef458b8e5e15dc3638756853f188c34f8646842b35649dc917d1ab9011e0239285077e329464e8fb70f2a085430285af0c06329c3318aa4842b328414f858b008e32749e085f5195205dc2ea9363192e0efc25e846f0bae1efc12f8fb7250a3294186830122e21c8c10a820d108e210c8dd885b1072182c0df86eb19360a14655429f82ee011c64e85d526c6325c0b893c10bea32a428e837f0a2e1ccc29186d7195a175c1df84bd008632848b88215194e) (ReplayFast.packedGroup 6 0x20f469a429f8bb61b2c2d983750c461a7c35c8715107220dc3a3874510863e24416885f053e19140b9800302ea1c5c205840f0e6e136411141938052359401a8d57250a35d42d98047032607f641c8f89042a178a0c9c4c5276506460148d65250a35d41bf8d570e66148c398851d0a2e05dc2e993630dae16ac2eb85f51af21a7c9128d7d1a3e16cc6a381bf1f46328201ac0291aca4a146ba8a6d008e00d465d8193032235da0c9c7330e5e4cd20c8cd570e5e104461c8d570b6608547c488390d7235e42088ae30c7a34d43588c34806b00a46b292851aea355c536804722d600ec3838d77032a097c2e98d7b03220a0c67284751c2600d43f1885b0b0618ec31e8ae2832300a46b292851aea00ec0ca85d31af6163c8b58d771aae16cc1ba8a6d008e1cbc257819115521cc40c984c11af9064e8b486cb0bb620dc0c98a41117a18dc41541938c721904463882a832335ec6ab85170e5e14846b9849908e22a2c52186411531033639884c0806b16cc709876d1f12162475d4029805229b401a81fd019a35d40c98d7b00ae14bc0c88cbb00761c1c0ca84af0506339483987dd1fea34d40238ccf199a014c6bc86b11eed06460148a6d006a07f40668d750326015c2978d770b6617740238733042a3e2441c85ad03220a0c6a381bf1a3e34d435c82c51af116b62d982151f1220e42088d7b0a2e1cbc2908ce5094211d456e8c250c7a182202bc0571a6914be0f181fd005203346ba85b3008e35dc2d68d790c461a7c2978cbb08223e1410a452f805214ba2d6c0290b5a178e2978cba8b5b00a40668d75006a1ccc1868301010a16b410641938b66011c39985d31a6a015c7d98d771976104410a87e1108a064c0f1829f1af216b61628d1f098b07046504193832612be6a381a383923282066c02914da172406685c903fa00a453680470e661cc40bb8d77095e35e42f18623034616ac2f685f11afa347c2628cbb23de14be0fd8d34898b05c42dc8377082208543ee8ff5105640243858c3a834700a46bb84af1af2188c0fe85b90b9229b402380111fa2078c0d18fb31976104410a897b12ce1f8433e8da8895f1aac39985eb0d210b1611485f70d350a9e399872f25dd07f60148d5680af1ccc39785cf03fa19ca01ac0291aae0a9c2e48057006a00a4536804702ee0b149128d47025a3282162c0df0e661cc428b872f0a4212846bd8a8508ea2a3c54c88cf0c7616ac30a8a94854f015c01a80df005229b402385170e5e148415385d3094235d42ee8d7b08ea2a64545863b10c50a9e0148d7500ae16e4014804703463ecc65d82151f1220e49da41a3805234d202bc035005229b402387330e621cbc6bb85cf0cda1a7435a8d750bba218c23784750dfa35ea01ac035007e00a453683a3008e0a9c65d805707e229ec20881a31aed015e16280571aed0b162e480cd8e661cbc06642a7805245ac6bb8d35005229b41d180470e5e3ecc0fd85c907e22a1c53d8641147d085601993d6834743cc69a40cd8d6a19b201acce5005300d426e80b1245217740148035058a0e8c02393b9019a183c41b8ff503460a9c64e41a389ba148428b8499008e0fcc53f40cda45200a401a9185019a11c465540cd806a1374290851709322a5c014c035058a00a46528603058a00a46ad803509ba0e8c1f980470a2e148424c80cd1b1900a62ee8035008e00a464e81c11a3634c415b86bf1abe357435c88371fea204413a8d63009233d2014c1a30bba0b1401a84dd07460fcc398872f042a00a42e99065050a2c6c3824029858a00d426e83a307e617740d18215005218cc2e786bf1ff640bc0978cdc805300d426e85210a2e126416283a307e6011c01480cd1a7d00a601a84dd0a42145c24c85dd058a0e8c1f980470052364c65384710382460c84e8c071a4a1f7415b8ff51b2219f48484029806a1374290851709320b141d183f3005212bc3628caa895f011c29185170e5e11c460284af0c7a18ec56c904f17e500a601a84dd0a42145c24c82c507460fcc02382b7005232a465591bb095f11c43638c008053137429085170932011c2578d950d7220e441b8f891fea00a40298cc120aa334a257c047019908565a48c9b0d7e07046a68d19042a35448c1869d0d3e41046a7421589ba011c29185170ba641947d98b1b19be10ec10a8cb683470b1401a84dd07460fcc02385230a2e0b240e48b49193a40bc35f81a30ba641947d98b1b192210ec646821588e610445f941a3993a13741d183f30a2e148424c8cab019b11c46014035808e12bc0d18035042a13146ac8d49273e352464485b10bba1ca471a8839106e3e247fa80cd194513de46a86df1529131601a8215034612bc16280470aee16c439787570d3a1b1c5a485dd0c1a20dc7fa88391f121ca43978a9f15562aa4295918f05ea34bc69880cd19310ade3599040842b12bc1628d8f0346352c6bf8215098a4f2c67d42159a96011c6918ca5037a21342f98d8b05623344093815719f500d60d184af058a00d46bf8d4b1b1a41946748215056e348c0de8ca4856f04b42d64215806a0b146bf8d8d0ba645f46c48d5b0a46145c69c8fb3197e10ec02bc411151d00d601a85b30b5e085201ac1a3095e011c3948057107220dc7c48ff5006a35446458d61195603362ee802f2152049c8b090911fee117c2aa83fb0a5e)) (q (ReplayFast.packedGroup 6 0x83439781718d8e4efa09fcd7f02663292019c0010f7e0c041858033027e0f949b6413f82e204fc6bd4171a08e000209fc03300021efc180830b0dba0a3c24780b1a0c6181469a408b875a134202bc3250f5e459201ac6cb20f6405437540338af64f82017c5610ead00a63898aaa80071cbc3ab4001805200bc0008ca5250a327a000c02f0002000c0148047006635546b483750b72172401a9033244a338c6b78e130fba3f842eb85eb0bda17c46b68d711a3a188c3658171105500d601483070616351401a85ed0be235c468e82bf037a4ca201ac0291a8a172400187330e6205dc2d580351a6617240148d5516323ecc4658411197100d62e48029037a34cc68e82011f66332c0608cb8806700bc000928500ae00cc6a581bd1a4617f401a92850266352a019c03300021b1c83a4057806600bc94280010006011c02b92250b1636346ad85170e5e14846bf849908e229fc54c86c706da2a543ae863b08962a2a02bd2851a964f749428047060e0c2c1ef93b11512130c3d48a8121ba363c3898a68806b35fc3e493b080674a1469c802f800200a4045802f1aaa357c35793ce805f022c000802f0e6600cc02b8ca8806700a464f402f811618040008029008e00cc6b6802f0162489401a8d6f0a2e14846b383f3093211c43578c00816300a46b68601008e35140e480b107e61abc54140b19ada00d63578fea805f00bc014869d1a660adc68e93bd038200d46a281331fd6359a01ac029008e48947f58d6f006a359a019c08b0002000c2d78047006648940588d95027e1a7483a413f805e0dd42d7872f027e349c0b885df038201348b39183107220dc6c18f890d320f7c663917303e62a1c5448d970c6e1c3209fd043052e0ad46cb85db0d9618248c188371b06217c1ef8717094a0eea058c7330bea1a6c348813f04261a740c9934d008e345c02682ba8067022c00080030b5e02c41ef803307be180402383070616353c0e481910f92454415e8cff1a4e29a414e81a08163022c00080b1027e360c0998d4e832317f42fc8d2727a6365a09fc7330bea4fc2058c37f0116000400180470e661cc40bb80b10bae16ac2e98601169200bc9e890c327dd02c63008b490006011c0588f8910724162058c7330162015c6c140b1a13a04cc0fe408b8002000c2d78601008e188c2ec81ff011602c46988c991a5e2d241ba8191024e33c480783df09862a2446287a9150220b43858d408163000404581ff0bb2000c34f8047027e06447c481fb04520f7c0d181c9016108a600185af0052011c0bb81fd0392183441b8699045235842e99363092a2c7c68d4229808e00bc8b981331b0a174c1c541fd9a8635246a884fb20ca337a0fdc001000607fc045869f0bb204fc0c88f890c4607ec0fe8d43213a35220fec5af0e5e07240fe86c7154d07f636e85210a2e126436388d709ed07ee2c580008347000c2d7804706020c2c6a1802f042a45cc0fe8cb68323176434f85af008e3aea09fc0030b5e011c75d8c9d000616bc02385170a423e2442c8215191a07ec7d987070ba6064412f8cab09ba11c42c184990345022e0ff85d900061a7c2d78047045220e441b8f890d32022c9128193027e327465582151c26323414d8c90827f48947c480030b5e011c141813f1a3634a410a8e131966336c14dc1fb275d0a0e00186751f120a7c91285d90b5e011c14d82a702e20704026843d03e60a5c14142a79a36331410a805f055632ca14fc5af008e0c341838213047210f468d8215005e32cc6819172853716bc694829b042610f214dcd6119a6085402f82ab19810a0e10985d90d3e188c9f38f890b5e0a0c365882d0d8e235a141cd6319aa085402f82ab1985022e0238c990326345c0e0808a8453000c2d793ea83ff1764001869f0b5e00a40238d551a66327c0ff8eb5008e085465c81fb274a1c1c6b782831c26338a0ffc02f0bb21a7c2d7804706020c2c6a281c910aa20e47c4821522e632e40fec40903f602ac518870683470e1c32086c715ed064e28e85210bfa410c03290ad056a3ea47cb83df09a9064665183df0b1903361ef8454800700a40018d6b0d7e34ca001d2850006362435f8d3880071ccc00180578bea4fb2019cfa522b5000e00186bf1aba36442ec8ca7005e00cc2c5805681631b1c54140579aba011c6c080350162364a01acff320a500ce35f8ca706020c2c6a681c11a4a400410f9042800705dc001803326c6173c69d40339a2e070481740039a62000c2d980471a7a17643074003808e20e47c48d3b22d632d4019917308121aec153400194da000402b8d76800300d46ab80291aca4a146ba85b3008e00046bc81fd0d7100060c98d47005235949428d75006a355c2d980470e6617d40d180010d3a1a4c69a81fb045232ec68f93e50429000601a81770e621ccc0148d6506fe17d42d5818d03164a146ba81931a8e068c0c880470afe20e441b80010bbe176c68f8d7d009233dc0938ca0800335ec6ab8f891c2633946ba85b306ea145c3978521000203346b9849920a611c400183871532296c31b92a68003351c6ba8d7b1aae16cc1ba872f1afa1b2c14f90431a3e05c40ff829b1056000431b8a70853f0c1c18582bf058201947584193805235949428d75032235ec01a81e31aae321c02387290326347c8218065052e0ad46be829f1af2) (ReplayFast.packedGroup 6 0x1dfc0a48147010a10d42a083de8c1b1abc93946058e9a3cf499b46038592402a2f2c5510ac9178e46088cb102a237a2eec33d06b516b62ce859506fe0df42d645dba72215aa2dccec9103d16ce00082088b5f4fcc3f745ad8c360fc22c6cb172775162e19090e48b13270c05888ba8b0700041868301047608222bfc63f229515be11d829c8a5f151456244fb825a396227bc3191fc9139616c8f72898b0dfc1be84c522160f0c26cc3cb1be513161bf837d1e260a7c79144c188320d62257c8b3016226e224ac4e70aca3e0c0e544938a5614a44bb44839f06450223ac49102a911ce35e874287b3151c1ec447182761e243e98358884f109c77c8dea88a70b641ac44498cc246aa1c1c37d0706392221ec33702a90a3e198828e884f378c1e583d11de910461be83830df2150c250440f8e5e152c7af440b8f1e051a1f6c31924cd0f9e12882df068e0af21f2cf830ad50f7e05880eb13350ed619f918e874f3f7c2b14215874e08541da43d987020df488143b58b3a0ed42ca861a877708ec7be43b586fa0dfc1d3857d07d90e9e072895e8577156c26841a383463b9214ec3491ffd03961be837f053a0dcc07286c105750e2e985887a85770df41bf829d05760dce78a83c907a60f3c78b429d81ca0a74360838b06fe0df41b981fb87820f1c6fb40e583f603921c5c37f06fa4cea14ec37d06fe0efc2ce8595053a4cf430c8e06853b16542ce83bf06fe0a741e083cd0c3237f214ec3bf06fa37d40fd829d08b50dce6f882f9879a37f2072cdff06fe0df478c83c51e4102c605880e50af60a7614e837f06fa15f442342bb877e0ab62ce85950c3107ee0fd837f06fa0aea14fc3d12489039607280b1055a0a7a15dcdf305630f046fc429f877e16742ca837f06fa37cc6fc83c3053d0ab607280b105620ab440f856b03f70f3c0fd42ad81620df43bf8f45055a46348b280850c6610dc03888ca856302c403888d2855b02c41df859d0b2a0dfc1be83b51e260f2c14fc61d2215039607289a684eb09d46de41fda6d64692072c1fd053e039440f877f231a02147a291650c6636f406f837d0f561b74968899681cb15ac26e80e5132d0a7e05883bf08a9080626e881f0ad505ce0b9817505f107f605881fd09ca0ac42b541d5847a3f6a058c0b103aa269a0fed2bd053d07562bd8575055a07540fe93db06e507560088141003e257c10080a703aa25a415d809108a232ec1b9c5711ebd0aee79c8990842b0dfc1be845107dd07564af81d509ea0852114c3270433094416f90b483ab02c44d340e586fa0e0c7cd8223057502c629c82b7071625cc156895f06e60e041be881d103e208c41487b50ffa1dfc7a282290efa1dd46de918d0f56459406f808501621b7431987dd0fce4b4421b843b111a113428b899112fe46dc31a80870aa2039437086cd1236233c0ea80b90d02086406481c10d45075647a8325027a1cac48481d5027e16143e58943067624b2072c5bd0eda20ac0728679016e0e9c224438b855a0e2c40f83b58efe3d148c6841122c90e2e29c82b6870f02443dc42bb8a822b12158d371103d0ab61568539134e0aec04282b1055a269c048853906fa25cc4c584370aa218cc2b48f8122c90b161b7936885630ac415689a70a720aee8c6877f103e0ade14d85688563024404782ad134e257c29c87350b52168c2ce85950b4a0df44b9844d0ec226cc4c588fd06be207c09f91e3121e1a5405c86811c950ab62be837d1aae0a72100c44b04010aae3c8880908ed0a9e19f8358840314f4100429f8032247a14ec5710aea3d7a14dc55113150a1627089a08507139c4cb42759eea4592114c77f1e8a36f423a87aa842b0df41c1853b042a126c111c6dd01be48ba10ac37d07064e72100c38106fa44c421a863303ff02146f741fd88e211cc91741fb86fe0df41e48f1283473bcc2588e7a83430ab41da41938b6a18320c8c3230c7a14ac39e413f84764e9a058c5b9042902b624d90c90939016e77481c51da9014e21385cb0732124c24186bb0e7e42142b78452808f00dc11140358bf22092019cfbf000300d40008d47006635cc0998ca0800300cc01a80010f7e175428b8521050a3fec24e80b0806b014c023803520ca00cc9ec8fd880a7011c00087bf006a0a148328cdf025e326a023c03520ca00cc00087bf050a011c6a4404f9402303460b8c150aa64e5a023d3d9194500d60008fb7006600d42ea8ffb0a2e148424e93b720c647ec2148427061a0c04826820c806b000401a93b7097a418c2268002806b00cc00093c10bae1efc12f8043008e11bc0c883e707b2014c64d8d4b1a9235446a285b1009e00d46a985f30bf6353c68c81c1104e20dc6978ff5199209d46794053800206441ec83e706021efc185828f01ee00cc9e08047015a17cc2fd8053274204fc02d8cab1946327c6548c970b6204ac0df82b11926454c647405b839217ec09981271b0a359c6908cbd19f216c402d413f806604fa029c00103220f9c69c800103220f9c5a493c1015a17ec2f983d90bae17540238c9922ee34cc41b8ff50d3200040238d3d1a2e014c82440ad800206441ec83e70f7e0c2c81280330a3a148426880ad169227445558a9b0aae1cbc554853906020c2c85a857d103e15a454f40ad80021efc18590250159064600083010baa3edc186916d0e46))) (q (q (ReplayFast.packedGroup 6 0x14bc02344999072457441d8d708797000401580010e5e05c468342999f4a014a0a7c26700a6053c7d286012792359a0a7c3d3078e3e9464f405384ce0d5c000830d06020c2c0df86370b520a641e5814f0c1632546518cab079a32742e887d900a61c8c1458c91194e323410784988c17000418685230602147428b830b0a420f4c1e88d0f1b0a35642e887d900a61c8c1458ce71b02083c8c9849984c207a451e43cb9a920f4c64d4299992e0f4c690414f80020c2c18086dd051a06fc183814f192a328c13183c70c16327c3d482bd19260a6452a414f80020c2c18086dd051a06fc1e983cb1a1e359c016860d0b7e12643cc87a90d32053c67c463786ae099c0df8a848c331de493341bf800206fc30c8d08837f00040e281bf1a0918660e281bb1a3118366a482631b0912661858307057e352469084991b0d182e6568001192a326c183830b192e0afc24cc1b722ad0db60b88d4684cf12641b642658002099c6848d1504ca3362133cffd04c6099c66f45cf8b86173a2f1c0011a0e32d40f48d3a8b9f1ad4337436d86da34e22cec7d90ba20a2c37f436d8e5e05c46ba435786da0dbc2be8724838f3fe41ab41c1800207040e38d0486db12646ba859d1a3e34d41b680010e5e177c01585b503761d6434e860b107220dc3cd86991942013401681f3030e0a5c7d845b18e621cbc2e893d48b5b00042da85b11a2916a665083d31ae516762ce8d350d6241022cec4991aea126469a8fa50b3a00040158d651af216a40e38ca08b532a2453e86890882293c1138ccc8b4b000468981c71951168e74f87d08b3b3e944308d748b2b00041868301040e0ee42d9452f88de164a27bc0011a2e341c0dc8c98898b131427b8b4b0cfa2d3a27bc6890d0231c2262cc4b167a19fc62344998c3e1b043618d348927118c277849888a7055424d849d007a1744211839c883303ac0a2440f86120bfc145438380863edc7ed8fba854f298c16c8a76850b3a549788742850700442e7915e82df05bc2e080370ed5004624982a71166004426e82850a5e0a0a142c01109ba0a1414180fd07050a1600885950b4a0a1437f855f081d10462b0875a803f15843af40118022253c00f89be87db1de41f6401f842a26e4397801f132e149c8cb881d105221fc3bc841106260c5449288fd1e6a24cc2c2890f212a262a208c2151372007c4cb8527067e154c7f24215867e154c29584f6803f0a9c459833f042a007c4928313271e0d621ecc52d232e106401142a78ac200447d0421581fa1042058c31308a5008e18b82a6803f00444a782d9124900464df8011003e085434a87570162058c10a89a70aa60f64397854711663d7c296815f0ad2105440e914f121d007e34a89b280231a544d98011003e19fc487401f8d2a08541ec84590d89004634a80b1065208541ec85a90b4616540118011003e08ec20a8459131619f46bc81632052029c7b487410cd90e061a384c486ff154c86a437d868a4eaa15bc34904761882156c5530ad102c6349875102c60dfc1568163117608544d380b102c60ab4456869325b20e041be8459114a151c21d863327250ab610a89a702c614b415b881f0efe207443f8693055a443c481914111d214b42ce88f111ea42fc20882eb01be051a15bc215056e269a2cec1cb05d60c8447c88f1217e240a262c2df201512be1b8836f1d4237740e18ed886ff08544d3852d11650ab647c910f1159039641f860d036e374a058c8fd01ca0e041be80b1086a15242a384ae816302c415689b30d721374072875107020df4008801f014a4c8c3198215134e26e4295832322de15aa156c69d0b5a02c64af80b10b3a165430c84c481630dfc05880e500220df400f80a5055a10da1bfc0e507020df499180b1055b1ad426240b1842a269c072875107020df4476896312c2154c29583230162227499186331f290a6e295856881cb178c1bf837d01ca0ab47928f1d1c060f1414d42ad855a168c2ca9158855b168c2ca82ad0ce61d4433842ad81ca178c1bf837d1e4a3c7479983c30537255c4768011003e02a471540e58bc6039414d8751098a1b5a14dc0e50bc6131431b40e58bc608544d382ad0ea218dc07284dd05350ab62f182ac8daf23b44ab863f12b51b161b88eea8bc70dfc1be85e307e10a6e4dc897311fa0a6c40a45e38b2a178c2ce861a8d7f154c89145e3842a269c2ca837f00220df43a883ef07e213740ca802b0bc61b0c6ec81c306de3b522f1c5e30aa6238a35cc37f06fa0fba35bc3fb05130d1434480b905111a8e042911a8c6f255c476864112c118d6439873c8b670c342d9460fa6ea00aa306cebd03763b621ecc3d90927269c10ac57b04290f661ec860d0c1e124a306c3d90d4619d430685532696212c2b489390c6e207431a90c10ffa02bc857893e8d4749cc34ac7510d27058c257460fa4e61d441ec86750c1d19167828ef707863bea306d2730c1a1aac358837f06fa19141f889628cf3208c3be80ca8c8b0dfc1be8ee91dc20f0c771463985ba4d5231bc33f0686249a31ac72d0cea207440f887f0ffa1d343a482f5067e24e44a2893f07f64624221460f92e6253c4df8529269516261a1884a87bf0f948a043d9a4e60e041be83d90c1a1aa499143d9a4e60f7c35783d887bf19d41c0837d0b12154c30688b30a5a212c2b482eb103e) (ReplayFast.packedGroup 6 0x341c0dd8d1686d30da47b5474982f205dc70a8d9d03723842336c66d12411d1e7528ec703723782393ce9b1baa06e475e466d8dca264a312c17b02fa0ca418745df86960cac7b545b981d2229a2c4c179002e00840be928f023d0a7619f829d21ad153607580ed112d1126037926e87a3224c049889e85430c7495c429d90fa1de40584283847a1122103c72f066e3daa0c5c5ef211904fe049809113b9013e1e883492462075c1938f6b23c23d5c2c2824d040e0214141804f1e861f0c01d84990316028c04d8767027e16920dfc2eb0b7104fe1a481d70cea15dc117819b0bee01840b0854d0abe1c9c0df852d0ad2207440f87c10efe04fc0a482eb10962ab463b8bbf05aa043c15041bf837e15a4411877d053a162489589d4853b44ac4e341bf8a56274c5148a3b13ee27ea0c5c1d707a2161410383491eae013c7a1803b064e3dac0c591e1246212641ab87c3050615840df874708b2025c2ef85cb00c2055c14e45cb8b9636e4741812d1cad172e2e58db1024e398a2e5c1230242379a027c2830ac2081c1a483d103ae0c9c8f08f6b037e48c410282910dba1cfc2e5848f0c4a0adc24c809d014200f437e866d0d761ad41e58609095e17f40af83f108fe4c84158804e8cdb0d2419381bf040e0814148873f03ae47842e583d11eae123c31292310932028433685992691189610282910b961cfc7b592310c4a1aa48ba8576891f08d4247822e8e8f40643a2c0a725410a0e0b38018840f0f442c2834903ae0c9c7b59231040e0624141857725411746335875685070c9c0eb820703120d241e891e11ed648c42e885770505174620a805d056d06fe0eb83d1064e0d240df9213061d06fe1a481d7037e3d0c19383d124f506fe1e885850692052c0eb81bf0b1e19a482585d1045d0ac61b98e9905621cde0fd8df08ba3029c0d944af895e17440e292a88ba337040e48e9a837f0d241e881d7064e47847b580392462126431281bf0aee0a721e8c32706161cbc3988001051a0f442d985cb0dfa0c9c185800105160d2418683d1040e1bb439780f70e6e059c3ab43d182ce0c9c185800105160a34399830d0a461cc428b872f06921d140a582cd015608d411781bf07a2174421986af0ead1d163978757064e0c2c000828b051a1cc4397874501fe1d1a3a2c32706160004145828d0e621cbc3a280f70e8f1d1c37e474586920c343a4876b0d52178c3a2476b846a4aec2bb4749864e0c2c000828d0e8f4cbc2e585e31692291a3a2c0010e661cc40df83570d56039445f473780020c342d982070d521262053c0130012029a394c53b071a3e3c27a851f09351c5e29b809126ed1c560ef90128e1b1e04064470789c2159a382c46b02261352373c4e123291b7e047928922491b5e18c90cd06b51b1618b808f242e4de235cc3370a9603ec8894699867e02c2141c1d7045e3da414182068d2b18cc96b440b862e102c0114693867e1a0e1898539257119ce3bf8f451b7a3d7439d4203890a072a0fbc1f704060c3a337c403017d19068f4910e8c6f03a416c91e9028518d602f83b68c1b149c2b342118ab60842305c03d1d2a0e842e887428c13189c03d8406802300449c245df80224c922d8c01123a516b6008932a8b57004492545a9802248822d2c0112401167600893128b2b004490e458d80224aba2bbc011241114be008920a89330044852448f8022457a1e8c011230d0f2e00890da86af00448d34307802244f215fc01122750a66008914c84cf0044896426580223e7a0f9c011202106fe008900280a300447f6404d802216aa012c011004900b62ef804d0b6a070c016805103e60b3c7d593b280a3177c2da81c300a106167d48599080d053e01f8fc0808f011c0a7830b060e0d5c0238299057e0f2c0c28267037e21841328b1687971ea415e9180857f011c0a78d3506ae0a641338047030a053c0df82bf192e0f441328d1a857f011c1ab829904ce06140a7830b060e0afc0df8499091e09941e5449986ae0a641338185037e32b41e882651ac5123e0df93288797350c1e88c9a86db14ac2a98634859b00e481c42658b2a011c2bb84dd06ae0004180872f06164f1c2d886bb051a0b341328a6514ce28f452f85e30aa610a440a8a5685330d5c13380471f4a180400083010616053c9e38b49030a21842c685770d7616c42ca8725051a0a6413282cd891e13fa14cca3d0bc6058c21480aa830b0d5c1338047029e18045a48a84829f15ec1b8872480a714c443b4047808e0d5c000873106021cbc185859d029e305c0c2805304ce0d5c000873106021474183830b0a420a342d68b711f4a2fec41d84d118160b341608298859b305c30080010a46147428b852100c22d2441e85a50bb219f434486830c1230445988837047a089c42493ad1b4620cc434429997461c4c1668d52830b053c5424047829e014c1338357053235647d280011a1e35240e285b50e621cbc6b38fb5206e097c30688391f121e6c0239017030a11bc38285cb1b0218fc3208d370b5235ca14cc14f00a6099c1ab829907960db46a1813319390db6397849906da34ba24cc5b50e62147429081c50f3e14bc8c28d6f093200dc2da87310e5e3e243cd8047202e06140c3846f04be1c142e58d6b0c7e19046998d650b531b1c609452f8b6a1cbc64f8cab1f6a40dc12f88391f12)) (q (ReplayFast.packedGroup 6 0xd4403680c9105b02bc35882388f8700844da466d863211ce295863d10a505b61b880210eb1005e1b880210eb226ec00b816d0482252a0b6c021002e19b40b688dd0b7226a42a987c308e622ba3e1c5b913521f0c4ba85290c720ab20b6c0210b72005c120816b002e19b40b687c38146198c42c416da66e1f447a287cf10fe0c6400b869d03c605b4431890712d62324445852b26b61f0c41686d70bc21b2c2db86851e82213a431d3370fae1fec29a82ad1345081e0bc81770d86369200bc01706e223ac48289531e9624ea00bc0170042081c2dcc1650045005e1b882470d8e1af4010801702ee007405f85b910c6244447f898d0172382472781e90055218e4c3852b00424c5c2a88fe7067a23948908863115d16e698b80850cda0d6c3ea877d10d219b4295835b0faa1df49ac85b890d32444346898c90c7008498b8165134614ac4c385510cda3f9a430c52b06bd217e31d8535067e1b5a42cc17b02ee0ccc107485786a2177a42ac17902ee1c9a426c5470e8521260c485aa908f05dc01281dd03e63f740d8484384ae43e241fc5d51ff520f611e8f6890770cdc9a74837801a002408f42c38586419c709483386463d4c39e482d8aa60cfc16e92be85030a048a0481184161efc21b405b80b600aa400ce65024237a2135c31304d5178e2a085e283ef00040fb44198a6610620a7c001029d07ee1e481fa85730c0c15c40ef859e03ba3f1c00120791f860008fc0842313bc10847058abe1c12249c53b092518262a3938a8a5f0c1429745b3884a1822180c3010b651f4e0bc93628f97195c8e347af8002325213fc0011a21053613f814d02091e1e1a693028f0b17ec966426b867609aa3a4c32f146106ae8ec81aa8e2f0cf488246ff86064d22154c3132289087e154821e8db7170c84346b380023722297c30d0a5d192e12c86da8c830cdc3b3866b014647ec83291b08c6f14ac554462583ae470a280c33d0a021414223878710020bb48e044c18982159a2efc72f25e5169e2cf85970c350f46312836886cb0b2c12781d285a3154c88e4283866a0a0a010c72f00420cd47b5836706a20d3c16885df0ebd0b46010833502f605dc330820f010a26ec4868365110a22243be87790d1a24ec46682d112510d9684a8986840f23dc4c1890b1e9626aa010c00f003a0084052820706ca02141e8834f0b4e1f4c1ae87d50efa261c346890c8b73263c346891287a3003c00e80210f9602921b2c36506d10c4605c9340804300842ef910d0a9a177c3d740218bbe268c2a685df0f0a1534010865f0b4e0c4496b82fb06720d441a7815d241e0f4437f843d0c6e125c96745a78bbe251c4758953127616e47a5820706a22412188c54d1296008432f85470a9a0c440bd872f02fa0cc4187835102ba46fc3e982430c6d0f461e885530b7211cc44988a11e962252239c52d062e3f9a188c5df0b2e169c381874306220cdc23989470b7322644759121127511ce4d183d1067e0d6c3e8877f115e44942dc88f287a3240445b9121131d00863a4837100410b5e19b854b08e5008601087490bbe1cbc12187e306a23dac19883d111ce224c45f88ef11d6240416b833f0e2d0f461e8864b119224d448a889f05ae14b4320464b84860d44125817902f614a43f0864b0d6608e405780c7106a1df4450882306bd192e0bc81771b3e192c01547e191861f8419f88e08fc71d2412187cb86a2081a010c7490bbe003c00b8021003a23dc4b680930e5e1f2c19583651ed51f2e2ef8019123a05ac4a3854b040e0cdc21e82d9069e0d4419c80df233624bc48587d1049e07443d887bd03a64a5c915474986d2177c0bc81770f9605ac103833902ba1f843a48e310182372c6e081b70c6d1f8646888c3117e232447083150a524d723e5c3690bbe05ac1a782068bbf05942ef43d190220f423d4c331237d1bfe49882cb124119b619f833d122518de17381e48bbf1d4c4a5874f115e0c5c4dd87a9135d162618b86368a9b1cbc2ef42818efe207c3734023915e008c4da82810a9a05dc2c487cb0fc1162616e88d88a9b26d42c488af0b2e003c01085a710590a064da8589115e165c00780210b4e20b44da80230cda22ba011c2c90b1222bc2cb800f0042169c01186ff02023d1c2a6883304062662011c8af0b1226ec164833f0046080c3e8877f136a0b243f191b9065a09fc1408f4711e51f863f08b0a90670cfc4e0479f8dba1e7a416c6ff02023d1c2a6482786a61d6240bc5330d892046047809111dd19b619688108a9b19b42a6922e902b023c3a4481182fa05dc146822305151f2e19f83170a721f2a3f1c33f062e05f40bb85390f7247dc20547cb8f72429c2054589915e0c5c2cf816d0b4e1c743e589bb067e223c4da899d0aae162410186930046015c3dc87cf0b6e21fc3a690d90c461c3c38591d08b1305e4164858900e91f8629c86408f9722bc4dd87d300461f3c43f87ca8fa70b4c49847cb933a420449847c98376325a3e1c52b24bd1ee6913835884070c5c10147af840e05aa3d4cf3f130d1e7e06f8f468f2f154c3a64795811e050a306c4e70c191e3e2958eee8b7303c48cc88e68a9b15342dc89188f0b05ac103875a887b152c21e436986ce0da22f1c44d23a90da63c2836911f6003c00e8163014a178c3198797115d1e161b4872f13691db60bc81771a72) (ReplayFast.packedGroup 6 0x4ea488f8a2490e73b6c40f486990c23122431c2670b812166344909a905b021421e40d781ae20b242ac2e900e90ae606b823b0ade0ae4416c061023d1ffe344934a87ab19f49a5429b85364cda1bdc1d7041d0de61c89126855726f41ea8553055614b41bd837922721e7e40f856888170cf492c42ab8556102c4d245318abe05ec0b043659ec20d92205c8b1081614c441643b9866e0ee488a879f08791fc604c809f00391f662e285c3107514c63ff89b708161fc44de84eb12ba14c44b8852901fa154c396856906f60de440e88290a1e1de417a87d88a6305e44c489b10a62058c4a648338a8a04640bd804d10b120b62738994903718f441947ff82c6253440d835d0fae1fec43089888fe313844cf47d99246058c058894c8c171b1c105449d8a8a118c24e43b980821f64867883a81fb118c2a2860b0df24b5c07e8e5b077212823cfce951075182e2a584630df203f424ec4f10939181e235811301e6342a205c8b107aa058c4a6881b26ad0f5e36e876687430cdc2a5860b087a010475c83a10b9a20ea1eac9a505570aac0b3894c870f100401043779e8a1dfc6de879f0f550dd637c876685570dd41c3895d02ca21544de874f136e20b429c899f08160aac274899486eb26c41c3816506ea26f419f853112b2228c495806f062e0d6c3ea877d0fe203241ea80af09c643044c0437586760e1c1ba837705a62574458806f062e0d543ea87f107ae181c46d4729a07e0edc2c78009073914262fc829487ab0dd41bb83d488e3164420342ab855622c2209c06f08e10e1e28484510e52104c225896f070e059445547298a12112c209872912ca0e1c0b288a28e53104c298872902ca22e2394c4130a12114422587fe8a630cfc29845098a121ca4434841302ca22e43a7886290d3059445a486391560cfc29888a290b30e4c89a47ff862e0e1c4bc896f1e7e2592394c9bd0a1226dc20983170e9e26c479f8988855726541ba837b0a6603ac15582768a13142442a84f509ba1ca44ca4531a17e1ffc43145098a6226f20ffc38d0a121b748fe93990c6607fc7f7482d8a7204f4395837b06f2155c28787cf266d14c642c855710d214c442a8995027a0504416486990b2104c42a85570e560dec1bc813d0a72143c3c692511b7a46344b880df010a477242cc99f10b214c442a813d028226544168559131114c629c853102ca22a242cc8590a72215242cc413081621560b288b08817206c19f831908161e7c3dc473d8dba1cf431991fc8e5314e41ba837b01d60aac8ce441382ce21644a88955127a21542ac872b06ea0dec1bc813d0a72143c3fa8729082624da394c53906f60de4395813d0a1e1e3420483250a7246340a3808501be03ac39448638ab20ddc1bc867d0885104e048841290b31d4c4a6485582ca226a1c3c37506f2494429b838690a715b4010482d8e560dec1bc850f0f1a467445848258256049c6d9481b85ba236a394c9410e5224da40ac6dd25651fb62af90b8827701b416d813a88fb0c9c803447b88f6140c23e450181720cf42a885011fce0d7c17690eb10391ace0fa86b28f870a640b047859cb603f419792b103ea0a2a31cc165065e094407e8e5b0c72058c3ad476d8ad61e048954639a5ae1be48fc461384a241c414941c7867e1cb40e88315038d17060eb82fd04ae082441e803b003916e640d82a68b5f0acc15a9110851f094414745ad8b3e141414445358b2a3e0c98242ad8a6a0ab2242c31301d212140a145098a8248bc3d580df10f638bc309405389ce435c029887b0a121fec30645a9859e0b4c5b54037971a317c3728c7a802f00dc00b45a787b6136a2cfc3450d12212a2cbc33d1fcd165629482ac8933095c24c44ab862a4d62253c4ab094e3a022c6c01916dd15de0988dac8a9b15346f481b91d5115360db81bd1b8d0f461818f6c85371f5c3fd855305350f2e43f87e880b301642d787ec806b3a0474484a71d09003e00780348023003c0084369801e16b21b1c00f0b510d5e0078594860f003c2c642bf801e1e1214cc00f0aed099e00783ca84cb003c1ab417b801e0c1a0bcc00f057d05de007829880a3003c133404d801e0992012c00f1049008e00780508043003c026401d801e009200bce390b823f3a007c02102ee05e400b88670b4e0da43a7836907a2167c010801d02ee05e400b8867214605ec1b182e91e86008c00743d182ca0da600e802106c605e400b82e909ee0da40bd816b065e46fa1b4c01d06c60b9a00ec59f0b2e005c0bc802102ee039430d86b510aa008400b817b02ee0b7416d894b12423d0c1b4400f801e00740528021002e23ac40a889886c7008400b859f06d20ca41b1933f21461db21b1c01706c60f42103c5e30a3e4b020bec125025e36d20b6c55b1f2d0086470802102da230c2dc88d10c6e237418c935882db05dc00b8369065205ec10486330a9a23740b680851bde058c448416d802e05ec0bb8fd706d1005e41687c3004216e44c380171356238431c8860802f005c0b680210b720d443e1823f02f205ec0be9337067e15643e787d710fe1fec86c874d10c21c2433a88d1003208e40ab8207058e0b82416c01702da08fc11e88eb11861f0c0bc817b10a622641a8806d105a3732429c01702da08fc4298165128d214e3e1801702da08fc49d88c302f205ec43088230efa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95c15e41878c0220843c4881d0ffa1a940c38205027603b443645d38b72174c1ae43b589ba1c241da487b80361e0e23590788ba71f5c3fd835f0f0511c60eb83510abe1cbc2a587530ba6177c835825b003611ac38184710a4921e61898fe690db2f442d68b24905b025c41645d38666075c1a6876b0ebe1984141883b0ba61c0a425c6611079209e2738c68898b149c26247ad89ce31023c1c59518391d4e436883a8d4b2f1c2cf8b208c03154c2ca856709ce2f22262c529184d11865ac85ad18a90f2e2d68b7e840b29cc97e8a4c830f2d9458786b716cd051610381cd0ea631b442f814508c2289a0a2c20706e20dbc0a2804f039a1d4c42f832b18da08143358f69010a289c2968187103e1dfc3528b88840b289c63a884b040a30b20a2c20706e207343a8875310be0514262860118d9051610381cd0ea6217c3a883cb10be081c0e687530ea221ec0a2836f06e20d9c195872f04a211f40ec9247203d051610381cd0ea631b442f8207039a1d441b88753028a1314300ca270a5a222463a44c58cd64b5c27c8601098a1a5c7784145839a081c3a8875310be05141e5cc6d0f5a0f2c43c82050b2a31d2102c81f0efe4c145c4414590be073410387830ea61d4443d836f06e20cac00c87ad0796051443e820525ae13e43008e5e828b217c10381cd0ea600643d680df104e051243ec40f21760a423c1c7510ea631b443d87ad0e420dc47128783169a0df463a487b98521eb41e5809110f330ac618837d166d21de00a8009020d21a620e84588a9b15346e88e19018238ea42fc163040d18069848c6c840f0734103874f18de18045f08a27062e31d479f8c4890b747a413b484f88960e3427a83ee8f170c4c16c80ed06aa1e2c22440d781ae08ba300c165040f31b43af8be110b6180463a884f0aa6073432f860d18b615ac96b84dd040e476a42ec76705060cd432f883d007607547f1485b8c0231d45f0884b109f0cfc414877925322bf2300c16b18ea1d7c0e6866110760cd43008283107a094c70b46018c022d32425c595185920b604e801c904f1dfc40f81869037013441647ad8a5a14a450247a58cce1954010478398e2424c5d846258b6e189236bcf8106bd0ab679d8f8305590a9615288828d4b0c740a4463b864a14e431d921921e11a2e8f890188c4b1b5c427419783ae1abc35d91f50412163c0cb46058a5615a47c090e08c0316b462443cb944a0f2c51541f983e207e418743cb94460df44f141cd839a31ca155c44b09ea47f20e6c087039a1a9457e816505564cdc63a42ab8fa21dfc8dc8a2685431a2c3d28782839b021c35282ab07960a840b281cd0cea289c29c92f50c0207545bd8b8b067e156430241cd869a059418c8353039a1804227823d03aa21a41748ed48c03217429c92f506320d6c77787d10dba1dfc13b8dbd01be18045c3832d0b0a094442546018632206c31280470b0a2dec79f8b8a839b28ac50889cd00da0b7479f835d144a1f54227823d1f221eb4310860103990a8604382ab0796217c33a86a510b6059418c835b0f9e21fc41381d510ee14e41508b7b1e9a2e2a43bca2b1e9a284242fc08705560f2c1a881d7104e113c11e8f910c423fc411a485b867e0cec5d94827904e1a923e3c5b70dd71bac42d87c68ed71cc47e543cb85561a9404383cb02ca08f4513853925ea1dac42ec33f18e91dae18c925906b62dcc92087d08797021c0b286a510ba1dac19f933724b21f3c61583cb183521765028a2510be28aa36bc8450f050aae15586a5010e1b5c5a6481b987a3cfc62e46d782ca289c7e187d10efe36f406f85391e3e021413b833d1dde1b7436b86330a7a15f421c8c5b0af64c42155c6a51036021a0b7c2ab02dd001e15580068f070aac3c147c785561f1a415c2ab10551da615587689037206c18c885d166e306c19e835b0f9e21fc84a8c3090bb102c5a6481b903621740b28a110d6e28aa42ec1651409206e0b289e28d4b1a945f040c980de03223b5cc711e7230c2352c167010d19b61a8816083ab0d44331832d03ae08f48d681d523c20c04050826524621daa31ec06f0195189622584f503fd176633180a321a10bce1c2847a810f021c6364207840e179c90a408798e60bcc04345b5847a1892179cc4910c220a43bc835d05ba2a6a0f3c2570531061e1af8884811b14ac9ca881b0cda064431e82f305ba0b6443c887b0f661dd43fd922b03ce1a942b5808d0b6a061c2ec84eb10b921a616e82d914b9165e2a88596810f021c5f0484b80020a4a129c23d03ae0ccc1a891ad23c249a413282350ed603cc91882530a42370a323c0a324791406340850088e70cf41504087810e31b2191c32308e5021e0438c731096058c434823b0c8d21a643b8afc9097021c6398163047e191a3d5cafd03fa30b2323ca2708c20ca476d881f10d11186624912115f90ffe1fc8446810f31cc3ab816318ea21f45a681e30a56154c2b4881f1e8a1dfc40e887f0d3a1cac1a2859f10961d2c3428a11027a3cec8c6919d1b7a1eac8b2808701c216dc365864710820ffc230850e90fb154c43e89e3223e2aca43ec52b0aa6167c43e911f15d521f6295887c9113154c2b4881f0efe222c1be888891172e1c8a08a249113278c8a08b1090ef21dc2a98a2b236e31c2442c5690aa6312a43ec59f14211cf639e873a90ef) (ReplayFast.packedGroup 6 0xc143ad804b8cd61d9c3b8820e806303340168c610ac2181c2af833302ba00c402f804b03e64782018c561019a181c016815d014600c407c875a806315840668607005a057405780a31b4e47ec204825f0666078c252805d08221cd433587670ebe09ec3b886f10dee0a1c34e86470d8648fc80686c71b4a175c88c83bf07ea13740158405223600c40c187990f3a1e6c7fa8845107245842c081931e55012e63091fb01461524199805f06ae07cc201839f041e198c334865700420eb4023845b086a012c21c402d8ac208142af81b1019a181c016809d02a6061c20887532182025c00e814b0516416c03383af0fc1019e3d180668517157c0b0830321820ccc1454187840a15840668607005a025c04e801d0abe06c40c380af02ba017c02e84d709a61484234841107421d4c37b83390e3e17b41f9845502960bbc35985ca85df0214177433984a21c6c2d842ef8e3e446c17385ed1b4a0fcc9c042058ac20334303802d012e027400e855f0362054c042818708e243040b0833908221d4c378856109fe0ebc26e856b103a208c414887f0ffa1df43bc80671d5a136c22e911b09721cb42a9874d093208141ad82ef00da3794549843f1ec912e662b868d16b5081699c86a500da081224ecbdb01722cba145c2e7051511c601680af09ba1a8a202c70d0ad500b6016843d08210ac62a88c58805b061c2b0802d09fe033430384050822057439783a10ea603e413d87710de21bdc2d882b108b2198430542b180be0fc430a875e805b06c40668607030e10140ae84110ac21cbc1d0875301f209ec3b886f10dee0a1c02f805d0b62135c2f683f31b4a4c8422a8dff1e5a0ac4781802b005a3b32202c4110ac2157c0d88161060a0334303818706661d4c3b89256873f000493d417182e21aec10641b18ac20334303811902b206c420880f981f210f214fd10b053e136478940f981f21d4c0f9827b0bbd06c604b887c830f158406680fd0eb503362b081870ac203343ad415386a21f0a072c2d305b22d8a029c0ed00a503360a980cd080a15842af872f0a961d4c830887b05d244a423884ff074206c4199875f0e7e0e7c0aa8097013a101c7f185250da612dc25c80210fb20fc43638e1b06120c14160816123d60394555439f8666052c083803f073e083c1828160893319e42b544058ac2054c0d8854b0e5e157c1998463233e13c4292875308aa12443778155012e101c2cc81db080a00740c280dd04ae3c9a202c55f0666101426d9295205a172a202c05f21820b8c2e541b18a961cbc199811b022604640ac84bf093a174c00584070b42097491f41538a961cbc06685610abe0ccc0d88155012e02740bd87530ebe054c1d0847120c20ba47f184070a4a1b4c23587030ba61f6420283f30fc1101617484c50abe40041d7805f1b4a058453c82a70672169a0a9c097013a05ec2a5872f0abe0ccc231880d0fda1bd4377840502a617e4010871f06a2075c11e8499247d06c62a580cd0ac20ccc0a585450ea61d7c425840510ee44a4413839f05d241940d8854c880b1cbc2af8463101a1fb437785250bf21c7c01190c1080a4f8a2d3c35d0fae1fec1af8b81188a1e2c5fe4545829603342af811b022604640ac81570a8a174c005803f0b4e075c1718827035a15362a682a71c51169e2a5872f0666177c107825d0caa11a483c459f830a14922a2c56102b20464089811b093b467c0f9849d0bbd0e7e43b92eb073d03360668561030f061c3ad4475a2861f2a1dac395220d0aa608c815702f607cc4354187a3f6028c2a4855f0cd61d9c0c3887705521d7c42e8475076a13fc902844d0a3e169c21b4475a252418493a8025218219bc7bf43b58abe1c1426a8fc524990aa68fd81870ece19ac05181130ee23f1410584370d8e1d7a0c3c7670e5e47ec2a4855f08c6467c2488525080610040bd804d00460ecc3f640cd876a14a42958187233e154c066810b0236044c08c815902ae07cc23a8c1f16f22f345d585ad06260b641548b3b25ba066c94e44758ac2167c066c3b50a5214ac0c38553019a2de45e6831305b20cfc1ac87cf0fae21fc3fd874b0ad61c2426e880c819b15842af80cd2182061c2a284630e5e1494199875305c61e0c94a85990bf2101c3f6809708e91e0e2b0878310190ed62088561076a167e089811b030e467c08c81f302b20ccc0ab817b012e020c291830f093b41ac3a943b58822061c2b0855f093a05841a890c105c61d4c37783b517ae167c59543b588c60ed4441908909a9220e2b0878389e212443f0449d82ba061c231855f019a12743c187ed09b60ed426e870927122caa3c1c54508c60ccc02f80bf00fe14943988001008e408427883ad04ce421224ed19f0a8a118c2af833303ae02f405d8299009a4b6c06e830b04ae1e0c2c885990a8a118c1858525009a1c7c97284db093a0612066c56102ba061c8cf854508c6157c199872f0a4a01fc20385a10b3219540ed923f228620ec3af80cd25d602fc12e805f0fda136c2788491205a1f8622a85ca819b118c2af80bd053208f4141825704621f8494a86c9101a033426d4187830e149c2949291183215842d68471166921f604e817a90db46d453243b589b60ed426947838abe02ec3c182988ba7041c00e809708790e7e1cf8106830f15843ad85d3261e158423881868c03)) (q (ReplayFast.packedGroup 6 0x2f52243cbd909b62c8a0c9c00d032511c62438b2c8327064c144c47117dd064e0c985050a52307461d82891671064e9c185210aa20d7c7f3881d10520c5443f877906ba15cc84a81928ae73cd4565452195e212ac62b448796462abc2438b2089b72f1c87d8ace89171eb42b544878aa218121f0cbf1165e2b5487d8bce8743316457a883118410d9e98d8ee686170d5c21e4199833200fc01d843c80e7075c03942a989e241420c1c183005509763408c8084b30e441f841bb989e2d543448c80835f30ec6418f3b147106b62758b30832f1acc26b41839d8206ec774415d868e1daa060cdd701823872081ce431bba03047114073834a040c187400d805a01cc2b0800d02ba0eec2c1818301420d240eb83290b4e079c1874183801a00b4039856102ba0eec050823b03ae0ca4104834906de169c0278183035a08b48d181971f2106b6006802d00e608ec0eb856102ba0d2419483bb01420dbc2d3804f02ae160c14c87a103060adc0c4c6af0b95060e0eb92df0ead0036016807303ae0ca41a4800d0ed615841b781632182046c0c6817104ce1c7a0b8c1a70d750036016832900e608ec0eb834906de013c29085610abe058c0b88415056e02f40ab81890306003480c4183817a191c006c00d0305063611d81d706520e820c4c34903ae0ca42ef830f0eae1cc42c1865d1d5a1f4c26d4171805a058c2af832900e608ec0eb834906de013c2908561031208140c6830b0a4a05c435483a082e31d5c7bc874102e106361a481d70bbe06343478756831300b42af818900e506361a481d70652427c18786910d52160a0c4c3490476075c0b08119254105c612e92cb0775057633185d0820709640d3886280eb06942b74073890e00b41b3836f035e040c039844d00ea1d441b7832925d638dc0b1901905e605740b840758abe43040b08119035a0bca039c561005a0dc40d7810308b201cc23192c32566150483280750eae1cbc25d852502be169a03ac45910d2107c1054073835e1584243802d02061d5c22c87670cd60d9c1b783710cde0624860811b1c6e01cc719805d1eb212bc42392de80e701d40398ec483130d9c337845906de0dc40c4815721ee3b141f583e100e6135a0c4c36f06e216a42d381190552082c0d6818d1d8a0624894861a857b14a42938c22835f06bc016834b02060dc41b78157090e195c1b790011c663d6415e41db875a17b426b41c98a2241720d7c487091600b41b3836f06e2040c1948e3f1daa195c0e48ee90c2e185435a921f035e0c040ed847d246512ee335876720ca082a245c02d06de0dc471f84870b4e38fc2b08ed50cae07247748fd322c6029c3ec8756890f2a4c55585ad14a50af61b7837107e21efc25741d988d210aa081c1030ac2116c016875103b2058c1a5855f1c6e4bac057832906de055c25d82f3264218dc2b5881f090e01bc36c808502e20c240f982bd00be44dc38487710916463c9c485b289172ab485a89d4890f29f452785ad1511040e2b081d90abe00b40ab84bb06de166402383290cae4c8408184870b9613fc2b984a309161d0c3b3807f2211040e01681d90b3215842af815706de058c71b92eb008e1d5c2e5810102061b6c68641039c6e00b4975810308c615842af84bb0cae4c841a583290ba63e442a084750b0e1a6c2f991368ba738dc9758103020240649098487247e0c3c334848a8b670d0c52544bba0024a0489b44879bfe3c0c106c1271d1d07660168561090e116c22a866306ce0dbc2cc83290b4e083410581d909760bcc860926b0a6112ee016932102c614c40c48770890f1664016836f1daa121c32b81c91dd217c430e85c90056070c6ec44878ac200b42cc8e3f0b4e4c8477384ff08c612ec3a88367008e0ca42af816302c216cc2e984c3090e4dca25dc5991c7e00b41b3836f008e0ca42b0861f1daa3ba40e487570abe05842d393211dce13fc25d85430b67157c32a8525001600ec2d99263080d1dc64e883df14c507260e48dd88e3f1e943ab46d98ad61e0406246bb8e3601d2359c4690e3d1a962fc92948cab157c32a852483b70c240ed82c10d471c64010464b88d2192a2d3c0a10b4d1a7e0a58115822a210a2d3c09b0b4d192e38c864a8cf30df458943a187760e84104466f8036003497585308cd3076420341bd9bb63b5c0de8ec28caf4cc476a46558a6201ec71f46478476075c19490bd077515de72f9307026615da305cddb025636d22e9c9c914f62a241568a868b530d9c92745a786ce14c22d0ce6d1bfe0484747459986e200b2290c5210db20c3a041c01d105a020a2c0c24f01d24be22a6c3d3079a37ca24ac52d0929151628991bc89b317e42f683f4876b1bec1da44c58a8e0da225ccf3d1f85088e9598223258512661cb80a1086d11c65eb85ad165503c65cb8c6901e228e221fc1d710ad10d65e5809113fd0e8601d9018873f0284408402d805a4c6219cc0a30cd610da179c6c70d823b12177c6410ec10a2e7e2843684b73804702869f1c05083e12d90f8840b18ac97641e383c616a45cf41e38b52078a08ec11d022a00720f1c2d916bd06c61698bba83270b4c58e418785e610da0c1c25d0b3606ca0aec05d03e503e618491b2819b094416340678cd2195c0104031820e13c43f6402d866615842af80cd0c0e00b405191fb1b4e3184154803102c2) (ReplayFast.packedGroup 6 0x14d420c82eb01c2039c3a6874b0cea178420a8459015e02ec05e818d018a18cc036806f00d204848978417021214341fe8017096600ac1d488490fd6245c3b442878ae606242a984e10a52158c40e887f21020a1c5dc837d16390a1e2b981890546154c27085290ac620743fe887f103e0a1c519837d05ea2782143c55309c214a42b1881f0efe02447aa85350832037c143867917210a1e16f828f0df20a1a151c02f03131d442b981890aa613842948563103a21fc84089f9103a21fc84082ad17750626194802d0546075c0ae81890cba099c13281a7056d062632381d704820ca41a583bb0b06063410492d5061e10543c3803b057204040c442a38ae614a4230855309c2158c40e887f05462792230c2ad08c115ce0168144874f1be486942f58e5a0fec33e8f71217e110c25682f50ec50e8629483a68547425450a42458e1e1baa114cb2b17de42545eb41af8a5206bc373881f0efe46943268eab04522c220d7c7ab18e503f62739356805b186436c81af074219c42b9800d17522b8c61d833b0ede0c5439685530f9e1f5c96e887f0ff619d49ad860d0e12308c07e8b77049e1f040d78ba9005a0d4460e835f0ad6141c26e8245101a073c0858157054608e2338c3a10c3206bc01686d91876430405e80bb015e003457186b30ce22b8c61d8b7709560b6415e881b0eed1b6600683a1035e30e45718c3b0d7714ac25546b3986a16cc60e465980da10121d0c3a1035e2f2a30cc3a1263111c68228b64827301b416a813887430e842384521a21e2b82238c1af18750fb6505904516ed0e860b18553001a06bc571911f141506be1d081af07c30d4c00f43a1835e003429483e107420fb418a8bbd06763f9c2a8852087db00341f08b0a87430f8432c83a1035e003401690c10ce202bc58580930eee0b645cb43e187c214a40d784ab001a11c21f0c529035e12ac2ca88290ef21a641d08659001a00b43388abc874306bc006802d07c21acc1f683150c320e82359c1af0a5212ac1f6c1af0a5200b400683ed07c314a486080af07c20e841af88230efa472458543e18a521654414877909561a64443870906a2046c1f04659a71a06be0d786590d37058c00f4659835e196434d8a390a17024c294911f234a142c3c987f9082e18fc640469b8126154c2ca911f103e1fdc519863f225e285232cc1af001a2c2c0068b0513b6165440f877f103a21fc006918b05d642fc57843e7a182046c168c47d04560f9a0d7c1af02c62fbc0d78163001a07f656985290aa615a4411877d0d3506be0d7800d0a521d4416841af801a06bc2a8855303f906be2948569103e1dfc0d78605234a28da0d7c1af26cd08161028659080d1a6e8d48a768ce30cdc86080bd0176046c2af83510c0e09440d2830b06ae03340a9909f00761c6c02882928cdf15442a98bda8cd3189c33846198aa246843348619105107f60fe8af485a32fbc1688eaa83fb28640fe8c5887db2c2c2a9856910522c241f68ac68cd32efc3028aca8cb3077c1184655800201ca309cbd900a62f420d2c72f066e0d34128830f03ba427c2a581a7034a0da4028830b06ae196430942a7854e0b6c380464da08a469455e464785be013a191c681064518be94d801c89db46348d28b0c820f04f4276910e805b041c0168b388ba714b4505438b87160642018c11b070100b60168163020e00c40068c2115ce0c445074031820e00c22bfc4e715f1041e2e9857f001a041c5ae8ab70f9a2d022e9c57f020e003429485530ad2207c7a28b5921c22ad20d7c9db055a2c22083c02d02c600342bf81af0172041a0d7c1070aa246842e9881f0efe06ba2f4c5e9080d063e37d80ff031d17ce07b80ff0039162e2738c448aff1584016875108b200342948163015615fc2a98569103e162c3bf85f30c0727948908ab48b17207c3bf881d10fe14a484a837d14264694577457f8d2e162c2bf8b568b170dc47758e1f0b16024c58345f393c24694558457f9682279c2bf8ab68b171a0433f8a190b162bd22f4c62f061d0a1e1438b42810707cc04145d3868a2162242c2d9090912be1b784ae88a7147c2294581863a160207cc32d01f101662f480588b730d4c2dc45d186121e1223ec34708f916ce18a8f3e8b5300340a2404f8476013a28ac3170f7112be1b884ae88a7145422945a789c21dca2ccc3210dbd161e19a86610e8515ce1698ba88a0b14ac282448789ce149c243450586321302243c2d9062613021f0c35d0c062af2143cc6306fa31a20c9c4e71439041e5788c5503fa2852016c02d167230ec018c5ad183900b6018810716b614a4255802d1569041e294802d0062041c62b85530ad220a43bc807d15e1041e29485510ffe15a44148779161601f619e9298806300c400683e0806300c45908bc7005a2b347a58bce8063158498c8529090e00b42a5872f0abe01f423180fd0a4a064c1a7811b218219bc71b807f204602fc203843d00be193401890b9094620ea03ed3190a52121c0168193069e430471b9023087a01f4337810680fb0d3c19b872f237e01f40f080bf0c9a48ec143883a890f00b42b0869708b2121c2828b22890f091c2438b2f165219f47754487848e121c775450597aa0df45ed44878d021a245f543a7874e4252238cb0b15c6165441487791e6a2b1a1f0c3e1090e16b423844db8cfe))) (q (q (ReplayFast.packedGroup 6 0x1c5c5788501160912ce2968527143911c65799125142d08565849125146d06c69c682150b52003419e8fe903624c2462a80b9080a01b45544215867a158410a80871fd20cf423881b18c72396c0428c55036202e43bb4215867a0d4c2b0802d0abe08542958fc30f1e1f5c36e87fb06be122c23192111cb64b0c02392e6842b085464144719612315463383150aa2149c7f342158b5a15842388087042a0cf431c8fe9018a2eea238c5ad005a11c410ac7ad042a3152238c55f0b5a0cf41a9856108c6484472d92c3008e4b9c36e878f18a9118651d886114311066275856a882f1b340ba85530e9a183434386ea882b18cc91a4387886e3f241ca8386881b0ff46ff42fd85fa37121fec54d042d0f1e7008e99078e37e21f9c04107390fb66f68e6702423a1a1bfc37f18d90f66068900482fb4c340be8e53025236b2161cedd1da239d472e8ed305863b7a137c31304de0d621eac023241d06be0d78fa88753297c1278a6a874f0fc427e43a18df24aca1bfc4e318190d2e7ea843a8617199426242cb85b23d8c0584199866e152c8738198857b0c2412a848e855b0fec14742a38e7e4a2a147c55522010a36192867283fb07f481f42878596093c0e3426f9ec209ba04ac5370c7e02548d2907f21bd086619a86670b8a1d0a10bcf1b1e5a0f3c70041fd8c6a06ba0fbd35f06e61cda0d7c5f51f4a08ca0d5c3f70bde0fba084c3ad07e50386070801718750316270855306861c4c0628503231d03860708109003d03860b1802d002e038461684e10aa606ac281852d018a27d20d5c017027e207443f9081175103862b980e10212058c00b85d3002e30d41a5832b0e5e04fc40e881f10fe1dfc1bf81af05be09448df81ab03ee308c5719199141507de00b8647167106ae96b86f90c520a340fb8f488323150c37c90f481c3005c2a9802d01c2140c2958c2f09c2064498a82ad2522477c295863900e62de20c8c0e102c6477a070c1090ac21d740b1802d002e04240e6813f103a21fc840881f035630e4070829b173503867a2877f186a0dfc0c8829b13fa07f45908acd04a21614196800101c106ae01680170212073409f881d10fe420440f8f450efe06ac4fa8bab174e46343ed916506fe0214561863307762c520d5c017021200b40e6813f103e1dfc40e887f0356283461b9045050e0dfc5bc8647167506ae00b813f103e3d1440e887f03560dfc0c8813f103e06bc19382df04a22b8c02790b513bd06ae3bf8a090a424114194821916e9042600b8c3b05460af410b8109002e00b442f828f0e420c2c37c8e5b26860b5c0d58ba9021e1c4c73f430b96ee03bc5d4428f842e005c016885f051e18e45bb82f58d320ae63eb87fb23210ab65d580c5a102043c06242a3842e005c14782a3027e20a43bc91b5151d0a8e15682168213042415142ad805a217a151c217051f005c0b18bca842f00b400b8217141630b461d84e107b20b745474217802e085c29691df0ea227f2143d10f15c9085e00b8573042e1d445e54217835e2f2c10b8a0a84a7077400e4217827e207c40e887f187642041938c3904322ea20fec47113f906be09f881f0efe0fb2073c23d069e0ccc0eb80e683130c1c0a9413f8a9e1c1a07dc32d237d03d619e80b0813b002c004809d0615039606f80fb01ea04dc085815281c33d143bf90fc810703941ae407385b24d5a00bc017005a0d4c103919110521de48da8aab005a005c03980e1010616544148779236a14a42558a46810716544148779236a14a41a98207110e1c4c537859510521de48da808302121cbc2c28a5282130d4c20840838b2a20a43bc881d0f6a14a44438709067e1774176835d0592094493b832f069e3e1c7e38111022e066c0f98217237e02bc291808281c34e3400b407380e6005c2ca88290ef21a64294835d05ba0382039c0170b2a20a43bc86990a5212ac0848abd0b2a20a43bc8699005a0d4c1038529110e1c4c5af86610b2a20a43bc8699103e1dfc928813f13de01cc589413f8b2a20a43bc86990795042600b859510521de434c8109063221b2084c0170a5200b41a9820709c20cfc2a985b90981038653083d514b1005e00b8bef002e03840fe40e780e61dac32e826704ca47fa039c23d03ae0d3c199883d0602025c039830f045e02f42e040e1802e15843af80e1005a005c0738be304a6042410340e7805a005c0708be30ac2039c3a98661005a0ccc103810903ae08f470d410989c22cac1d08bd681cf005c20840e1a632005e00b8163005a03840738a390a162c2a073c13f01ce28ac4ee854f0c0a0422073c0e70ea213b2084c7511475039e3bf881f0dce31d2070c5290b5213842a7856510461df4555806d14720244065401782c6005a062c713101d005e0708573002e039c27087510a52154c2b3881d0ffa21fc062881e81cf14a42a984e10ace207443f9081223e2b1c27085290aa6159c88f881f01ce1dfc7aa80df0a6a0cac55e8af905be0e9a073c1b50efe1384294845f01d6106489c840d08ed03862b98017005a038400b8a370aa618144ed40e18a52154c2708567103a21fc84082ad223e06bc56440178ae6154c27085290ac6207443f87fd103e0a8c0c4834b050e075c2ef8017018b28cc17a8a14802f154c27085290ac6208c3be881f0fee1dfc40e880b10fe1584048918b1eaa) (ReplayFast.packedGroup 6 0x94416f803102360f9c0b887190da2145c2918177059a10e20cbc25f0096122c0068163004e00b40ed8751047e158422686c109fe00bc1b79360825b097c025848b001a0c9c0b180270ea208fc1a8924f21820dbc08c92a1061227643769035247206cc11986af1c7d009e2b98027028904261b783710cad03de27892c3092a03da081c3711d89022e2318351249e044c08c855f09e209ec9598495076a427c3798021057e022a017c56b103e1dfc50f84da804f009c017403f93b21bb472040278abe097c025848b0b52009c01f80bb017a04240b181db02060dc477341038abe097c025848b0b52009c01f80bb017a04242b0810309fd042639785f303e503de07b801c8207137412f804b091616a4013803f0e5e0f9c0b183a10ad6207c3bf836f06e213b40818ff10cad040e276805b1f6e13ec060d04307e100fe397825f00960d44927811907ce15841b78371007e030412f804b25420c240c883668183493c2a3872f0abe12fc27f840303e603fc298403f86e20dbc12f804b06a2493c08c872f07ce0c9c0b18103018200fa081c351249e04642a3872f098612fc2018531072203041f840278ac2116c0cb848b06e2097c0258351249e046439783e7004e0306757908b0465009e2d4848b064e058c12f804b0e5e0f9c0cb837106de009c1a8924f023200fe1d0854725420c240ef90f513b201441c88108804f097c0258351032e493c245872f0a8e058c20485a90ac213747e684bf07f2100c200841b083a107c22d853125ae0da41df83eb004e0dbc1b8856b103e140c3bf803f0966040c0608ec4820715ac40e87fd0aa2175c08180c18bee079406084411cc204b46ef4103816e084c119867508860eac3f587ef1f1213340cf810322e63afa259c56b103e1dfc5a984ec832f158422d83a109161cbc2d484b302c6097c02581db07ce0dbc1b8819683b715fc3d691210325065e2af825f009602f42b0845b02ae065c2b5881f0efe4d84276419783b63ebc0cb84d28967058c2b0845b074212ca281c81f0efe310450a919915e113ee76284ed9396136e26d89d08967137405784b309da15ac411877d103e1dfc8f384db89b603ac54b44ed8cb2274201fc0df007e12bc4e584db93a2051c1908a4689770b9c906448b84be012c2b08207005a122c0b5449588c64b4a245c3510c0e318414c92c70a6111c627d8dba888f20742b544178ea207321e5cdbd14910df61118bfa84f74b0c13d92b286a714b41be43458a56149c621407d8a56149c5a2404b80fa2c4c025807d01c20d141e5835302c616a41e583270ad6207c0da8b5b13ca03142968b1d04a20b7c85a8b590ece0dd436e924316850f2e2708b4c86a7058c2b5881f0efe27948928ab4868b058c00689e5156a448459f404b80fa012c59543318e262d7a176c63305d90c468908b7e860b1134278873c810f27c44eb93a913d901f603e804b06220c140438b9717220df429689ee810f0c142d48b9716d61a742708751172a021c4f7431180fa0c441e58ac113e644845c0431180fa012c182c16316ce16b45b642ed87f24ba2162c6fb254a029214dc0af0a61097634484da820f0c445854087868a14b48c790c70e161c3c342808680fb01f40258106843702e438685e4820f086c083825d0b5a285212ec163043705d45f741eb8d022f6a0bac5ad17ad041e0b18a3880fb012c03e80e1020e16b40ba875117dd05d62d6831102ea13842d48b0a82eb1a5c296835f103a1ff43da85ad01720c442a3872f0aa215840ba81eb001a1d9c27c86f101e6111c72883f925d6057c93f41eb81720c442a88b0715f61a0424a82ed05d6086a0bac5ad0df24b5c3b38633160e05ce34085da820f0384017852d06be207c2d683110ac22c2c3ad8c830482198c162407d80fa0382043c5530a5a159c40f877f22463cec0b9407d809601f4043875117ad021e62b84090ac2097427085a9010e0a6c0e88321068a154c396869d0a5a449404781070f1a1e4c3bf859902ea21fc3d9881f0e961e5c0f585e10d9e1a142dd882b1082190c20b8e9285372bcc27384eb05362ba212ec3450d3a14b486393890d0a1a1c12e85a90aa614b42b3881f1e8a1dfc0a0912308e20c9439d86cb02e509762968345218e1a1c34293890e16154c34e912318aa05ce2a9852d0ace207c7a290c70e5a04f4192836d0e7605cc312407d8a5a315c12e807d09ce138427583310df205149598bfa84bb14b462b856104ba1afc27384e109d6021c182833186fa30fa182c52d06fa31441118bf884bb14b462b856100fa139c27084eb0b52021c12e8af30537088c56b407d868a14b4863867f00f909761be8af6802f005c5bc409d866202720f9c5470df24b5c231842b1f1906c6088846681e7097462b407d8d12313a025c07d00962c4a04ec6f9241e1d7a025c07d013a012c55a8315167e03840798b5a81f313849ab40f39e7e4d645aa85270cbe4b5c5a1409d80fa2d6414d8b5a80fb01f45bf85ad172d01f603e81b100970d4c9c6804b0c820382025d38d001a15849a184f901c2152c2c386f70de24d0c330809d06621cbc05191fb01e612ec07c804b0d861b1c18281f3223216c41d883f480fb03840d8938d09da140c03e87d70ff6122c2938c410b5a31a2281caf10b5a2c2a245c35f091513b619886f925ae396c9078633010a)) (q (ReplayFast.packedGroup 6 0xa6c063414784ae062205ac147161101a603480b5080906c6974868107fd06a622691db0ad506960bb844d0871068e03784eb0435067634687810bc9065e11e8620823f0b6408f419184ba07aa02dc71300b5063e299924282e313741fe4155800207e20a3d12118a904e613182610b4d047e2a9811e825b0d94272411f867e1302084c44d0e7903fe88e814681ef31145a38bdf0a02319206bcbd716563d2c56940c195f64484622409d97e22f6c5f5832315a9022e297863080b70a9484040598fe20552028d043036617c41fa404f948e44944e840458d5a08e201fc52b0a5a28da018c4eb182900be2c78591061500b69af81f706e607ec17c40278a26432a007c233045e17ac297400d84a64a82001c0e10ac2003c001825f0096003411f8030801b003c01386390ac205ac0078027036218e4128800304be012c0ea800d094a0d442b0832706de427c3f9802d09fa00bc1c6815705320b4407f86ed00020112016c751064e094412f804b005a011c23e81dd003a03fc1cb804f0dda21ba017c25109fa1134017920d003a100c89986a923c900be128818f206a1bcc01081a7005d00c604e875a805b11341c69126804f003c001825f00960d442b0802d02c6396c01f872505ce026405e85d1004d00b62b0816b001e1504001825f0096075400684a506a20c9c3a8836f0e424734403802d017a0a6407f8397031e0994027803110de3e6c8f686ed0a3e103c89386ff08663e9c8ed86b500a100c6252856109fa016435a803080b312942b084fd04be012c13287510d9218cc02c8f9307e1016626e836f064e153c118830900b6481c31b86dd0ace207c3bf8f450e720852027c39704be012c2b0844d0d82476c27e81fd26c215ac409935f103e1b745439287139100b6390880706de097c0258561005a013c27e81fd00b2476c0284059864e1aac84182330612077c2f8932f004101469b08e991509013e2a0838d005e3e4c1f886b50c2e00c630a8852805f08cc11786a904ca07741629214805b1d44193825f0096158422686c10d5e476c27e90830ad64d841848109103d003e001825f00960d442b0800f017602f4016823f04421c94013816a805b097c025800f017a02ec00684a52612158427c800306a2055c016832f18c2058c1b185ab0e4a427c2ce8031045600bc066804f0eb6197c90788810d91013e22686c1085207f49af8eed150900be12f804b001e02f405d802d18c2058c001832f0b560d5c0ea84ba801f00bc00684a52612097c02580030ac2013c35e86b10d8e08fc9638c61065e129427c81d506a2084c04581610eb643440e4920f0e2a0ee47db8051077e0304173821f052e21940078e4d1e5e3c84766844100b103060a58749081e06742d5408b8d621b0c11f81d5060e0b9c3ad8721241e1c5437b8051032a498408f928d0bfd013e12f804b0ac2000c01fd2c718c20cbc0ea835102c61d6c90786f70de2099411a8233061214bc0d281a905ce0d5c90640318d1e1aa4262875a805f1584001825f009600b411f816a805b003401684a52612158427c8ee6805b097c025856102d60dbc0018751001a129498484f903aa1b049b0802e804f31842ce400381c215843af837106de009c12f804b009e1584001802d05a200c42338299072e03fc2a08327001a12941a8875703221be496b86090612095440984a10ca6008426e84fd08ba3e9c1df856b103a202c25287210a9e0b0c01f8127024636b201fce77096a39f48378e5280630dbc00684a50e42158498484f904be012c016804f02c615ac40f877f09da06f47c981a2805b055c013c36f004e0c9c12f804b06a21584027875706e2064496b86090579009e1b7800d094a097c02583510ac2013c01381610eae144401f825f00960d4401381610a3a146c1b8802d001a1294984856109f21c847988e8f006212c40fe8f20804f097c025804f005a0c9c013825102c604444ec86ed206a206421b90051f6e3d6a013c25f009600342528371009e0c9c1a88163004d00b61b7800d094a097c02583510ac2013c016816108b61d5c288851b0a3a00c401fc25120560e0487a81a7211d00c61b885610eae097c025804f064e0d44018837102c6158412f804b009e0034252930909f20d4401f830925424d94720403f86e2058c027832706a20c3c0ee80a51c8100c6004839125420c2415186ed1efd00b6006825f00960dc402784a52612158427c832706a2058c0138251007d009e41b89d90612035a006c48b004e105c018825f0096022c245800d02ae119c1b7829901fe172a006c02d04be012c04580bb006202f407b848b0abe011c7dc8541004e1d44006832702c60d4420d841f02ae119c1b7829901fe12547c6804504f20c3c11582f302120802045c02d0062150424580270ea2097c025800d064e058c2af823f06a2493c860836f0116042c0238fb9080614c407f8495072e3e3426e86dd0df61bcc1329083061215ac4108789103e042409680c10a5604e44fd40c19e8a1dfc060412d90421e2440f877f224a42d409c8ac882131dfc4e89125216a2922060c21526f6276a018c25f0096122c013802d001a04b40cb816303b61d4411f8561005e00c427f8ee6806300c411f8ee7017a08fc06086b50c2a0fa421b81b323da183a060c23f00b70dbc02d8fb701820422018c751064e) (ReplayFast.packedGroup 6 0x16417a885f01ea00c42b54083803e020c29582d926aa0d7c62b408380b2320a029c0590096030434e801f06260b6410980530aa60cfc34c92dd0f9e1f443eb887f1e8a1fec86c860d0bc2020c295914724be218431185b70dc225f41504083803e016402985530d321f5c3fd860d18cd014e16c808300a6035c622408398b2154463593550c19016602580e1003e01642a986990f9e1f5c43f87fb21b21c2404186b9013a217c072817b101a13742b5409d803e0bd402c408986a20c1c0d3886503ce0b1a041c01f00b2154c34c87cf10fe436438487d50efa0304070865f0096000c1a880830112137498d8705089a031c145843c8113007c04e80588107007c02c86990fae1fec984856a80b303840608089010605e477f80588107209c02cc56b01c203040448337241e1b74025801f06260b642a4881f10521ef43bc835901060bc486081d3017a037c02c4089803e022442f40f58abe20cc15440e581764b1a06bd35510c103061f0801e8107000c041408d866e0f5203ec36f2735007e0b1801e80b3045402c4073a5864bec959401f803e1cd4208401f882201cc02580e1003e01f4001872f0d72030404682e303c6035c42f855f1f7215ac201882102f61e24072843d083e172a06bc0ef173d0236025807301c2007c19b920f0c121bbc13283510e2a008c35c81a7011a129400f807301c2030419b920f0006012c2da81990cbe158456980d7010a485488c84fd0d8e388206bc0c10eda29da060c0e109d6391c0bc8bc2811b217c38d90c10236157c05d8147058d01ce00f807317da012c07085b5066e197c90786dd261e023440f8821036a1e245ee800303c60b8c07080ed089211ec09b8bc3070a042c22684370bce172a039c5610eb6007c5ee804b00fa154c070865f066e483c039885f011a4304057855f0236208c3be881f036a20743fe930f0dba0d342b0852701da11ec23c83850a1a11745eb84450746134c27f844d018e10da046d30f0ad501ce36e807317b901f60b18bee80d3075c1a6876b04ca08f40eb834d0ed6065c0d3865504ce0822025c07d00d22cfc02585a90c05012e025806900fa0a044f2407d82c601a4025808d05121a643e8877f22822794046807d0512012c34c87d70ff6154c03481e50ad101f6046855300fa007c0708069009616a410380d70d321f5c3fd860d168605e40d6856a811b01a45ad407d80fa023402582f501ad01f604684e1003e0384034804b0cc647ec05180df018201f490a828906260b6419f81bd08262cca03ec0690096072403e8313023d030607080a30666007c331808d094a1524034804b0b0e1b740398b43242a44640d4881d105221fc3bc869904510236034804b165e022616c80f880d301a42d6808901821d4404680f509c207342d484eb01c2076c50a837d18a903d604680690b5a012c2a98a150502448c2d48af0818301a404685ad142a0d4c627408d82c6022603485ad009602240c48bd68113007c03485ad01c2012c044808d09ba1384275885f01822f5c18986990fa23d1462a8bfb0a560422060c17917f50236034804b011a02769c78698811b05d4034408980d216b43d680690b5a154c025808d068a02242b3408d803e01a42d680e10aa6012c12f872f066e483c36e9061011a217c2d4809d0c1a159c5788bd10a0e0a1c16c8bad038e0d3c860824d1b7d027602580690b5a02342d488290ef21a6406b408d80e63102044c81d105221fc3bc90950d32184a034c04b01c201a439a8053063e022404685a9039a0274060914104461dfc40f841910c22ff2060c52b0e6a03842308a19103e208c05c8f450efa032439d8815140502760608a20811b0a0451c408982c6012c034831f0a56023404e808910be07dc29580e117b621840d1881f03d62f1204ec04b00d20c7c029852b17be165c622408d809601a418f852b0e6a03d42d4809d0b2e314c0468af481eb01a4025805301ea0c7c295873501c215842a7813f03e620745ed849d17d602743fe9283270e028c17640f597be319419e808d15f63fa42d44069809601a40b180f50ea228ec14085a901ed03d603480f502c6012c07e85a918ae041c51c40fd81c215842a7828109c228d450c856b01721a0440e911b0bb61ff40428633036103de586912118b103d6025806902c6077c07a835f0b1615aa07ac81f04be1dfc0784069803e01a40448c8301c2081c02581791dfe15ac41188290efa1de407a849d01922f12044c04b17de0ae407a40698ac205ac025806901120ac40fc408981c2012c19b865f241e209c36e8c690a4e03b4044831303ed022629380e10cde2f6c306819d0346207c0428bc5036a11340c3407381da169a034c04b00d22fc463582d901f901a6025825f01ee1a5c29384e700d216a40cc824700e62fac62983130b2d01ce2b5882310521df43bc80f515aa2f6c0c881730d1a07a4751406981da038422f85a707ae1384034852700e62f7a034c4e1027e207c411882110521ec40da87750f121de407a8bdf17d62b5407685a708ee074418d86dd0dc601a441d8633011207b435081390cee19ec09b810d02dd07e65f88c6b067a121a0fbc59718ad07ce19e887883d73d1418241e58a562d620efc52d0a4e28820e4c04b165a014c59241bd8a560b649aa813e8313285459f852d08e5031e042809f0132)))) (q (q (q (ReplayFast.packedGroup 6 0xa2e0c882db00990a2654b86e514c504e612281608127024c047813883e707cc09781251b3507ce70581291b3103160f980c51cd2048c74540c5878603140918e8c850f0ccc97b428180f200720cec0eb033909ee0488fbc84f30c542d1835884db3bdc78183cd1e09098e7418de702523c0a130c02b1d9e41f46e7425d878e3a641e983c91e45087e10f8a7684ab033442a4253852609441734247894e3c02122c2fb24a5086629f821884530b7416a8b9e843f0b741698a6e843742cc0319126842f2cfc33e8b5a8047008c0104215867e4712100c307254600720f3c319067e155c16e820300ae4b7428a81e721fd07ee0b98181032107e60b1812c8287032c3bd814283ef027429241f39d223c140918e6e826307cc2388133026236aa0f9cdb71d0a04bc72a416f82de02e407e41ed81ce1adc07b41eb80b20b640f4c0190321079e31186cb0b6e0912001c00314350796001837e83bf000c1d44037800600da0edc0030b19074e001929e83a3000c90d41c9800631ea0e3c003145d06fe0018c32837b000c5d041b580062e720d8c003176d06b60018bfe8353000c62f41a7800630220d1c003178106760018b828327000c5b4419180062e320c4c003171d061e0018aec82eb000c56f417380062c020b8c00314bd05be0018a50828f000c522413f800629d209dc003154104e60018a06826f000c4f5412d800628b208fc0031545043600189ce8213000c546410780062eba07fc00317a503f60018a9081f3000c59340f780062d4207ac00318f103c60018b7c81cf000c62640e580062c0a070c003181d035e0018bf681a7000c60640c986421e52063c4f5093d031673783c31cd501a632e80688183134c31684d4816b09942978234813b1cc43998020810f000c63e40839faa01ec054407d881a05c49a2821680b3000c5f2405380062b449808b68809f000c55c404d80062a7a025c313025900fe0018bb48033000c00c403180061ba200fc0030e9e2f9a00bc54b0b0e039c069843e8007000c01f804d0622005c01f8abc802f00c400f805900a600fc018804f00961d442d48017018a198c03a8b6080a7007c018804f0ea200fc02c8b98803f007c01f8031009e012c2d489f301c20314331807513d1013e01f807d0aa6013c0418053223e2aea029c083009e014c01f91b71579020e027805300b200c2027c07d0aa600c4029852b0e6a00fc00f804b010e16a40708569018a208c4f4877d009d01f60188053007e007c4f98b93236e2b0402cc5a909c201f2029c03f00960134296803100a6154c02c8017223e15a455f88230b521df40628b6101ca15bc05791e714c901660298553009a00fc02c911f15790166018832b00a6154c026852d007e012c2d4823b01c2020c33584e106623da42b3918f010a06fa029c03f172d013e072856f015e479c4e2404d807e007c4f7403f809e013426e803f0a5a014c2a980e109c216a40e680c90a82118c05a828d0f3d014e01f88271dfe138407081cd0446320a01fc4dd003e064c51c84e10aa616a407089db063600fc51b84eb27522804519844d142a1b5c39e404f80620134027875100b214b40298553223a450202cc01f032628e427085a901c2289c4ed831b09d628044fc824f059e03c43dd8072809f00c4195872f009a137402c8553009e16a406080e10a8e031c06486090139032600f81da818f447c9bf40c1809e00c4195872f009a137400f81930a8603843048a27013b118c08d855f0a4a4144200871b0d450166026809d00a7209c77f80c1063a138407080530aa2315a029c52d00a64b0c06f80fe80a7447c57f404f89c20132011c0231e9d0136063855300b2031c02680d7009e014c2a980f50a56159c40f80e1063e3d1439d86dd039a4acc410878910461df402580310692007c4fc8a01059e4d1c08592c50191014e06b804f018e03d429585530ace207443f801f00a503d600f8a36809f0f7c027407d809616a411d832910e64652027c0f50a560134018809d0aa6159c40f801f063e0db431980f713b60e2c51980e1009608fc3bf826d00fa013a07bc0e100ea012a07ac01f01ae28da072c1d7065205740d3806700eb160c03a40d7818e154c06b803100b2007c3a880e5088e03c61a1855310fe1d34519867d1429039600f89f881af031c2a9805900621d4401880c701ae038400f8a330656007c2b5881d103e21fc3bf87bd13b60c6c50a90bf0cfa0bc42ed8633109a013c36e82db21c5035e025808301c1031e1ef809c81830a042d4409d803e28e2041c72f0cd601d61a681d706520eec18780a10136095c14c80750039014e84089f8809b01342a9805300b314b4241856680a715ac4108789003e287400f80ed02762742026c3e5003e03c2018d319003f007c00180e100961a6c2da803100a6013455e86bb1729013602c869b003e000c070808309c213ac026885e81071a6c070803100a60cfc02585b5003e000c55e938f2531016602980310096038434d85b5003e000c5c28abd0a4e12aa029c163003e000c5b5404d82f22dc2018c01f00062e5a00fc0e10096007c16c805301ca020c2a9833f0d321f3c3e887d710fe3d143fd90d90e1200c4295850524be04fc26e86dd10be20342318119009a3aca018c01f01061a643eb87fb0aa61f3c43f90d90e12012c07080e500a6) (ReplayFast.packedGroup 6 0x44c08c810b01b602c4227806f1bcd036e3f886c7153902c634e8017003205ac0fc803f032201bc167813480ef1aac119407180e20b9c1728167003101c6038844f00de00641458dd480e30d4492792ad03ae0bfc18483bf0226046400681af00e2059c03b81e31da901de376807700ba023635a843680ef3edc9be407180320a2c76a402d80e2034a012c3f504ba034a011c7350d3a005c1a783370a9600649078023225241840168877022e10f48fd8077011a0a1401286d50ed60b0416390ef1d6d023600c88770cbe4c9c363844d09fe05f203bc11700120054830834f066e146c211841f02a605840f0805f0ed61c0c3ec805d87e20a7c069402d80320cdc907802322521cd434e8017069e1cbc02e851f0a36100c046908f00ee10f401687a101a2095c0b082c7045602fa03bc09f0fe20c1c03b408d8046017420187350d3a005c1a780192182046c05f808d0d3e1fc2046c3370e6a1a7400b872f087a00b43d082e9054900b621e8337241e44a432f8fc5086e1b0422680d309fe3ea4016405d8cbe0cdc907854b00321cbc02e855f25361b4c3f892490e05017600c8337241e418489487350d3a005c8478337241e0d3c2a5872f01c601740b085250da611b406a80db087a47ec18782c704563ada02ec51900ba1fc403bc14b10e9017632f854b21a210ec22683b88047197c19b920f0e6a1a7400b854b0e5e1ae40468023022e044418387f10902100c360815b0161008e0468337241e1bbc32f81eb0e5e008c38e88810bf2017403b85e301a613f4016815f1fa901de046865f066e483c03b814b092e124490a802d01a501de28f854b087a108c20f83a70935017619b920f0dde023438e85f911021bd432f87350d3a005c1a781610a36178c06981e509fa01bc0168de904ba0e24391843c8047023432f87350d3a005c1a781eb0032008c0b0851b0bc6034c0f284fd00de0ba46f44023866e483c37a86b90dde197c2a5872f00ba057c01180f100fe01dc1a540f1817e099404440b18bc611fc7ea80d3076e00b2011c6f50dde197c39780231f2e10042f180b108fe3f5406986c10059017602e8854811b0cdc90787350d3a005c39790c10236157c2318fb902f203c420084a3011a10f408a871b046e1fc207cc5410a720c943bf8f45051a05248b2851f082903c608d90c10fda142440640d781224a4a039c39702f5015e169833f06321a0c10180570a2a085403992dc81a7305c0788bc301f2280418b80d318223cfc5fd40d381f2280460b80f117860cfc06980ff15b61b1429c80d681ff03fc0788bc301f2280460b80d30e9e30540838b31018a2fea083c0d30e9e30540788bc3182e07543498b7081ff03e45008c1701e22f0c19f925917e903e60b280d281e3059c06940ef855a1e32076c1f31c19038607082dd05b6064a070c13f05b205c2001c003033a04da06bc74f1829031625c909480b70acc030805b0365030e19f827880b7016c3d382b305924b242fe85fb04ba157c268846306de030c0b28bc3140203141018c02818b0cec19f8ba48187035c0d181ad01c2076c14e83131e7e005a02dcf930f4e0acc0cd810b0592030c1fa80c501861e9c1fa82b30336042c1648ba3182e059c02d8206818b069c0de805b01c1030e3d3825c8163150404e802102ee3f542b640a984760ca493286a70b860a5a04cc55f09e20aa495986a50fd901ce36586230e221f1a02cc0fd01e206040c3401f80be3a7200bc1c9056e03d400b801f0a9601cc2c381d10dba01641ae87d50efa07a404c80df087a0214061809780da013203cce3d02ae39d2039c05903d2006402780f503a602c43ea877d007e01cc0b991c9037d01ce12781d301621f543be87d10f7a1f3c3e082d9066e483c36e804b01be03b421e8085018601bc0908803006206a403980d2803f0adc0b5401783920adc07a807903d205ac330883b0dba005c06f91fb003e00fc135817f0506066200fc43d012e152c14380af036a007c077820701f20d44298401784be0b8c330883b0dba07ac04c80f9047a005c72e409983a602c402583130f9e06c4165887f049a10fc14d810680f3072415b816b02de03d4363801903d60b8c03c808380621c84786407981ea0b5c00c82e303d61b0c057872f0abe03fc21e817500f213fc23f848d00f6020c004809f030a109c0694083887a01ec36386c3015e02a4298817b08020c0c87c808d0fe20ecc06280d280f310f42af86c700320b5c36183370a9601e401e808280f300642789061087a0cdc2a5872f00f2002c04f83f1080e12da03cc079013214c41a882a080f30064054935300f241ac1878351033105d621e855f01ea1b1c16b86c3066e152c0ba91f101060fda0ccc1bf03da021a041c72f01064dbc14284692141020e3978179010505d619b872f02ea0ee42298fd482eb09b406940ff80320b8c0f586c7015e179c54e408181020c3a07cc0ff017203e20b7c16f003200c40f5872105c63b7a0b7c0af02d605bc1a8924f255a073c00c819900320b840e88d2d1a563a6c6ea805300da074c027835503be3fe20b7c1d102de01b400c82e11ba9024e13d809302e900160028580856f03d43a881c885630c1c300801c854b0c2495a42a3847a3e72150d1d704850a6e84a80f6852f458c15b40c5818a1912149cc8121262ee2144c2891551)) (q (ReplayFast.packedGroup 6 0x6414580971ba9013e05d91f2809b005c0b54023810203da00bc1650032005c02680a321da058c0b2802301ea092c0158053009e016479f80d28047005c0b281630045028e0268165002e058c05180e1086e0ce4331876081c3005c02680e123f6028c3df8391071a409c7e280e50b6a198c2ec92eb0271039600b816502c60bba070c16502c6038403780e5009b05940b1804d00de038407382e91ba9039e363816508b601360b280e7002e058c177816502c6039c3b080e702c6092c0b280170a920cdc87480f10055005e09b816305d20594086801701c221c40264017802e1162086c16502c60384037845501cb0ba46f3404d82ca0132069c0e5023e06040c4409981323c646f981271e25026604c80d3024a3c8204ccdf9024637fa009c58f0132004c7d440c380e2030c21b410981263cfa07ec25305d1030e7c586270b9d0206040852481633c1c71340998b220e542034093862e0c544ed4031951e2aa45558a47018629da00fc09913fd005e228844d01620dc4073819900621d4434e80170126007c0e340318692006439a80930652075c018801f0259039e0b180b0812702ac04981e901ce042408680fd20fe4c12073c06d1b3902c63638451012e114400c80e11baa00641744031a40604b40f4904501ce1e4c05887f9006218cc06b81be81fb051c08480fd239604ea0adc0e3086d054e2be8070829302ac0eb8744805300a4537413782ca0062015c02b0afa04da0a0c55b1f7104de00c828b216e3a6a09ac2af04e500d601a81351dfa12c478741358952091a020c07100820142099c0511d7201c207fc0ff17b902b629d80ac82630efc7fb40d3879e034a095c4e301a5049e1e480d2824b0f1406941238782034a01dcfa70075043e1a782b082030d3c100403d807a43d203ec54300f901fe03f8204807f00fc13140ff89d2034a02ec02500ba13cc277839881ef17a429240f38afa0092037c06f01a5020e01390d10872135420086a280a30144041409f8bfa01940b6405180a204c204cc0eb17b9021e10b867f01e5020e0988801024a04a46d7407d8dde119203cc60b0266049c73d403f807e04cc10640758b4201d4092812f1b7101d67368e57025236c2038c07d07ee034a034c00517c1018e63180eb146501460918824808b2e4416c8be8807f37fc0958db8807b14fc00c403b9f2642341174037874a034a00fc75103d2007c07b81c9239e1e3443f80e7212a021a018c30125c6082200fc24106520d1c0f480e9003205040eb875102ba0a2c00f80370b060824018830f02fe01b412682690a7204ea01bc1d70cba01a405d848e8063075c19483bb0b0608240c692d500761e1c0808dae803f198c03a400d8c7a034a002c4df17b9000e0068003085e198c01e80d3089a007c002816526ca449a002c0050105007e00280030cbe15ec3ad400d800a000c21784250862197c01e80d3089a157c006911709e61d6a006c65b026e05da002c0030cbe00f4069844d0d3a059c00b80050061000e01e80d3089a000c0228f93003e058c11f800d00be15bc9b2401f800601147c9803d01a611341a880830aba00dc01f8161017a007c0cb90310af60de201fc351026a018c0ab8e9d054500de0b28082800b00640fc803f0322088c29c80370009011601e80d300061134821804500a201e4041823f00320b9403840838d3a03fa03cc3ad0abe14f4279870523e20fdc0a9838f084613240fb4051808a00f406980032086157c22683e307ba151426a86c302ae01da022c03d01a6000c82183ad0abe11341a893e7098e460426792952142493c04c83f70d8601140b381650e9e0b9c06d86ab0c4208c416691ed263a3c2c3938288808b1a7400b80190e6a00dc10e87470099003674e87b71f2d000e022823f0006003401e80d3089a01440b2802380461d6a028c2e706a204d40b5855d02c20b342e54045800600341a880450aba059c0b282e701b604d40b080af059a01e49708e5c808b000c01e80d3089a00c600c828b05ca020a006c1d510ba08f40eb82e5039a1c840068045051600c4744810f007d011611e81d7001a00f4069844d06a215740b080bd047a15ec01280510d561882006c35102ae4ab2001c149007a034c226869d001a0e4404f803907de4b0c279801700321cd41728593006e0a2c0018e66801b034c30a869d06a2056c0ab8119022605ec0d9800d03ba01120adc0d30abe054c23584d309e613c400b80190e6a0b9474b8593006e0a2c1f64149807a034c2af844d0d3a009402e825909e613c4211842d002e1cd400c82e50b2600dc1458d51097e04fe94d8152826f027497f4135a3b220dc052410783b205da01ec107007a059c1734107807a006417240f183f6013201ec03d01e2059c06d40f1803202c601f82cf032101c6762804c807b00f40378dd4807b1b1c07883bf00e20a542fc80b1017a3eb411f82e701b61a7435e803d01ff1d6c39a8016807b157c2bd870504da0a640ab803d004e1352078c23f05ce036c07840b18d8e08fc1df8071017a0edc06d82e7016103c636380b18d86379c91b8efa80e301c41df80b102ce1d4411f81cd03fa00c439080e7077e13f41d281e51e51038e1c1820a816301c410380db05ce0efc271806f1bd213f42278de680e301c411f80b101b708a410f40b186a201c411f82e7249e) (ReplayFast.packedGroup 6 0x20bc98e814b26a100be01582e705d2092412581d7069a09442ef8758805701b4093802f00560a9c6ec8249049632842c2402f81b601b4015c1271bcd00661538ed4802b185430b802e8003010c033838f003200540198001024e047c01c802102aa100421c8629071a0f6c257824b0056049c1c7809d00b6410c0d087df029a01d201cc0430032005401980010bfa369401e804300ce006400a8033000217f46d280a107620e441d685f90bea023404b8123071a10ac39f803908d9025e093811f0902007402d8da50142082c1228249011248c4170408d802a1d62033c0430032005405f80338bde0f740c240158032010c093801507ba023200ac019008600cc1c7801b075a17f400a401b823e008420081a4802b010c09a803300023694173838d071e00641c88127023e006c8688481002a17e41a783070015006e021813500660004050838d071e04dc37e839102ee17e41d88067003611b403240679b4a028400e803900cb048c215403985ce036406a82fd01f900ce02180190002057c999815f024e1af40c140198086019401c8019006600040938067048603d4038838d071e108c13280ed0bf217f41d881371b4a028437e82e705d20d3400580d101fa4c7419792550471019e07a8065003200cc021812700e20e3c21786c904ca400404b40658086000401980190072092c032813b1f26219a032c043024e00640008033007201c4211838f23e2092c015811f00b6027c7c985fd20021f4c3ef813e80b7092c433403d86d6219a01cc019000212ba00cc0330002010c09385ef07ba0f8c00c802f0b8605a420180d306de0dc405280a30072016a017c11f005d006602183dd0bde00cc0008127023e0064017c0210ada193c30d401987c60f7409385c50b86185c00c8169007a092c051802f224e4d940a5815101f900be09383e30b8a170c30b801907ba05a401e824b0146100c1d7806505ce007408a8759029600bc08240658072092c051817d02360b9a01ec4031f26019482185af007a00e4125805a807b007408a82570eb2052c01e8104806700040218127023e00cc06e85ef00ce05a42b685230042185c0b680e700ca400483480a90eb1039e073836f06e2028a073c16d0c2e1d6206ec033008602fe09381968143039c0e0827f0372348a019c11f0086049c050809b07b60e3c1ee8423006600047c982608067057496483af013a18ba000c043023e000408183911f6e0374211809b006605741d7862e8067040c7db80dd03ea010c07880bf0f7e09f41c8838f006600040ac80b1211a03ec09a856f0d2d056604d83b10b4a0d8407dc0fb05cd03760818fb700860e3c0938155075a0ec406e4155823e008403393a281bb040c02180f1017e0f6c41f8fb70f7e09c41c88127023e06540138481003a03740ac815702aa38fa0cac83f07220e3400087c50842065400d846d024605ba0cac01d023e05f406c816b82461492081c043024e03c407a83f681e3049c08f85ef07ba172401084010ada45ac0b540bf81ea03c40008043024e047c0388033071e0e443df8fb71d8a3ecc87981f1004e1204868847500420ec42d580bf24da092205fc127047a02fc07d81a281e3010c07a812700e200cc08140b180421f2c0ca404381ea02c402180f0816317bc30e85c901e6425c7d2860e808742cc0798199023e066c023819d0baa010c3df8195097a3ecc0f880f5070e10e42fc80b10c6a0dc407d82e70347036c54e40b18e0a02c20cecfa504c1066e7d287c504c10666079802d1bb1065e07a8070832702741c7804680574aac01581c3038a377204cc3ef0131016e0be805b0aed005608f809d1f2e008400a840124fd064604883411ea90636236816e83132c2c0478a3882cf04d409b898518aa315c5eb833f002e28543418a9305ba46d40f382030fa231240b38c40830f2f5c19f8683130a2a4c99b81e70fa2059c6244185a156057a045c4690115002603880090049033630f80cc8027082c95b801283031104722417984e60412076c177011501360f980ed009a3682060c15d0181058697686d2814f0d440eb823d1fb646bc05390c12541054e0918160819b054c07840b18802100c01083b30039004e0588ae280170ba406682e6801305e4394804708c6057409c852500260e741f98009001505e63f283990736163c8bc802482eb04ac01b8f2082e72fa461a92591465022e0108265011502b60ae851f0c5645fc269400b827202b4005859e8127024c93e417198822bc450a881717ad05be08f8f6680330aac00c416d84320062061c0c3003102b605680188283050400c409f813e00620b5cf8b003105a6739801880bb017400c40c7818e00620b3c37700310596108801882c7124c00c415fa07600620aec55b0031054e2778018828f13d400c413b89e6006209cc53b003104de3a78018826b1d5400c412d82ce0062093c44b003104962ba8018824715c400c41218a7e006208fc53d0031043615d801881a3034409a8039050103de2bc801881eb15ec00c40f38afa0062078c1530031039e3d787c919490396079801881c3213c00c40d382d20062051c02b0e4e06dc0e18dca812f01c47db8866810f0d048c6408194c62aa44e892bd152d0166231817704ce4524244809d0c4e132a029c087037501360908e0e803301341b8804d06de))) (q (q (ReplayFast.packedGroup 6 0x156419f8317025a19ac3b383350dba00ac022804d25ba03a4242801100a602140bf837a80571cbc00b812d06ea014401882030b0a00aa00dc559067e015400b812d0a721a4c02b80c50d8a013402e805b00920cb41a781d723c2006c0008068804f0e140b44019825a00fc096801700e6010418b8f3f004e00d42c48019006e037c0758c6925ae1be400180f501e6081c24f838d001100de18b814300da2aaa013c12d00e6010418b8f3f0cd61d9c07a80f30dba01d45cb82d901d2162442d804b010a31a45de84370dea12641a78037071a081c03b802680eb1d9c3788001155501ce02083171e7e30ec92c863b012a102c048833b19062c2c5ad8589177a075c0128b968083005c02082dd13a1010600b804106ba1f3c43f87e914710026095806f1bfd000e0018008807b000c01e402b800600aa034c00302e5019e00180ac80c7000c149404580060112029c00300a501860018f7880bf000c640405d80062ee202dc00316a901660018c7e80ab000c4d640518006318a027c00317d101360018b908093000c5824041800628ca01fc0030eb100ee62a8a15236e2bc201ac08f03122bc40848ad28063000c631806314662fa492d8b54805b000c31586908053000c066402781e605d2010c1470041009639787a88047048c3364021824e07fa00ec46300b5006e0018aa4802b059c62740138006187a008c2d904dd003e0368190801719f4738400982421cbc231802102c5000e09a8123001e002402e80f301ea002c11e80112446198c0ad81d5073e1a3c1808003013601c4183838f214201a400e401180ba002c0eb823d024a03d41a88137001e002400b80f3004a01c401d8fa7075e004405380e305d21a2c00d8148802301740eb823d06a2048c35482670ca208d48fa81610c95002e07a813700260054009800b024a03d402e8351001203cc00e8157022e044401183bd1f263a747cb804f0022166c044846d072606aa00ec05d06a2009a009c00b01ea01741a88013003a009e0a980bd00463e4c7cc8254803b03d4007800900ba008c7c9801c8047003c072401d822e0d441de8e9d1f2e013c89f80888027017417380db0006004c0ab806680270174004872101b60b9c1038351001e084c34e8153006a410c84685d70b3600040148e891d963c4402a8611033d00461a8812304720f4417f830d0045002e09280f500ba0d4409b800f0012005c07992c9004a01c41d7801301560054860811b0176006c16482e900220074005802704423cdc0268179191a32c40948cbc804f003c079802500ba0d4403f8027014200c200ec00901e6003c01283af00e2046c02e90c101760ba40088017044e0ad4382900502f9006e86080bb023603cc0388025026601043258101021e089c11686c900b23a9a00ac00f01e601c47db802505ce036c82180728027003c07980f500e23edc0048025075e4b240918137002e01741c781930722041c034816f214205ec00e80370036083c17380db2086037c6d280130fa20d7453b40138efe274406483ca801f002402e80f30c2a185c04e800f07c60f7401f818b02ba04dc36186ab0d6a01a41a88013208647d4310830905fe049401180030185004e02e834d001e00fc0c580090c2e185435a80690d86057402f83dd07c60274079811b024a13542928719002a01fc2d78051005a053c03c8012807f002400783e300ba03cc1a88153043643048218074801f1b0c07a800f01e6055c73c402da0960142007c0f501e601741a881530012185c04c800f00c21e9c3f18049213201741a881530012185c30a80b5007e201c153802c807f017400b83d90d5600b411a840f054d003e355922d00b9002602e80f301ea0d44004803f0132171c858859b0be21b0c007805d01ea00241a8803f01e602640ab80bd0102081c2f685f10016095406d80348103171c35a80c109ae17b4034403fa03a3eb402f8152801303d4079805d06a200947d28009052a055c2fc8255007d002600b805d06a203cc07a802500ee00240238fa500e204dc0a990c102260464264805b05ce40147d484bd24720a446d2808080ef41dc31a815280eb1b0c03b40739b4a00c2034c51f0115019e0798a9c80170b9c1a7800a80bb04b403381371556294c53b805d1551019e036806701e603d409b806900e646d416e87d110b601d459c8b5901f22d0a03ac2dd00da059c05c876480e703cc5958bef179600040b390570d123812034c091010e2d642058bec80cf04dc00b89ff13ca28dc51c805d818a059a01fc0f305ce00fa02dc12302de01ca016c0f30d5642cc01640438b1e17ac2fa805c807b115c004403987f6110a01bc11f090210e408e80830e364442019c45f09be11da017c06924f22f82016c1671df60604784402ba7862ee2013c4cb1f3100862e681230a4a10ac3344019957a2e5c5bf85b316d5000600080f5025a0064010812701c2026401285c70722186c8b1802b005e136427b82e702460d3c00583070222046c0c6402181e603d400080250c3e006600080f501e602640128019004217b435a802d02ca04344288026805b03d400c800102ce051401b802d025637ea016c0190059008607980252162026200cc0f5000203cc01286150132171c00d84230722038409681370d864c7c01082e9003100860108177023e1aac09186310162) (ReplayFast.packedGroup 4 0x4b4001801713fe2f5c5f7872d0a6e0004103813d003e2f740778f54800304b4001801713fe002c00f80011796003c53b40018026049c096800317ae013c5f7867d14ee000403680611c09002e009813b025a005c00189ff0016088c1c6801997da005603e800114ed002e2318139002604ec096800317ae013c00b89ff179610d431d8bed0e5e05ac5f780f30016010c016400b8cfa3cbc7028e2d025e01ec862800a8027005407a801300790056001812d009e005c0798019003e03fc07a80151cd90066037804708c6050407a802900ca004c00e806704b50056324801507b2401423580c0802b02647d68070802314e4395813d01d60a3c1fc80270065002610380f30011000e00b812d0006005450a83170032004401d8af1011e16245bf8c57067e49f40b887d10faa1be43bf877d0192003406f838d018d004600c80170006285418b801106b61f443bf82771882006c62a87670dde0004549401b8006315c00b8a15062e00441ad87d10efe09dc620812d030d004600180108033000c00b8a15183a4964008c33f18ad000e00b812d0082006402f833f00060044034400380be006c02c833f062e005c0248093011e1b143e787d10b1214cc43f87b1009a014492e92d70df218cc00181ef00c6073c01240118032010402f801b00b2)) (q (ReplayFast.packedGroup 3 0x2dc0358b2b0262008c3ee87e70216001c1129271019e16fc17b400f825a000c5eb801713fe013c007887f002a2f740e582eb217e2fba00ac12d0006002c5e58001002e27fc009c0f500120e340108018801f04b4001800b1796000400b89ff100a003c29c853317da2f7407a8009071a0052007c12d0006002c5e58001002e27fc887904515a62dac00780f506ea00240108bec801f04b4001800b17960004103801713fe007c5ee8dbd031e0f5c5f6400b825a00041038017000627fc09e8bd7009e14dc31d8bed17de002c007878d0fea4c1406b869516d5003e33e872d07f6155443f87fd0a1e3dc425680388017) (q (ReplayFast.packedGroup 2 0x2f72002c12d00062f5c000800b1796001c007879110121e34103801713fe11bc075818f000a1b743b38bed04ea18cc008400781ee049c0044005800604b4007879110120004103801713fe2f740c7801f0a6600bc2de845f000a1e4c3d9877d00162f5c4a48ad3011e0c848958835001a032c05780b90166) (ReplayFast.packedGroup 0 0x2e04b400189ff0002002c5e580050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28856 : (runProg 6 (evenMask 217) (s28856,get4 s28856 0) p28856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h8 h12 h24 h40 h60 h64 h68 h72 h76 h79 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s28856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1137,(R (R Z5154 u60 60) u124 124),Z1137,Z1137⟩,⟨(R u109 Z1905 109),Z5770,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,(R (R Z6857 u40 40) u68 68),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1346,(R Z5376 u84 84),Z1346,Z1346⟩,⟨Z2166,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2166,Z2166⟩,⟨Z2797,Z7344,Z2797,Z2797⟩⟩,⟨⟨(R Z506 u76 76),(R Z4366 u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z6284,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2995 u124 124),Z7703,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z894,(R Z4627 u103 103),Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5631 u103 103) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),Z6636,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1177,(R Z5177 u127 127),Z1177,Z1177⟩,⟨Z1956,(R (R Z5795 u103 103) u127 127),Z1956,Z1956⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6975 u24 24),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z292,(R Z4158 u103 103),Z292,Z292⟩,⟨Z1381,(R Z5410 u84 84),Z1381,Z1381⟩,⟨Z2187,(R (R Z6000 u40 40) u68 68),Z2187,Z2187⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7506 u24 24),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4458 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1508 29),Z5533,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2323 109),Z6424,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7769 u40 40),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z960,(R (R Z4684 u60 60) u124 124),Z960,Z960⟩,⟨Z1763,Z5667,Z1763,Z1763⟩,⟨(R u113 Z2515 113),(R Z6724 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1242,(R Z5318 u84 84),Z1242,Z1242⟩,⟨Z1996,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1996,Z1996⟩,⟨Z2754,(R Z7111 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z354 8),(R Z4256 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1409,(R Z5442 u127 127),Z1409,Z1409⟩,⟨Z2223,Z6092,Z2223,Z2223⟩,⟨(R u128 Z2883 128),(R (R Z7570 u24 24) u40 40),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z671,Z4527,Z671,Z671⟩,⟨(R u29 Z1564 29),(R (R Z5565 u103 103) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),(R Z6488 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3198 128)⟩,⟨⟨Z999,(R Z4730 u127 127),Z999,Z999⟩,⟨Z1820,Z5712,Z1820,Z1820⟩,⟨(R u49 Z2532 49),(R (R Z6794 u24 24) u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3852,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1321,(R Z5348 u84 84),Z1321,Z1321⟩,⟨Z2107,(R Z5846 u127 127),Z2107,Z2107⟩,⟨Z2775,(R Z7234 u24 24),Z2775,Z2775⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4310 u84 84) u127 127),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5477,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u12 Z2249 12),Z6196,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2953,(R (R Z7644 u24 24) u40 40),Z2953,Z2953⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4584,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u80 Z1638 80),Z5596,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2435,Z6560,Z2435,Z2435⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z1091,(R Z5107 u103 103),Z1091,Z1091⟩,⟨Z1850,(R (R Z5740 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2586 49),(R (R Z6826 u24 24) u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1143,Z5161,Z1143,Z1143⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,⟨(R Z2649 u60 60),(R Z6893 u40 40),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u8 Z250 8),Z3886,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1353,(R (R Z5381 u84 84) u127 127),Z1353,Z1353⟩,⟨Z2174,Z5926,Z2174,Z2174⟩,⟨Z2807,Z7351,Z2807,Z2807⟩⟩,⟨⟨(R Z511 u76 76),Z4396,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2302 45),Z6360,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,(R Z7708 u40 40),Z2999,Z2999⟩⟩,⟨⟨Z926,(R (R (R Z4639 u60 60) u103 103) u124 124),Z926,Z926⟩,⟨Z1735,(R (R Z5640 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2496 49),Z6656,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,Z5181,Z1181,Z1181⟩,⟨Z1963,Z5802,Z1963,Z1963⟩,⟨(R u113 Z2714 113),Z6985,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4163,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1388,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1388,Z1388⟩,⟨Z2198,(R Z6016 u68 68),Z2198,Z2198⟩,⟨(R u128 Z2868 128),Z7515,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4482 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1528 93),Z5538,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6440,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,Z7780,Z3105,Z3105⟩⟩,⟨⟨Z981,Z4702,Z981,Z981⟩,⟨Z1788,(R (R Z5677 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2520 113),(R Z6742 u68 68),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5325 u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2002 u40 40),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2758,Z7122,Z2758,Z2758⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R Z4278 u84 84),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1413,Z5452,Z1413,Z1413⟩,⟨Z2230,Z6128,Z2230,Z2230⟩,⟨Z2889,Z7582,Z2889,Z2889⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4541 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),Z5572,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z6508,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1009,(R Z5078 u84 84),Z1009,Z1009⟩,⟨Z1827,Z5718,Z1827,Z1827⟩,⟨(R u113 Z2552 113),(R Z6800 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3857,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1328,(R Z5353 u84 84),Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2779,(R Z7249 u40 40),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z471 12),Z4320,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5481 u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u12 Z2257 12),Z6212,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2969 u60 60),(R (R Z7661 u24 24) u40 40),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 Z819 80),Z4596,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5603,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6580,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3320⟩,⟨⟨Z1114,Z5115,Z1114,Z1114⟩,⟨Z1858,(R (R Z5747 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2591 49),(R Z6832 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1147,(R Z5166 u103 103),Z1147,Z1147⟩,⟨Z1943,(R (R Z5783 u60 60) u124 124),Z1943,Z1943⟩,⟨(R Z2653 u60 60),(R Z6947 u24 24),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4126 u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1357,(R (R Z5392 u84 84) u103 103),Z1357,Z1357⟩,⟨Z2178,(R Z5964 u68 68),Z2178,Z2178⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7371 u40 40),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4414,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,Z5515,Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z6380,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3017,Z7721,Z3017,Z3017⟩⟩,⟨⟨(R Z930 u84 84),Z4660,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1751,(R (R Z5647 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2507 113),Z6676,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1196,(R Z5186 u127 127),Z1196,Z1196⟩,⟨Z1970,(R Z5806 u127 127),Z1970,Z1970⟩,⟨Z2731,(R Z7083 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4179 u60 60) u124 124),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1393,(R Z5423 u103 103),Z1393,Z1393⟩,⟨Z2209,Z6040,Z2209,Z2209⟩,⟨(R u128 Z2875 128),(R Z7539 u40 40),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4502 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1533 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),(R Z6456 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7801 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4711 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1801,Z5694,Z1801,Z1801⟩,⟨(R u49 Z2524 49),(R (R Z6756 u40 40) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),(R Z5335 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2073,(R Z5833 u103 103),Z2073,Z2073⟩,⟨Z2764,Z7154,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),(R Z4294 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1418,Z5459,Z1418,Z1418⟩,⟨Z2236,Z6148,Z2236,Z2236⟩,⟨(R u113 Z2921 113),(R Z7633 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z711 80),Z4547,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5578 u60 60) u124 124),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2384 45),Z6524,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R Z5725 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2556 113),(R Z6811 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3873,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1335,(R Z5361 u84 84),Z1335,Z1335⟩,⟨Z2150,(R Z5859 u127 127),Z2150,Z2150⟩,⟨Z2783,(R Z7268 u40 40),Z2783,Z2783⟩⟩,⟨⟨Z478,(R Z4340 u103 103),Z478,Z478⟩,⟨(R u29 Z1473 29),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2270,(R Z6248 u24 24),Z2270,Z2270⟩,⟨Z2979,(R Z7669 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4611 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5614 u60 60) u124 124),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6596,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3328⟩,⟨⟨Z1122,Z5125,Z1122,Z1122⟩,⟨(R Z1867 u68 68),(R Z5752 u127 127),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2605 113),(R Z6839 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1171 u24 24),(R (R Z5171 u103 103) u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1950 u40 40),(R Z5789 u103 103),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2675 u124 124),Z6964,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z282,Z4146,Z282,Z282⟩,⟨Z1368,(R Z5401 u84 84),Z1368,Z1368⟩,⟨Z2183,(R (R Z5984 u24 24) u68 68),Z2183,Z2183⟩,⟨(R (R Z2838 u103 103) u127 127),Z7495,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4442,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1504 29),Z5526,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),Z6408,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3041,(R Z7741 u40 40),Z3041,Z3041⟩⟩,⟨⟨Z934,Z4666,Z934,Z934⟩,⟨Z1759,(R Z5652 u127 127),Z1759,Z1759⟩,⟨(R u113 Z2511 113),(R Z6714 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1200,Z1200⟩,⟨Z1974,(R (R Z5814 u60 60) u124 124),Z1974,Z1974⟩,⟨Z2743,(R Z7095 u24 24),Z2743,Z2743⟩⟩,⟨⟨(R u8 Z310 8),(R Z4187 u127 127),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1400,Z5438,Z1400,Z1400⟩,⟨Z2218,Z6068,Z2218,Z2218⟩,⟨Z2879,(R Z7543 u40 40),Z2879,Z2879⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4520,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1553,(R (R Z5556 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2339 45),(R Z6472 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z992,(R (R Z4724 u60 60) u124 124),Z992,Z992⟩,⟨(R Z1814 u103 103),(R (R Z5702 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2528 49),(R (R Z6771 u40 40) u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3843,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),(R (R Z5344 u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5837 u103 103) u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2771,Z7181,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1425 12),Z5466,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2240,Z6180,Z2240,Z2240⟩,⟨(R u113 Z2939 113),(R Z7637 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4559 u103 103),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5584 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2396 45),Z6544,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨(R u93 Z1076 93),Z5097,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,(R Z5730 u103 103),Z1845,Z1845⟩,⟨(R u49 Z2576 49),(R (R (R Z6821 u24 24) u40 40) u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3877,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,(R (R Z5372 u84 84) u127 127),Z1342,Z1342⟩,⟨Z2159,(R (R Z5863 u60 60) u124 124),Z2159,Z2159⟩,⟨Z2793,(R (R Z7335 u24 24) u40 40),Z2793,Z2793⟩⟩,⟨⟨Z502,Z4356,Z502,Z502⟩,⟨(R u29 Z1483 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6268,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2991,Z7691,Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4619 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5623,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2479 80),(R Z6616 u40 40),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3339⟩,⟨⟨Z1132,(R (R Z5135 u60 60) u124 124),Z1132,Z1132⟩,⟨Z1871,(R Z5764 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R (R Z6848 u40 40) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3697,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1139,(R Z5156 u127 127),Z1139,Z1139⟩,⟨(R u109 Z1906 109),(R (R Z5771 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2640,(R (R Z6858 u40 40) u68 68),Z2640,Z2640⟩⟩,⟨⟨(R Z244 u77 77),Z3883,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1347,(R Z5378 u84 84),Z1347,Z1347⟩,⟨Z2170,(R (R (R Z5872 u60 60) u124 124) u127 127),Z2170,Z2170⟩,⟨Z2801,(R Z7345 u40 40),Z2801,Z2801⟩⟩,⟨⟨(R Z507 u76 76),(R Z4368 u127 127),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5502 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z6288,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2996 u124 124),(R Z7705 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z904,(R Z4630 u103 103),Z904,Z904⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5633,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2492 49),Z6640,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1178,Z5178,Z1178,Z1178⟩,⟨Z1957,(R (R Z5799 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u49 Z2682 49),(R Z6976 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z293,(R Z4159 u103 103),Z293,Z293⟩,⟨Z1383,(R (R Z5411 u84 84) u127 127),Z1383,Z1383⟩,⟨Z2188,(R Z6004 u68 68),Z2188,Z2188⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7508 u24 24),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4459 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1509 29),(R Z5534 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),Z6428,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3049 u124 124),(R Z7770 u40 40),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z962,(R (R Z4698 u60 60) u124 124),Z962,Z962⟩,⟨Z1765,(R (R Z5669 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R Z6734 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5320 u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1998 u40 40),(R Z5821 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2755,(R Z7112 u24 24),Z2755,Z2755⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4270 u84 84),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1410,Z5445,Z1410,Z1410⟩,⟨Z2224,Z6096,Z2224,Z2224⟩,⟨(R u128 Z2884 128),(R Z7571 u24 24),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4528,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),Z6496,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3209⟩,⟨⟨Z1003,(R Z4732 u127 127),Z1003,Z1003⟩,⟨Z1821,(R (R Z5714 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2549 113),(R Z6795 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1322,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1322,Z1322⟩,⟨(R u109 Z2110 109),(R (R Z5847 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2776,(R Z7240 u40 40),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4312 u84 84) u127 127),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5478 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u12 Z2251 12),Z6200,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2956,(R (R Z7652 u24 24) u40 40),Z2956,Z2956⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R Z4588 u127 127),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u128 Z1639 128),(R Z5597 u127 127),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6564,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3317⟩,⟨⟨Z1095,Z5109,Z1095,Z1095⟩,⟨Z1852,(R Z5742 u127 127),Z1852,Z1852⟩,⟨(R u49 Z2587 49),(R Z6829 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1144,(R (R Z5162 u60 60) u124 124),Z1144,Z1144⟩,⟨Z1930,(R (R Z5776 u60 60) u124 124),Z1930,Z1930⟩,⟨(R Z2650 u60 60),Z6901,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u8 Z251 8),Z3939,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1354,(R Z5383 u84 84),Z1354,Z1354⟩,⟨Z2175,Z5942,Z2175,Z2175⟩,⟨Z2810,(R Z7354 u40 40),Z2810,Z2810⟩⟩,⟨⟨Z512,Z4402,Z512,Z512⟩,⟨(R u93 Z1495 93),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),Z6368,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3011,(R Z7709 u40 40),Z3011,Z3011⟩⟩,⟨⟨Z927,(R (R (R Z4640 u60 60) u103 103) u124 124),Z927,Z927⟩,⟨Z1736,(R Z5642 u127 127),Z1736,Z1736⟩,⟨(R u49 Z2502 49),Z6660,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1186,(R Z5182 u127 127),Z1186,Z1186⟩,⟨Z1967,Z5803,Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R Z7011 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4175,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1390,(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),Z1390,Z1390⟩,⟨Z2199,(R Z6020 u68 68),Z2199,Z2199⟩,⟨(R u128 Z2871 128),Z7516,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4483 u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1530 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),(R Z6449 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7782,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z982,(R Z4706 u127 127),Z982,Z982⟩,⟨Z1789,Z5678,Z1789,Z1789⟩,⟨(R u113 Z2521 113),(R Z6748 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3821,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5328 u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2067,(R (R Z5827 u103 103) u127 127),Z2067,Z2067⟩,⟨Z2760,Z7133,Z2760,Z2760⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R Z4280 u84 84),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1414,(R Z5453 u127 127),Z1414,Z1414⟩,⟨Z2232,Z6136,Z2232,Z2232⟩,⟨(R u49 Z2895 49),Z7586,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4542 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5573,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2365 109),Z6512,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z1010 u24 24),(R Z5081 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1828,(R (R Z5722 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2553 113),(R (R Z6806 u24 24) u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3861,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1329,(R Z5358 u84 84),Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R Z5852 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2780,(R Z7257 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z472 12),Z4326,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1468 29),(R Z5482 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2260 12),Z6216,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2970 u60 60),(R (R Z7663 u24 24) u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4602,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u80 Z1649 80),(R (R Z5605 u60 60) u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6584,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3325⟩,⟨⟨(R Z1116 u24 24),Z5122,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1861,(R Z5749 u127 127),Z1861,Z1861⟩,⟨(R u113 Z2602 113),(R Z6833 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,(R Z5168 u103 103),Z1148,Z1148⟩,⟨(R Z1946 u40 40),Z5784,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2654 u60 60),(R Z6951 u40 40),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u8 Z263 8),Z4130,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1358,(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),Z1358,Z1358⟩,⟨Z2179,(R Z5968 u68 68),Z2179,Z2179⟩,⟨(R Z2835 u127 127),(R Z7489 u24 24),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4418 u127 127),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1501 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6388,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,(R Z7733 u40 40),Z3018,Z3018⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4662 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1753,(R Z5649 u127 127),Z1753,Z1753⟩,⟨(R u113 Z2508 113),Z6680,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1197,(R (R Z5187 u60 60) u124 124),Z1197,Z1197⟩,⟨Z1971,(R (R Z5808 u60 60) u124 124),Z1971,Z1971⟩,⟨Z2734,Z7084,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z304 8),(R (R Z4180 u60 60) u124 124),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1394,Z5425,Z1394,Z1394⟩,⟨Z2211,Z6052,Z2211,Z2211⟩,⟨Z2876,(R Z7540 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4504 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1534 93),Z5549,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),(R Z6460 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7803 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4712 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1811,(R Z5697 u127 127),Z1811,Z1811⟩,⟨(R u49 Z2525 49),(R Z6757 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2077 u103 103),(R (R Z5834 u103 103) u127 127),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2768,(R Z7176 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z440 65),(R Z4296 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1419 12),(R (R Z5461 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2237,Z6160,Z2237,Z2237⟩,⟨(R u113 Z2927 113),(R Z7634 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4550 u127 127),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1606,(R Z5580 u127 127),Z1606,Z1606⟩,⟨(R u45 Z2385 45),Z6528,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u29 Z1050 29),(R Z5086 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1838,(R Z5727 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2557 113),(R Z6812 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3616⟩⟩,⟨⟨⟨Z194,Z3874,Z194,Z194⟩,⟨Z1336,(R (R Z5365 u84 84) u103 103),Z1336,Z1336⟩,⟨Z2151,(R (R Z5860 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2785,(R Z7312 u40 40),Z2785,Z2785⟩⟩,⟨⟨Z491,Z4342,Z491,Z491⟩,⟨(R u29 Z1474 29),(R Z5486 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,Z6252,Z2273,Z2273⟩,⟨Z2982,(R Z7671 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4612 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,Z5619,Z1659,Z1659⟩,⟨(R u80 Z2474 80),(R Z6604 u40 40),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3331⟩,⟨⟨Z1124,(R Z5126 u127 127),Z1124,Z1124⟩,⟨(R Z1868 u68 68),Z5754,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2612 113),(R (R Z6840 u40 40) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1172 u24 24),Z5173,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1951,(R Z5790 u103 103),Z1951,Z1951⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6971 u24 24),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z283,Z4147,Z283,Z283⟩,⟨Z1369,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1369,Z1369⟩,⟨Z2184,(R Z5988 u68 68),Z2184,Z2184⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7501 u24 24),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4444,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1505 29),Z5527,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),Z6412,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3045,(R Z7742 u40 40),Z3045,Z3045⟩⟩,⟨⟨Z936,Z4668,Z936,Z936⟩,⟨Z1760,Z5654,Z1760,Z1760⟩,⟨(R u113 Z2512 113),(R Z6715 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3797,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1229,(R Z5192 u127 127),Z1229,Z1229⟩,⟨Z1975,(R (R (R Z5815 u60 60) u124 124) u127 127),Z1975,Z1975⟩,⟨Z2748,Z7100,Z2748,Z2748⟩⟩,⟨⟨(R u79 Z340 79),(R Z4188 u127 127),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1406,Z5439,Z1406,Z1406⟩,⟨Z2219,(R Z6072 u40 40),Z2219,Z2219⟩,⟨(R u128 Z2880 128),(R Z7544 u40 40),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4522 u103 103),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1554 29),Z5557,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),(R Z6476 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z993,(R (R (R Z4726 u60 60) u124 124) u127 127),Z993,Z993⟩,⟨Z1815,(R (R Z5705 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2529 49),(R Z6772 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1299 93),(R Z5345 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5840 u60 60) u124 124),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2772,(R Z7207 u40 40),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4303 u60 60) u84 84) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1427 12),(R (R Z5470 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2241,Z6184,Z2241,Z2241⟩,⟨Z2942,(R Z7638 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4576,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5585 u60 60) u124 124) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2409 109),Z6548,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1846,(R (R Z5731 u103 103) u127 127),Z1846,Z1846⟩,⟨(R u49 Z2577 49),(R (R Z6822 u24 24) u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,(R Z5373 u84 84),Z1343,Z1343⟩,⟨Z2160,(R (R Z5866 u60 60) u124 124),Z2160,Z2160⟩,⟨Z2794,(R Z7336 u24 24),Z2794,Z2794⟩⟩,⟨⟨Z503,(R (R Z4358 u60 60) u124 124),Z503,Z503⟩,⟨(R u93 Z1484 93),(R Z5493 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6272,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z2992,(R Z7697 u40 40),Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4620 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5626 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6620 u40 40),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3393⟩,⟨⟨Z1133,Z5136,Z1133,Z1133⟩,⟨(R u45 Z1873 45),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),(R Z6849 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1140,Z5159,Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z5772,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2644,(R (R Z6859 u40 40) u68 68),Z2644,Z2644⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z1348,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1348,Z1348⟩,⟨Z2171,Z5886,Z2171,Z2171⟩,⟨Z2802,Z7346,Z2802,Z2802⟩⟩,⟨⟨(R Z508 u76 76),Z4378,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6352,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2997,(R Z7706 u40 40),Z2997,Z2997⟩⟩,⟨⟨Z906,(R (R (R Z4637 u60 60) u103 103) u124 124),Z906,Z906⟩,⟨Z1712,(R (R Z5635 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2493 49),Z6644,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1179,Z5179,Z1179,Z1179⟩,⟨Z1960,Z5800,Z1960,Z1960⟩,⟨(R u113 Z2708 113),(R Z6980 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4160 u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1384,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1384,Z1384⟩,⟨Z2189,(R Z6008 u68 68),Z2189,Z2189⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7509 u24 24),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4460 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1510 29),Z5535,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6432,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7771 u40 40),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z979,(R (R Z4699 u60 60) u124 124),Z979,Z979⟩,⟨Z1770,(R Z5671 u127 127),Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R (R Z6736 u24 24) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3500⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3813,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1249 u84 84),(R Z5322 u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z1999 u40 40),(R (R Z5822 u103 103) u127 127),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2756,(R Z7120 u40 40),Z2756,Z2756⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4273 u84 84),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1411,Z5449,Z1411,Z1411⟩,⟨Z2225,Z6120,Z2225,Z2225⟩,⟨Z2885,(R Z7572 u24 24),Z2885,Z2885⟩⟩,⟨⟨(R Z693 u16 16),Z4532,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1568 29),Z5570,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2362 109),Z6500,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3228⟩,⟨⟨Z1004,(R Z5075 u84 84),Z1004,Z1004⟩,⟨Z1822,(R Z5716 u127 127),Z1822,Z1822⟩,⟨(R u113 Z2550 113),(R (R Z6798 u40 40) u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3855,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1323,(R Z5350 u84 84),Z1323,Z1323⟩,⟨(R u109 Z2115 109),(R Z5849 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2777,Z7241,Z2777,Z2777⟩⟩,⟨⟨Z465,Z4314,Z465,Z465⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5479,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2253,(R Z6204 u40 40),Z2253,Z2253⟩,⟨Z2965,(R Z7653 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R Z4591 u103 103),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u80 Z1640 80),Z5599,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6572 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3318⟩,⟨⟨Z1102,(R (R Z5112 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1855,(R (R Z5744 u60 60) u124 124),Z1855,Z1855⟩,⟨(R u49 Z2589 49),(R Z6830 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1145,Z5163,Z1145,Z1145⟩,⟨Z1931,(R (R Z5780 u60 60) u124 124),Z1931,Z1931⟩,⟨Z2651,Z6910,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z259 8),Z3946,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1355,(R Z5385 u84 84),Z1355,Z1355⟩,⟨Z2176,(R Z5956 u68 68),Z2176,Z2176⟩,⟨Z2817,(R Z7362 u40 40),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4410 u60 60) u124 124),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1497 93),(R Z5508 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),(R Z6372 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3012,(R Z7710 u40 40),Z3012,Z3012⟩⟩,⟨⟨Z928,(R Z4642 u103 103),Z928,Z928⟩,⟨Z1749,(R (R Z5644 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2505 49),Z6664,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,(R (R Z5184 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1968,(R (R Z5804 u60 60) u124 124),Z1968,Z1968⟩,⟨(R u113 Z2720 113),(R Z7012 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4176,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1391,(R (R Z5417 u84 84) u127 127),Z1391,Z1391⟩,⟨Z2203,(R Z6024 u68 68),Z2203,Z2203⟩,⟨Z2873,(R Z7523 u40 40),Z2873,Z2873⟩⟩,⟨⟨(R u12 Z579 12),Z4488,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1531 93),Z5540,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),(R Z6451 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7797 u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4709 u60 60) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1799,(R Z5680 u103 103),Z1799,Z1799⟩,⟨Z2522,(R (R Z6752 u24 24) u68 68),Z2522,Z2522⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R Z5329 u84 84),Z1254,Z1254⟩,⟨Z2068,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2068,Z2068⟩,⟨Z2762,(R Z7145 u40 40),Z2762,Z2762⟩⟩,⟨⟨Z406,(R (R Z4282 u84 84) u103 103),Z406,Z406⟩,⟨Z1415,Z5455,Z1415,Z1415⟩,⟨Z2233,(R Z6140 u40 40),Z2233,Z2233⟩,⟨(R u49 Z2902 49),(R Z7605 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4543 u60 60) u124 124),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1590 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z6516,Z2382,Z2382⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z1014 u24 24),(R Z5082 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1832,Z5723,Z1832,Z1832⟩,⟨(R u113 Z2554 113),(R Z6807 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3866,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1330,(R Z5359 u84 84),Z1330,Z1330⟩,⟨Z2133,(R (R Z5854 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2781,(R Z7265 u40 40),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z475 12),Z4332,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1470 29),(R Z5483 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2263 u60 60),Z6220,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z2972 u60 60),(R Z7667 u24 24),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z830,Z4604,Z830,Z830⟩,⟨(R u128 Z1650 128),(R Z5607 u127 127),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6588,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3326⟩,⟨⟨(R Z1117 u24 24),Z5123,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1865,(R (R Z5750 u60 60) u124 124),Z1865,Z1865⟩,⟨(R u113 Z2603 113),(R Z6836 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1167,Z1167⟩,⟨(R Z1947 u40 40),(R (R Z5786 u60 60) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2660,(R Z6959 u24 24),Z2660,Z2660⟩⟩,⟨⟨Z267,Z4134,Z267,Z267⟩,⟨Z1359,(R Z5399 u84 84),Z1359,Z1359⟩,⟨Z2180,(R Z5976 u68 68),Z2180,Z2180⟩,⟨(R Z2836 u103 103),Z7490,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z554,Z4434,Z554,Z554⟩,⟨(R u29 Z1502 29),Z5523,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z6392,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3021 u60 60),Z7734,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4663 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,(R (R Z5650 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6692,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1198,(R Z5189 u127 127),Z1198,Z1198⟩,⟨Z1972,(R (R Z5811 u60 60) u124 124),Z1972,Z1972⟩,⟨Z2736,(R Z7087 u40 40),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z306 8),Z4183,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1395,(R (R Z5428 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2212,(R Z6056 u24 24),Z2212,Z2212⟩,⟨(R u128 Z2877 128),(R Z7541 u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4518,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1535 93),Z5552,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),(R (R Z6464 u24 24) u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3158⟩,⟨⟨Z988,(R (R Z4722 u60 60) u124 124),Z988,Z988⟩,⟨(R Z1812 u103 103),(R (R Z5699 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2526 49),(R (R Z6767 u24 24) u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),(R Z5340 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R (R Z5835 u60 60) u103 103) u124 124),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2769,Z7177,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z441 65),(R Z4297 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1421 12),(R Z5463 u127 127),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2238,Z6164,Z2238,Z2238⟩,⟨(R u113 Z2928 113),(R (R Z7635 u24 24) u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z722 u77 77),(R Z4551 u127 127),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5581 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2393 45),Z6536,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u128 Z3310 128)⟩,⟨⟨Z1065,(R (R Z5087 u84 84) u127 127),Z1065,Z1065⟩,⟨(R Z1840 u40 40),(R Z5728 u103 103),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2558 113),(R (R Z6818 u24 24) u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1337,(R Z5368 u84 84),Z1337,Z1337⟩,⟨Z2156,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2156,Z2156⟩,⟨Z2787,(R Z7332 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z492,Z4344,Z492,Z492⟩,⟨(R u29 Z1475 29),(R (R Z5487 u103 103) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2279,Z6256,Z2279,Z2279⟩,⟨Z2989,Z7688,Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4614,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5621,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6608 u40 40),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3335⟩,⟨⟨Z1127,Z5129,Z1127,Z1127⟩,⟨(R Z1869 u68 68),(R (R Z5758 u60 60) u124 124),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2613 113),(R Z6841 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1173 u24 24),(R (R Z5175 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1953,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1953,Z1953⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6973 u24 24),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z290,Z4152,Z290,Z290⟩,⟨Z1370,(R Z5408 u84 84),Z1370,Z1370⟩,⟨Z2185,(R Z5992 u68 68),Z2185,Z2185⟩,⟨Z2840,(R (R Z7504 u24 24) u40 40),Z2840,Z2840⟩⟩,⟨⟨Z558,Z4450,Z558,Z558⟩,⟨(R u29 Z1506 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),Z6416,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7743 u40 40),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z941,(R (R Z4682 u60 60) u124 124),Z941,Z941⟩,⟨Z1761,Z5658,Z1761,Z1761⟩,⟨(R u113 Z2513 113),(R (R Z6719 u24 24) u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1231,(R Z5314 u84 84),Z1231,Z1231⟩,⟨Z1976,(R Z5817 u103 103),Z1976,Z1976⟩,⟨Z2749,(R Z7107 u24 24),Z2749,Z2749⟩⟩,⟨⟨(R u79 Z343 79),(R Z4253 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1407,(R (R Z5440 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2220,Z6076,Z2220,Z2220⟩,⟨(R u128 Z2881 128),(R Z7567 u24 24),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4523 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5560 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R Z6480 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z997,(R (R (R Z4727 u60 60) u124 124) u127 127),Z997,Z997⟩,⟨(R Z1817 u103 103),(R (R (R Z5706 u60 60) u124 124) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),(R Z6777 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,(R Z5346 u84 84),Z1304,Z1304⟩,⟨Z2083,(R Z5842 u127 127),Z2083,Z2083⟩,⟨Z2773,(R Z7227 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R Z455 u77 77),(R Z4306 u84 84),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u12 Z1430 12),Z5474,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2242,(R Z6188 u24 24),Z2242,Z2242⟩,⟨Z2946,(R Z7640 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z4579 u60 60) u124 124),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5586 u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6552,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R u93 Z1082 93),(R Z5101 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R (R Z5735 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2578 49),(R (R Z6823 u24 24) u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,(R (R Z5374 u84 84) u103 103),Z1344,Z1344⟩,⟨Z2162,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2162,Z2162⟩,⟨Z2795,(R Z7340 u24 24),Z2795,Z2795⟩⟩,⟨⟨Z504,(R (R Z4360 u60 60) u124 124),Z504,Z504⟩,⟨(R u93 Z1485 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6276,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2993 u124 124),Z7698,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4621 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6624 u40 40),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3395⟩,⟨⟨Z1134,Z5139,Z1134,Z1134⟩,⟨(R u45 Z1880 45),(R (R Z5767 u103 103) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2617 113),(R Z6850 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1142,Z5160,Z1142,Z1142⟩,⟨(R Z1920 u103 103),(R Z5773 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2647,(R Z6863 u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z249 8),Z3885,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1349,(R Z5380 u84 84),Z1349,Z1349⟩,⟨Z2173,(R Z5922 u40 40),Z2173,Z2173⟩,⟨Z2805,Z7350,Z2805,Z2805⟩⟩,⟨⟨(R Z509 u76 76),Z4386,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1492 93),(R Z5505 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2301 45),(R Z6356 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2998 u124 124),(R Z7707 u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z907,(R (R (R Z4638 u60 60) u103 103) u124 124),Z907,Z907⟩,⟨Z1733,Z5639,Z1733,Z1733⟩,⟨(R u49 Z2494 49),Z6648,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3433⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z1180,(R (R Z5180 u60 60) u124 124),Z1180,Z1180⟩,⟨Z1962,(R Z5801 u127 127),Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z6984 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4162,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1385,(R Z5413 u84 84),Z1385,Z1385⟩,⟨Z2197,(R Z6012 u68 68),Z2197,Z2197⟩,⟨Z2867,(R Z7514 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z573 12),Z4472,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1527 93),Z5537,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6436,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3051 u127 127),Z7776,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z980,(R (R Z4700 u60 60) u124 124),Z980,Z980⟩,⟨Z1784,Z5676,Z1784,Z1784⟩,⟨(R u113 Z2519 113),(R Z6737 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3503⟩⟩,⟨⟨⟨Z88,Z3814,Z88,Z88⟩,⟨(R Z1251 u72 72),(R (R (R Z5324 u60 60) u84 84) u124 124),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2001 u40 40),(R Z5824 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2757,Z7121,Z2757,Z2757⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R Z4277 u84 84),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1412,(R (R Z5451 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2229,(R Z6124 u24 24),Z2229,Z2229⟩,⟨(R u128 Z2886 128),(R Z7575 u24 24),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4534,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5571 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),(R Z6504 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3229⟩,⟨⟨Z1005,(R Z5076 u84 84),Z1005,Z1005⟩,⟨Z1826,(R Z5717 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2551 113),(R Z6799 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3856,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1327,(R (R Z5351 u84 84) u127 127),Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2778,Z7245,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z470 12),Z4318,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5480 u127 127),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u12 Z2255 12),Z6208,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2967 u60 60),(R (R Z7660 u24 24) u40 40),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4592 u103 103),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5600 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6576,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3319⟩,⟨⟨Z1113,(R Z5114 u127 127),Z1113,Z1113⟩,⟨Z1856,(R Z5746 u127 127),Z1856,Z1856⟩,⟨(R u49 Z2590 49),(R (R Z6831 u40 40) u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1146,(R Z5164 u127 127),Z1146,Z1146⟩,⟨Z1941,(R Z5782 u127 127),Z1941,Z1941⟩,⟨(R Z2652 u60 60),Z6925,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z3963 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1356,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1356,Z1356⟩,⟨Z2177,(R Z5960 u68 68),Z2177,Z2177⟩,⟨Z2820,(R Z7370 u40 40),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4412 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5510,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2312 45),Z6376,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3016,Z7716,Z3016,Z3016⟩⟩,⟨⟨Z929,(R (R Z4646 u103 103) u127 127),Z929,Z929⟩,⟨Z1750,(R Z5646 u127 127),Z1750,Z1750⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1195,Z5185,Z1195,Z1195⟩,⟨Z1969,Z5805,Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R Z7056 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,(R (R Z4178 u60 60) u124 124),Z300,Z300⟩,⟨Z1392,Z5420,Z1392,Z1392⟩,⟨Z2206,Z6032,Z2206,Z2206⟩,⟨(R u128 Z2874 128),(R Z7531 u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u12 Z580 12),Z4494,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1532 93),(R Z5541 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),(R Z6452 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7799 u40 40),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4710 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1800,(R Z5682 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2523 49),(R Z6753 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),(R Z5330 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2070,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2070,Z2070⟩,⟨Z2763,(R Z7147 u40 40),Z2763,Z2763⟩⟩,⟨⟨Z429,(R Z4288 u84 84),Z429,Z429⟩,⟨(R u12 Z1416 12),(R Z5456 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2235,Z6144,Z2235,Z2235⟩,⟨(R u49 Z2908 49),(R Z7606 u40 40),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4544 u60 60) u124 124),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5576 u127 127),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2383 45),Z6520,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 Z3304 128)⟩,⟨⟨Z1042,(R Z5083 u84 84),Z1042,Z1042⟩,⟨Z1833,(R Z5724 u127 127),Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R (R Z6810 u40 40) u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3868,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1333,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1333,Z1333⟩,⟨Z2136,(R (R Z5857 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2782,(R Z7266 u40 40),Z2782,Z2782⟩⟩,⟨⟨Z476,Z4334,Z476,Z476⟩,⟨(R u29 Z1471 29),(R Z5484 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2269,Z6224,Z2269,Z2269⟩,⟨Z2978,(R Z7668 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4607,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5612,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u128 Z2469 128),Z6592,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3327⟩,⟨⟨(R Z1119 u24 24),(R (R Z5124 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1866 u68 68),(R (R (R Z5751 u60 60) u124 124) u127 127),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2604 113),(R Z6837 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1169 u24 24),(R Z5170 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1948 u40 40),(R (R (R Z5787 u60 60) u124 124) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2666,(R Z6963 u40 40),Z2666,Z2666⟩⟩,⟨⟨Z281,Z4138,Z281,Z281⟩,⟨Z1360,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1360,Z1360⟩,⟨Z2182,(R Z5980 u68 68),Z2182,Z2182⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7493 u40 40),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4437 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1503 29),(R Z5524 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2316 109),(R Z6404 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3023 u60 60),Z7735,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4664 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6696,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1199,(R (R Z5190 u60 60) u124 124),Z1199,Z1199⟩,⟨Z1973,Z5812,Z1973,Z1973⟩,⟨Z2742,Z7089,Z2742,Z2742⟩⟩,⟨⟨(R u8 Z307 8),(R Z4186 u127 127),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1396,(R Z5430 u127 127),Z1396,Z1396⟩,⟨Z2217,Z6060,Z2217,Z2217⟩,⟨Z2878,(R Z7542 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4519,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1536 93),Z5553,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),(R Z6468 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3176⟩,⟨⟨Z991,(R (R Z4723 u60 60) u124 124),Z991,Z991⟩,⟨(R Z1813 u103 103),(R Z5701 u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2527 49),(R Z6768 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),(R Z5343 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2770,(R Z7180 u40 40),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),(R Z4299 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1424,(R Z5465 u103 103),Z1424,Z1424⟩,⟨Z2239,Z6172,Z2239,Z2239⟩,⟨(R u113 Z2933 113),(R Z7636 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4556,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5583 u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2394 45),(R Z6540 u40 40),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨(R u93 Z1070 93),Z5089,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1841 u40 40),(R (R (R Z5729 u60 60) u103 103) u124 124),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2575,(R (R Z6820 u24 24) u68 68),Z2575,Z2575⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1341,Z1341⟩,⟨Z2158,(R Z5862 u127 127),Z2158,Z2158⟩,⟨Z2791,(R Z7333 u24 24),Z2791,Z2791⟩⟩,⟨⟨Z495,Z4350,Z495,Z495⟩,⟨(R u29 Z1477 29),Z5490,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2290 u76 76),(R Z6264 u40 40),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2990,(R Z7689 u40 40),Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4616,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5622 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u128 Z2478 128),(R Z6612 u40 40),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3337⟩,⟨⟨Z1128,Z5133,Z1128,Z1128⟩,⟨(R Z1870 u68 68),(R Z5763 u103 103),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2614 113),(R Z6842 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1175,Z5176,Z1175,Z1175⟩,⟨Z1954,(R Z5794 u103 103),Z1954,Z1954⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z6974 u24 24) u40 40),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z291,Z4154,Z291,Z291⟩,⟨Z1380,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1380,Z1380⟩,⟨Z2186,(R Z5996 u68 68),Z2186,Z2186⟩,⟨Z2841,(R Z7505 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R Z562 u76 76),Z4452,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1507 29),(R Z5531 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),(R Z6420 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7748,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z959,(R (R Z4683 u60 60) u124 124),Z959,Z959⟩,⟨Z1762,(R (R Z5660 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2514 113),(R (R Z6723 u40 40) u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1236,(R Z5317 u84 84),Z1236,Z1236⟩,⟨Z1993,(R Z5819 u103 103),Z1993,Z1993⟩,⟨Z2750,(R (R Z7110 u24 24) u40 40),Z2750,Z2750⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4254 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1408,Z5441,Z1408,Z1408⟩,⟨Z2222,Z6080,Z2222,Z2222⟩,⟨Z2882,(R Z7568 u24 24),Z2882,Z2882⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4524 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1557 29),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2358 109),(R Z6484 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 Z3195 128)⟩,⟨⟨Z998,(R (R (R Z4728 u60 60) u124 124) u127 127),Z998,Z998⟩,⟨Z1818,(R Z5707 u127 127),Z1818,Z1818⟩,⟨(R u49 Z2531 49),(R Z6793 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3850,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R Z5347 u84 84),Z1307,Z1307⟩,⟨(R u45 Z2084 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2774,(R Z7231 u24 24),Z2774,Z2774⟩⟩,⟨⟨Z459,(R Z4308 u84 84),Z459,Z459⟩,⟨Z1440,Z5476,Z1440,Z1440⟩,⟨(R u12 Z2246 12),Z6192,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2952,(R Z7641 u24 24),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R (R Z4580 u60 60) u124 124),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5595 u60 60) u124 124),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6556,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R u93 Z1083 93),Z5106,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,(R Z5737 u127 127),Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R (R Z6825 u24 24) u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1345,(R Z5375 u84 84),Z1345,Z1345⟩,⟨Z2165,(R (R Z5869 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2796,(R Z7341 u24 24),Z2796,Z2796⟩⟩,⟨⟨Z505,Z4362,Z505,Z505⟩,⟨(R u93 Z1486 93),(R Z5498 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6280,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),Z7699,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z883,(R Z4624 u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z6632,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3397⟩,⟨⟨Z1135,(R (R Z5145 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1894,Z5769,Z1894,Z1894⟩,⟨Z2626,(R (R Z6856 u40 40) u68 68),Z2626,Z2626⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28856 ok28856)
