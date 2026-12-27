import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32878 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342697) (lf 9076734934150581715000) (lf 90117)) (node (lf 61026049810471) (lf 1116998268757737488) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772246155) (lf 7084369478396991160372) (lf 15772246155) (lf 15772246155)) (node (lf 69826572574823) (lf 8559928838321111941132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9597722763) (lf 954852741669879836) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 11677319208) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 738675560167014408) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205941) (lf 9002749776382260445198) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117108525670547) (lf 954862087988478004) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297269) (lf 136352327729216) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241755165) (lf 11007123492) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 8781587009179482718228) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414891845003001860) (lf 810733698323546128) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 954875276826345512) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 8781289765007005958152) (lf 7986815079) (lf 7986815079)) (node (lf 3522861) (lf 9076680879959936892964) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 9076897071433748742214) (lf 7158066364012550996100)) (node (lf 131403384971431) (lf 1135023662652096528) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432077) (lf 9371810780636921724982) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762366017710) (lf 7231862344203410636812) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 95118293049483) (lf 12885450816) (lf 95118293049483) (lf 95118293049483)) (node (lf 93696104730989123407855654) (lf 105564659515436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 16845438984) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440148023) (lf 7305739393590442262542) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100065692762246) (lf 954868679756505152) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564861) (lf 16912449614) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 138004682637422) (lf 6376054863) (lf 6376054863)) (node (lf 1148555360443678910) (lf 6789149499130388987926) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 127005875364007) (lf 14227767312) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 1117010363385823272) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 7305586267904576503816) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 1044931881714122790) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 1335312) (lf 13221601413) (lf 13221601413)) (node (lf 131953275027628) (lf 131951865233436) (lf 131953275027628) (lf 131953275027628)) (node (lf 44535523155985) (lf 1144026463994495052) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507191877809) (lf 8560117989505461846028) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723237347941498886) (lf 16107462768) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015642742935) (lf 117659421818926) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248956272724) (lf 828747553519894548) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 140204310323383) (lf 114358739402766) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1261038683465875464) (lf 1135019269370642508) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575917) (lf 139653010145376) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 13154607172) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 9076680872263355498518) (lf 3178765) (lf 3178765))) (node (node (lf 57728185999369) (lf 136347495235600) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 963864884029276204) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712081641) (lf 828759097586679816) (lf 16712081641) (lf 16712081641)) (node (lf 3260743) (lf 8781587019075087368230) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 123158389325840) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 7084360458003596869660) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429430988) (lf 1144046255204073550) (lf 131956429430988) (lf 131956429430988)) (node (lf 64329148440629) (lf 6124994650483552600078) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1225023080250834952) (lf 116559171977256) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362543159) (lf 139650057355316) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 1130531059885998102) (lf 1826971) (lf 1826971)) (node (lf 8121032761) (lf 8781388850795878055956) (lf 8121032761) (lf 8121032761))) (node (node (lf 15101075613) (lf 1080980471888609364) (lf 15101075613) (lf 15101075613)) (node (lf 12684992669) (lf 963869282075574312) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 5460866824533992112136) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 6789149506826970382372) (lf 3473693) (lf 3473693))) (node (node (lf 1351112876580225036) (lf 1135002771930857488) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 15637995657) (lf 8265060175009817395246) (lf 15637995657) (lf 15637995657)) (node (lf 16175112397) (lf 9076689871766028861448) (lf 16175112397) (lf 16175112397)) (node (lf 3359067) (lf 1107999869354557520) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 9076870042139403075640) (lf 1204357)) (node (lf 11142328842320922066958) (lf 1080976068271767568) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12249052440094493458500) (lf 8265006135112823734324) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 69826438324303) (lf 9076464693983683182604) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13624270987) (lf 1597480) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 13690830888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098995421161226388) (lf 96767426232328) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664330421) (lf 7305658328797149446158) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136348821) (lf 1135006070465912884) (lf 117110136348821) (lf 117110136348821)) (node (lf 1116998273120780468) (lf 116561923440716) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980386013) (lf 828753601303609382) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065559612) (lf 130851816718356) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 125906229436549) (lf 954848888546885648) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028284) (lf 116553870327848) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449927719) (lf 6051198663690790535176) (lf 7449927719) (lf 7449927719)) (node (lf 3522863) (lf 9002902910864219226148) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 130855843250256) (lf 4630585349)) (node (lf 131404458745999) (lf 1144052852273938448) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806791) (lf 9150593966940080570422) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144045712696983726) (lf 9002749775282748817420) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112710479093893) (lf 13691805772) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 117659287601196) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108003719927611542) (lf 138000521592844) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775538391) (lf 9002839848374808018958) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 117659959222406) (lf 1116998268757762112) (lf 117659959222406) (lf 117659959222406)) (node (lf 2056381) (lf 131955623329876) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 1441947) (lf 17114603743) (lf 17114603743)) (node (lf 3162371) (lf 91269531746326) (lf 3162371) (lf 3162371))) (node (node (lf 1035923583015338118) (lf 16643981328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 1135030259721961512) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 6125057697579801018376) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 7305739406784581795878) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 13086556176) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 774704900767809564) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 8265105227498765598796) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 7674737324360576057356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9597698182) (lf 16643981379) (lf 9597698182) (lf 9597698182)) (node (lf 7010591510958326464662) (lf 138550143057966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 1130531059751780372) (lf 778315) (lf 778315)) (node (lf 9372063017957968363702) (lf 130851414065166) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269899) (lf 117653516173379) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 138555109113976) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 13959299099) (lf 1925351) (lf 1925351)) (node (lf 3211535) (lf 9002902903167637831702) (lf 3211535) (lf 3211535))) (node (node (lf 7181017131) (lf 810742494416699408) (lf 7181017131) (lf 7181017131)) (node (lf 12027736546106338197510) (lf 8265105209906579554348) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925323) (lf 1071953477465128968) (lf 1925323) (lf 1925323)) (node (lf 3457357) (lf 135251071254566) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208351879) (lf 138549404860432) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593337364) (lf 7896026204447548293148) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 9150593983432754987092) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 7674521152677973508110) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 139648916504616) (lf 12013707411) (lf 12013707411)) (node (lf 8120639543) (lf 116560447045686) (lf 8120639543) (lf 8120639543)) (node (lf 2056395) (lf 10403102742) (lf 2056395) (lf 2056395)) (node (lf 136905641238713) (lf 8781397857995132813332) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15033958556) (lf 1144030862041055299) (lf 15033958556) (lf 15033958556)) (node (lf 4362592311) (lf 864791188308672552) (lf 4362592311) (lf 4362592311)) (node (lf 1908965) (lf 792710509358055432) (lf 1908965) (lf 1908965)) (node (lf 3195173) (lf 828759099465728036) (lf 3195173) (lf 3195173))) (node (node (lf 11879686315) (lf 1116991671687872528) (lf 11879686315) (lf 11879686315)) (node (lf 15638077577) (lf 1008901980485697582) (lf 15638077577) (lf 15638077577)) (node (lf 16174915757) (lf 127552476479496) (lf 16174915757) (lf 16174915757)) (node (lf 3539291) (lf 15973351534) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 9076689904751377694788) (lf 1204359)) (node (lf 131403519221931) (lf 116553870327824) (lf 131403519221931) (lf 131403519221931)) (node (lf 12249052438445024641036) (lf 7896161325630509187124) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140203907735787) (lf 792716007184711692) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 24740152582155) (lf 11678277678) (lf 24740152582155) (lf 24740152582155)) (node (lf 9002857884217955877012) (lf 15033172008) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839052823) (lf 1130512367248523272) (lf 5839052823) (lf 5839052823)) (node (lf 9298276040563618382004) (lf 9076545759876487626766) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 954862087519248530) (lf 963870386754863158) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 516157) (lf 136353133035596) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 11141341222) (lf 14832803997) (lf 14832803997)) (node (lf 14093884496544902529118) (lf 7231862349700968775702) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1026919682161262724) (lf 327696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575601) (lf 139646433083432) (lf 12953575601) (lf 12953575601)) (node (lf 16040927463) (lf 7674512142180183867400) (lf 16040927463) (lf 16040927463)) (node (lf 3473717) (lf 8781695104366632828964) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 134156391448686) (lf 4630683653)) (node (lf 8781505959783715651726) (lf 98966515908636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197523471) (lf 918839882334961728) (lf 61028197523471) (lf 61028197523471)) (node (lf 202317723713616) (lf 7305658327697637818380) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 918820095354028164) (lf 14228414548) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015777091735) (lf 138550008840236) (lf 105015777091735) (lf 105015777091735)) (node (lf 712789) (lf 10403037198) (lf 712789) (lf 712789)) (node (lf 140204444672183) (lf 7674737325460087685134) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 188437) (lf 112163272900684) (lf 188437) (lf 188437)) (node (lf 2056383) (lf 123159664394326) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 1130531062167699512) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3318163) (lf 11812388886) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 95660598951952) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940561512599404548) (lf 9371729710346070769708) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044840) (lf 90169080578056) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178821) (lf 9076626837863919976486) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 107215269134352) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 7084324429206577840156) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078771788) (lf 9150593979034708475980) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16577896691) (lf 9003056020057410568204) (lf 16577896691) (lf 16577896691))) (node (node (lf 95667109314694) (lf 17046986878) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651826838) (lf 112162266251316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 1130537656821645332) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 6789077440436839301140) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164998020038606868) (lf 136347495546947) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 1008900880973791272) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 1108016360619688046) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 9076734915458884042774) (lf 3457297) (lf 3457297))) (node (node (lf 11745452171) (lf 1116987273641295888) (lf 11745452171) (lf 11745452171)) (node (lf 15503777927) (lf 8264952088618760306734) (lf 15503777927) (lf 15503777927)) (node (lf 15772246187) (lf 7674674271766769500168) (lf 15772246187) (lf 15772246187)) (node (lf 3408207) (lf 1071957878195994680) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025331) (lf 9371864809538799108124) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 136905641320629) (lf 82472901722126) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7748434236364146507923) (lf 918828892922937388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 136351656640566) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 96768029392923) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933496) (lf 11812372500) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368227) (lf 1144031961552699459) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 1008906378532012072) (lf 8523341879) (lf 8523341879)) (node (lf 2007269) (lf 9076428662987640897544) (lf 2007269) (lf 2007269)) (node (lf 3227943) (lf 7305739405685070168100) (lf 3227943) (lf 3227943))) (node (node (lf 103915728511141) (lf 954863182198259728) (lf 103915728511141) (lf 103915728511141)) (node (lf 127556637982856) (lf 9371909855430677545006) (lf 127556637982856) (lf 127556637982856)) (node (lf 16980222125) (lf 5534662810227242549260) (lf 16980222125) (lf 16980222125)) (node (lf 3473761) (lf 107764488110136) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 9076734941847163109446) (lf 1335435)) (node (lf 105015240155279) (lf 138546787237904) (lf 105015240155279) (lf 105015240155279)) (node (lf 112713566560397) (lf 8855446060660679245876) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735727) (lf 82472767504396) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 42334217707533) (lf 12080144436) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424767508519) (lf 17046683688) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 1130531058946473992) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 936845489046421518) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 918839888039215168) (lf 5838659603) (lf 5838659603)) (node (lf 516139) (lf 14362001486) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 138001058758712) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 9002749780780306956310) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811084653856798556166) (lf 12214255632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 869299194305118384) (lf 1135023662652096552) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577847527) (lf 6051207670890045292552) (lf 16577847527) (lf 16577847527)) (node (lf 3359035) (lf 828759099599945766) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (node (lf 132503030849709) (lf 10469621788) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929465358) (lf 954875276826361932) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194321) (lf 1044931879969292300) (lf 16175194321) (lf 16175194321))) (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 105564793733166) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120967253) (lf 738675560972320788) (lf 8120967253) (lf 8120967253)) (node (lf 140204310421719) (lf 108861181181966) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3825377289) (lf 1008918479804039244) (lf 3825377289) (lf 3825377289)) (node (lf 1400987) (lf 139652339056726) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 12349300792) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 8781478923887937257494) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241161) (lf 112155286634512) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758931077) (lf 7896125292435443646508) (lf 13758931077) (lf 13758931077)) (node (lf 16712016103) (lf 7674593206973476683784) (lf 16712016103) (lf 16712016103)) (node (lf 3293509) (lf 8781541983078813581350) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 13086867472) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 7527055294175667142684) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 1080981565829988430) (lf 15101206733) (lf 15101206733)) (node (lf 16577880243) (lf 792714907807285262) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 98966985670696) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813353) (lf 123157382692916) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810587) (lf 828747553654112278) (lf 1810587) (lf 1810587)) (node (lf 8121147497) (lf 6789140490831622602772) (lf 8121147497) (lf 8121147497))) (node (node (lf 12684861589) (lf 963886874261880899) (lf 12684861589) (lf 12684861589)) (node (lf 16980123837) (lf 819754091852234792) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 16375832692) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 9076897045045469675542) (lf 3424537) (lf 3424537))) (node (node (lf 24741897609229) (lf 95662746484752) (lf 24741897609229) (lf 24741897609229)) (node (lf 15637995717) (lf 9297978763947629002798) (lf 15637995717) (lf 15637995717)) (node (lf 16980467917) (lf 9076626821371245559816) (lf 16980467917) (lf 16980467917)) (node (lf 3211601) (lf 936857585956028486) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2751602697) (lf 864780749122306076) (lf 2751602697) (lf 2751602697)) (node (lf 103916265447589) (lf 8855401011470265925660) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704818709) (lf 698134917183275016) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028069) (lf 7231862345302922264590) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5704491029) (lf 864790095440904244) (lf 5704491029) (lf 5704491029)) (node (lf 66524816023593) (lf 12885540928) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241820749) (lf 1130504672546062372) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 107762072190996) (lf 1040507) (lf 1040507))) (node (node (lf 29140078370853) (lf 1135043453861691459) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 105558351282216) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 792711608869699592) (lf 16443547813) (lf 16443547813)) (node (lf 3391789) (lf 101166076067876) (lf 3391789) (lf 3391789))) (node (node (lf 11879686285) (lf 918839882200645648) (lf 11879686285) (lf 11879686285)) (node (lf 5302231115) (lf 9150666020136072118318) (lf 5302231115) (lf 5302231115)) (node (lf 1135039063197843628) (lf 6789041407241773760524) (lf 1135039063197843628) (lf 1135039063197843628)) (node (lf 3195235) (lf 9076689898154307928120) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 114361557975096) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 1144019866924613648) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 7896026217641687826484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826572574799) (lf 78074720927756) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11476770955) (lf 954870333855924252) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 12080021544) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364932) (lf 1130493675550572552) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641074869) (lf 90169483231246) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136283283) (lf 954870335466537012) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184567) (lf 138551351017536) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369885) (lf 16845668388) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 114359142055956) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044026257412) (lf 819740897712504848) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 963882476215304232) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274567) (lf 9076437670186895654920) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 107763145932836) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3375485) (lf 135253218738246) (lf 1089541)) (node (lf 131403384971407) (lf 1144030862041055248) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832738501) (lf 954863182198456374) (lf 14832738501) (lf 14832738501)) (node (lf 1080995317913796782) (lf 7305649320498383061004) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112710479093899) (lf 13087801408) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407855638) (lf 112161729380396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 698136016963354636) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975031351) (lf 7674674275065304383502) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117657878806662) (lf 963875879145463872) (lf 117657878806662) (lf 117657878806662)) (node (lf 1548467) (lf 17046683726) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 138005085290612) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443547838) (lf 7305658333195195957270) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 127005338427527) (lf 14362001424) (lf 127005338427527) (lf 127005338427527)) (node (lf 1614019) (lf 1144031961552699432) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 7674521149379438624776) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 1071953479478394918) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 548880) (lf 11074183301) (lf 11074183301)) (node (lf 1080969475564880044) (lf 136349911810076) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192783) (lf 7896161338824648720460) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175145169) (lf 9002839847275296391180) (lf 16175145169) (lf 16175145169))) (node (node (lf 9961593105863934074886) (lf 16107044931) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 135802505322663) (lf 123156980039726) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 1130504671472320532) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 9003056021156922195982) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 1144026463994478659) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 136355548954736) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 16845930564) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 107762206408726) (lf 3195149) (lf 3195149))) (node (node (lf 1400875) (lf 138546786926608) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 1008900880974069804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117024664621465828) (lf 891809492369981448) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293511) (lf 114360350015526) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 131948912074768) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 7896017197248293535772) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 1144050653250650190) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 792716007318929422) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 116561319460904) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 105565330604086) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728715) (lf 1071941933532561430) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 9076536755975767752724) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1573020) (lf 1117009263874179139) (lf 1573020) (lf 1573020)) (node (lf 16980091053) (lf 1008905279020367912) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 5534653800828964536328) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 7231871364596804927524) (lf 3490077) (lf 3490077))) (node (node (lf 1351112876580175884) (lf 1144009971319816208) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 15638077637) (lf 9371864819434403758126) (lf 15638077637) (lf 15638077637)) (node (lf 16175112365) (lf 8560226073697495678984) (lf 16175112365) (lf 16175112365)) (node (lf 3391835) (lf 13960085584) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 130854232637496) (lf 1335429)) (node (lf 11142328850567594852366) (lf 1117004865827602448) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344237589254090412032012) (lf 9150449850652492824628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438291535) (lf 81373255860236) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13624500363) (lf 11544059948) (lf 13624500363) (lf 13624500363)) (node (lf 9002857885867424759972) (lf 639016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653250196) (lf 138000521560072) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 134705544077493) (lf 7674593210272011567118) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283269) (lf 864791194952532022) (lf 117110136283269) (lf 117110136283269)) (node (lf 136351858475188) (lf 117661435084876) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101304989) (lf 1130504672680280102) (lf 15101304989) (lf 15101304989)) (node (lf 16980549821) (lf 134150351650836) (lf 16980549821) (lf 16980549821))) (node (node (lf 810742502000967812) (lf 1116978477548142608) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223028280) (lf 117653516173352) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986798663) (lf 6124985639985762959368) (lf 7986798663) (lf 7986798663)) (node (lf 3375413) (lf 9076689887159191650340) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 134154378182736) (lf 1409392645)) (node (lf 7010555477762724118670) (lf 10469310492) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 9371954895824997842998) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 9076536751577721241612) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835717) (lf 1335374) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957911) (lf 123156845821996) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 936833944040112140) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775538359) (lf 9076626824669780443150) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 963870385950048390) (lf 1135012670153392192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 136353669906516) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 2056368) (lf 17114587351) (lf 17114587351)) (node (lf 3195139) (lf 828759098526203926) (lf 3195139) (lf 3195139))) (node (node (lf 1035927981061849222) (lf 16912449552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 1135043453861691432) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 792723703497785352) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506497) (lf 7674674288259443916838) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006706695) (lf 98966985670672) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 864776894657396764) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 9150548943038434689100) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367650955440) (lf 8560181039900245147660) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 95667109314694) (lf 16912769148) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 139649654702126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 1071938082556829716) (lf 778267) (lf 778267)) (node (lf 9372063017957968232630) (lf 134149948997646) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1286173) (lf 117660831105102) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 139654620758136) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 16846028880) (lf 1990887) (lf 1990887)) (node (lf 3244303) (lf 108861718052886) (lf 3244303) (lf 3244303))) (node (node (lf 11745468587) (lf 819749693805658128) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 8855401020266358947884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925291) (lf 1107982274484158472) (lf 1925291) (lf 1925291)) (node (lf 3490125) (lf 891813893100847160) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355835527) (lf 139646432993296) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593222676) (lf 7896125283639350624284) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 9150666041026793046100) (lf 16309215443) (lf 16309215443)) (node (lf 112434528969722038816768052) (lf 8559964868217642598414) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161191059) (lf 810742495423397932) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 117659958689846) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 10067337238) (lf 1663131) (lf 1663131)) (node (lf 136905708437736) (lf 91269397528596) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 303139) (lf 1080981565829988419) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 918834384642424872) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 6789032397843495747592) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 1044931881579905060) (lf 3309861) (lf 3309861))) (node (node (lf 95119232770189) (lf 1135006070465789968) (lf 95119232770189) (lf 95119232770189)) (node (lf 127557309087940) (lf 1116988373153202222) (lf 127557309087940) (lf 127557309087940)) (node (lf 16980418765) (lf 130851011411976) (lf 16980418765) (lf 16980418765)) (node (lf 3318163) (lf 16376004724) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3195253) (lf 114362363281476) (lf 1335431)) (node (lf 105015240155303) (lf 117653516173328) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249052440094493409292) (lf 9371900851529957670964) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507192090799) (lf 6789077436038792790028) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42333143932939) (lf 11677491246) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002857885867424645268) (lf 16107044904) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986667543) (lf 936833943771676680) (lf 7986667543) (lf 7986667543)) (node (lf 9150688575524852891828) (lf 91268994875406) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087049461892) (lf 1116992774085738550) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499755) (lf 138552156323916) (lf 499755) (lf 499755)) (node (lf 16980353229) (lf 16845684774) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 7305649325995941199894) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526040113556504708) (lf 11543085072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 963886874261880872) (lf 12953559225) (lf 12953559225)) (node (lf 16577798375) (lf 8781316786604770230280) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 127554355527716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715618958) (lf 100066027552796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465414) (lf 1116998268757852224) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657386792662138960) (lf 828759097855115276) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 918828891447050372) (lf 14227767363) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505339063) (lf 139649520484396) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120967255) (lf 16845488142) (lf 8120967255) (lf 8120967255)) (node (lf 136905775440087) (lf 8560181040999756775438) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3825393673) (lf 954875276826345539) (lf 3825393673) (lf 3825393673)) (node (lf 1466539) (lf 131955757547606) (lf 1466539) (lf 1466539)) (node (lf 15101321425) (lf 1071957876786708536) (lf 15101321425) (lf 15101321425)) (node (lf 3482023) (lf 7305739397988488773654) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241189) (lf 98959536488464) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940565910645915652) (lf 8264952087519248678956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860028456) (lf 792724803009429512) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195205) (lf 101166210285606) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543626759) (lf 112155286855696) (lf 1543626759) (lf 1543626759)) (node (lf 12282388627) (lf 7895981168451274506268) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502292496) (lf 9298167931624653324364) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16443662547) (lf 127552744914956) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 17046683715) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 12080234548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 16845537300) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 7674521155976508391444) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020038606860) (lf 136352529055822) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 918829986595848232) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 15972810779) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 114359276273686) (lf 3490065) (lf 3490065))) (node (node (lf 15772016811) (lf 1135001672419213328) (lf 15772016811) (lf 15772016811)) (node (lf 127008023044231) (lf 7084369475098456277038) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980517099) (lf 8560117987306438590472) (lf 16980517099) (lf 16980517099)) (node (lf 3457359) (lf 1107986675215024184) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 89620666974236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517816152213) (lf 1080949679992717340) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933445) (lf 9150666042126304673878) (lf 5704933445) (lf 5704933445)) (node (lf 139104664576213) (lf 6125057700878335901710) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220629) (lf 963865988708352046) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 138550679928886) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321741) (lf 96768030367780) (lf 6510321741) (lf 6510321741)) (node (lf 136905708339384) (lf 7674674278363839266836) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1400995) (lf 1117015865977405536) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 1116992771199516712) (lf 8523341871) (lf 8523341871)) (node (lf 1876165) (lf 76974940848136) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 8560118002699601379364) (lf 3309863) (lf 3309863))) (node (node (lf 97318390243469) (lf 1116992771199516688) (lf 97318390243469) (lf 97318390243469)) (node (lf 127557309087880) (lf 8855446057362144362542) (lf 127557309087880) (lf 127557309087880)) (node (lf 1135039063198040268) (lf 6051171644292049518604) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3490145) (lf 7674737348549831868472) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597579) (lf 3277175) (lf 114362497499206) (lf 1597579)) (node (lf 131404458762415) (lf 139646433083408) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980237) (lf 9150593965840568942644) (lf 13758980237) (lf 13758980237)) (node (lf 140203773485231) (lf 6125057699778824273932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42334217805837) (lf 12215148598) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508503) (lf 95669054717996) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 1130534357481406472) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827109511283) (lf 1044931880103510030) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 5838921751) (lf 918839882200670272) (lf 5838921751) (lf 5838921751)) (node (lf 516123) (lf 15033172046) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 138001864065092) (lf 6510338135) (lf 6510338135)) (node (lf 140204310388959) (lf 9076536757075279380502) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88859811120682653817520134) (lf 12885426192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 1144030862041055272) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 6124994647185017716744) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 882802295128490022) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607919) (lf 116558702215196) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 963882476215320652) (lf 1712209) (lf 1712209)) (node (lf 16175194289) (lf 1071953477733564428) (lf 16175194289) (lf 16175194289))) (node (node (lf 43433863553039) (lf 15033720928) (lf 43433863553039) (lf 43433863553039)) (node (lf 100617327796375) (lf 112161863598126) (lf 100617327796375) (lf 100617327796375)) (node (lf 794709) (lf 1130493676355878932) (lf 794709) (lf 794709)) (node (lf 140204310421687) (lf 8560226076996030562318) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 172041) (lf 1080976068271767619) (lf 172041) (lf 172041)) (node (lf 2056363) (lf 131956428636256) (lf 2056363) (lf 2056363)) (node (lf 876645) (lf 16845832248) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 9076626829067826954262) (lf 3211529) (lf 3211529))) (node (node (lf 31338833158153) (lf 5234819088) (lf 31338833158153) (lf 31338833158153)) (node (lf 15369674949) (lf 9150503889449974857772) (lf 15369674949) (lf 15369674949)) (node (lf 136905372803301) (lf 8560036922513145774088) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162439) (lf 9076689888258703278118) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764917767) (lf 116553870237712) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412517) (lf 783712102304301084) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 1144031961552699470) (lf 16174948557) (lf 16174948557)) (node (lf 16309182643) (lf 8781316789903305113614) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224988445433233416) (lf 100066497314856) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825655861) (lf 131953475846196) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 1130504671606538262) (lf 1827027) (lf 1827027)) (node (lf 8121147449) (lf 7231862348601457147924) (lf 8121147449) (lf 8121147449))) (node (node (lf 12684861581) (lf 963886881576763476) (lf 12684861581) (lf 12684861581)) (node (lf 12685058221) (lf 864790088797028392) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 16846323828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 134150485868566) (lf 3375389) (lf 3375389))) (node (node (lf 11068316684945203691532) (lf 954858784151683088) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13356277897) (lf 9371765740242601426990) (lf 13356277897) (lf 13356277897)) (node (lf 16980467885) (lf 101164197019656) (lf 16980467885) (lf 16980467885)) (node (lf 3244369) (lf 1044943977013116998) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740061023700435124228) (lf 878307490923020316) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103916265447573) (lf 8855446047466539712540) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852433429) (lf 698136016694919176) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028053) (lf 7305649321597894688782) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5704687637) (lf 864790088998453300) (lf 5704687637) (lf 5704687637)) (node (lf 8120705081) (lf 116561118134336) (lf 8120705081) (lf 8120705081)) (node (lf 8389369941) (lf 1044925283906158628) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 7674737328758622568468) (lf 2072827) (lf 2072827))) (node (node (lf 29139809902597) (lf 1144050653250650179) (lf 29139809902597) (lf 29139809902597)) (node (lf 12819292335) (lf 1008911876090232872) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 6789041405042750504968) (lf 15369543845) (lf 15369543845)) (node (lf 3440941) (lf 7305793448880598712356) (lf 3440941) (lf 3440941))) (node (node (lf 11611185293) (lf 105558351282192) (lf 11611185293) (lf 11611185293)) (node (lf 5167996939) (lf 9298276001523035996206) (lf 5167996939) (lf 5167996939)) (node (lf 1135035764260307116) (lf 7231763265011608305676) (lf 1135035764260307116) (lf 1135035764260307116)) (node (lf 3309923) (lf 108863999754296) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 1106053) (lf 3285391) (lf 9003056044246666379320) (lf 1106053)) (node (lf 11142112669538808283150) (lf 112155421147152) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 8264961099116549947444) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 6051198665889813790732) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13624254603) (lf 1134996726765027356) (lf 13624254603) (lf 13624254603)) (node (lf 103915996881045) (lf 12214255656) (lf 103915996881045) (lf 103915996881045)) (node (lf 990909030104334484) (lf 747682759421771784) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664461525) (lf 792724803412082702) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339626117) (lf 1008913530995081268) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184565) (lf 139650862661696) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305045) (lf 96768164585510) (lf 15101305045) (lf 15101305045)) (node (lf 1711436586065756220) (lf 127553281785876) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 99517413499013) (lf 864776894657298448) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 1080976068271767592) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274535) (lf 78074452492296) (lf 7047274535) (lf 7047274535)) (node (lf 3408175) (lf 8560181053094384680996) (lf 3408175) (lf 3408175)))) (node (node (node (lf 872488965) (lf 3391869) (lf 9076843033735778336848) (lf 872488965)) (node (lf 131404458746023) (lf 1135043453861691408) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758931085) (lf 8855401025763917086774) (lf 13758931085) (lf 13758931085)) (node (lf 1144046262788374702) (lf 8560027917512914272268) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112711552835723) (lf 13691543628) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104703966975552176150) (lf 11543363628) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 999917328870719638) (lf 738675560435449868) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113038991888536552793096246) (lf 8560117990604973473806) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 117659959222418) (lf 1080969474624847936) (lf 117659959222418) (lf 117659959222418)) (node (lf 1548459) (lf 117661971955796) (lf 1548459) (lf 1548459)) (node (lf 8523604047) (lf 138005219508342) (lf 8523604047) (lf 8523604047)) (node (lf 1148555359906676926) (lf 8560036930209727168534) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 819750800901554310) (lf 15033171984) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 1080987063388209192) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 9076473698983914684424) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 1107982276497424422) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 1597456) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685166) (lf 138548935098396) (lf 131954281685166) (lf 131954281685166)) (node (lf 53331750412305) (lf 9150539935839179931724) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175145137) (lf 101164465455116) (lf 16175145137) (lf 16175145137))) (node (node (lf 9961593105863866925062) (lf 16107724912) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802505322647) (lf 131953073193006) (lf 135802505322647) (lf 135802505322647)) (node (lf 761931) (lf 1130511268542185492) (lf 761931) (lf 761931)) (node (lf 135805189939383) (lf 127552879132686) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1286299) (lf 116553870327875) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 138554572243056) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 13288824902) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 7674737329858134196246) (lf 3244301) (lf 3244301))) (node (node (lf 3154485291) (lf 139646432772112) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 8265096202707324796972) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 936845488643768328) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 127554489745446) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 136347495456784) (lf 13355786375) (lf 13355786375)) (node (lf 93089501971846011145191444) (lf 8855247889082935050268) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 8265105231896812109908) (lf 14430150867) (lf 14430150867)) (node (lf 68727597867061) (lf 6789077437138304417806) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1543675923) (lf 131952334995496) (lf 1543675923) (lf 1543675923)) (node (lf 3825655849) (lf 112162400469046) (lf 3825655849) (lf 3825655849)) (node (lf 2056403) (lf 1130537656955863062) (lf 2056403) (lf 2056403)) (node (lf 136905775554745) (lf 90169885884436) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1835164) (lf 1117009268907638868) (lf 1835164) (lf 1835164)) (node (lf 16980091037) (lf 1116991671687872552) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 6051162634893771505672) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 7305658340891777351716) (lf 3522845) (lf 3522845))) (node (node (lf 97318390292645) (lf 819754091852234768) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027366537) (lf 954858784151945262) (lf 14027366537) (lf 14027366537)) (node (lf 16980517069) (lf 9076734907762302648328) (lf 16980517069) (lf 16980517069)) (node (lf 3473755) (lf 1071984266475061352) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 134152767569976) (lf 1597573)) (node (lf 97318524510375) (lf 1135019264605519888) (lf 97318524510375) (lf 97318524510375)) (node (lf 12248998395249496195084) (lf 963869282075787316) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826438094895) (lf 6051207673089068548108) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7453250302387237781643) (lf 11543273516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759956) (lf 14227767336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 828747552714588168) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 8560036925811680657422) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 810733704834072708) (lf 918834390481076278) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136352328261814) (lf 123158993305676) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832804045) (lf 1044926383417786406) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054572732) (lf 6125057705276382412822) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1026919682631049378) (lf 1134992876326060048) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 175926223011896) (lf 123151745400872) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986798631) (lf 792714907404632072) (lf 7986798631) (lf 7986798631)) (node (lf 3391797) (lf 108862657576996) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 135253889826896) (lf 2483134469)) (node (lf 8781505959783715651750) (lf 94568469331996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232238784527) (lf 9150666024534118629430) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129856913489) (lf 90169349013516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552966797) (lf 639043) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669491) (lf 131952938975276) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 10403020812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672231) (lf 101164599672846) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1543675913) (lf 1135012667535679552) (lf 1543675913) (lf 1543675913)) (node (lf 1564843) (lf 138552693194836) (lf 1564843) (lf 1564843)) (node (lf 139653010940118) (lf 1130512370469748792) (lf 139653010940118) (lf 139653010940118)) (node (lf 3219847) (lf 936845489583292438) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707295297670) (lf 17046683664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940565911115702338) (lf 1144050653250650152) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13282160193960349040680) (lf 6789140484234552836104) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522881) (lf 8781478932684030279718) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543577607) (lf 98960543219728) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 918820090991149084) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 9371909871923351961676) (lf 62127843418129) (lf 62127843418129)) (node (lf 1990771) (lf 9076734909961325903884) (lf 1990771) (lf 1990771))) (node (node (lf 11678113930) (lf 16912449603) (lf 11678113930) (lf 11678113930)) (node (lf 9076653869361651925142) (lf 100067638165556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 614427) (lf 1071941933398343700) (lf 614427) (lf 614427)) (node (lf 9150697582724241866934) (lf 6051207677487115059220) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478020865789331144716) (lf 123158389325902) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 139654889193596) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 16846225512) (lf 1892547) (lf 1892547)) (node (lf 3326223) (lf 8560226081394077073430) (lf 3326223) (lf 3326223))) (node (node (lf 11611234443) (lf 864785690750451728) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 9150548925446248644652) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 11812274184) (lf 16040943819) (lf 16040943819)) (node (lf 3539277) (lf 936849889374634040) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740197) (lf 9150503880653881835548) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 9298239993616737894484) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028083) (lf 8781325797102559870990) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 123157516910646) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 16845553686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933496) (lf 828759098391986196) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 319523) (lf 1117010368419266646) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 100060793061416) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 8559919828922833928200) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 11812503588) (lf 3162407) (lf 3162407))) (node (node (lf 11611234469) (lf 1144013269854748688) (lf 11611234469) (lf 11611234469)) (node (lf 114362498449544) (lf 9298113871936450363438) (lf 114362498449544) (lf 114362498449544)) (node (lf 16980418733) (lf 135249057988616) (lf 16980418733) (lf 16980418733)) (node (lf 3375457) (lf 16510222454) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 134153572876356) (lf 1597575)) (node (lf 97318524477583) (lf 131948912164880) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432139) (lf 8265105214304626065460) (lf 14027432139) (lf 14027432139)) (node (lf 140203907735783) (lf 7674521151578461880332) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 24740957921293) (lf 13087653934) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 16643981352) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 1130517864806744072) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298262528114529304756) (lf 828759097989333006) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087519248516) (lf 1135007169977540662) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 499739) (lf 139651667968076) (lf 499739) (lf 499739)) (node (lf 14832738461) (lf 101166881374235) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544902398014) (lf 8560027923010472411158) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368103) (lf 11677319184) (lf 1368103) (lf 1368103)) (node (lf 12953559217) (lf 1008922871206674472) (lf 12953559217) (lf 12953559217)) (node (lf 15638257863) (lf 9002677715489687502856) (lf 15638257863) (lf 15638257863)) (node (lf 3408183) (lf 9076870031144286797860) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 105563585773596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 8855446067257749012544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 202317723664464) (lf 891809492638416908) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 918828892453707914) (lf 14362632278) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717107859607) (lf 98967723868206) (lf 101717107859607) (lf 101717107859607)) (node (lf 794711) (lf 698140415546802196) (lf 794711) (lf 794711)) (node (lf 136905775440055) (lf 8781541969884674048014) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 188425) (lf 954875284275494988) (lf 188425) (lf 188425)) (node (lf 1466523) (lf 136353804124246) (lf 1466523) (lf 1466523)) (node (lf 15101305041) (lf 1130537659237564472) (lf 15101305041) (lf 15101305041)) (node (lf 3514795) (lf 7674674279463350894614) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174537) (lf 100059182333968) (lf 31338833174537) (lf 31338833174537)) (node (lf 14295867589) (lf 8264961094718503436332) (lf 14295867589) (lf 14295867589)) (node (lf 136905372803303) (lf 6789149491433807593480) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227973) (lf 7674737338654227218470) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617368583) (lf 112163272884240) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 9150359765465805717532) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078771728) (lf 1135023662652096590) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16443662515) (lf 135249326424076) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898509) (lf 17047249022) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 116560312827956) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 738675561106538518) (lf 1810635) (lf 1810635)) (node (lf 66528440393833) (lf 82473304375316) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663780156267462668) (lf 139646433083459) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 95662746484776) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 16846274670) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 127553416003606) (lf 3522833) (lf 3522833))) (node (node (lf 8633859947400709554314) (lf 1144008871808172048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 7527091332868290822190) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175161549) (lf 8781478916191355863048) (lf 16175161549) (lf 16175161549)) (node (lf 3539279) (lf 12349472824) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1122313) (lf 774708756574732316) (lf 1122313) (lf 1122313)) (node (lf 134702322573477) (lf 1144000075715428380) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158341) (lf 9372026971011221946454) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576181) (lf 792723703900438542) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3556941843) (lf 1144009973803499566) (lf 3556941843) (lf 3556941843)) (node (lf 8120639541) (lf 139650191573046) (lf 8120639541) (lf 8120639541)) (node (lf 8389402717) (lf 138000521789476) (lf 8389402717) (lf 8389402717)) (node (lf 136905574121656) (lf 9002839851673342902292) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1466531) (lf 1117024657037197379) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 1144014369366392872) (lf 12953575607) (lf 12953575607)) (node (lf 1876133) (lf 6051171642093026263048) (lf 1876133) (lf 1876133)) (node (lf 3326247) (lf 8781478931584518651940) (lf 3326247) (lf 3326247))) (node (node (lf 11879686309) (lf 1135007169977434128) (lf 11879686309) (lf 11879686309)) (node (lf 127557309071496) (lf 9150593962542034059310) (lf 127557309071496) (lf 127557309071496)) (node (lf 1135039063198040236) (lf 6124958620587021942796) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3514795) (lf 8560181064089500958776) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 127556637229126) (lf 1335443)) (node (lf 131403519221903) (lf 1080980466318344208) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432133) (lf 7527136373262611120182) (lf 14027432133) (lf 14027432133)) (node (lf 140203773452463) (lf 792723703766220812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81000833945388945089052676) (lf 13087719478) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65424633258023) (lf 98967589650476) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068487) (lf 1130537656016338952) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827109511255) (lf 1071953477867782158) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782145171) (lf 918841539252813888) (lf 118209782145171) (lf 118209782145171)) (node (lf 417835) (lf 16107044942) (lf 417835) (lf 417835)) (node (lf 6510338127) (lf 127555161251944) (lf 6510338127) (lf 6510338127)) (node (lf 140204310388927) (lf 90170020102166) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88859811120685952352403462) (lf 13690830864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 1008923970718318632) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 792716006916276232) (lf 16040911015) (lf 16040911015)) (node (lf 3473723) (lf 891809494383247398) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607917) (lf 117658213859356) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412365) (lf 1008918473160114252) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074449) (lf 11812306956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9961448974183116652550) (lf 15033172035) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135801968418983) (lf 11677581358) (lf 135801968418983) (lf 135801968418983)) (node (lf 991317) (lf 747682760227078164) (lf 991317) (lf 991317)) (node (lf 135805995245751) (lf 8781587005880947834894) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 466965) (lf 1117004865827602499) (lf 466965) (lf 466965)) (node (lf 9224227824150015983770) (lf 136354475212896) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 1071964473856475204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 101165136543766) (lf 3227913) (lf 3227913))) (node (node (lf 57728185999397) (lf 116553870016528) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295801989) (lf 9371864818334892130348) (lf 14295801989) (lf 14295801989)) (node (lf 16175145189) (lf 8781397851398063046664) (lf 16175145189) (lf 16175145189)) (node (lf 3211591) (lf 108862791794726) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 116561319460880) (lf 4765048839) (lf 4765048839)) (node (lf 31339638464533) (lf 8855220867485170778140) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 1080987063388209230) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224480056519836713138) (lf 9002677718788222386190) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1225023080250851340) (lf 105564055535656) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 66524279136309) (lf 136351522422836) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827019) (lf 1130511268676403222) (lf 1827019) (lf 1827019)) (node (lf 8121131113) (lf 7305649324896429572116) (lf 8121131113) (lf 8121131113))) (node (node (lf 14832345229) (lf 1008922877850550356) (lf 14832345229) (lf 14832345229)) (node (lf 12685058205) (lf 918833285130780712) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 16846340214) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 135249997512726) (lf 3391773) (lf 3391773))) (node (node (lf 1351112876580225060) (lf 1080959575597105168) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 15638077639) (lf 9371810776238875213870) (lf 15638077639) (lf 15638077639)) (node (lf 15772262573) (lf 9076680864566774104072) (lf 15772262573) (lf 15772262573)) (node (lf 3211609) (lf 13288996934) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9195012228) (lf 918823944650850332) (lf 9195012228) (lf 9195012228)) (node (lf 134702859493557) (lf 9372026939125384740892) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135043605) (lf 698139315229851656) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028021) (lf 8560027918612425900046) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46732801187861) (lf 918833285130903604) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639529) (lf 117660629778496) (lf 8120639529) (lf 8120639529)) (node (lf 6241820701) (lf 1071946881670430756) (lf 6241820701) (lf 6241820701)) (node (lf 2089211) (lf 8781541973183208931348) (lf 2089211) (lf 2089211))) (node (node (lf 55528894308389) (lf 1144052852273938499) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325175) (lf 1116998268757737512) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 7674485120582419595272) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 8560172045895129923620) (lf 3457325) (lf 3457325))) (node (node (lf 6936768500368374268044) (lf 954868679756480528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 9372062977818008420398) (lf 15772262603) (lf 15772262603)) (node (lf 1135039062795190444) (lf 7305550241306580729868) (lf 1135039062795190444) (lf 1135039062795190444)) (node (lf 3178857) (lf 8560226100085774745656) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 1138821) (lf 3375473) (lf 127555697705016) (lf 1138821)) (node (lf 11142328850567594852390) (lf 954875276826345488) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 9150404814656219037748) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856700463) (lf 792714907673067532) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11476787339) (lf 1335336) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 12885426216) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364884) (lf 1130494775062216712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461493) (lf 6789149494732342476814) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525670533) (lf 1080962874132160564) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565532897460) (lf 13690847308) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305037) (lf 138000521805862) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 9003083046053221351444) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229502117) (lf 85767141687312) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 1135019264605519912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 5534689829625983565832) (lf 7449927751) (lf 7449927751)) (node (lf 3457327) (lf 8781541981979301953572) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 127557308317776) (lf 2483101701)) (node (lf 131403384938639) (lf 1144050653250650128) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 9150548930943806783542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788341934) (lf 8781388846397831544844) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95118293049477) (lf 13690830915) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407757334) (lf 116559775957036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 1130493675819008012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672243) (lf 8781478919489890746382) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 963870385950048390) (lf 1116998271643877440) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548443) (lf 123159530176596) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 1441819) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 8781397859094644441110) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035927981531652258) (lf 16107044880) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 1117015860944044072) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 82472499068936) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 11812519974) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 10939072528) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 139648446742556) (lf 131954281685164) (lf 131954281685164)) (node (lf 62127843434513) (lf 9298113888429124780108) (lf 62127843434513) (lf 62127843434513)) (node (lf 16174948529) (lf 107761535320076) (lf 16174948529) (lf 16174948529))) (node (node (lf 95667109314694) (lf 16644333688) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 136351119769646) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 1044920335634071572) (lf 761883) (lf 761883)) (node (lf 9372063017957968363734) (lf 9076870019049658892302) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269907) (lf 116561319460942) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 139654083887216) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 16845946950) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 8781541974282720559126) (lf 3162383) (lf 3162383))) (node (node (lf 3020251147) (lf 783720896249823248) (lf 3020251147) (lf 3020251147)) (node (lf 12027664488512300269574) (lf 9371900847131911159852) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1958123) (lf 1044931879700856840) (lf 1958123) (lf 1958123)) (node (lf 3391821) (lf 130853024677926) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134610055) (lf 136352529055760) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337380) (lf 7527091322972686172188) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 9150548947436481200212) (lf 16309199059) (lf 16309199059)) (node (lf 66528305913909) (lf 7305586271203111387150) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10134659219) (lf 138549404860456) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 12214452278) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728667) (lf 10066550806) (lf 1728667) (lf 1728667)) (node (lf 136905775456441) (lf 792724803814735892) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1835200) (lf 1135023667417153620) (lf 1835200) (lf 1835200)) (node (lf 1564735) (lf 1135006070465789992) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 6124949611188743929864) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 91270471270436) (lf 3178789) (lf 3178789))) (node (node (lf 97318390292621) (lf 954862082686615568) (lf 97318390292621) (lf 97318390292621)) (node (lf 15637979273) (lf 963865983540903982) (lf 15637979273) (lf 15637979273)) (node (lf 16980517037) (lf 114358336749576) (lf 16980517037) (lf 16980517037)) (node (lf 3490139) (lf 15570698344) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 135252279214136) (lf 1138823)) (node (lf 97318524510351) (lf 1144026463994478608) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249052440094493458444) (lf 1008905279020580916) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 110620845065368920025317422) (lf 6124994649384040972300) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 14362001448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7986667591) (lf 1130511267736879112) (lf 7986667591) (lf 7986667591)) (node (lf 9298276040563618513076) (lf 8781397854696597929998) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 954848892909928580) (lf 918834384642531382) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261812) (lf 131955086458956) (lf 136352328261812) (lf 136352328261812)) (node (lf 16980353237) (lf 1071947981182058534) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 6789140491931134230550) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284114751620) (lf 1144000075715018768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575609) (lf 131948912164904) (lf 12953575609) (lf 12953575609)) (node (lf 6912794663) (lf 6789068426640514777096) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 114360215797796) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 135255500439656) (lf 4630618117)) (node (lf 8781442908838841073806) (lf 95667980976156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806735) (lf 9372026953419035902006) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657386792662138960) (lf 792724803277864972) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 774704907278172292) (lf 1597518) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015777091751) (lf 136350985551916) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120885333) (lf 936833944174329870) (lf 8120885333) (lf 8120885333)) (node (lf 140204444672215) (lf 7674728318260832927758) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3825393685) (lf 112155421147203) (lf 3825393685) (lf 3825393685)) (node (lf 1564827) (lf 139652204838996) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 1044936279022436408) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 1107982275423682582) (lf 3293443) (lf 3293443))) (node (node (lf 31338833174565) (lf 94560953106448) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953868503918561476612) (lf 8264925065921484406828) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282196222757368004648) (lf 8781388844198808289288) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3547567) (lf 9002839861568947552294) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 105557613084688) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 1134992876326158364) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192721) (lf 8855446073854818779212) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986913395) (lf 114358605185036) (lf 7986913395) (lf 7986913395))) (node (node (lf 11678113926) (lf 16913031292) (lf 11678113926) (lf 11678113926)) (node (lf 9076626847213796245654) (lf 105565196386356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 1071938083429924884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372063017957162926262) (lf 792716007721582612) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10478164980977407000588) (lf 131948912164931) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107757) (lf 918828887084204072) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 1099009161364930670) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 8781587010278994346006) (lf 3408145) (lf 3408145))) (node (node (lf 15772000427) (lf 94563234840592) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 8855446056262632734764) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 7305739390291907379208) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 1044936280431722552) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740181) (lf 9298077833243826683932) (lf 101716973740181) (lf 101716973740181)) (node (lf 8929188018558074372242) (lf 8855446079352376918102) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320661) (lf 9076473702282449567758) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 131953610063926) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 747687708499165220) (lf 1810525) (lf 1810525)) (node (lf 136905708437688) (lf 1098975076034707476) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1351843) (lf 1135024762163740739) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 963870381587218472) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 8781280757807751200776) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 7231952429390097743908) (lf 3211559) (lf 3211559))) (node (node (lf 11611234445) (lf 100060793061392) (lf 11611234445) (lf 11611234445)) (node (lf 1044949476048404616) (lf 8855401021365870575662) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15369609389) (lf 5460875833932270125068) (lf 15369609389) (lf 15369609389)) (node (lf 3408225) (lf 9002893914660080746552) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 8560226107782356140102) (lf 1204363)) (node (lf 131403519221927) (lf 136347495546896) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980293) (lf 9150548929844295155764) (lf 13758980293) (lf 13758980293)) (node (lf 132507192058031) (lf 8559964867118130970636) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42333143965709) (lf 12080930868) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772698647) (lf 16912449576) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1044920334828765192) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040562678857908) (lf 891809492772634638) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1237015) (lf 1144014371850010678) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 14227767374) (lf 516147) (lf 516147)) (node (lf 16980353181) (lf 101166881923128) (lf 16980353181) (lf 16980353181)) (node (lf 14093884496544365527102) (lf 8781388851895389683734) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 30239724216359) (lf 12080021520) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953526449) (lf 1117009263874179112) (lf 12953526449) (lf 12953526449)) (node (lf 15638257831) (lf 81372987424776) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 134151425392676) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 106114751783085) (lf 112160655638556) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364581849158054887438) (lf 9150593972437638709312) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175194345) (lf 936845488912203788) (lf 16175194345) (lf 16175194345))) (node (node (lf 918828892453707908) (lf 14362001475) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802102669479) (lf 100067235512366) (lf 135802102669479) (lf 135802102669479)) (node (lf 991319) (lf 1130485979774369812) (lf 991319) (lf 991319)) (node (lf 136905775308983) (lf 9076689875064563744782) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 466967) (lf 1008918477656555596) (lf 466967) (lf 466967)) (node (lf 2056371) (lf 138552827412566) (lf 2056371) (lf 2056371)) (node (lf 123709958095056) (lf 1130538758749208632) (lf 123709958095056) (lf 123709958095056)) (node (lf 3547567) (lf 8560117995003019984918) (lf 3547567) (lf 3547567))) (node (node (lf 57728185999399) (lf 105557411561488) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369609413) (lf 8265006130714777223212) (lf 15369609413) (lf 15369609413)) (node (lf 16175145191) (lf 7305658325498614562824) (lf 16175145191) (lf 16175145191)) (node (lf 3260741) (lf 8560181054193896308774) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 5235040272) (lf 4764852231) (lf 4764852231)) (node (lf 8929043885775664726162) (lf 9371720694350722990108) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078755344) (lf 1008923970718318670) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16577880275) (lf 6051198666989325418510) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 94568939094056) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558581) (lf 117659824472116) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 138000521674774) (lf 2056413) (lf 2056413)) (node (lf 8121147509) (lf 6125057704176870785044) (lf 8121147509) (lf 8121147509))) (node (node (lf 10537312397) (lf 139651063988302) (lf 10537312397) (lf 10537312397)) (node (lf 12953559197) (lf 1008901980485435432) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 1130538762775740532) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 130851950936086) (lf 3408153) (lf 3408153))) (node (node (lf 1417261) (lf 819750793317302288) (lf 1417261) (lf 1417261)) (node (lf 14027382981) (lf 8264961095818015064110) (lf 14027382981) (lf 14027382981)) (node (lf 16175161517) (lf 9002839845076273135624) (lf 16175161517) (lf 16175161517)) (node (lf 3178833) (lf 13154779204) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1140924423) (lf 810737553593761820) (lf 1140924423) (lf 1140924423)) (node (lf 134702322573461) (lf 7896161312436369653788) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852433477) (lf 9372063014101892137072) (lf 7852433477) (lf 7852433477)) (node (lf 134706483601589) (lf 6789140487533087719438) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3557007381) (lf 819754099167117364) (lf 3557007381) (lf 3557007381)) (node (lf 4362543145) (lf 112163071557696) (lf 4362543145) (lf 4362543145)) (node (lf 6510321693) (lf 828752501791981604) (lf 6510321693) (lf 6510321693)) (node (lf 1024123) (lf 101165002326036) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 1117024662070427760) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 918839882200645672) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 6124958618387998687240) (lf 16443547845) (lf 16443547845)) (node (lf 3375405) (lf 9002839860469435924516) (lf 3375405) (lf 3375405))) (node (node (lf 12685025453) (lf 1144014369366392848) (lf 12685025453) (lf 12685025453)) (node (lf 1663051) (lf 9371954891426951331886) (lf 1663051) (lf 1663051)) (node (lf 1080992568731861164) (lf 792711609138135052) (lf 1080992568731861164) (lf 1080992568731861164)) (node (lf 3539297) (lf 8781541992974418231352) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 9076870049835984470086) (lf 1597587)) (node (lf 96218744414351) (lf 1117009263874179088) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 9150449851752004452406) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374758) (lf 6789140486433576091660) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 81000834017446539126980612) (lf 12886237248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633159703) (lf 100067101294636) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 10402988040) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827109511223) (lf 11812323342) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782145159) (lf 105564055650368) (lf 118209782145159) (lf 118209782145159)) (node (lf 94905178124558540946620442) (lf 16643981390) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 138004279984232) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443678942) (lf 792724803948953622) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 100617059360903) (lf 638992) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 1080981565829988392) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 6789077433839769534472) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 936845490657034278) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 89620666875920) (lf 11074117765) (lf 11074117765)) (node (lf 105564995961004) (lf 123155772080156) (lf 105564995961004) (lf 105564995961004)) (node (lf 62127843434573) (lf 1080976068271784012) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074417) (lf 7674674273965792755724) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961593089371192508422) (lf 15033983072) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 135801968418967) (lf 116559910174766) (lf 135801968418967) (lf 135801968418967)) (node (lf 991329) (lf 138000521658388) (lf 991329) (lf 991329)) (node (lf 140204310323415) (lf 9076734911060837531662) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 466953) (lf 1117004870861127756) (lf 466953) (lf 466953)) (node (lf 4362575925) (lf 138553498501216) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 1130537660042870852) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 7305793441184017317910) (lf 3326217) (lf 3326217))) (node (node (lf 57727112224777) (lf 131948911853584) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 954857684640317484) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016101) (lf 91268592222216) (lf 16712016101) (lf 16712016101)) (node (lf 3227975) (lf 8560226090190170095654) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597689991) (lf 123156241842192) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 9371729701549977747484) (lf 64325255864357) (lf 64325255864357)) (node (lf 16175079633) (lf 1117024657037197390) (lf 16175079633) (lf 16175079633)) (node (lf 2007157) (lf 6051207674188580175886) (lf 2007157) (lf 2007157))) (node (node (lf 1225023080250851336) (lf 13086867496) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35737953558569) (lf 138550545711156) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 1044920335768289302) (lf 2056415) (lf 2056415)) (node (lf 8121131065) (lf 8560027921910960783380) (lf 8121131065) (lf 8121131065))) (node (node (lf 8117414155484147122316) (lf 1080980466318344259) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 954862082686615592) (lf 16980091061) (lf 16980091061)) (node (lf 7047258181) (lf 5239505895649074839560) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 792724804888477732) (lf 3440925) (lf 3440925))) (node (node (lf 1351104630041640972) (lf 1116988373152940048) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027382921) (lf 918829986730311726) (lf 14027382921) (lf 14027382921)) (node (lf 16980517093) (lf 8781541966586139164680) (lf 16980517093) (lf 16980517093)) (node (lf 3277145) (lf 1044949474571255888) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1006739467) (lf 918841536836894748) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 11543085096) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 1130484879457419272) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205973) (lf 8781388847497343172622) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 99516339626131) (lf 98961281540148) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 131954281152576) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 1130537657895387172) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 108861583835156) (lf 2056435) (lf 2056435))) (node (node (lf 88255274378863047984037892) (lf 10469212176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 112155421147176) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 8559928836122088685576) (lf 7449944167) (lf 7449944167)) (node (lf 3506477) (lf 9002893903664964468772) (lf 3506477) (lf 3506477))) (node (node (lf 1433647) (lf 1080969471201902608) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 9372080992216517935150) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 7674485122781442850828) (lf 1957999) (lf 1957999)) (node (lf 3211625) (lf 8781587028970692018232) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p32878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeca8cac5c70c45464e31b85910c45464631b90c6a25b074c19e47b3a25a1eca8c7c029095546360b6858f0335462e2cb90eaa3131f0c8be8198a30f0e742c5848f0795461610b90e6a307428c3de51818506044a8bfc6cb0d9a166487f517d8fd61dca8bdc1ff0c5609128bcc1f9084a02ca8bbc5990da245d62a88628a2e7446c3fe44ab8736158c23b83b2895312a426d84aaa2e31194253516f8ca215dc2ad516d88f20eca8a2c03d02ae4512168c39702c50b3e167832b05a145960b691648e9720643a5516b801200140905169800a048a8b3c5590a96085403481a8a2cb161402c819aa2c7194437286cc85271abc3588124851f0a4c191828ea14301c48504129806a01f400780b2824b04a40088124a2c31ac48744e3b82de00fc0c54e3985fa0bdc605469781ce0432348ce391c6e18b471d45fd8d2e150c34845f98bfa15042fc515f8dee13fc04c910303c24576415877d901a1df23c0c7af0f01456e2c185aea2b315ec0c95157810202ba8aac6510d1d454e32885770d1d3b0e15982ad06793aa61bd82c89ca33b0c7544e4381ce048a720ce511c821b7472151518a821882754cea50dba3aa2761c6e10dbe3b0a3e8c7c7104e1f4261ec447089e113461e504d84161be4826514f8f4220028a6c2770219394637086df1ca1452e0738112a293020406346cf810202ca365c6cb0a961b3a0d6c5a10359104e1bb8412a28f0a8c41b8797903a1e5a8a2c0810161450e0a4814501614506233865c90271ef44108812a27f0204064513d82e60734010513b8532066a89cc0130ab544de2c783c9873a0f2289ac39d00ba0f2a40ac805102944ce126833ca26305c42ce855aa25f167403181a893d744bc4f5866313cd44be332866714411da603d8769225b208439d512b8c4a1ff2894d11b0fad1eee03d87bb103e1ce2893c1cb04554496221844f1375448e69a825d19a1411637b9044a24316442e1511f86d60e1288ec3450e090ec61cd83b0a237207c3dd44eb89b213ac213417f82d605fa382c6f70e09446637b834b0e09444637f9110a22f0e6c2af83b0a22b072c19e511383d20cf2888c65309d9443e2af85aea21b072c04380c6a2171a2438640b781ce043a05ac0b5000e02da884c50d076a109a883c6fd0a561b0c3914ffd86d63ff2882c6850ce6156a881c34f0e11440637e83790a521c8c2cc83590a12171c08a50ff8a5243ea209c1cb046e08c2206c40d098a104a87ec4ff208943ee37e83790e4943e622186032051045637d870d0ca215c42ad41118222002408a50f782de00e42bc828103211cb600b801101911cae001872d0e5543d62e6840287ab01bc1ea50f38a621c5c878d03f0fd91d6640e875887ab0e94250859f07a943be1bf8726a1db15840bf50eb82e20ad40d550e986fa1c82873c1710b2e06a2872c56b0b85438e0918017019143860b3850b02c5437e12a833ca04b09341654a6d94da031a800c04502253ff61a283888db71b6c7fe86d920011b6e37086db204929b600b812294ab2744536809914a9205e1a0903c8e4f1bf439344238ae6108c1e147318e62205a86ed0d50ffd436e3f587b8a1b3048486bc017018d43564108768a1a703a419e408d82920232868c213041a0cf23efc8050fbd433e04480c8a19b42c41f850cb8b36168c11650c98192414600b81208fa741443e950c78b8e187a862c5a10355430e0b881aca18303b409050bf81ce048285ec1070202008285dc14b02c942e62a8868ea16f072c11850b58a1a1212859c59f21630e941ea50afa13a14c2856c3a50b460f52855c1710b4606b2854c50708b2109a3a2c8190e891f3e41987cea14f194434650a58a0e109a851c8210f6542862d181aaa13f1d743f74779904e1de284ec8250fdd426e3dc87eb0ed51f763d988210fb942663c7881d0ebd1c8637e8720a12f1ecc41087fea12b052406450938cca0d2c38350918b8e17d283fd07f0c61423e3c7881d105120c62cc861e8f1720c4419878aa11b072c116508b88fe13b2844c54b0aa2187a843c53f0a82187a842c1fd067a05dc1248266a107282c41650818b321b2283fc8311066201a405c6310e671ccc405505d869a417283ed03f104541ee37c85250c061c42836c34920d941e61699077866608d283ac17302ea0cf281ec6f90c0640f2839c3ff09d91d9e37b8766a0e3001c064506f80ce0322836c6f70a061994383476d86d21db2835c7a50ebb209c3ae5069a0a60e123a9c7ab01ba1cd639a8752a0cf09a43d2878d904e1e32832c3a7075213b2831c24b04d141861369058a087410c31a505f81e6197c243505d8a061c2282dc24d20b3072c1ad833ca0af050c2818150a0ab1bdc1778665070a1c14829c8250f491db612582a28ecf140c38346278ece189640f876c819f18942a48626819b033400780ce8f5b20f41c287378e6e1eb23c4c7370f1141368268716a0a3203441c504f8416413641c8787901a1e1a825c20b100e1e0e4198782a093039c010504788ca121a822c6310e12410e4048825904e2092820c05f019140fe4198830a07b0db42928717071240ee41888330f452eee28e8b1e94171cd43b1474f8eba209c3a749d194162eec04b89d09417025404d8a0aa073110c1c6c51d0a610e2e1c68311071540de0a184f70686054281ac6070c6540ce17083690715) (ReplayFast.packedGroup 6 0x493e203802f00fe03541cd924f01c611c423c87411dbe027401b814b016d493e1cd807f080e038c9275255836e3de2929c03100fe101c00152519efa06dc7b7524d87b63e3c03291bd00aa05b4921924b249a3c5471280e580fe00bc203800323963b7a001c39b01ca11e4001924f8f620eba926c0650b0a443c90387ff2146440c8e58e04a497472c92440e38006038c09152499db63c42923c1371e2949168818e04a48701948d1d1a300f9486e28284849f133e248cf81311db93dfe7888f8124363dfa920c05523ee1dcc3e192291f193e4621790b10b363e420cdc55f0dc2066a307c0c10c1e0eba3a4cf131e223834215805700fe101c3a480c09db704c476d5103805e440a91fc563076520063a380bc8e9b1d34400523d86420b4a91dc42b1f1948e62c2858f1f093c662b6856b1e223c6491bc03109553c6e2478f1aa46b164c37191daa467094c07850d9a1b23da2918d183079548be24284e3084d48b603190c88b6712442498f8a8b631f6c3da45398b6614e42d8522b892238327c3c42f08563e1a90ac3ff011941e61bd90788e931d243a590a30f7e0ec429c83c8a3470024091518981aa38728afd09722bd45f67b784071c3d45be2c183c8a2bf157c2d6514da2521152885d17d2319440e2039116a2031bd432886f2805700ac23c8407075d43f684486c6a1db10ac2148e7ea1b33dac0db8f5ea193085c849c59d03511c2e2b8870aa0bb1bdc87e4a6d807a4852419c5872311209e1a7915e9043019c86c481f80ce29b240ec0672191206e1a781e09033017c03e480d8ad2468a402c3a322dd1fee074914c8feb05ac87647f38dee440a3f5c6fb22151fa688090fe82a3050c0a8418382d6060a0c0c16b0301054e0a1815282ab050c0aa414d828605320a7c143029d0eb61cd83ac875f0e6c1d7476d85ae1db20cec16d03390f2e1ce83ca833305b40cc47138df21c4a38cc6f90e311c5637c87148e231be438847e78dee41723d7c6f721251c1e37b8706878f0e741e347098dee1c2238bc6f90e2d1d963d787648eab1ebc3aa479d8fea1e723e5c7f50fe51e863fa87ca8e9b1e843a6472f8fd61cba3e1c7eb0f851f2640687c88ea320343a8478f903a1e3a3cdc8270f351ca641387288f8f209c3e347e190661f823c9c8330f251f96402881a8fb720643ed474390421d0a001c81f000514f63fd853c899f1fa426747e38fca133a3f0c7e1099d1e763f384ce8f371f8c267431f8f3a0c7a394c79b063d000e39480028e5f1cbc00152298b1e017421583c8a3ab015c8ea522780c246f28c6c05d231945660b79158a2831bfc8a0513780ba44da87ac3a721e9108e1d18422a1d701b487540f1828e03c232ec6ff0cb907560b981d48e3f1bf438f47238dfa1c8a392c6fd0e4906a60b881a8834f05c40d34403874e100a0afc14502bd064e0b78192832305bc0c8418d82de06320c7c16f031d06960b881a487870e8c1e1470d8df61c3212bc17504ad11be1d4846e831705bc0c5476786a21d9a862c06d2189462e036918a810f05cc04351af80d246ba883c37d220d42ae03890aaa44b015c02e8e72a4470ccc19682caa44300842a681a8a43f1194251460f8e8e1ec229dc53b0c1d487632886d0a437167c15c9162a30311c48c0419b8b0a05b4902819aa433018c0b882150351485e03f80c0a2db00c48b6521582ae484e0868017015d48462e385f2a41f018c03e520d80fa00ec1f5512f848a4164123505b80c201f23cfc245048e1d8e1bd905a844b1d8c18f87f50f3d06ae0318171225e167411082250355482e03191988eeb1e843ba41ab83564826154833c819701f400380caa40f00c4887909722d9481689585aea18b05c416390c4a1c701848715071a0e201f28b9d1730b59480e0b882b70b42069a900c171035606a415490d0a33305c48cc519f8dca467a8b6c39b0abe45b28ffd06b070547b61ce91eca3fb168415b9162a3f707e412351f982da080c0cc43b387360eca8fbc16d0335021e2e58086a31305b48ea8203231147d6069807a835b01b40b882c7035947ce0ab810ca3e3157436e915aa3d705c48f551ef8a0a14da8f6c491079542860b882b7214147ae15a90a0a3d301ac858519f8ca215dc8cf51998b4246628f3c5c909d946ae0f7833ca29f01c4856473fa29e1cfa24ec49d235543ce28f90f2a3cb052c8f1c38102c547862b1847d0cd51d1e40f874690072064401479990661e6418f51df872e091a8eec35b0521476e32886c6a3b3043c1da80b0a3af15a42e386370bed47562c384310791474e2a88622a3a305c4850448b8d6e0b3a244c48909a6122a89dc05d2275473e1aa81fca39b1adc25451cb806e01f28e4c0c1238f1d2c3df51c58a82188a8e1c5930b854706199822aa37f170c2ad81d30c2608c28dec03500f946ee15c8126a3730a0c18751b7872e46c28dac27b04de0cf289dd18722fa05b489d51b382ae02c28d8c15702c546be10a90e6a35b15342a78020a2fb45f43e151ab893213b28d4c157007a02c2043c20f03d2021c0ea51a78d4e156a8d2c051230d468e32285c285870af4161833ca3430aac158833ca2270e5c12247f990421fe429e470b8be617dc38591128f7305c40d547318e621ee28cfc48105061a4a8cec16d009e44ee2c6913aa337171c2fb5199856e06aa8cbc39b0052)) (q (ReplayFast.packedGroup 6 0x200630780e31f1e000c3a28063237a165c0d481ff0856015c40087bf0e96030403f8f868c1f038c7c780030e8a018c8de8597035207fc1f3918b218a10ac7668e431d02015c215807f005e0304307874b08f21efc8c38ee29d9b015c7108f8100fe47248c34e819c3e39fe09e8e0481c7038c3a24e7b89223c3a73cc4911e21397e1cb816683df07bc2e580828c1f01fc203860e9caf0dd41cc4e2d849a0a22715c3eb0076483a713c5a10351014e7888e2100a6485a712c1d30ab5386e2b886f48e8b000c0318745241937ce34186810785284e15a81249003015c8ea83c709223c5a3ecc48107851ed62a485f28f3f018c86491bd1c4d1d16001806321591d0e2e78083810607522d9c5b31e2505b625f816c8e83166487e44558d06120a001c0031ed905b625a8c72817f16442b486370b85027e2b485c28007000c741402b82c643840af40039f1e000c1f083e700561f6204ec4911e1900ae001809f07ce1b4c7c780e30b1e48a43de87c521461dd404e80d5017e05b4015803700fa003c32286d322f2329c6528e0d026e115470f402b8da619142c792290f7a428c3e2877501aa05b40158f7b026e04c476c8cbb197211561cb830d0f3e0c3a015c0d524521ef4851802a82db0154030922720b60024011812709560a54714819d0ad6080c8bd8e26817f38849138f11026e3dbc8db8eda813b038c7c7842b24521ef485187bf0fb61d0c3a0809d02da12fc70d84051f0e00d48de80bf001e46ca0b6d227100102fe3698f8f017e11543158a1309223c6c76685931e32170a071c3e11f1902fe2598a128007027c0018f8f08560f141f5803b20b602fc78a8491026e3dcc50980d5026238948db8ede817f1b4c36e8e57072e0c3c78e81311dca0a0c7cb40039ece027c02a816d1f1e02fc7c2806507b646f403e8f7d1c4a4934011803700fe101c78a80031dbd02fe7c780bf1f1a01946f940bf9f1e02fc36e86d91cae038c78983eb1f123e2a071c06507b646f403e8037249249143da87450fb639fc71640bf8db201540b68061244e416c05f8009024e395c15c80e31c55395e3708f789be710bc7c890b10db2167c2cd8f94817f045c7c683db1efa1b8436c86dd1efe3dba04fcf8f017e0f841f3809f1ce639ec73c92250b1e3b5c72f849107961ef485181311cae00dc03e8011026e39dc74091b71be53a06017840709560ebc8c08e809daf163c030922720b637cc0048023006e101c0938e57052a11e41d787b10c4a446c0ce913703fe43b42c8863f2329386e89b912908a5027e05f83e707c23e3c04f87d99eca3d8c21580570fbe3c3424883c70f7a1efc3a187db1cfe386c09b81311ec246dc76b409f817e1f6404f4e7f81aa02723eccf8f0fb248a43df87db0f7a1d0c851858f08560f9c76e8e7f01aa45f401b807d001e45e4716517d9f1e48a43de90a30e861efc3ed87d907ce10ac2c78edd1cfe03540158f7b02623b928bdc63f224139fe7c7842b013a39fc01b807d001e3e1c8bcc15703f202ba7c3d22b14253e0e1cb8e1e9cff3e3c0158e7f1ef73b340188479075e1014395402ba4a200aa76ec7c50eea1efc3ed87bd0e86428c02a8061244e416c0048023006e049c2558295033a080c40080d51c0a38a471384790ad618fc89083af027a1ba48be4801813a38b2015ce0d00563b323ecc3e71f051d061f38f8f08561f7c73f8f108e5707e409441198ad6164c37185c2813f02fc1f0809f244e3c4c09b8f71072e04c48d88edc813f02fc1f083e71ef60e6c02a816d1f1e388c06a807f005e101c3ef924f072e04647c3863f048e09140eb81ff013e20043a041199e263e3c509924708a61f6408c872a8fbf01848d147c183fe075c120474786fa0cf204ec07f005e101c04e8453029603962978164817f02fc74140c3a1121b4205fc0e507d600ec7c780bf1eca10ac82d8f0d0186035470d81f9084a04a2061ce7f1ec902fe07283eb00763e3c91c9241017e3e14215807d001e00440308f150922284c06a8e2502621d1c76f40bf80763e3c03e800f0022018491d83971f1e02fc06a917922f604c48ec922909221f0488d87df0ffa130423880c3021e40040a2815704de0a0c6538e290aba16ac315862d048a44bc10d8e26a3b3388c3a38edca2f33e3c06a83970a5e05a48bd81310186055c71640c3a2f2381205fc39700aa3e3c05f92290f7e1d2c3ed877108aa18ac12281ff018545ee8bc8e0c8ee314bc0b340bf872e3c4c92381311dba02fc711874782ae476205fcf8f00fe284c02a811b017e1d1c3a587d70ee211548bd819ca48f12d4509524181ca0fac01d92411ee601f40309246a48303941f5803b1f1e01f403092410856493e7b881371e25490607283eb007601f4030800f1f1e49047b88f0f0922284c06a91791c3d490691c9240a49701847215241836e3c7414b92409cff124450940e59ece0f6c0328f8f01ca39f473c85850abe46f46f9910321461ffc2d5862d1cfe490e2cd90b081cb03940328f8f2496490c8e58065237a01540b6924f1e2a3b7c9298e24a49f1614927525182623812927d2450abe0e5c9275245a2da4912927d0a30ffe16ac315824702c643841b0815ea49b493c71240e3873601fc881802f01c61ec2925c3db00ca490c92540e5a49a01540b683db00ca3e3c9289255237a389492780e51e29) (q (ReplayFast.packedGroup 6 0x2c6298ec5c723254c6e29b816488fb34f46668d3308fa4bac6a74ccd99fa34cc76d8ccc99c7462c67153198cda1972989c17126254c5e09f8d32a62b04fc67b53138ad20cd427385c7017e156c37486e70cb94c46336870ca61f05140b250b9a17217d2986c6e90b854bc6193833500b64bc4021828ca6170c9c19a85970b86016c97887b90cfa010c959c3010519469602192b28f7701443dd91a4a6131c8c2c8861ea60f128c09182cc91c711dc47153058aa217ea981c0450d2d4c0602883caa5ff04d467452fd8b8e44c297dc3a3074a0fc297cc18503f94bde33d870ca35b051c0a491aca5eb0c0c0b147b38a9217ea1d8c3b10f6601ea979c2b522d54bc60a38149031e05bc2a280208fd7143c1af87eaa5df168c03887bea5db042418352eb85020632974c09b02a54b9e2ea85e10ab54b961d483a509494b8e2b9857109054b8628b92bb0cda4b5296fc7010b9a13b296ec10b0d06122296dc51f0df2050c27b879aa5b3119424252b3850e4aca96bc1d104614b562ef85d30ab54b4e33a86870ab54b4603c80e0a59f071405d904ca59b152c29f8692a5970fd41f68595216141361b9860d20994b2627b92c0a2bf0dc48af52c78eaa1fda962c5b7079a0faa961c0a902bd078e27184dd094d077e0f1831303bd4b061a6809502a5466e31c919aa57f144433d92baa57b172420152bb86ca1c3295cc34124f54ade2b885f5256b154434a52b38af2064a958c37f255f1abc119c52b0e4508be119832d045d4ab630c92a4a557488c11652a9887e49aa953c529254b0dfc39252a38c1a082a133c665069e1c14414882b0f1e1df413352a1a0761c52827c60d209e1c6294fc5ff032a0ddc116529d8b42069a94dc4f50f5d4a660e28826a52f11b4078529589a6129a949c06903494a462d48fe6a51f14ac87d528d8aea063a3c4c20b0f1210e27c0c5711f0217da945c4ff0e114a260cf830aa50f195c2374f8d8cb23e32942c7990eee0772941d27d1ed94a06358872284cf05e40ee831d04cd49fe3028712a4fb15d40c6515f8a3e457a93dc1c503c149e627f87068fe713fc3f952778e6e1f323bdc34124e21e941c28319062e0784134878f0ef549c63bc878d24e149d63349250a4e70fe4207527183c20c74134526f8cfa1c32936c571233549ae1b6860324d3149483f472f833e3aa229ec72f0a79499e2f185d70ab549961b692418a464902931c36d0e2949863068ec8a48b14949225181905e460292fc0bb1d9149761a586690e0d47b683f8631099247b440452498a120d8c294837d0e461c942ed9248a4b70f1425152598c0a1c5a92bd0690e0d49568298708a4a714243864409a1ba1022928c34b249f423c383524d8b3a069a924c5990229491e0d88fa0a48b180c38b52418d3a1c5291fc1fd247715d40c852398b5218d2319c7330c6548ae23284a4a44b065c150521787f210e2906c60520fd4806226905ca3eb01bc85f507fa0fe1c5a8f6c7c7081d030e2cc80c2a3b3166436351d38c1a1c5a639c69f0d4631ca8e4c0f702a1423e8478268a36f1c5c3e98438a367119424151a389f6198c38351898a4a45ca8c0c6630ecd45f68bf859923a520ee3ce883aa2f31a8c38a517386e2457e34f8714a1fb092c3cc47d5a1da102a3c4c7890fa91d5e3ab8140a1db1f243b050dd8f4220b286bc579031942b620184eca12720ac3e4840e8eaf1d743ab4f8980863e226dbc5710d1e15442f94d9b8086062a02dc56f031901360268db700ba016c6cd4db7809a36dc02c8da0809b013402780511e45412603390489f2b03ac0104f918b1e06627c6c0e904ad3c4e789833c8257019c86b812a9f17019c0914f8981d6043218fc20b0f0e0c7a7bdc447089a3dea7c3c5290e4511f623e923e835701a40d54f818aa21a4a7bfc54b23a53df601f818e9ef70ec48c191369db7010c76d4f738caa095a3dfc57b008e1efa7b7c1a90ec61ee27b1c0430af20a1c0c8449f893e42c278dc57b008e0f0a78cc08521e93c5e0ea833c9e27173c0ea4f1181d611ba786c5510a821a4a025c025009647d2771c28103213b7e10a91489c4715fc31684291c453b761ab815e8fc7103c3e487e29db715bc76bc27f03213b362b383b09d0709341664e819d02480429f8191031e09b40f290d1067a0abc0d24e8183e209e40c54e798b4606a2714c1e50679388e8b983c88b5b0ec484b85ac9c4300cc0c090dd22b51d263a487fe9c1b09341bd82cc9c0b13442534ca78ade063a652c4790765200e01c905a9003159c0bf909b07651f962cb856f0f7f1ee40d481910ec6063a3cfc57b03211e562bd818e8e9700e40c54749a1aa06023a2c03900f91a960eb82468c1f005c089453b843a45221d7c58503720662113c795054506ae113909281c7124478d40c1a2be440a03fc05b23d9014e336855a8007193c25586a50fca1eda000ce830006018c7c7874507c2165c1f381a903fe46f400080d52312472c03e8e231c421e7c70280230856161c8ea84790f7a1efc8518803075e0ecc226853a8003000c3a283e707c23e3c071860f1002018c2cb81a903fe46f4215805300ae01fc9158e0d194a329c1e387bd0f7e428c3a580c10262000470284ab1c5204dc70f86e9050606ac1c9830e80ff015c215807f005e03043a4874b09221efc1e3405380ae39e402991c7078d) (ReplayFast.packedGroup 6 0x156a9c6c1971d0946160319184a71714540af538982124b629c3c6190c954d563609354a70b4d94002803b21620fca39ac7350f554de6116937904614e0e0e88234a70301041fa4e25a0ea389419e537f807e329a9bec07926a54dee03583f0a6f301a43dc53778cbe1c129bac5c10c954dce128833ca6e30e8c1d283eaa6df150c29f86cc9d973b1436e8ecaa6db2b0c05d8b1aa6d7416c169536980820f0a9b3c42108c14d961fa83eb00ca42c29b1c06303494d8606a8e3ca0c3072c1ad8d2920c207f29afcc4f015a29ea9aec31d040d4d6e136833ca6b304240af53578c3a156a9aac6bb0ab54d4e05d844101bd4d4604c934f888249ca9a6c46709054d2e3b380f30cbe12229a4c75d1aa14d1e2238630a68b0d143f98827105e0c6439b8388a0871134821928aa6870d6c08480ad02bd4b0628192c08fcf1f9c281908325814d0617b838aa67f156c99d81a105954cf60bb81dea6771aac35a855aa67302640f053318f421dfa997c15705114ca622092d181324b42993c6130c2e156a879c6f921e54c5628893149c43159c71052b38d064aca92cc37324b1478628891e0a61b165c98652cf8a4a4b3a133c2f304cd47261a491c8900300cc4004ca580623292974c34d25d145e61b89178a15f0d448574edf80d23b7a766c0331d993e4602e8f90a5d715e4975525d89f6497224fc59b093d49e61a79278901b165c4065055868a415269ec5751a79343e13b8d0e8fb315dc3ec531b874a4c9a3cac0470f294aee28b92baa2b3011c8ac531789e6112429852e98a024ba298ac7310aea0644989c10702bd4ace126810925654c2e27d80f906a205428bcc52322f14c2635586b525cd4c1e291836d0d3a4a8489c53018a520df439152ff8a0e117429b52f386820e0a978c4fd258135462808d50a46304d479651e18212469e3418486a30b017c117515b89ae057a89cc2fb07150a7681f87170e26132c14e8798a1e343c438a50c9868a468a857c50302a5388e3038ec89aa3025c0a94d4f86fe18643904d458d5a469a69ec03f03f6064a699c57125f90a9e2c180290abe0a9c8ad84bd096e48c41d942a780521ffc3fe90a322360ecc2589300854b0a9c18b82a49a3b0dfc0664d0f81d23dca1d7c04f075d1f6602287d8833706dc0cd4d099cea3a140d88d789a0b046c5784cfd8b8e33de2cd861e99e701747114ce3876a0fd2419c05d10653366203899c999b01a489f4cc1802a44e265cc0fb01f22602644c0fb030131f6857870881a3034469449ef86020492398c03f1a3911f66828cf303623222068cc7d1a1203448f0873108fa17fc06881f5251a00143228339065e4254994473181a219142b48cb90b26470c2e18c810dc64a340218cc088fb1914270832f08fa171c984447d81a234242b48d0f267635440d881b5251a07d46868d33199a008c0c68d3d25d609646a7847d0c9e1b5c39840d181a2336468489ef19fa06ec09a8ce31a6533662cb90c9042e00540369313034d27be2b486450b2e170c94681f5000a06348c287b906024c5a068c5690c8a165c2e1814709c20cbc19a84e701a24a340fa803f1a1a00140c687b919ee0c0427592f107ba1b8c98340d18ad2191468480d1218a470c66c81bb2629034668084e10b2e342427381bb01a20e9403890b1264e129c9798d3881a3051c27084e709460344036812281a335142b486450b2e170c68480d103764bfc658807919b210c40a292f513dd336609a8cd8a5ff34242cb82950f7201b497f4d2f80864a32686c0472519342665c8c9e998332e4193833519020a340fa805a98fb4cbc63e4c978c764ce263eccb918fa32366468d0d263532366469331192d31f665c928d00863304646813d18f93306660813f1a5d33060e0813b198132166848c97190a06dc6464cf783ea15d4322930b0bf1320667b8c81190a06bc646533b9a1e06c467e51e19a0206c46884cfb99f64cec64b47318e62478299cc59d042e4652684d339267933de67b81bb036a33ba67bcd09036233da98dcd2f037e33da686c1c1263533ee99f8d0d036233ea99fc1b9037e33ba99ecd2f0372342299dcc850366320299cc1c1036a3432998c1bd0382320298dcc97037633ea68ec57503f6063a65cd31b197201849988147028a138426c8d2902464cdc0b285372672431499e4cb9a66232e401b931b1a3932e665c931b828a138426c83e9263532e69988cb926754cf66638cdf9a5e33ec0d78d0c998f331c0de81b719dd331e67b81b31a1132e66638cb919b204c46604cb9807206f466a812f1971331e66f8cc7025e34ba99dd3311a3b4cec6978d1d266e33ec0d7920f1a194cee6949331266e4cec0de81b3241e342299dccf7036e483c677533989c2139c1ef84a2a3871b9c8e1533780724a3299ac6450ad217da999c1470292154c2aa8020a66334a4997c14505a14cb62cc8622a51b07d4946532ba5e6416a771c037021d189e2bc8ee282ff189c0bf5329846a0902993c147029205c403880208ed31da40bf5325843a0332068c21501a139e60d8807a81a3052403480d0995f140c655c3510e11328e0388e7898f71df43d449d193a2262a63ccc7b18f2034c06a8c9298f331e406b8caa98f731ec65180d9195d4c8e0a28162a627171c2ce832f066a15a498980bf22621aac16653218d5e128a98fcac10176)))) (q (q (ReplayFast.packedGroup 6 0x12126bdc0d91af547b622683730c0a47b29fbc74f01c14fd627e9418a48f46f401a93f49ed74fdc7b592471b8d4fde9fb81b9037e3d7aa0dd05b237a018c16951b78a4a46daa0cc0f902a1504602f806304554fee3dc822a830b06140b353e981a6370293fc1fb02bd41861b7927e830b4fa48308185261e05948d5c6fb06b6145c95d828304e246ac0af426d9b9a3e9c0d88f6c83db0d6c13681eca7ef36ac0d98db2a7d30e3c83053e387863c6c02081fca0c30d6c830939786ee08dc1cc534386b617c437d9342a0c34184548535fa39600dc008810e98530b946145061a0c208f40c286fb06b617c41c881652687051428b92bb0bb607e4385827702bd41861ad839906ea2bb4561819705ca41847cc51318b2e170a830c195034e4a4c9b185972685415e2c994190d91061e04b814e830b06140c3837702cd3b9e1a88d5097eb0d4482b424f9d0e0a6c730418782ce06141c7818506ea093c0ca8187034e4a4c9b1859706ea4d0c548481188d61aa43389396849f06141ba9410830f0e440c2c167030a072c1ad82371022093c0b2814b028a4fa40c3859d0346104c89f81fd17ea41820c3c2ff02e208dc0e5835b0f724de400a93fb08c2171c773818703fa4d7c7f14ee7a7ee44c2408c185046e06140e5822b1022017c773481183963b9c1ad8810a7c30934164424f830a08dc9f04185849e4f8c0c2816728170bfc9b18ee6830b059c9f1824f05fe0614548940b15d950366e6805f1d3d502e56190db80f2065ca04805f26da3a127cdc08f28191dae6e68ef1025a3cc20c2d3e305fe2bb41278a9100f206140eb82590ed62b0a0c2c18500fa3b9e9f58a908ed7065ca048f5f239601f4773802300763e6c2b381830ed6436c65253bf86a2140c9df5409832e36caa03c1311b2d5016417870683db07b419e53d9a7b237329f1c167049e4f861ad8398a75b35e46fb80d91d314e666458d190382347a9a1d36d268535a66bc8d6901aa37129a1cd79275a070474d532f80c204828adcd191a0e06d46454c2985fa30a272fc33303f932369f18dbe849f397c1274bf584fe456a35dc5112685093e0b3823d0d7605c4997824d1522093c16685a1035200540348063049a0d6c5fa8c8d0b86061c2b5828a991b2fd4126835b191a1b8c9dd828b03e64be697c8cb097eb09341ad8bf5277632349cc833d16762cf40f285a91bd2401c0dd8f92991b0934a034bf5991a07cc5fa92f9993e034c656424f8d764cbc548824d06b601b487381a90a9a50240b2814525f24e6419e81e5049e44f29dccd3b1a9a06f468153999a7635340e08ca0a65f1aec0d393632526165c548936d17eb361476281c11d591aeea08824d05922a449dc93e10d76502c5fa46bb86b65044126816715224ee411e8165028a4eec16493e10596506c37e86bb067a4cbc0f2939926b21a342b5941d280a4f3e9e78e44a837506c59d540b80f2502aa0dcb3d168218149fc53b9849a0b2c16486ab0d6e1ad412693b906b64f840b2814527763304091941b003e4ceaa12cead0196376aa10c5c32242164c390518186a2415c3b29180a8232a445768ac328425042a11d0af0e9e036aa10c19715d9507e803941da81e06dc0da8de8a83741d403c8ca0a833150c2e14c5d8c1a31723abc3510eae415aa0bc273067950560678ec8a827065ca08c2e51f654f861ad806127c201f2a07cfb31b7e06ec7b3540d941642baa05c2fd1bb550261ad920f27c306149f05407a7724cea97cc35b030a041414440cb80be032a408d2f900f91d563aa8810a80b34e4756833d221b019c886540386ee0e62a00d24d253a1c829ffc231045616749fec0630f714be68de92f8a7f7178c309861727ee4c9a9fcc5a905fa401c80585910c414f3617293cd1bb54fde37f9058a7eb003c05853f38702059a9f8c4771fe14fbe03c93ed832e37349b18fa6a7d701e46e653e986b64e2c056827f03f94f9e8b5905aa6b314449ac53e5a53a42ac0d2806d09514f8e6d881b31bd14f4e12693b90ec61bfc9e953d781e64f5a9f0c0370511093e12780e705114f7e1a28706a7bb1b0c39353db8cfa4aea997c145265e0cf29ecce3d01a63a7a9ebc08f029949fe34f927e8403080438953d58a4a1c529e9c24d0ec60dec380933ea7a3166436853cf81a6376a9e6d3631f654e7e561939f16754d7e61e935f2797110462e53c989f21e943e3934ea573033474f4c7b98f64ae29e3d3a31aa14f168328114a7870d0c6a851d38a4a474a9e0c3cf09514e3e0ba938ea77f1c2484190aea77b0cac14453bb8e02073c19e53b986b6061c340828a853b0a7410353b78e6a037a40dc81b15554ed60e281dca71702b49c553b3832e3a1a102c7930f06065c16f820484030c7410082a0a763209438453ab8a060d449d58150a75f3f0c7a98297200543763f990dd26a14b0e08292c2a75b3a549498f98a757420c3b353a98efa1d82102d225063a08128a4d149000a1b3a997c35b03d64cba9d3c06d035131a62588c6881ff03fc0828020a74b025c3e4934ea74741ac1c4535189fe4d429d0c2431d3d4e7e3038b1aa38b14fc8e2539d832a40929cdc3b726c90ce61998325067238929ccc333064a0a2a20ec3f3083a0fc29cbc2510cb94e56145828d0086063a9c9c36907114e469b2938507854e3e1278020a0b30d6c82c907504a2) (ReplayFast.packedGroup 6 0x5114351811b228d52ee6e68e3d01b23f8a90ec6f3243a1bd2a5ccde71e0652de0968f52a96b153c2aa861ea967005c00480b0a963005c05852518cd213ec07d9250a95b0cfca564e9d8c0a4db406680cf1d39511629194448403092c10053c786864f1aa57c4fd21064972a3dd0e70de54bde181839898bb143c97b443987f2110421c4bf381fa51ea5f4cc5d17e6180c5f44c5d8c0a3172100c6f90d3e0802a56c36d05de0e1a60cc44708651d4e3a9838a981f119c3684c099812303c60c54918a024d3a9eec3590e1930ae1be93dc80a7144c38685d90bd6014a5fbc5950ab52f5e6158bd706e22fda909c03d2425523ea48948e844b0d3c37b8143044a4b0285cc571217152ae0fe94978aea525aa54c2bb04554e969d2882aa94f00fca52c56f0321528e12a94a18cde4502a4fc20d2445527671e8e3b1ed9526e377856b0de552660df8fcea92f00e40c854958ad6170c2a5868ea92751642719108a9231d94417906c98370bc417e8c1aa91f140c8e444fd869213f407e8150a4eb140c07e9274a91b0da41c3548b86a2140c9d842a3849620d441b878d0f2e09a409882a2a91300dc08654879dce420c9454b7196c60b6c5b8548586e24912607d03d181d520e0768256a90306fc803479f808e1e7aa3fc75f0f1e0992a3ed1cb006e004408654038476500a602c2e505e23012a3dd09904d151e64168a0b239151de004801100f951d633f855aa80b140c1a89405215d51ce00c800b016151c626e8426a8df0ea41d18482a8db00fc01e8288a86f50dc5e74e3f9c7e37440698ea2a8d70db492253e99c664fa474a53578c364d5a9e5c77903c105de0bb8164840f44fc035805f07dd05de1038176a70700140874c4f86e249a261ecc3d2796313a85ac00f000a02ca1e0c3c1021642d28dfc54b0b8536d67228e371bb506562a68599270600820c2c1b71b7d05de0b391bf05fe05940bb8185049a36d40ca417782ee46fc126837b06a605940a2912d030a0bfc45f88bb28524eca8dfd1bf02cd51a6070842f01b5519e1e683f2a88302cc0af539f811e4e7a8dfcb3f28ba46fc576817704760e5ca20816516762a4458d82e5088e43746ed9003161a4cdc93c83e91ef2483c80381b31f6551962b49420851f15bc2b5828ea8c710ac7ee51bfa37e059aa30c36920661a7c29292a0a8bf0db42928387207645caa2ec0791521512e116822f03a241029e6c11b16614e7e079815ea37f2cfc5488079030a4e7c1828a91167a46fc59d93e1252146fe9cf8393060a059459e91bf1fd6198c9e68dcd030a04a48de845b281a01947f18fdd08562c6a8dfc177273e0e4c1828165071e4c3c0c28aab117e2a441408283289634ac7b68e3d1b9a41d48de805f00c608bc7d38617036606547f3868b0cee46faa2dc46528b30ed485a41898ae217d2082c10503120a3aa2bc5a10d995156036822ea8a71eb438b539fa73e059aa28c22d03a20322a27c52b0e4d36d61ae9359021236d2666c231199a08b2a26c289103e063aa25c08f0132057c28a8b0ca893017c89f54478aea17d2a22c6a30e3150a612686810ce24cfa896c701225949a6301844724d1502e23294098a1a0ed424153e18ad2170c9dac5490be94eb61bb835307314e7e1a9940302ed4dce37f9372a73b44fc961c231045616762ce87b8a5030d7c9374e37a37a00d400780ae8eab03843aa86309ad335a49d680d301ae38da632c4bd18c949e628a835d2585436e8e591bd02bd05de0c2817702ca059c1cb82ff06ba2a445558ac328162bb403c819721b650248e591bd02be38bc28a80991619424623684ec92730d041c44937926e24e401042098d0614441044db5903e3df41444c2986fa4a0240fc2890af20a3240dc65f0de90a761b980bb0c1a149422083f90f1105de0b3816502ee081e95d867d0fd6065659384bd167905de614816506ba06140bb837904820e620bbcb3f030a05941ae8c29155606541a78ac3038a2cec5a0860502ee081c3bb8823103650a438442079b6a1bdc81f8783053a1c4c1038aed0d324e720bbc605038a0d3c37b832b06ea0a2c5768177053a1ddc9da42098212411a0cacb3f02ca30a493c83792882197c0c2834f158607149cf936d288a1e14105820906de0654576910727c2207c7648571212151161ae8779104a206c3839429811e13ec9e6d359164d49e6614818515562b0c59f8b3b168207146da834f0c0a4ddc411882b0f061df4399820b24f2206a614cc2902ca0d74561818515224ecc03c824d15da065c9e653b3851615d49ca504f8a4a413a8aec09903bd30a60b2835d028a197c5618571288a1bf41bc942d20ea18ec066936d0e421944a2081c5167e22fc548915d161a1754973942926aa168461493b315d951165619441038a2cfc5a0834f26ee208c3c192a31635510e2e086f2a88306145554b5180f22d42a1fd3a903c10a761b98783053950f61b68388a877019c090420186de40fc3c982010f3150e60e281daa86f49145e1543580f20502a19c5c10de950c68298388a5470dcc05d92a28b9f173c19e518181f2460293cc0d50c6145761a7927922ba4ce2a17c59f0d9130ae1b78373185550b61bc8398a85706f47d054058eca50126ddc095284536d61b98b409b5336d46d481bd1b7550a6340855b1a8a1854390542789a21212a0cc4e509ae)) (q (ReplayFast.packedGroup 6 0x8449b68c0484230de41ab8399028a186c295872321f62dc437e8211067a2e94a3b945d1bb5186e5b881251d0e3cf212dc33d055208aa0f4c17b06f2096c0f483031676519459e92911521096e1cb81e982f6441c1bc816506ae051437e83991bc608dc74e8b3b03d243a4a4f861b0c3a085c19e82cf297a094c0918cc1017e15c495d825a83d305ec0b2835706f23a746f186fd028a41d436081e90c361c6c60d817b02ca0d5c1bc8399046e2b645e28aaa83d305ec360816506ae0de474e8ba70732378c11b90fb09a22ea45b181e8975305ec1bc8e9d02ca0d5c1cc8de3046e441c59d86c121f6519426886fd028a0af483a82350666074c7548ea5024600545d44ea582f6059437e8379028a0d5c83a801f1753045412dc25b16792d8e0bd837928ca05941ab8b3b0dfa051483a8b63002a2cf45d4825a96c705941ab817b06f21cb4a328b3b0dfa051483a80c9227e001c00d815f02262cf412d92bb0bb2441212dcba704b616a4803425b84b62d8a15ec2bd21a13a760b2835702f60de41cc8de3220e1bf40a286b122c2527c30d861d042e0cf416794bd04a6048ca4d8cc09bc703349b68de3174e3ab26f1c17b0d6245842e391930de53016a2e942496e330145b84c1b828a378a5d3cc1b16c60bd45d34e87a79a2bb26f1c5172789349e1a29042818f1e14063855a98a7124474b4c51802e0024a204c3d86c2145ca704c37802e094c78940ed857e03b261ad3cf1d59302633480fd1b292fa602f907097af001c00280c8979f15bca104bc38a561c92063ccc10036031a5dbce871cee06cc7524bb382ea0074009812305a52ea62ec811481db03b45d2c65904ad2dee29280bb29a5087e10f82d285cf065c173935d244920a62b886948eab1eb48bc4267a79620220bdc17b168109261b0938a82f705dc0bd8ad883d31184414417b82f6059a0eec1b91f4d07662888361014e4c4a0bec09727ee35420bdc1d9049217c437d8b3b06aa05dc0b281450a2e4aec0ee817b03960ddc11b833d16a20e64047830b05524234a2e8b0d0bfe11343aa417b83ba07641248b3b02ca176c95d85710be205dc5488b3d183601e42d481e9072e37347f390f707ce0fa41f091311eda3f5c7f18fdd1f4e05ec0be8f7a83d316a403c93f91bb6401c30283e917c2113480141dd83b209240b292bb0a2e051437d835502ee07740e58377046e0cf4a728b5104ce3dca0eec1d906aa092462e8b3b02ca145c0a286fb02ee07740f481f9072e0e4419e815f01d2044c01b8a9100f20bc46ed4829987a400a124c1d906aa05940a28b7b06ee08dc1cc824902ee0c2c16a81cb1a560cf4154822b167a2cfca2e80b90cca3734a0691bd105109261aa8377046e0e640bb92f7152201e41244b8d80da4302124c2d51b9a4f9c7988b3f03960514695833d0492072c9288b2702623bc40ab931503f92dee0678be926da03347644b5182be3d8c0fe4a7b8366378a133c0112739077674e8ac283b305dc133838103b22ecc1a08c0883b3099c1c0824706da05dc19f83890f4640fc0ec81dd207a49f47b68b8d02f250da0eecbcf03ba3db4a4e90d7012a4aec53d41d9867e0db41c487a50f4640fc1c082470df205dc0ec816483bb2e940bc8bce83b350dc0ec8bb5175107664128d2725061c1413181dd1de207640ab8e3c84cf099c0bb8ad884cf05dc5a8816504ce2dec1238c35176e30dc0bc929100b63db2133caab02ee49f45e182d504ce05e48ef8f6c84cf099c95d865f0a2e0d5c5d2939f17192f0e0bb927d152205e45e1426782ee2f5c911817929d6023c04c94ed18a2099c6295223974e2ea433291df21723faa5ebc177178b096c0bc8c1b2995096e5d38ba90cca0bd412d4bc398363de25a8c17702ca2d445bd8247176e2ed60bc928296a305dc548927d16a22f140bc8bcf176a0dc49348bc2978b4a0c1cb8c051ef12d46a7392bb0cda19e40bb835724fa317437d8703152205141ba830329ca2f5c911825329d22f145a880fb05e23bdc6ed8037022553a60bc82f11ef1539e54894e7155605dc0bc94e929d6023c2fc94ed86ae14540af83971b363db2a75c397293953a60bc8177180a532aa73caab152205e4181817705e2532e93e8f78a50b472c01b80110225488e83a912d067a434499f92231d52005400f8cf18d6e048a5ebc35702ee090497b8b3f2576435c55594cb17ae1be41a38a9102f233c494281c51585062e71d818b007235aaa72c35925ef0dd497b44fd849613f2a71c35918b953860fc815e83c3080c7d341c7867e09a2048c1c701220782a6fc04303f953760fc8242a9b70d143844201a07e08042659172a9b31aa423584a2a9af1aa435992668e5307141a38728a9ab199438254d38c1a10e2a68c54b22e9533e0798268a99b0b6c134460f800e183aa65c24b15d9532623794c78a5a13b2a62c0a702bd4e7e1a38603088e49a43188319062e20243bc878d03c24e7c134425ba17240320eec7790e52096c0ee531186c64c42842c36306792fce0fe85c70f1315d42f944fd86922fcc27e47858032004c063420b84161e243c284cb0e5120a61a590850f1e20a488c54c38a821a3a87ec36f21f9426684c91c8a8ff0d2407b947f2391521e1a89486a98300f408654bfa9161e9232dc65b08da095aa5ec2550595514e1bd908ca88b0db4a29514786e2) (q (ReplayFast.packedGroup 6 0xf141f88803078a137c27284a51726124466d86e10dea2e5a65fc57928311ef636b87bd199215d49bf8c671a4a04ec65f4cc9a6fe4e623dec7bd1ec633249bf8cbe99931ef487b813d1a751ef636b84d709ca120c3de8cc919ae200c6704cd7826e34c2664ced71992200c0988ce099a701fc82d8ce48f7b3e5466b8d0b0b0601fc3de90a309ca135c2418ed719a5342e68581b726fe3462685c1371a15335e4018cd69f2b018c3a24cd7a6fe335a76bc03904fe51dc0894d5d90060fc2692d37f1915348e0dc8d1299a7356c6a1923719a5319e0218ed691c71b5c6a646df8f72344a36bd37f0dbe238c2b7941909ca135c24184df078a1a642518d1b0dae348a471c4df078a139434c84a30ade1c0437f84d702de16e42ad8cc100360034a528f951a36123c4ad847908ee32fc7b18d228dbf4dfc633856f0e021bfc26b816f0dbe16e42ad8cc100360034a528f951a3601d469286e30dce35748628d2322b6238a6aec13f24dd1b7e9bf8d1b09ca135c2b7941909064dfc38086ff09be1bf40b78d5d0b261b24363855b25ca0ae4691847712ca1b7c7ea519d836a4672a0cc6ff0df63d8ca0c868c98cf0fa465046d788ee1b5c2478c66a9e713a426b8731084d53c63ba819ca9df05bc2b78bf6a9531bfc37e94478b421b1aa17c6ff0dfa50baa07c6dd221d34fe36e8d3ea32f157c8cb53f18e5a3e2a5fbc7010dfe0e945fb537f8c8e1c0437d81f5288d49be09a8cda9a6f1b643708d369a43166c69052298e021bfc0b783a30af6156a8eac55f0aba34fa8c7c305280545562248c7ca1c716142d7500d8dc6455273cc3332951365e30290f2994b0d3c63e472786f61c9a40ac35f0a1249ba400c3790e451ede09f813d1b2d1936a0781b5035e36c21d6c1371b4d09ce0d78fa680971b9c139804b07ce376a025c6e70c9a09cc373804b07b23fea095c6b70241012e37390c51f6609cc373804b0e72446c3738fd5226e44d424682730dce0f8c801922908523ab4805863f043a033c358812a8097012c3e283ad07c6400a1d6d135091a48a475680670276390c77b404b80a20eb47568fd507c6400c06b804b1c8a1cac2b18f788e57009c73c404b809606c439543ad80ce1dd41d681b11faa1cae6868f78875b04ec8c68ef7052a42fa139c6e71faa1b9c1d68ddb04e6193609a8f3c8ac707cc9bf427384e60eb41ea83ec84e71b9c7f886e3201a0eb46ed918f0f62446c9f885690da60f747fd8273226a3ecc09a90c51e7909ce6ed80510c92463c3db88150f62446c31285631a7234ec2c9848d09223cf48628fb30b1e1cac7bc87c1008606440c78259050a09cc0f2866b067a193416286d106fe1c74805812b23aa3ab23e0cddb02763bda395c1b110021f040cc43ad8dc61b9c9f88ff1201a3f541d683e920050eb62b183ad091a0f847fd84911e7a43147d9872b0f7a428c2558ca500663bdc6978f788e570f847fd922921c63ab21d6c56307c23fec39583ad0f62446c89a8fb3218a018c79e91cb02623bda395c405080e1cac72251358b1e44d20c1c03303054a861b6852325424c529f8d3f120191eb63d69262a9db141424154eb835e36e226ac4e309aa120aa73c52724555386282848329a7136c29b539d8a3e4e72a67c50d09054e0e0089382a99714148d9549f8a16057aa4ec505208d479e97185f30e02479aa3ac4430c0640e431887330fe151b61bf8720a8cb0d240a8527f80d2439a0f6c14503da135c93f41878a02061a153c051054d474e1b991d2a5670d74959530d8ad64c3224fc06f093d49c61a3927080071b5c0014c7d89ea31f29c7c35d01fe4e3c1484bd386e22f4a96ec6b709453e56341946f25ba11547ca848897b70db41b5836917b5517625f84b51799510625f8aaea87b0d3c3835437802e043aa18c34d02a5509619082cca8430d149d8541f8b3e1b42910c171244150766e281b11f3d50363ae930aa7f315dc1e153cf8a3e26b29e6c06d0b494f2e0368e42a78b003c00280ae9f4310947d053b7936e0bec4e0539fa18a128a7dfc1bf03623efa93fc35b04fe49fa9ced0f10a614e2e00b8009016503ae075810ea6db0db4879529380d24a4a8abd46d22ad4d661ae9358a6d30d0c0a9535d8fe62b229adc4f509e2259a98ac34528794c4e2ba85faa5274a4c7138e82940f13cc2788a069bc7378c4c953059b8a06d47cf52838ad615bc145526d868a0d045584ea586da3a92912c4bb1341488e2a19304a327264c4bf92e91339454604b8a2ca1af151c2aa85fa8f6714fc3d9507189ea13cc506506b821601f2829d2e30bf5410e23586b9094d3e862b993689ec3026404a8a368e4f4d54393427984f24d6a3a3c6fd049a1d1a6d4d41f283a3d840d981bf1b513d866d681b91ec13c4e7898f991f4207046d94f139e26371c0db8dc09e2706e40da8fce9d93414c1c54e9d897e3a72752c34528624f7a74ec4bb1655233e864834520d1223e454888f0fe6233a6f1c7f31355311e27a84f309e2311a60dc4b5097e12ec6334c05a46237125e2cdc102763bb25d4d3b707152e9e337947496e34ba4835893896c70db459dc7ad24811c6e93692ba8d8315c42fb461d82f23db230dc50f220a1c32108d1210b2245420f4c65f299d05ee0b3817703d2084430d817b06f20c2c9578e87024a3cc230dc397042307a40bd816516e2) (ReplayFast.packedGroup 6 0x7542a68545002a00340c78241035201f472b8f950aae53947e04f95a5760d940a286fb04e23e522abc365028a1bec00f855704ae3e561c7833c9caf005400685170be201f42a681a90a8a063c1b283a5003e0e8c83e94e327b6044c0af842107d930f6321851706ca051437d85530a8a17dc61e8e5702be07bc0fd8f9520264bdc00a800d00fa222400a854d218609b2809c54d002a404c1cc8375218641f62a68545002a003403e85c3202b36a44445013802a15342a2801f001a155c1c7833d04ae0aa403e8fc18b863dac4444f9586ca145c0af81fb028a3e541c791aa9f2b4ef41cc4e578c8600548e583a5074611841f64c3d86ca15342a283a5003e005400683a3187a0e4403e93430226317469fc5c307e1190e1b285171a7e057c00a91cb074a0e8c1f6864325f5356e21f83f92125356617683869a8710fc9394d418c3208c269fc00d0036259e2f285e7016525961b2815e92bb0bfc72b428d86a60a324adc5132501251e1a29256851b093417f828c91070d149c946df849a0bfc255c375059111ee2559065064e1c341d18d41028a0ea4241847712ce11ec44144ab8746350c1538d0300660e946a3854d002a0ea44248483095611dc3d8895d223612fc25a896512b644d44a386de9a630e9c1d48d591ab613b249fc4390f9e1d6a49bc44b0a61212649b8d31127e0344424493f9dba24fc69f4d319dba34c41f48d3f1dba116400a8f95127e425497c493f8df624fa7cac6fb001a450c49f4ed79dae10c42148e8a9daf3f042158e8e9c8f14246aec5290a6d34fe76e85530a8a34d622c85f29a630e8c1d28ed707e1348e29384a29a4341f48644d1b8d2a1bd268cc527094925de1bb912692c314244abc5270a6d254e00a801b019122e608d88b8929b14ac276494b86a650b249fc3a7075224fa4a3c3a507524b7249fc535126b14cc27649059a6a2fd2433c7d51dcd21861a9918e90bb140c2048cae88f7219c23d886112ba52bc482447b88f6346c6908861126a521c42e4937874a005400683a308be01f41f648619a4624fc433890504b221840a5801f002a00341d1801b0a1a24dc7738765105e1d9c32f810d091124fe1d183a91a7d219e4338f950a0614c428e851b097e254a28dc5190a35240e264853088f711ec7ca8d1906a2140c00f8015001a0e8c00d893f1206252c6ae87ef128e253449b886107f235443eac0970fa9252e4818957127e11ec7ca8d1906a2140c4ae89350a3614c43f7875d1aa22172481c957127e11ec7ca8d190a060ea44818767105a282c3e58bf501e651644ae89478a3614c2481c94b08b6255c23d8f951a32140c32f897712ba251c4b090390fde1d745fa850302960e8c09e91c902d23fc4182890292ef1434a374957927e11ec7ca8d190a0652bc482851b0a6250343f7493f8a323e5428184d1127e3e5468c83a307522414a57895d1a6251ba4a5cf952025146e1d283a90a36147428f894b2642255a23dcf9508f6404a4b9c51d128d11ee7ca8d1912e6140c1d18d411a8611ec8328519127f14c4433d48b0fdd11ee7ca8d1912e6140c38185450aae0e8c84b88670a1a116c346896512ee254c80a847b2072427c5fa486790ce052c00683a3003602c449f80971c8d425e7ca8d19097e25ca68cd0130a6a3462809c3a3202525ce4b985030e0615142ab83a310c224140bb94af0f5e1a3c4ae882d0912282c0798bf49a431164690508390aa24c62228930a0d314744a94f9588763b761d183a507da3b5e00a800d00f934862838d20920b21840bb890492db12fc25a896c9abb1d74412934b17e9355e4228445115d34fe69884829a6b420c6574d2387460ea42828d231a631214692c65f01e64eaa691c3a3075253b2690c3a70746109c68fc08f277d346e23b8479275534661d18d411a8614cc8324d0b88b64dc2672c6e90d1d338601a938099bb166431d9194855f0abc9044cd78a7e15242fb476980a2009c3b44cd388ca509c9154cd1869e13d43844cc99dba059a65fc033076532de28493dc9953011c153931b25dd2dae5bb82e116d5204e1a89069195d19ae02e864f230e204c33542a7854e34346954c9d8d061bd263fc4a50d95238e6918d4c8f7b35542148d468f1302b40b242a7854e1e24a778d468f1332dc6648789074a327421d94f30e021bfc0b785750f7a34842ad4789993a10eca7987890f7a346a3c4c57f193a18b42af87890b561ffc8519103087653cc39887bd19511e261d28c9d087653cc37f816f0da632fc36e86d91aae1e2463f88e29993327421d94f30f7a347a64ecc9d1a95331609f8d3a996f0a9c6a34c9da6fe34aa647c4ab212e503a63fc59f24cd238e38086fb2625200e38085910dfa187a153c2a729e61ef469547898e021bec3c447bd8e021bec2ba81f50bf51b5e02b842b22dd0a9e3de88e30b061b5c7b18cbf0da6200c153910f240e1ff463f911b0072160c65b48038dae3d8c662880302623372401c6d71ec63314401813b191d1b5e47185830f7a1b5c1e291d5193a34fc2d787fd223601fc6ae8cdc993b139426b848311c6160c3de86d7078a32741f880391dae33248f886dd0ffa481c88d8cb780fe416c65b4cc98b0633448b687b12236334a64ec8e30f7a0a9c2c18cc908ee34d464e86e11006443c67287fd223601fa664c8e309ca135c24187bd0dae))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac83284d90dc619b43918d3f09c241d226cc70d09a21364391907519fd13ae2f985f503ee07e4275907519fe1c8c834c4d128e141960fb8359048d4166228912922dd0ec6014804f076141262a48301049a152c29f8cbaa02b4c442f685db0ab53f062cc85c702291ac63589300997f159c23c8cbe9dbb171c2cd855a9c4f036c3a781529c4b17043754e23877202a42134d978a4e487a6acc6cd0e8e1b1a6abc5c9010a100a006c00d20911c9e00687269aab00349c7461b801a186a07fc00d01fd2e9e0068ba69a8f0034a6b4053801a014a6a2c00d285134fe00693569a67003482c4d31801a389219cc00d0671342e00693d29a0f00349aa4cff801a351267cc00d261133d600692fc998b00346994cc3801a499a65dc00d267d322e006932698ff003499d4c5b801a4b8261ec00d25a92fc600692e697df00349694be7801a42f25cac00d24912e4e006913c92ef003488247e9801a1fa208ac00d0229156e006855a8043003401049738b0a013c2b081bb004e25cc8fb82e905b61d2487149738b0a15840dd80270ede189486a87fd03020bd42d746cf83f21b3a4b6c64523f5254e29586af0e3d252e8a686d692830c0481249379c4e0b340d24931a07e474a48ec0e723e5237e32f8ea491ab137c37e84e5285e31fa26bc6ff09ae1bec272868f0bfa15dc24242638e021bec2b485f284c30a9c1318cf919fe098465d4263a246097c1318cc2918b165c9fe472b809e1caa45fd12b0331000e0198002915f0a9c6838cf50362322a454c8a9115e2fbc3018bf0915f18343038c749153316c5f3860518b1228e37f86fd0b261b1a44ac1351941223e6628ca090ff14fc363438d888a0e32438cd290ec521461bc944e909305e40ef4845908a0bd41768b7c908b2d6c17d8b648c87190c5ca84b51725190e25d84b11739155e00491688a9b1944a5e453d82d6159c019853c801b2144297800d02cd0e8e19f8d5884b714a438f401b86fa1c9200ac373241900361d1800d04b6005400d80c90826153446288951c4622ba2a6c845115d007e1ba801e8a8b0bfc812451b889e10861b98d9683c33a7c0f08fe8874f0ddc11b908c87470e8c1d38849117e252c00685e912da10843f6903f001a096c00a801b0192104c46a88af23a62252210cc3d0a610e9e0068849117e17a44a043a58a3e24da1d1c8491f810036424800d02c9007e17f8e82801b146c4248643074a3b74210851b001a0e8c00f83570a2e057c08993db1092190c0a283a70a9a151400a92bb0aae469413b828306ee01f42e1839921a2405228dc8a3111e20b43e58871109222fc1d1935b1dba10ec28d853090e3212445f887107464d6c76e843b10fe1fbc412845b111d21fe298897712e50e962308edc87470e8c1d28145074e14448328849117e3b744a08519087622a429843a587463b74424864308c10e8e45194e310fe15342a283a5002a00341d1807d1a7d228e438887f88b63b7243dcc8d036206fc7e24553838206f46d843a9a1b20ea40d7942a88f70de439043a7874e154c37d85450bf50e9e23d84d707460e9c21383a5002a0e8c8de83ec90e3154c2a285f488f71bec2a9854508f617d2324c3730c1a02ec8db447b88f61bec2a985451a1617ea23dc33b0662096c00f8015001a006c1f4895308f61924118922110e111ee12d895307d20a9c1d2887108f64c346598ca11a06351c6aa8d3b086206ec46f447b89be135c23d4871854e096c1d28cb31942340c6a38d551a2606c44194845912a02ec4224859a83a3e3a23dc47b1a6121561cb8da884b7096c428c849117d0ea67cc81b31f9d096e2ff8d57224e2164428887f26da17fc6ab912710b2096c1d4885110fe247443d851f21e614c4188906890a3355c42889311281214612d85ff224e216445143a990aa440c428425ba13e0ea411d8377218621646a5852f261e449c28f8d570bfe005400d88710192190c1ab8941280614c412d9115115124c632183a890b3355c498885910a924c66ab844b126144d603e864ca24f0ea44a588d492bb0d4c4ae510389e64db2864c37121e5430e31c83a8a13f0ea44a585530a9a18a26abcd570752427c31d8fe2a13f116c1d448a3a1e60db44515097a7621fba12dc357028a153400a833304b64fea841d4f10f8941a69a487ee92ef14c425c90688753154c2a683a90c3d25b628f88d491531fbc412888e911308dc4bb487190fe147c879853106221fbc4228871269222a21d4c849117e22241d283a912da14ac2518849117e22241d2801f002a0ea44b684a50d86048283ec34525153e5619f82ed291922e61a98f94913b03dc76748898a5e059c2978165003e00541bc92af024621144a5800d06ae41f444e88b900fa222403c8da6a0fb154c2a686b122c20c0c97b82cf042e188a809c24d28993a661c087709a830dfc6a04d7d887a14c24a5cd570a9a151400a800d003621140648771115e22246be90130352225405d8e991d0a065c44e894b032239d468481b307d23a6a6bec8890a9a151400a800d047a08ec0c781a9112a02ec03e80791afa0e5c3248da8a0270de430c8d4f1a8208bc8cc83252859250627a84f312813f0632181649f2b0c141cc4c3d987a420a72bc2e502f2092ca3f494b85fe252a61ec44b10b310f442c487f89ee13cc43f45578c8630f400d85530be2) (ReplayFast.packedGroup 6 0x45bc1b388c705f62304468838b0f4640fc92288aa90f34aec2d948758b66058444f45b3a3c6247c43c88ef0b6621d471e48ef812a025c47785f1123121d68f18c09123e249c43c8875124a16cc2a785470b86237412385a90be2246404b8e52923f16cc37d817302ea0d644b28391067a23c6068888690eb16cc37d800b02e6004c0ba88f110ea0d644b294030f0a191c1c8807d18f20cf2478c5b311e221d68f188790bca24642f388ef25d21d843e4850110ea4d3c48f48f1872e259243ac8f110e932d618693e8990f0dec1694c09902a04aa4b3c17102e645324b2c17302de0d640fe825e929751ac46048f9a3c623e2489c17106aa0e446898d1120e921560b8816f10a924460ba816f06b60a2244ec2fb113924060b881750d6e0b2a47bd2950a6d23c604a809711e12386215894a91b305d40b791dc915f0e1c3d1903f22f2226a44ec2e11225225e29492fe910b14a495648818366321a43bc967062e4942439c34320c921b61b4889a90bf0d74a4f43a98a2e259214dccbd11ee0bb4485425f84be0dd4436885f064205d40b7830505160a2443b887302e20a6c37183a9110d21de00990be90bf097c1bc88d10ab2097c1bc83750a9e1b244398377110e217c34f88c690bf05c47d2819711210a6e43b829b10be3caa14dc29f05363e6243bcfd305363cba439c86d04be0dd446d8873060a09ce0b8816f1eda09cc7ea487390b20dd4489855906f2153c364891702e2004c00e816f10e606cc1368fed1fce1a74090891107c212a2439c1711f4d21b612f83771122222c44b83751136221c0b8816f032e05e47af48698bfe0782255c8970cca231a12fcd2b02e605d412f835909551db61f2848884bf34a483a825f0ed921660b78f6c85b30b647bc484b9ed237040d88f988edb0d5c1a9876c907f140ca3c87068edb20fc434884b0a0651e4657425f9a5241d42aa85470bea435c22d835700160064057835302e205bc3b6839310b238747178e33035e21cc46c88e704be501242cc17102de450c42c80d91b8236ac0d78db28edb002c009807c895734a419e425d8606097223ed1d32076447a168d28b114909860b8817300260064a5a80c9046a0dec44d425d82e2004c00e817506ea33c45d9412b85a2151c0058173003a15640ba876d02c20434095869508fa0e5c1ca839104ba0cf4130889688fb04ac00e800b0eda05840868171002605bc2558901109621dc23e88d900fa01e46c78d89035e362a23ec00b00260e3c1c988d900fa11f2255c12b00161db40b082d1002612ac16a838f07260c0c03e886d08fa239c47091b711b511f60b8817302ea05bc23e88af067921b6005801300fa151c2ac8695003a0434440883f110a21cc43b86691b2912ae2a3855905a21a5400e800b021a21b4440887310ee12aa436c0f70956239c47080f70016004c03e8669181204fc77a44ab85e23bb2095c01d00161db40b0810d02e2004c0ba812b0246225c43688b5196a227444d83030955227608d889c996b0e5c1ca8bb3196a226a69ac45f26e92ece0b88175095504ae282852708ca04ac29b83d709091db63b6852721c20b4429b85550a8e117c69a412b8a4e004c00e922b0256365a479d45902ae44223b6c897113e007400981230a9e0bb447986b107161e8c3c988b51136046c3b690b1091e3d2a479c84123aa23441d187a3207e47cc176801d0026048c0b8800b02de221c03c807d1b4e376c64683070dce2ecc6f6837b092623ca8f9d1d3115547561b688d0a36f092c93a4d9580f236524b3ccd524b921de07c80fb10ed0b46168916f257e4aec1b288970a12002c00e811302c2057c458889f011e197c1b3833f01f60bb41c187a524e2222c0fc8ef090fb002c00c896685a30b44436487590ea026443e42d190820074005810d112e0b44178888685a30b4407b8ef6a357116429b4d6188be14da168c2d11ac2025c4524d618016004c03e85b301ee358403c888685a316cc2f8888b01ee02541688e068b67002c00c80af0be251ca071c0e30b65465695d8cb702c532d68c78cb5112d45a669d9074996b21b407b801d0016463c0868cb51ded33be0b8816f1b5221ca66ac82f0e6e0e8a65ec2db05c223e265ac2db231e225a12ec00b003a05148c7810d232a225c00e801322d2048469c817102de32d412e8cd5052e33ba65accbd052e32d28cac89b22d30cbc0b88013003a05d48b4518f801600740ba816f05160a24341810ea2df051437d836520e945a61648cf199e20b2a8adc321059145361bd8234a287235c04a8872a1d3341c87446bf8d7e417a6c8c43f242d295e2ca91e88273026404b8a56826704cc6d18f3502723b4a099d1431b2204cc7795143825e04b46e84cf5846233d4115513d889e111458e5127933e10f44ce40b1801e001405844e38a0a0ed485484e3090924fe49f8d50a2474b1c06f51159f821c8a882c6bf0d72156a881c34524aa0e22871c343012a4e8ca1850d9867a195438648018a522002861c4872606120a39ac73501c1417e295871e8d83145c95d90150d812fd63ae882517ea417c38350bd86be1c3284fc5290a121c8c7e08724a0cb47fc9fa417f804e06c4027817f23ed3c7e29480ce85370a6c14b8fa490bf3cbc14c8f1e900710fc82e44eb82f6217a26cc3e707d2171c2c8861f263a0dfc40180bf0ad2)) (q (ReplayFast.packedGroup 6 0x9b40258feb0aca0f9c1f08fed1fae3f7423b866a8a8f04c409e8f2a89d70064778888702e200640b7826d04e621647d38f6d002600741f383e11fae3f7465f805d0b1e1ec488d807f0796461c798848d23763fb226cc5272161097e00c817302de473c12f44ab888613d482242d19eea37540d88fac85370b7c1c2425d8c9a3ecc7bc81b11bb505d60d78fc4825f401c7d981b31ef104ae27f9102818f21ec6468f6703723e4a00cc84102ea0974009801901922344455812f068a09748ea83890f561f2c3d1903f018e04ac11c85251a9a1c5c443888b117617fc9a28967114a0bdc45788b504c3149c97f425d818e04ac0b981710c320dfc11a801300320322097c12f119504ae0958175913e12ac1cb81710016004c0b79135110d04ae74c80c7025e15542a3812b02ea08dc2fa4175818e0dfc37e812f113e15542a391e31bd617d2095c8d1025e13ac12e80c705a213641308175053605bc68085550a9e151c2ac8deb1a66478c095868f11f224ac49386651f2d0a6e063837b02de002c009801d00fa04846d881351e390986097825d11ce23744728345207a22aa0bac4eb04ba031c16881710016004c0ba816f04c216cc7d9864d20b6472c7548911053516ce275854f0a8e05c4005801302de01f443d8dbf0b861ba4095830111b242fc09a8f2884c3031c168854f0a8e05c4005801302de06bc0d881b30b660dec310807d10f6170c37491c3025623646f690bf1b4e0a7c13046218a9e151c00990071bb6170c8e58911025516ce0d880c705a21364005801300fa15542a7854702e205bc43d8c9f0b8634cc09544d982e2002c0098d031a26221c0d88ca085a3091c12ec0c7025e153c2a3800b00260e5c1ca823702c201f465985c310aa33bc42388e70fce235a063c8ed05a215542a7889104ba1884063891309b223d44748197122d13663c288c089570e5c69c897285a32244122425d84ba031c476812f05a212ac06381710016004c0b7890b072e0e5448f906511b512ae09788ed018e0974168889f002600741cb8395123e244c0908d39052e33a2168c8cb23c621b41a283890f4a209488184fb09560b4435d88b085a30d1416844ab825612ac382425d82ce22440b8816f072e0e441ca891f09c21c944438c81198e136466f40c784ba031c0b2425d912223b42a78547028a16cc6f58879072e09742e1891312e6226c6814879818e059a2d9c879018f224488989011766058444f85590a8e15542a780c7108216cc46382fb1d592ece2aa854f0ab2151c06391e3113e0e441ca8cb10b662102480c89111da04ac1808911048a04ac180801307222ecc4808e429bd705141b09074912321042ac85470aaa153c063800b002601f4448888700f205c40b78c8d1b7e361431f82031bd535862828d609967463c09548ed908215642a385550a9e031c4768391072a16cc658ccb1196641d2320c6411d81328603e8ca091db23b444f4d4d89ea0e324b9c391072a45a244dc00b0026353403e897319411d1e2278ca4862f0d6c3a342ef85de0d1482a9119062e423a3c2c1711136221c3c28890a0cb01f4640504fa3a24e7a806c35900a53f1e926929d0e3d3e962e3864a85830b0415d833c9a7b0a0469e4f6984a64a5a7afc57b18cd3b26355825505993a0626e84db22124f5ca2c42a98a1e19ec2ef85d30e1a1bac19185b52282156a093c009000a049a078c2b5055203c273cc34f1d921c22688c3011a2108161b782049c4714547114ce58ad6339272ac32b1cf138be15393b88fcb0a9c3f24d958a0a255a6c7c03720b5362e1aa93968a8b0dd42a2491d807a24720c1c5670305355e2b5900c86730cb419c441b8836355a641c2a71905340e1538d029b1309ec0ac811085470b741514d45806a506a173c36f05cd06562d0819499770dec65d4c37828e30da5a8c36116a134461bd8d449a170d1ca6a4cf18602342a65ec373209d1efe91487be86770a9c7404279854e09e219cc33b067132d629591050e453026295835906f22e3a32ec2550cb92e3e88a90fa92cb11142278b8e929713d454b492586f24aba48fc17302ea1bf41bc833c921b1bec842486990d243ca478c883113b13fca1087a4825f04bc420487d86fe0cf2409c36d102521d63e38d428763159c1d8485982e221647d381b31fcd1e1630281971f8d071e16b824b038d16ce45580bb112104be37d889d06c604bc4789074825f16cc44e85550a9e05c4009801d003221d41c7839106ee0dd42f389650be21e1431091a9024221f4434891f1eae04bc784487d86ee22422d9c5b310ea0de443e48ef82e2004c0b791bd04d922760058019113a02bc8b788750722097a44ec8750b6625941c8887da2de059243cc39102cd21d60b385b3802614242d9916f06ca21d443c85e710fa057c44e837b0f0a23b48e5845f1ad123b61c0823e913b16cc1b288790bca14242f3887d02be21d41c08c09113a23b44428785047e004c8e58cb491db153c2ac86c911a223b4463888b114a1a7c04c8e5491db22741c0890d11da02641868e4490f321d42d9916f181221e41bd837f113a0e2c3d1903f11a2252c45548798b6623bc43a8c0922de0df443c83650a1215542a78623113a1e141c08171123e0c24141815f29ba0784448491f82e23ecc8058ead0406224248cc5090a6d23be43a8c090b66) (q (ReplayFast.packedGroup 6 0x2332431c4d5084d216e25f88c890af12ec25f8962908712ec25a8969124a256218dc4b5116d0c5618a84f50dee0e841cf8843097612fc25a88d3119222cc45b8209124a226445088ad0a3a14c43f687f70fc21cdc18d83a290872234421467f92a212d44928948862b12d445b84bb097e147c27a86f707420e7c33f85310fda1fbc3f08825062a1c1c32f88b32816232428f84f50a621fb41cf83a10dee1f841ce885708c2352242bc51f09ea14c43f6903f073e0e8437b87e106361c5434c83150fde2094429c7070fab197c712467f90b6224c21d84650faa111421e886510c6214c33f940a8fab119421d885710ce2544225892f11f219fe1da88f30cde19fc96287d49127113c449485b922e216a427c44b109d245e22289449227145c23286890212121a47cc92f28162512461c96f124a24b2453c61512a505a61ce81689127110c42b488d888a22b2433c44f118521767d083a9008a20ee2b983c290370e7445e480f846e25721cdc39b073e219a3eac3fd00251e6e2939170895f1e8440744378df20e841cf85251075102e1bf885888130d1421f860720b90e76257845f08b210ec2058843114e22b4461839d119a0d1427f8408873b102c40d88d30faa21bc1ce839f06ca21641bf88930176181c4898436895f102c1cd84af119a1424723879b1086234c453836d115a110440d88c30bce223429b83410132149c45b840d260e1f34464873725020e0c176889890370db4493479b9c8e102c2f888ad111a234c1a0903d0bca230a257c843081612bc3cd850311f221741b690e3122e170448f9487126603e443993ab05aa206a48fc5e91119245e2058345123d2176421879b122e102c42e89430faa11044aa485d925618ac42e492b8816229c46193c3110a1d7444987a51ff9245e2838d5d11a523e642189670f35217642e88a68f3712bc421840b0dee0e841cf88f91256141443788d306da25cc45384ff122e22dc29188ad0a6e110426d8d4923c21e6c44c87a5074525ce4b988c325fe136c26e88f292e7102c1b688ad124f49143e98926925722cc495897288130e6c1cf844d08124a2a48bc527122d25ce25888b6923f230c81e88ac91f314a448f44af895e23e4495c527123d23e647c8d95095d23e64649181116512be47c88c9116e234c257852923dd247e43789178a1614da3b3c3b50ece197c26a8d1f221112be25788b291f3245c205836d068a23e459d88c8922f22dc205836d1b2a102c46482fb119e22ca47cc2fb1191102e205884288231f24208440b91f2247c45089170a520e6c1cf892b0a0614dc28388a7012e3b9c3b087c908161104456492b803a233248fc8f9123e2284466891711a624ac45989678a0a14dc1a8850302861bdc1d0839f0a321f843ad8e811dce229a495c50302861bdc1d0839f26161d6c3f085251159217642e88c2924f14941ce839f0c06306242ec39b073e113442e491f91420e6c46988ad123e179c2f2888d114e0264220840d0f9a05843b292e910dd247e45688c3088e230c1ce839f0a4a180c21989138f9e201c31848f98876116448988a1114e234c45686f90a4a245c0a188f89227244c4508459114e10ec1cd839f122e140404b840b0f9220ac65588cc922f05844374913803a2282488c36510b11f561cd839f278614043ea490b8296058a480d3c5259523e61d0839f0a02025c3f148f580ca46f2477c65f0ecd23b624992a091d3141c8d5483b90764912473c37d10b1239656280bb163923760ab94df022507ae0f5827891b709347be82908c93401c6f481b51f89131646384c50c910e9627f83a48ecf14349d5876701e620b47cd922e91b3170422d83f491af0b6c1708c0a91a300f4a58810e9197147c59748c786e6111430690f2913f13cc1d2451386f20d64289889e9183124c2478f32917704f46c648b580865292458c32b20ed18ce319882a915f0174841913691573ccc2478f3a914b15c42e480128007000c80642a980060aa244fc003171d226e0018c089123000c65a488b800643a2443c0031db921ee001910490f3000c7e0486d80064052360c0030d812166001909e90ab000c824400d80060032393c0030e4d211e0018bf69083000c6aa461b8006186a07fc00301fd20160018ba68fd3000c6a340538006014a0cac00303291eae0018d108f0b000c69f466b800633c2326c0031a0d18860018cfe8b67000c67c455b8006330a2acc003197515560018c8a8a9f000c63f44eb8006316a139c0031879097e0018bf082e7000c5f7417180062f9a0b7c0031729045600188048043000c4bb401d80061fa200cc0030229004e001855a80170084001c0190006097c47788868007221c00c817102e605bc275800304e6002c187830d04f634a4695885904da3b0c8da83e1056212a2005c273000613ac443801902e2002c00e816f10b209b42aa86e907ce043408985112365000e27588870032153c0b88173002600742ac816f216209cc2d9830f061a048c141827b052a34a47b68fa710b209b47ee8feb1e6235642c783e71fda3f5c24b80028b6709cc2a780132162221c00c885909d6221c00c817102de1ba43738f6d1f4e09b42d98fdd1fd63fb42c783e7052a123c0018fd684e7221c00c82728beb123c7ee45b3860e155614182590da60b54443801902e205bc7b68fa710b2) (ReplayFast.packedGroup 6 0x37c466853d11d61c9c484491f8a4a511248ac6ff21bd242648185e9068a0e243d1903f166623e659c946b16311c9e4d1838111f2058c1bf85290dfa072c0a28361067a242412a85ef0f0a17743934909874a0d1448483870f521ccc4428915123717fc5998631088e2c6248bc043032124561d2814503960dfc37e8361067a092429490ef1f1a1aec88184fb164923e61bf85291f0e4a9435385ef0f0923ae46680df0a7a23ac47c890386da2ce2475c88511d6268a47cc34511f123ae29488eb166514f646680df0a7a2b0446c8b191ffa1e8c4988b388a7b240c466415182a214f23fcc1510ff1243e81d91d292130bec1708c269207240c585490788be3572481c4ff11fe440a47cc8f9071123fe1b58ac091f31e94412928b161523ae585834509fe480488185ff06ce1c92469c0bb0c0e23e2466c0df119a23ac51e88ff11a6240c48385e90476140c43085c11a6a17842aa910106062bac5478aa91cae2b5a481c8ff01be234c4d188970bd22b0458c8b39259e2aa2469c0df11fe28f4481890713461f9c4698aa9164a0e6ca578ad6920723fc48180de920f234c59a91811649240e4d188d9019a22a40678ac124be2c620b4c35502d123fe4d18a3d290e2c2a47ec0f701f2304247dc23d285923e6226905d0c620c4c188904a91d723340b148d98a0e11646ae48d388b21d9a466c0df02c22bf2464d3771c49231e1f5859f26c9230e1da88d88e230264415882d0f921f2c481840e8c17182c388858b08651f4e5bd87d323a512ae1a784aa873708dc1cd48bd888a112c61d48b788b60ed4325861726c922ce9b98d5890b3111442c48ad86964552435cb8b02f2303242bc44509891e7611e88b881bf037c0b343a586d22baa06fcb31074a037c3ce8b3713462ce4435823710ad21ae40d8b331346113c1bb88b915ae2c641a5851d18f91e7606f83a502ca268c59b84f515822ccc59c844f06f21e741cb8a8f00f222b4435881a915b2a3c5608aeb2802504a435cc290a322c6429880bb2245215e599844f09ea215c5548519069e43ec2ff90448f3b0d5c547807910362a3c56092f727da2baa06fc16506ae0e943ce80de90cb2e845e68c1710b701e40bc8daa8f3b08ec59c885b10364ab426884db1a9e18641bb823b0d5a1a9c9bc833925c612ec59240df966e268c5608b19088a02ec547807901be1d443f88d4c8e132b0458c80bb1d3d0e96598879d13460e943848b37046e147c5998865089e1fb481f8c7d06220d2c38a8ad7275a0c1417f88428e132cdc27a870890cb13d428f8d4d0a6221662278c588e132b0428d8b32874b1e740b28357134621642f48b3709ea147c58583a50fda1fbc81f882510ca2bac8b98b3510c22b5c1a5870890cb08f442dd2f71035216659b84f513462b044638b188f3b2cc44d1851f0f3a2cdc42bcaa90e8e2cca3cec79d0476268c5548ac1259e2c62427cfeb25d63db23cec79d103621844d18aa915ae2a3c426c17900f23db43a5c74b1b99210e59a869f15d51e760b2879d103712fc59a479d86ae4bdc56089a315d64fbc54742d982f20b623b2c01f2796151233fc6ad04b5133e1b188588743065c16f8f98873f0c3c167439b860a4eb218dc44319490c56080945882d308f497b415387724b2a0a8c31502d2054440d83150636133c0a9839f096a25c4232839b1286502c692945887370e7c0a8831b099e0e6c435439f8636133c18a8351103613dc0a1839f07421bdc33f851d0f3a20b4384467f903612fc33f439b862a206c27b844b07350c6e0a8881b02a6538c18d84bf12f50c6e0a9850f1036226c18d44cf8702054440d897d097e12d44618978886f21e444384a282d3052c0b4415382a2206c421885682a3206c28f831509ee0e841cf92db0fde14c421d84bf02a2215c4a88d7d207224f44ba87670bca25e20a8c81b062a13dc25d84cf0eca472421b88b3062a206c27b84cf0eca0c440a9808f02a203cc427851f07420e7c96d87ef0a6210ec37c81430f3a20b4a719493109a2264484928b11f9213618a881b09ee0c441b8851f07420e7c0a186f90f3a20b448a928b121d10de1d0839f10360c5428f84f70df2050c25a884f0f3a20b4657843710b6538c4b74437862a206c27b8143096a133c3b291c90976219442688ad086e23e44a2868311fd22b64b589071276257c341940a909b0e841cf881b062a4b6c41a851f0e2e17fc38a869909ee133c3b291c9109e1fbc298843b2886170442683050c964b2411e88ea90cb0e841cf881b062a4b6c27b84cf0eca47243f7889f10ca213642783a1073e206c18a92db106a147c38a869928860c1442648659036147c18a84f707420e7c96d87ef0a6210f498b894e909f206c28f831509ee0e841cf92db0fde14c42678765115a219425a84bf2392248c49488fb0d06502c427891a915b206c18a83a1073e4b6c26787650f4a0d0c1b68387027a40da450c3590c352266341828c899f0c5440d84f702860e841cf86f90a3e133a310c6210e451046208876091271acc354801290ef03cc1d4439d85da21da18ac39d062a22f2446c493202121be66a94da862b21bc18a84bb1165219e2c9809e90cb12ec49046c192a6166c360485b897612d44ac46c186ca254c02984eb0b8e1b02054c87b1122417c1bf859b0c45028e05180a900150c5642d8315257e)))) (q (q (ReplayFast.packedGroup 6 0x315442b8bec90b32afc428c857162d1d36050874c909f17b4349481b84a624323e6c89f097630e2364c4030aa2152436446db839608e40fe42e78d3e0b9a34dd24d253a2142344c1a10ab5190e334866315b918261e783ec8c030b5c4da455980d6002a0cdc52f025b014c0b240f58aa215243634059855e24542aa822c80a7016406f8053012205844d18b310bca22f202cc0df0122014c95d85e70bca05841ac89a300b204b411d94031a7a04a407a819b02ee30545ce885b1791066e1ac94031a7a08ec2f3819b12ba12fc432419b86161fac0a840f5a5760d64a018d3d0476538ca7286e91f4203d2096c09101be014c2f285e700b24e2c85a812302ae268c8a4812903364c7c72c8e63025a35e20cdc3970c8e04ca02cc0df00a6024495d85e70bca05841ac89a30752469402c823b28060a0c0cd881b182a2e745e48c49099b05e404c8e1c88f719346a7419b81be024402992bb07520d6402c9403050608ec2f391a50bca1f64a7194e50dd24a1407aca8f1ed647441f8408780220014089405981be0ea4266809101be014c2f292bb0fb2174c2ef85e7072e191c99a863b00b2021c59a86db0ca21b1c2cf83ea810f037c37d809106b2051402985d30bce0e441d285e5266a0e5c95d85df29c64f6c089800703aa0cf4687854f0de5016604880df0bca1f644d1847b11164c7c066929d024a3a8c7348e8b1d5e3aec14b80590335014e0488161134603d406f8091010e014c1d4816126ce3f8a043c09102c2268c043860882db3c0c09e900281d304b477b40878122037c02983a90e6207e41cb93db0d35014e048816101be145c0a286fb1346055c3008053010e05ec95d857101d2188460d8e3d02da517423f8099089e3f8c2ac8cd71706312c2e1929081d302440b081570c02021c1cb80e91a5e08dc34d4559882a531a074d35902a1021e02980910c020ddc0ab816101be145c0a283591346538c9ed92bb0cbe1884942808707321ba47f3884f1b9a06fc32140878cda15c41ac8f6329c60ddc37d83970d12176400180e91a1e0cf4868808704ba30d45b782db16c103a62a78559034203a4167855702251a6e5548a8f29d22b5a344c57119ae229469880e92991188611b81cb16a1014e048860101be268c02981610c13206c0bd40538a2e014a300c601019a268c98f80df0be2090474f4601819a268c98f809102c203d42308ec0874b005c0748f1682a3306c6328c7081eb21643e68c6e8123037c1d285e502c6037c1d285e713460d9495d85d315fa188447f865f0d122424300861b0afa240c59c8aa925e61e8c3d287a9207e1d4459a88eb06821de404887c716162c6456b809908821494304946924e2077c206926300ee03d434d81508d131a24496492f8342321a496cb0b16322aa459a8b2501324f2489c48ff9346037c0b383a5110a4c7c066836511ce188457e88ff12120c2474a86471c8d23fe06f8167074a14a42e992bb02e6185438f859301be059c2f3888508be08fc325462195fa059c1d280df257e20542f389a311fe18064818b0b16322aa456b8b2501320fe422082ed09f2103c93b92f2874b2ccc57e892d01be0e942f8893d16710e9649d8afd134624b40b380df0a5217c41d28601125e4a944a187eb0bfe188440587a8925f268c57e893b125a037c0b385f1074a28f4300840b06be2524310c9090715180649989a2874b17c429488150bd61ac430083a5147a24bc1c1894918ba0c842ec862092931e943ae8aa925e22c924a2c459076a0fb24a1c43b1c8d24f658c8817155124ee57e89a312762ce44819269163124ee4d180df06ca24b40b3840b0be224ce066931f274123fe95d865f06ca102c40a92bf11fd24b6599816315fa268c0b380df06ca24b4205893318763134223926a92672bf406f816706ca24b42058b3925522c62498d079034234c2496c9a3263e033449648ff91fe1ac44978ad7067e0e0c3d2878d164a2bac07d81c6925f0b841768c02925b091474f492b86c63172494c19f20f11a9e6a786ad0d4e09ca3bdc0fb05da1dea3a6c0a7001518061a1833f14c5014e3a6837f06ca051437d93db00a64aec336867919ae1e1469891611a1e095c9c583a880a70d9495d85eb00a619b4300474d8bda21b498886018f0a1ab4a3640c5818a18043a685ae8f9b111c62b44698d4e1e1218ac46906291e061a0844f09e6026449593170992103c3e687370f0224a2495c3410fde1fdc3bc873712534ce418c8938924f17b42ed8012924331d46398c2492372dbc5d0869f174523e6161865928ad2336058913e91930d4428193a5251521ae4358bc08e1313d4298909d0fe513364d180cd0e110c7e266831e90873a4c7568843036a0fa46c2418583820612421cead1d2606dc76241f183ca07c419e47d190862ce2393c7270132025c529472797720254535453d8fa24d3a06fcb370e4e14f446689a301be246c4818aa91672232459a89390f4a20943ae92c1147a1de458c946115d60d148d18b25223a415432f8ad706ba04249ac824d011e4cf414848c9920624e43d18b390f4a209481f88f916660d1458c852524c61a6446448f9920624e43d1903f11f1246e1a289210f521ccc442852912364a92490c38912421ac41d2492389f6536a490c38b05f62cd2484c2fb05da305a475d03f16721c5c2928b188e4f) (ReplayFast.packedGroup 6 0x199c5964cdf81762a2a608c2ad182125f625485a1023225f24a6c6fd1299335608c84a8998f12fc54a4c2b8a5630aa661c3f307da15b48904cc199464f945e984a8997f2af425c8ab723122b2a65dc1c11b8932e636282ce890b00ec01b8484996b0184032922a898b12e4262929b164232ce42b8b4c9963047c6504cab897e12e2646c46b191906b60d684a49807300c1d44ca182ca327e3a68157023a3da2646c6bd0cb9322e2258445160d31f68b580b118f9321e59180bb159532069828fcc98ff31c437a4ba5867a196c5d284a698fb52c40904c759f4e3f9c0d98f6c98e30fac0ba83f2981b1bcc60686f48c9319247c742758caa09d434a46498c9237440d88faa8c9306eca7540a7814e03920bac03b27f104be0978175036e06f47b341858c9206146ed81b91f653196a0585dd1009305645a81e512c520ce7c790031f8606bc41947c18f6e1f020bac1751f2529961a58a64978b08dc0e58355247d2cee3a281fc9177305456247cd978a04fc45d454d92ca15323dac53f0f691e76273865a8a9b252c2a64621828e434a1cdc4ed0b9217ca053c7710736538c2f892bb0a2e217459d866d10da176c4a883cd07e2029c254439b8ee20e6c0b485c10f3a1f3440e87e90dd612a45548621079e44fa5cec169047a17041aa87cd103a072c2f485e30fd24f8c3758aa9040e18823e6c377039608f4961841328220f3c31c83f28f3b1dc41cd85e9124a2e7410483050f3a311ca2183670d321f345ca4b9d8ee20e6c06685e90b8208f40b4892527ca2e740ec8c5b18c231bc4ba843b1ed6252c6324c6f83b2144423283cf079a0f5c2418485100a04042004c65950221a454c4c618b820fcc1e68c5698b7416c03e806518952e769f280cd0b82311c5ce8c57087615ac5ca886986e621a262bc64b1f4a18a2626c0bb162d312e3f484a89893440468d4c3f951a03ec5414c0d8af2224a496c355125919be0a286b7187e1bbc37981d90cde25449dd82530802047c1e791cc8803073c005840118310f4e1e98951279a12a22a6ca9915021084549439b8ee215341828811073617742f78c0c984f224c3794c0d91262544379439b8ee21534104839b124a14bc4b58461019e40a40668ec111ca305c2b5c4bb157d15363b883550ad602b4124854d125b072c11b8d8b10b307f44568c668a9b1dc41aa854d25ee15ac0668249015a21640ec81011212249406785dd125a17bc1aa93e5247607f419994a1079e33044a885a490b31dc449288588a9b1dc42b580cd0a2a02b41cb8391181a1adc624854d03b22f4a606c7710ad60e441cb85dd049214540568145181a24b437786f30cde2542606c77127ca0d5404390bf1892309c6064c4983c61bcc25483dd07b2109a61fc6b70a9915ae3b8852f0ad608dc61ec96b08c23f8a61dd411237922b62ba81fc8ad71dc4492852f12d6118406780cd205222b4760454d8dde1bcc2b586950a9615349d38ec898730974a538f12985306d47e14c27a50a3e3412e82a71c5121665ca84bb10b130960cf811f0915196e272865b067922b647288ad182f02ec60b4c1980161d3404648ad95962b2455a8ac5115a2aea60bc6051645305658e8857168d30469dd8012981b12ec5464c0b965e10845944c0981762c7a603c24b01ee53325ddc8051775300e04390be88ab119422a4bf7889210825f8caf901762ae25f7c3eb00760fca5f6c52b25592f9e32585b50ab52f4e08f811d12112f3634085bb0de9275e1b4836b13ad2f268b580b690f7167c2c983f28d1721ec82f43bf8d160efa5e0c465094601bc8b84bbb8d5e38925dcc36d06d22bd25d9d03b1ff92e9e36182ce887317fc21c4ba3a8163494a2d44c595a62b842628ab489732c7c5a584c5158d0e361c684b90a6124b6359892c97430d8c269846b109e1c325cec54b0a7e1acc34a86ea93d73f8c74f80d71b9927a64f589e8972b12ec5974b8f877a0fc24f4c9e9143d276e5118a1d0842276a5c5cba50c0128260a39090940b12ec59449099212029400549e79972262407b89e6936726cc221843d141126ce50a8449140921f61f983ed0ada0f0a300c6fd039621f2175c2eb0c0226ca175c2eb05be27925bec067217d2dee7268de501a63afa46bcb7d11ae2dec60f44b9977612e458b46438c862caa5bec8d716f92e0e08f811d00152df617d82ed180d2dee17a8c0096df2df41748b6896c312fc4d44b3b8a2e1acc43640a7814e416a12bc2570a961ee2598c4bb14452bf61b08145067a4eec0e586289553134c70249e9944a19a44f44a6b897612fc50f48ad8a3e22b246bc2e911ad294e12682d2936b17bc2ee801292fb04541f849099212002a4bdc4f509e228824bcc6c50d7a33024bbc3ff02e125d6a5289738f3e0fc24b8c56119e506160c2864892df4d847f1496b889e11142258c3e90673b04814901b10663f0a4b4c6eb05061bca4b3d3bb0be5258e15394168f9b147c87887cc92bf02ec760495986da0dcc5e94955a00200dc1f849518b7216fc009494f9e7a04d46ed494988d6129a4a1c44f088a318249ecf53026a379a49dc53f0d29216e27a84f110b524ce6f38ec101a6393a496c465100a224c1dfc3bf299d24265c992148f9b0e343e649038ace05fa053c0a711ff00dc1d448eb8226002c05083a8917b005c23690ac90cb001c08983a890b7)) (q (ReplayFast.packedGroup 6 0x4400280a7178a134426f91a901620cf47b990470c722e720f6c77100d214bc03989b308c208dc7f141e5846e0d541bb830b0731029e1bb83050cb643ac8e884a480d3029c039852f00d22d84104816480d301cc5b0852f02ca1dc405381ed00d2249411e807303b203344c88c5b0b823184637854c814f01cc91240698ee201a42f880a70a1e226c0f240a780e601a42f889b3014e281c9f291070b4901a606680a700d24f9465191070a5e0794a0585dd02ca07649078bd312f907b665193e5239a1adc181806d28f501a6039806914d507860df8f6c80d3029c297930f00e61dc41aa8925084208cc160837525ee1adc262806924fe07b40f044c585821adc3b88375046601cc49280a706aa14bc0b287890cde49e466042c1a7ca029a119c771014e0c0c9f241eda35e4a4c717910d058107868b381a912761bb2053c0730ee2029c2f881e110b50796039885a83c30de411940a783ca01cc3b88355098a07b4053807303ca1dc41c78233019e108428880cb03c212fc4ef451188ca15e4a2c940b05063d8ca4a80c6846714ac1198724898b0e641bc80cf019a07844ca427599e63e3a0f2c52f261e029c3b8839103da09d4039839703ca032c26280cf03ea119409783e907ce0f8441989b328b2533c6c78cd4898b14ac28841e58ee213140f2427580e612fc4e041ed814e01cc535418580760f0a053c0730ee224940c282750ee22494067807303da15e463280a68af314bc23089b31fc5029e067897b166215e421d80a68af312ec50e90f9142115364b980c6830b1dc44928073030a09d62f88788830b01cc3b88925019e06140f68c650f11079603984210ee20d5429786d528b611844d98de71852400a0c2c0730ee224942108397072214bc9878355030a15e42df83e103ca17744a888930a9a34420f2c97b1366029a0c2c0730ee22494210835504ba061436a82a703ca15bc19e82750dde1edc0254421884217c443445798dea04bc606857904ea4eea448ccb5090a01f2434c9bf136226e44e284f317ed07b61e685b903d910864df89b1138a252c892842090b726cc42d47898f1226cc2d2485b8b4a13cc4ce4789940e538c83845a5934e265421089ac8a9b1af4a5e41ed8d661692053c4bb13b501ce3b88073046e34a41aa83771b1615340e580a70a5e1e240b281ed06161a24053877100e6362c2a68355046e0ddc69481cb0f120e9c42cc6170ab507b66c58377046e072c1aa85e303da210e2aa8ccd0db51e2648a9373061515363b880731b1608dc0e583550a5e1534391c1650d37092405688588a9b1dc403982370a5e11844b5835506ee12e42a694bb1bce451489f8f0300ce52da25cc1cb282212e22a6c0730ee214bc230823713d512e60e58c3b167507ae308889080e703342978073097207ac22d878883d701cc25c852f0ee2029c34d885b087617c41aa81650a2a02b486d806310d20e64196837906ea2d442a6940b10861c8c0f548698d361dc41aa852f014e01cc25c81650a2a436c0318249006e216c1f485f110d20c2c9429107281615343138c7490d309fc1198c75251e153242dc52f0f131e244b7469b819a12e4039852f0f124f622a0c60718ed12e629781650ee208f403985f1097203341cb85410a9a0d540a2851504920e4486d8d8f079e018c42d812f07d244f434d485b83ca258c7b1940b25091a6e0678ec11f8640a480d93af11ca321c2c78c170c0622ba262d1070d3606145e7825c897301cc3b8823d0a5e029c06684c5072e150421d8165015a30d42f8854d05fa12e2391c85b190d1b560c28c1504b9150629583790a231c8c66e8724898b033411e852f072e05940568c3512661114227896505fa317a074c0e91e790e3662f8bf90c1a31da0f5cc870a3e21a429887ed207e32fa039c6d500e614bc0b280a7191607ac7f183e51d3a14449c441eb814e1dc436a807312ba033429781651a524f640ab815d198e0e349f281ea871b27ac1f192d91d3907ae0c281eb018d01ce29781650daa34a43b88541014e0d5406684c500e60e341f483df198e178ca4b8c3906ea0e6460884a920b6076474e4c3986164d8c097438d8bce4a3c4b7864b244e055c1f383e119a6322c1c640738a5e1dc436a80cd014e0d549ec8c3906ea32846588399079e01cc90184a89873331c18593e5187113162978c3c871b311c262838c99ff454c96c4c118d7a1b146084bc380c6439a5aacc09158d1b563b886d5019608f429784610a82029c1c88397178625ac7609029200623946438c1721f22d5417e8bea8dab03342a0877107222f0c1cb823d12d614bc23089331d82379c814900303e6239460b8f8f03762a0235cc5531bd1150698e86b9220e033c31c85410d72441c06787710bce53444ae80a718ae178c2cc868f0da91ae62a080a70ee208cc35c8cff1a0e340c688d3e709511b5664584b9204e40b436a902a9a0f029c2a093eb198d1ae63b882330a560de439186150d72156a119c0cf06f2171c119489186f22242681c3df1a03166c62b4cffa10216648ba44c58fde2094262856a83d70e3c0f54cf99cea3a6c0d98e8499e73e7c0d98fde99e30dd448a496f92de3a7a4bcc97905a515063b8823d014e14bc067846106f2441c34d82330a8245ec4b58fc3204e0e5c80181b7198d08ce067932d046532e60d08cb899df) (q (ReplayFast.packedGroup 6 0x4ba48768d4284e332dc2b883590a121bec1bb82370396362c694890d21b205841388cf5119a222e5eb8bc490cb005426191ec90a70c3c504830c909b1cb4475481b83960dec40d481f87ea16541f647439fe23914203900288f705141b0860086fb1abc12d41738bbe179c28b85d306ca051437e837d02e611ec3a141738ba605cc29f86151115203e08d8ae486bf179c1af47f7a9c6037a3f9c35511f51fc607f815e8e87222c30a8c370c3609cc48a874310ca07523d5c11b15c519f6165825302450d7e1af867d060209349d9447b8ba6177c23d478985fe38b23c0c11b1ea51c6608d89988e2323f453180fb14ed1c260e88a0884cb0c7413245a58c42044a2bcc0e500ee13ce25a805288d7203c4cb444b8d422bd2224c11b1a0a1a7457a42a98552177c2e9854e87a72b1c3068b1e850b0bdc1768b5c820b1adc1bd814506ba0c04337824d1022273c612912d002604743d5881f020a002c14581d1050901de297816707a61124492807716290f4e224806907a601dc28f8b0f154626743a38b1329c612ec58443d388920f4c11d886100ee01a4551899d15a22134544444980ee15e221ec50f25c510e625086ea881f0d0419f89c887f70d045b8831911350b06235931880ef14bc0b3840f089601dc297892507f610e404c82c10a3910e60348077124a5102207c0770a5e1c440b343fb88c2059206ec92502cd01de2d2843d087216940348077156626b45a3809905821e045a68b05018b538c5ca407787a601a422484f30a3e14c43f887330ea21fbc3e387790da607fc38c870901324b440ef80e1269e103c06e86310c6a158403b83fb01891c2603484f30a3e14c43f8875108921c64279806928ea2a92224c4f30a3e14c43fb87370fde20944c98de30892266c1b689388893538c91244398b4a25ec224844b0fe21d443f787c709e610e404c92d1142111263f887330b4a269c4d48449247226422d2c4f30e1216944dc47098f12039403483d30a5e1fbc3f8878d104a1d4450a8167089608ec430835725ee500c16a8709257e4aec32f87f325a22a145418c3f068e418a3f9c4bb154d1c2622584f30fe6147c3848a0725a20dc45588a9d273a0d2c34c8852942b1fbc4128de3257e48923c4c4f30f121fbc3e38b6100d213cca208099269e2592508d34f15151c2654b870914fd28261bd913293bf25fc04d89928f131e249e7844b13bd1e2627987890a6212fc2258a1690b7185c42d497b89e625ec4ef851f08922d1a4afc1a3045d10f621e895e940f2a7c3848af293c30b8457849df8a62147c4b549db86da2d2a4e7c3011c1925ee98b897a908b21141788e38938f2a540bc8aae92e705e4772495f88922c7236dc1cb0db634a445682a700b112ae30384aa913f2824005489ba5d2026ca1f471995264b4455644618a2e226a1e9c3d308c22aea320c3971d5911861e986410e3214bc23080cd160e257c4ce464187a61dc444f80cd160e267458a80bb088a14ac87d86411d3d227e1e98b0710ae26721e9c3d3089610f44cf42c189e60b02388c92516c1147625f8b48887301a4a2043d380d20f4c2798771087214744e38925113e25cc3888bb0913f0f4c03484390a3a227c3f7882526ba2a6a4e3c3d300d210e428e8a9b097e2fec86e8bea8a3b27844e387090a3a276221cc9df07a610e43b88925139e01a44ed8b4d21ba2aca4efc3d308721dc449289cf10ae01a44ed49cf935a01a4279851f06e643cc30689cf0e1228623f6c09922a110e63b889650a3a1e243f6903f0f9e474c4ef8b610a5643ec05d843893bf32ac4d647f3969a1fcc55949db954a4a6459049b98a6226ce28e851f164525f65a287f3155925ee25f8b4292e72ffc3f98bb092d712fc5a54965897e2c7a4b1c4bb162d252e1a88a6481d303a46ed493b80da04822e8c5d1080522be1cb825c835b06b4251485b8b6e192a1e9c3d30b4b112c89343d390b61dc41ac852f115e538c03485a50b82059428b92bb10ba13ac2e985df0cda0f3435992c523360fc41e990da8b4b0334279852f019e11842d28ec1097621544728c0b21f22f92457c85b09e601a4457851f0a621fc43a8893b132a2a6c9688a80927713cc28f85310fda32ac47fd03f23a6267a457c0cd0a5e215476084610c8e3a7a09cc139131e026c4ea45d18ba20cf2449ca7314ba183453e4869957a180c565485b8ee2226c28b80e490ab321c4d6469b86c21a6a421cb93183120ce2328ba0876306c41d8478989e635f2391c349180d1c664b589b2850b0a144b1431b8a3a0c6a15dc2bb17191bb6034819a8dab08dc9d6466f86f621522d6c55f0b59196e1b5836917a915e625f8b108a9b0dac563451186d60db456544c986d62b12262c345068629ba210c42112a505ce1af81730e191086453861117750b0638487f30992424a119c3730c1a1c64219869924b507b61a0911e83cb28544ec86051435064e1b4836b17b1029e4088681002500fe0c98043007e0ea2039c03511fd01a6297877100d201cc11b835506ee0e640e5872280e71dc403981ed014e05a45b040a780d207b43b8852f261e08dc1aa83770732072c05385e304f24dcc42140a7814e01a40f28770814f01a40f6877110c2029c40e8bd7178a44fc0358c4a814f01a40f6877110c20d54297930f046e0ddc1cc81cb082622249618617001e) (ReplayFast.packedGroup 6 0x1eac04840698ee20c6c03481cb046e14bc2bc81650d36362a034c0e508c201a403b820b15962a72034c51300d1118623084f28f97072c11b888a8a2714bc2898578863715e418d852f0a270594289852b09e5147605d8a3886371f2c034819b088901a618d80690a390c6e18d87cb924a147625a80de8637082c28e87cb097e2abc18d8b1e8f97269c5a1929b105a1f2c6a68b1c84170394105892509e5082e5d18bcf041512ce03b8996841703941058bed09e5082e03b820b088b12fc56e420b81ca12cc883928f0bfe2d844bb86f7069612fc5638b1f15e22abc222820a92ef03942598b61169225dc4ffc9ff159125de8838077019a0bd41858eac89670334029857912ee3024623845b1d8211142598bea988f12cc5aa4c098af2116c2598c091d82111458f49ff81762c824bbc4b3135123e647c88b09187116c4ff40a38b82116c46183b5062a0fac03280a3221225dca49415f9c76366c0af49f793ee289a4ffc5c1076a231ca2149f993f627344c289f911f627fa105c24b06de082a61fcc4d157d30f675f848f1d6130860308122863f02ec9c6420b8176071418f820a94c308e4846426b868e05e4178826a90734abc19582c106421abc4a98839155219e438644fd85b613f2528c323284928b651681791455292e1dd936490d329445308179149516ee2dd886915892f76564907d157525664ac8bdd06de308260dc37b255515161a9854491f352a447c42ef8cca0bba0a8cc1b02a12f461ac94029037051c40d42c18d520b0255acab517a1066e12c819a974302945d042338a4a08ca02cc37b00b1237646e811092ab255408948f9866623e245ec14711790e960a383a48c1714943054c138dfe43625cdcc1302f22e6a434c5bb10d1176600185eb0bb216e4613468f8ae21a3a132c26503b530ee56f8179152d2b2e56d8ad306362b7a255c4ab159530e66688b4c9397026c4e5495b9a820c944ad4a5589263cb24e8ca5513a1283e09c8a0e986f167c8f44c359e5a12447ec4c299ea2124480c49dd83ca183430189dc9833180c3184bbb8a7e2eea605d17920763e52225c69d08952fe68af8b37a90a2c7a1a7c34f208925f64be8b0e94c70ea44ad90b5227d256e30c8a6328d91ae63f68f611545154e2a986b91bb5154e2a994811ef1154e0dd85531f25232e03394548e13052438448b397ae08d20cac19503a222ca430ccbb1fbd01de297816700ee09640cd85790a5e1b5411b8bf902c919be85a83a880ef01dc2bc44f78cde097a082c37b033e294a03bc771020a09640cd886101ca12d4029845b00ed0416297816701ca302c08284f7096a2cca27bc20914090416072895b181613dc27984f504b2066c4928209020a232c5598993153e113c86486031549232e59b84bb11952cde3a3922489ef13dc25a8b3689ef26ac22782590336249408284f7169a2bcc86486031641256e2bc895b1817302c2bc4c17869a50fca184c15a3a24ff42d084a89823009c0c04c0d8aae5132605c52f1d3a0594084945b09e5301e7e58dc303823f6a5bac69d16e92ffe337867104bd2fee7a9849120352f5678d8bd497f3072c34d4bf7a05e407424b8f5483c33f9c0f08dcc83bb37340ee8fe697ab0114148495f9fc6518c74f48a788b6216c12f45f58c2e257a1e0c5f51fd9040ea2d83c10206002a1e0c465078121462a1853f0da1066e25a819a83e3257414482a703e2513233bcf31072e3cf20cdc677033512ae5a38ab309562c8a2ddc5bb0c1a181c5a345bb8b762c8a33bc771156a229c2978165124a082425d885089ef2f5410484f680ef01dc33b8e9c914f039403b8e9d0212516a2ddc605163906b685581ac814f204435788a712a6184405380130b761baa27bc4f509ee29125facb21196626aa428c9a110a22cba5f2c4bb18d92f66558809513552f5627a84f11659110e89e89a70886267a5d1c5e50af12ad655a87b70af2256c5648bd5145e12ec55f8ac1896a2e8c5604bd597aa08242b54bd5896a2b025e7c4b50dd924de49b86de8f6f12fc5634677876a502c962867704bd03a63db80e8978b3cc47ee84971fd92eee2de939a976b0f5437949f78d4227da4f9c69d0d4627ca5d8c34520b915062a08c629743073490a4b9d8d56528a5c6cf39249a3c82394c1d71769089e125836f0e52089a382c3470f4a20943824b71837239ca5aec3232479285650a8aaa96a34e149fc4b3b80de048a598cf7f238a1a5253ecaab142a2b6253bc571256a17ea539c13f1b2529be6518da894d716640094127824e1a5a532c00502190546532815085cf0b9c8304a65896e31a2531c9cf0b4208ba52ec1c50d3a32f250ec32322b5226e1a6889a93730cf44dc81128a8b0bfc12692830b8644c42c985448e2b15a489042a385461c524a6c4651299286e23290c29063074c4184a1582f22a42110c33d04420b4a3aac2e10ea9284617690670745281e8e082d2807f15d401f49cf8ba6353c95684d100311d561b6875490cb4b348724839910e12a221ec465087920de1b185db0c350b9e30282e68f2f0db469092408f0f113443242e790721e1c41b879705cd272611e8d2903960ddc1aa86db19e2216466649b9800e075214dc505090d081610287a306d60a6a4bdc35117e91936326930091fb19d4139467f8c2a19fa445c413199a222a47dc5010136)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16fc46c85c108d20a4c4c886b1133a26ac4d38999133e065c20481a713350a4e2348994834f1ac487f8801124a17fc373829301bd064e0c686b10b7216fc23488d90b82205428f801d071227e420782eb13ae0e0c3d2875d2325063635885b90b7e11a40d388d90b82064c1bc88150a3e00747238389048e02d40c683e917e2033473a8df71a1213144344379832616fc23488d90b82169c1bc8ac515922aec55c844d09fe43fc0b085ff145e18bc04b8abd10ea20221bcc3790d6216e42df8469034e170429784691526065c06688e51d2514be1bc81930d6216e42df8469034e23642e0852f0a6243fc40089250bfe1b9c06f856b14562a2c5448a970a06025c05d85210a7a36422b5c92501be43fc2ff88010d62065c149c29302360b945c64531819a09145438bf1271914be0c985bf08d217040b0850b048a35741f480cd17e235e403c8a8686f316fc2e0852f08d21ac41bc8ab68a5f1ac45774379832623642d386b115ce1ac4297837915c514be35892af01be148457280bb0c0e111c6c887cf100e18ba262c095012e2d3a1c4c5290a3e4aec38d86e30e3d064e0c985bf08d217041c082450712239474f43898b7e11a406641938b7e11a42e08381048a064c285852f1aba0fa406693d883271ac42dc85bf08d2069c2e08381048a3e9c46c81931c7a15ac05a851f0a621ac46ae8fe309de1134262865b07121e943ae936914b2065c53341938b7e11a42e08381048a1ac4294808f032614c46ae896f2976134c41083e1094a15e67988fdd09220242298c3e927d5064e46c85b90b4e064c52680990a6229222b5c5c111b216fc234819315260e0412285b90b4e14bc52680b50a63147c6938a4e8a5f142c0ab8d5d1de20fa409d8dcc832716fc23485c10702091435888d90b7214bc0a58e3d016a147c29893c7290e064a298c343170e196c9d190ae8a5f16fc23486b111b216e429880970cb614ba298c5bf08d214c435888d90686169c2b580970cb62d4c1c487a90e662dfc22390348ad716fc2348caf105e1cdc7fe89b088d311a41bf453191b217045c28097137d14be9e38095170e2d3c28fc50910d90dfe1bf8f8688d311a4953444395c62be45828c4f15fd0b5e2218b02843f087c597426b86d20b5c13544f589ea2b543318ade89eb199467744bf9b823f3406c8e328977035c74a44b580d229f20f6cc7b03d912ce2598b990cca2d7a259c6630cce2d9a255c36117261d340fe444f8c862d22100c069040105ee034817a888b1aac32e444395ee2be486e8aa0870b4d44998915c85b3035c6d6426b86961c141c242018bce05ea0bbc06902ed07a616e8200833727cc4fb40e5838a32f203bd24307d501a607281e900ee01a416c8579097e028c56e40698a5e4fcc22181e900ee15e40cd826b00d2147c56d8acf0e8e15ac54e444385b207a403b8adf03d201dc3b894e308890b6603b81e909762b52135c1e90965087e594946b162d07a62bc81e904d6028c0cd857903d21dc425f823b0bd2145403b821e84d712ec3b8819b03d208ec2bc85e906ae145403b8aa702be1874546421f86ae057c4e38f6c83d301a428f8579043e07a427a84bb069612d402986ed04d644f429887ef104a1c1c32f940a84d728143a38aa683d31dc416c84bf03d2110c5a141e985b215e43b884b500a61bb4034826b089e538c5588af316420d1c16d824b03d25212227c4bf0af22bc455782db04962fe41a381e98f1607a2135c2d90af21dc425a80530dda087c1ab851500ee066c13594e30606309493e90db15622a5c61d82f100f236b2135c44f0af212d402986ed097e01a45578b1f28b6502c30180f30cbe2a54135880b0f21110ea718b4485b3087c3b8857900ee12d425f84bb00a60b645f28c6b0006176435985b9079a0c0c254841d244e300a16cc771096a1bb425d80690a3e01dc227844305b2180c574837120fd0b6662a803f18462efc5c482d9072e1ca2221c7710af212d402984bb1d3a0c0c2ec8b2c843f01a428f84b50dda087c4c984431949087e3b8922516c2538c4d541e9a8b607a4a0540c5843e2452034c5790a2a01dc0cd84bb018a17a43b8835704761a6c0af80a300d22f1c5cd8f6c818b031427a870300d21a2425a86ed095626cc29887ef104a30e40348ab2818b1dc40348b4d00d2031434dc06912d51a2603489ac8ad70d840e58249015a08dc0fe88ad122d146e0e5837b122a1554278c1cb06f624543448a60895701a44a14373a3a62c5a0cdc19b09562b242bc84bb157e0dcc5608a2e86e7066c25f8ac709762afc2bc80a306e5066e072837309e2066c42b857912c612fc0518b1e833713c4034819b15c212ac5a684f506962c8c84b8d4c89e30dcc03489ad0336265c2bc84bb1342267c8e98835104a2e8c4d584f50f5e028c4d444ab8af217941b9c06906e622ec1b984b50dda12ac28f84f10a362a6c3a38ac88a3701a428d84f517e913c6278856b0ee2538c3db456b89e212ac1b988570ee2538c4b244ab896a1bb4034856b09562d322b5c06909e21dc4a71896a89e30dcc34d84f10ad51a6e0348b9489e3146c42b84f1162d0dce03493cf134e26544d69259107a1cdc41a882506e612d4376899319a224e425d89ab13362684a718b608a3b41f45794513987e2682279c97f0a3a28ba230c9ff13550c6e5f8899a8417) (ReplayFast.packedGroup 6 0xf6c37a867b18fd04ce4dc8133092e22ec43584410e32268a1afc2f105ca3002154c7990bbe174c2a785e70bca0d7c13986fb0efe05140b08365257613ac33685b50c320aa41d4938b0de644fc42487a10c8e22c40918806909306840f782ae85531e64154835f0bbe174c3bf84eb0c1e179c30c92bb0cda0d940b081450a9e09cc37d80c90f42068432388b11c86201a3d0c5e70efe1e640b08273047e34d23bfc5df0ba61dfc2a792f50de51dfe2e985e70bca4cd43bf479982ce0c0c2ef85d30a9e539432286f28f2337f42488df084e71c0c3158273010618eca7281668f132d449b242738bca465433d866d13e609ca3bfd4e502c5191e1bd896102c6191c30c84eb0c720684a28822e8c7b1abc4a980a70c7a1c4e18386f28e0b2ecc8e946ed856a01b43dc86ed1426462ca3346eda3d6462c71543a780fa01941f542dd817e15a41d342a1849a0dd449b41e98d3e0dc437c82dd049640fc3c981e90f321c4c15086ed0e0a070c94f477786a61e22391c06b24851a9e28188748d371bb405d853c853f0a7c732466f8bc615545f340838106059a045c08b067918661b28c5d0bca021c33740838a6217d404144c7a1321c8a041ca490bce190c33386631492196c2f2808304d302643444083a1760d1c16d8a490cb617941ac86fb0d36051495d85d304d24e2c7b984c70dda020c0e2927b067a1ddc1c783911a2a345c87e44c78d3605142f28689068e092c1ac86fb06ee186419e84c503861be41b886a70eee1dfc3cc87a1098e4d3c29e42698d364aec32f834705b6092c1d480f304d21e443be86a79092176230cc1650bbe4aec5e8823b06ee179c2f283590d4e2fb430c8d4f12b6273c531865123fa164c8cf8283045a1a4c0e8840f02e129260bd89a6947f3f2c2488f2a942b08e485b43a7a2620e9a4ffcc7718e630b2259c4b313fe2eaa435c86b141f046c573487f8a8621fa418c22b106208ba503c1931a61281633182f10bb1016e0ee805b04d927fe38184b3172e19a45b2426586f6281a0aac34704ca0552193c1d7064e283a4fcce13026a35aa4fbc45f0b820fac3799101283d27ce2e0845f0b3616646388e248c53171c3d9862893d316248fc45478a8e3b3c09b8eec93c3381c0988e1093af3cc40988ef0937f27a478549b993723c3c09a8dac937304dc09f8d98936726cc79981351b9d26ce09b813f1b4126c64d885870b123c8c09b8fa8936326c42c78f27026e3eb24d8cf47026e3fda4d2c57f0b0616147dc484f8e1a304c427497786c25312319c633195d25ae40f85c292cf3cd409a8dd092cb25946bf8e8d036239f24b2c9651aee06cc6ba4965837e2dc24b1cf8f1f7e29ec6dc486990d22c3a054d2df0151250e88d86d69263222c5b7439f94a60e7a18bc30d062e0c3a460c8c11ff124663508b7491c30bdc17e82e5183d22ee4078b0a915b2dac17b82e51839222e17d89e090eb356c657486d97d6180c5fe486990d22f8c3038c4090d318143018bde90af07dc4b34821a65e0fc23d6c36d0f59202e232846d0225201e1bd89308fdf32dc33984650a4e142437d84ed114a1b141e68d968f77142485e46c98d06527224dc49b0d9213b23dbd0ff22fa20023c7c815257e044a3b4c45912311d7e17d8b628e9f0dd41818353049a1d946068e8284cf0c6413347058dda08ec304c17b0cb517d60bb865a84cb1d843af877d0f1e09920a6c0e10e9e05320bec44d02f915ae29f93b4892f125c09f813d1b0d125e6cf813b1da1113e27a844e874b3ef479484971f910c9e09c809514e10a9e08d8aee851334a411b823b23be08dc14480d1054e0c9c0a2833522ad0a9e6568a7f054e02544c842a7828a28aa144c23b046e085419a814906ee0a248ef906f05910a2611d823723be051c0a2909517ae207402f810d01d1075619b82a7051104b60b083570a2e174c38685e50df6051409683a9071e4e2c041833d0ad60c0c7b9412d86ae145c2e9870d0df605141c783a5025a0c0ca718d0f137104b61ab85d30df60e3c1d283970ad60754003812d022515ae1cb838f06ae145c3868571028a304c349812d8bb2174ca7181610cb60c2c0b0803f00f204b425a8daa825b058428b86fb06ae051403990db20b6003c03281d51d8612a409684b70cb91336039817728ee04a41d48113007e0d5c28b90db10321da40bd870d0ba600842fa86090e0a2ad4266856a8ed3145c1ab817b04021c342f286450c8e04a486d83a900ca1f641f5473b9cee0e5c73a472b85b6092c334924e86471a8c3068cbd063a451a113c3231cbd060601381b10e5615943dd87690e761ce486a862503023e44113918c8f5f168c90c478b806e2062034c06914291dc603490588e8f01a4470472980d23a1a382c069175d1bb60348ac288a701a4229445780d2115a260c06909811aae0348b268d3701a451f468980d22c32333c06915d9198e0348ad88cbb01a459e465b80d22692321c069155518260348b568bb301a4548445180d211422b5c06917c114f60348b1a8a6301a459f44c580d22d02234c469098a06cc79b84911fe914be9b283cf07d513167d484911e4111a673d8f70881f017c9bd44099b2a04421c4c5e31a52146a1bcc1cb17e50bae1da945b01ce42fc997860885270ce411841a78a02025c71341978ad248420c9c6ff0e02004a0c6c193031a)) (q (ReplayFast.packedGroup 6 0x2a34596834526821e94412928b11d22c220bec1a7154e2ca44d08a8d01722bec51d834300f205f458485f1165a52fc9a041a781722bec4d08a8d0d564d043d187a9207e1d4458b821f265224da05cc6ab02c20b9c5968373165626845468079034e2a9c06880b905fa28ec04a831f23be36d218fd3eb1c6e38f205cc6ab196e15c41ac8509154e26842f2816116120aa451d889b0a020d3471381c3038a02e455f83770476304c67a42e7834e2a9c4d089250d55069e0d38b2913421aac0b08a3b05ce2cb400e85f1165e2c2413880970f0e2afa173c1a716520dcc59586ab02c228eca478ad51342521c58485e1165e2a342d482fd00f20c7c57482e7157e08dc3e445e191b21aaa18fc2ff0a8a401a0d3c9a1151a01e435585e7047a2cb40b08a3b06a220d487f88010fe622143089203162e03342898abf063e2ba40d3864d0bc22c2241ac6ab02c228ec2f38b2d047a0dcc5958b2f291e2b544ae8ae929162c5c415c83523111f266e693e726be275a1b9c6ab151a26841b98b2d026600745948b2f0f9223e457447c989862b54355830302c2044451d80f705e23bda1b9c6ab0f922ba4358830302c22cbc51d8caf104640fc4158aa71b160dcc55f482b8fce26823e4c6ab134222bc5978161147632bc41587c9162e201c49bc8d9161124960b087e7147522be355892516522c5c45789a10d5632bc411882b207e1f248bc8807164a09845844925934223e66278b16915f058451d42df8d560b7c17c8ae90d622caa436cb2d0a060db48814839887e3062410c459221120563288a6a822b166408a47f7865a52aa38ec22f27fe1c7406147358e6a0e2a3ddce4909223852383ce170922392a36dce11092238d219ac491091e3d62193c33511f104e609c83268d83278c0cb46af927e3f3a340c34116c519e617b943485430bfc150466f847219ba171c2e328bd0e2611c83888c7b116c5dd432f84720cba287c50f137914ae02a89e8832f18dc0cb432997b625620eac32903a9132e3dd85f4898720542fa422186f60882210c33f14210df6281897a82a700140a9432f86f61b6a160c8af04d90a7e17b82ed05c22d6214cc01114c90a5e2ab869681bb1fdc04840a998a6398a053c0dd11b2037414b850b255e0c8419592b106fa1ac429580a9014e317495d88390d820b0433c843710ba4c7423688208153037429582970a1614dc35889250c79029e06e92b106fa029c357818d0dd602a45984297924a058a054c0dd255e0cbc958837d0a561abc21085051b2e11948e280a8814f029c2fa4281926e259a053c6af014e06344b4424f849e0a0473782971d550a0614c829e849f093c74840a791b24abc190832b014e0df440a828105221a0490842818d5e0a040c686f285030a040c686ea85471aa44a441e98546130c265870703d2208a371d0211e9212a42498091196e037a2e8c1cb06aa0ddc19e41e583ca269a22ac5d109d90b1e6c78bb508121bd2146c0e702421adc7214127824e363c14682c708130fc41f984590fb10b1e07383d500de1bcc1818120851b1bd41818305058d049e14685bf0b82470c3718161024e1adc15f855701ce04341a9895d051607d49ca412782c2049c0928bc90a0a36541f18454851b0a3418183050dd20b1e0b081278222049c2828a1a851b0a342048d8b0b820584163886d022220542fc486d9b2a0f746cb42c78aae0b1a146c8e90a4e0a32204c5b9274e1bbc7b18d8f031a1704073816110da0f7403790bf02460dd44a0840890db0334436825d019e284c2dd89f69427337c54049f79d8e3a3c75a913b1d4d21b606789a703ca2644168813f1b7a06bc6d742c781ce04940b0876502190a36092830302c2155c22c93f109a60a3437789f70d061a5ca2c428d91d2138482d845902c20dd408b818d0b7e17041ea82bf058e1b8c2a783ed076a02dc14694a51426033c2ee8241084a35a44d389e703ca29cc4364a1390620e5489649f78b72000c09283030b7e170437789f70aae02dc092818f0eee4ada4fbc30306ea16e46c585dd274e52f44a846bd8d4603920f1cc8d0d7a44440f183ff170527ce79b81351ba513662d1807109b112ee7e684bb1b8105760ae80b4864f0c9c5de49e38b22475c1b189270ca61c32437ce3f10de35ec6fc49dd8892367a0f2c9dd03ca181c4f149df96aa26a24e7c27f1f11270e3028a7490db3c1c77e8ccf1dd23b846c98ccb0301150643686050a8126f6339934c92d725ac1fa4937827e24da4adc4b7188524fe49f8fcc92a737240d88fa288231404208814e927f18b47e84937826e368a14ec5250176183414e8313127d13de5ff84d3088a13da498c19b134523de42d90b091c327144de89c3136e1e5c4e0487591c224c2437c0d701aa35aa435c06f2485031632a80c48fe33c646154559811215621b8c35d0fe105c60b88cc885470dc41514807812e52423d0d4b329811e6623291e68eff12dc048467b89fe21ba323c0bb0645186699187628b6b113431844eba57e058a269c4d329a5125e29388f685531ae44ef899c84e735c42498d6282671c0c31582a9010609cc0998497072e34d224bc16302661c0c31582a9010620540b0830682671c0c31582a90106117c381862b0552020c4b08e470bca27dc381862b0552020c40a85e722b22584092849702661f64a19449787ce) (q (ReplayFast.packedGroup 6 0x2fa49ff418b866a1b8a0afc45f12c10396072865b02be13740c581a70cb6268429381c58962268a0d3c45f10420ed43228ce1034b0e9c1fa418b81ca08f44c980e50cb608ec4ca81610315057e072865b047a08ec0af8161132626540c5c1c5133a226c4bf417981d21f641fa415f81ca4bfc32d40e580d2058407240fd823603f450740e581ca062c034823b142611742f2823d072e19140af81791c6e1cc453783ee82f3117428390a509ba14da0afc64508ba1e54212841702be0f6c01d882120b6006c2698d190962037a0afc553142503f605d8ab681cb01a40b0818b00d2225c0c5806908ba141c2f280e512ae037a072c18b0476033407e85e5047a12340bc815f15be2d345908ac91562039434c86a30e9e2bca0afc0fd03b60694541815f146106960ed823b047a062c2f280cd02f212341a98305034e4f1411282a103da069410f824f22ee046c0af8e6d15022a2c3068a98844b04942ab8e432025069e11d823d03161794066817903b612340d3812503da02546f8811b043f057c54241ed945e28e452386bd1465076e11e823b031617940668179091a03f454e8a7f15362a9455981a7153e0b9419141a7831608f42d9874e82f305e40ed81a714fe0bf432041a783da057c0d341ed945e28e49678a4683b72abc5218a9502bf01e46dd41558f2a1cc485240fd82be0d2c0aa818b047a01a422e825924fa179411d8161072e03f40f6866505ea076c7bb8d950bf907b65638aaf03da290a0edc23b047a062c2f2806902aa057c0b0839701fa117412c927d05ea03347c7800105b239da07ec0cd08ba271c3328a2d04b212dc06f8d950bfa006c08880fd1dea39741798a12834f2a0454c92cf151505e65648ab116922d3452e8b2082bf062c11e825924fa179411d8a9715620bc461d80cd08c21cea0aac06902c208f40c585e502aa057c12c927d04b2291454b8ab117b22bcc07b817905e20c0c76c92131c3d057e0c5806904c205542f2823d04b249f414a812501be046c54b81db156105560af81a7038a062c034826102aa04942f280df043e0dbc1258225023608f4034825924fa076c0b08a2a843f0d2c542817902c207b451941db82f20bc41cb8f0e834f062c034826108ba0554092815f0bca037c11e825924fa08ec5408ab702f201e408d81db1b3105560af8069047605840d38a81145e05e417880f70a0602540aa41a780d2058418186b102be062c130823d08ba096493e81a7145628b403c82f11b5a076e16f8000834f07141a58503012a50c43ad87610f061df40ed817915324a8c545415f83161794034826101be08f40af83030962230c553415f847a08ec54d818b0bca01a413080df047a29fc54f82f125fe14a45528647156501a60d3823d00d208f40d38165031614541ab839704b2057c11d85d900f20bc46d680cb0d3639da102c39701d107b604a943927524b020d3c5f50cc5062e102821f047a069c0c587ed016a01e40f6879504d208ec1cb8d6b08be19146b683ef036e328c6b34269a66e07b603c81ed047a069c0c587ed016a359416f82691f050b7e11d80ca84d307b411e81a703161fb405a821f00f2359411e80b508be00046ca935f1cfd087e0c5816483db07b4102c23d034e062c11d85d9142603343f680b5040a117c6ff420588822a2a0f6c1a7047a062c05a87ed03da117c7278441040a08ec55e42058476069c0c5823d016a1fb403c8397040a35ac0de86451ad908163f680cb040a37e40de81af1c022f0c6fa42058fda02ec51c8501154a071460b41ed847a05dc25a418b847a05842fa84b502c208f42fa83970c8609a42ec8a0500f2062c70f81291b59069e0d381610d11069e544823d0d722c1c11d80cd00f208f405a81a701760e5c6fc82fd146e2c44a1181331625069e11d8aba82fb1bd437988150c9502e669a94330b8e2054a21401b83da2c244d0817d00362cbc58b80b915f61aac4428abf06d62a3416f81a7165a0d141c187a90ea24df200dc01b0bfe069c59680b915f60d1454682f7043d006e05c8afb151a26840d38b2d03da2c2400d8b2f268a2a9c03c820502fa373411c8abf0e0a2c5a102c205062e01d40d38b2d03da2c2427f817d134202e457d86ab003634d45978b2b10da4c5475284f514761ea41ae850b0ea2436c031805f045e0be2102c07501722bec0d38b2d068a2a342ff82f7040a087c597420581722bec54689a10d560bdc0f68b0902fa221458b851308822ea200dc6ab02fa14a400d8ae90e3e1a644428abf01722bec0d38b2d068a2a342898204862f01d40f68b09034e2cb40be89a1151a02e457d934526822a9c3d482390ea20be655f9353162d0b9e03e905b103224a210fc91f162d07b605c8afb0d5605f40d38b2d0bc22cbc1b693150f4640fc0f68b2b2482098459241ed834e2cb405c8afb13421aac54685e1165e4c543d1903f06da01e40be845d068a098459287550a462ba438b8b170bd218345538abf09ee2b5493e81791b622fa400041a782fa069c2f28b08834f1aac0be85e7154e268404c8a8d01722bec0998b2b05f201e40f68abf110a2cbc9838735164a10ec4b0417d82fa02e457d8a8d26821e8c81f821e82fb069c553817d06c202e4355814515f62a3429482e7099e05bc205832d15d23f1c55f824507420c5c261830685cf1aac29480b915f6) (ReplayFast.packedGroup 6 0xc9e0a281cb06f60d8448a859913690bd603485e90a160514293880b25be2f4c65c8ba70c3d0b660e5923e801b01a4187837b039608d440c82d9229600341ff882085b30dec16782c9066e094c13c81e9186e099e4a2806883d301a429382f482ef0584187814503960dec1b089152362092c0f482cf05920cdc129827904ce08d4113806910320c3c04892a702ee21fc0c8426786c20de4034821d02c221141878db7242215cca65809109aa210c4a7806504bb3cf42488ffa8497216453041e9a296039c1bd81cb044e3e2c0f48234844f01a428581450a4e202c8f341e980d21ed490881e90bc2431a0f4c2bf08f61d020bbc25d025905860b0806980d2196a0b8c6832811059e3168fe882cb3db442581af037636ca041ce1b184d01a60b3816502e2020c0bb860900d21452041c2270c12059c034808302ca4c3c0f4869b1d3d07a61ba835503d1089e0b3808302ca0dd498783550c1203340f4c4f10396185c48a855a810718240b3817703d20c2c3f9808283d30594304816700d207a405385d70bc61fa401f85c10de6192c375838f044e004c4438d1128cd089e2a586ff0caa2bf20f4c16700a618240bb80690bc600fc2e0864b0bfe199c3318a050496451c262869f02f9020e33381770cc6197426286090c56020c0f48166843f49a413393468403089c2e8417b8e820c9a0a8c151246105ce0b0817a82e3058428d415181b20b62096c4b7152901660b08609007e0514100816102f60d5c28b870d0ae21bec381821f06ea0e643048177025a016419985d3026605440b8811f251225e20b8c20102c205dc30483570e06087c0bd8375073204b40a285170e1a15c437d805903a217940ff84cd019227aa0a8c20102c205dc30483570e06087c0bd8375073204b40a285170e1a15c437d805903a217942e9813302e605440a283570a2e1c342b886fb0e06087c1ba83990c1201640e885d30bca19cc0b888a10aaa02cc424836e82e705cc28b86fb028a42d41d484030a5a422c043421f8c1218ac041420182c20802044c21f07910206044808121510b6e0728162854b11b468c414786c6494c49386511291002e0a481470015052e2a0838c817b12f400d40938126196c0b480bd0296266425e801b0a0a11941be882b133d052e4cc89a30e1e1b2c498811b024a3d7205ec1691351024e04989a701ca25740b489a9132e41b44168a0b029602f44ca414b81ca25744cb89a920da23fc41140bd829624148c980f708d5024e4ce899f06a24a2c41187cf207e1bdc280814307f210fc30185250d4e41ec30591d31b221f842198093092a015c05e91c7079505a60b482db05490a2e18183530d0609344ae889902164a3414542dba9c619a407980f71132265a152c2a5133105a615289990e9e196c4ce8169134e0b6c181814b13ce19a435885010d6e2584379843b0b4e265c4d694650ec21ccc3178603133d0b6e261873b003505a615280e502d225744cc416985b604cc15285c10d920c0c0b48a770de91b264f889e5295e27d216dc65b01ca04cc15285051ac200fc2e084db1f4a414c0b48998854b196c16d94e3054a0a543ab83050d061bd437785930d9203cc33446c98a0a1b2460791a68eaf265c07b866885b7006c16d84c30e7703e4334c9051355131e0728305179a02e216dc2db0cb626742808cb70cbe131c4cb42db932e267428084c70cd226aa152c99d0a021cec32d801d1356029c4d1865b10021a644cb91c9049603dc16d811b0eb651fc3ab8793132206c4152473b8cb61cec053874f93461d2e258801a8e770c14341818d0de91ca67a58493204505f67d2817c8e3f27246c546e38bce04cc4e846bd9396260a355ca0d131a026c4e946a18e3617e234fc0e5007e196c2e08303270e1ca409280cd0d3639c2344d14f07e5193625884b7143d191e5ea83c28c8711fc78844558116115231cc57110ad18462a782d2853f0a7c19145f580621ffc85190d519120eca2f0c25b06fe47122ecc4fb1cf1169654a875f153111f61a2847c8ab32d349328b48895f10fc6a184af0c690b2e1ea914f0595154e5438a9315162a649548a888a7b14fc2df8a4a8a63149c8e8904f1a31022e04584ec83db07b4490451385e6246a07dc0f901f628c2286c03f26e907a634f8665069607a20bdc0e502f509e60e5837b0ec616920fec23706ee072c1aa8413199a0a245eb81fd04f248ea281c3c1012113d67c58234896b10a42158ea688b73cc42488fdc870b1434431403f88be059422f85f509ea00fc1c286390a050e1627a845f01ca144a01fc45f08b6196c27a85f501ca00fc32186890a7a12d41c2403f8bea14c425a803f1ed9146e03c85d88a2b1d2c25a8f6c8a27196c34d92b889e30d84278450386ee1f2a27ac45f02cd11761bd81cb28210f1e29392dc8743141467f949c8707178c28d43739852124c2478f4486bf0d7c249848f1ccd0dbe5eb822e86d721ec37391e907e50d7e75b84911cdd0d0e0ab80e8866b02b40b1432386be2da416d8b5a863f23f42654227806a00e4113431783a2072c05742f98cb21b1a17ac50508ca48ac2ac84ec83db27fc0f6869d185d0bce48c8b730d462eb216fc04107dd0b6609a8e1084d3442c1e5424f80ae10ac10f83c6847b134c68c423b82ae1e8210fd12908a507b635089fe83b722ac24888c0834f)))) (q (q (ReplayFast.packedGroup 6 0x1a41bf819b9f1a18020c5c29f1b3d05fe0048161060d05de07194071b4d038e09d81351da9030e207913e80e701a4006800902c20d84285814527ce01cc048817704720c1ca3b90db000a012402f8065053e076c5c5830701c602440ed80c310a206440c5817f1e65062e08d87ab054e283c5798acd15ea0d2c81e417f9362076c7908f391cca10c41e487c50eea14ac025846882ef058400493e706c2072c18381a70fee46c42a3412180ca490a071c8d7025901ce034800927ce142c2938073006e202c25283df0a6d01ce034800927ce00340b083610396527c12491bd00ca34643ce8367060e01cc041c0e31ded01ce19188ad05ee0bb40958b66801b00240068083024201a403993e700fa01944198d18824301a403981610612235c1b0840b00fa0194096408380d2020c0048161001a0c2446b85f106c2102c090812d8122049436581da824301a42f385270242415c41984a2824301a429386fb0a1605141f8885d1b2e539c24d800f20a1020e034800902c2003418488d70be20d8420585e70df6075c2858145010621741ec83bb07ae1e7c6d481210a4e0f3c23284ed219e04b485f841b293d04b6140834310de26744d3843f1375048618488d7012204943658513024227cc2c28fb0810701a40048161001a0c2446b83610816075c041857d0a7e16542cf83cd01220494090c0e9122e27cc6d489b905e6158479d8dd91f62046c0bf40a183361c6479d408380d200240b0800d061217c437d850b0106149c1e785db117a04840a34083824a42c407480870a1e249a006c009001a01a428f859f0b2a0584389400d80d2147c2a485f1257e21742859311001a25441f8400d80d2147c2a492bf0bce00240b083610396003418392850b72020ca4f86f303f21c72006c073257e017c426400980d2072c1bd80090be2003495f851f10ba02840398bd7046a16442cd83f0814301a400680090a3e17c495f885d10360dec1b081cb0f1e23aca4f81f9045a432c22e859107e10036034800910360dec0a281cb121a0d8400680a1293e1d3403381f91ca90286034837b028a072c004890d001a0afc40d85e706c2142c050809f0e2a165411a8f8b1b2e213a050c00d0012206c0a281cb06f60d8448a8d8f124e01a49298409079a2cea006c06900120dec1b081cb0a1605140068977020e213a006c0690012179c0b0830f059e219c2f88361081605140e5837b122a17b40c889270b3208d440c8da90aa50026034800902c20034422830f06c2527c050850b12ee05140bb812d17062e9a096c06906c20024a4f814502c2142c4bb80a1001a0c3c42281770c02094c3a685290122062c074845d00ca07cc29b83e908d204b20c5c069057e4c020bbc1cb06f6245477b81770316416c09d8dda83170dec16780e90d8e206417a41779dee2e0c071c1311e79003603483610012527c12486b1001903262238b06809b08b4391822a801b0dec0e5838903f21ed4863822c801305140e5837b06c22454006804d001200140838037008a092c41480e302ee0324237818b032f1bac35a90cc831701a428581450dce15a4169833703160fb4299836f0735062e1ee92ca81930dec35b84a90dd61654064417780d2155c15c82ab067a13941e386eb020315a442340e3808a00dc00280e3051a1bba064c1cb136a0322071c005000e0dec0e582cf09161ad41938005219a03260cb88b2809b0dec1b08145009a05dc006804d028a072c1bd8361122a058408080e3049603244da8197044e08d404888191f16295c4d9849104ba04fc6d340e3801a013437986f50d6a120423f8805034a01a40a281cb06f60d8448a850b049614cc2ee91e6819301a41bd86b5059e1bbc379847f0b2216541e384f480ff11a40de81af1e49013603481cb06c20dec0a2837d067a0aac00682791d8601fc0648915052a058428581ff23620cbc071804d09b614cc24186e90349038e31388b50dd5013603491ef0f36024423881d70a1605148f3847f0dd60fa41ee86c112a20134071818b074a17141c6856502d606740bf876f21461fe4139864f005a0ecc6ee437d80d201fc064800d06f605841b0850b028a139419b837d090646c4197863905b10df63808337250a021c8a5861105a614fc2b486b7219901fe064883b001a03241bd81cb00fe1c041be85730a9d0df60a28361122a1c044a887d90dd501fe034800d0f3e03243ec814503960dec1b08915052a05840eb81ff067a3b0c155879b01220df42ad8573242217cc11a85c50f1647a402680e3031605ac2b283a500fe05fc1c6c5890b1a163c80f407f80fe16242c78dde80ff06743b787730ff21f0c3278da500fe37821bec7d91c4a1ed2064c00d028a072c1bd8361122a26d435a837d076a03221bec27922960cdc49740c980d202b406484e910410de664188811931032603480ad0a160324374847f034a0dbe034850b028a105449a40c980d21164431400d80d205140e5837b06c2245414a816103ae00340038005020e010c01b804504960dbc2f780c9046a02fc443845907dd0dbe2fe830f0f6a211404f8da909663ebc7bb8fef1bae40142c28902864f072c4da80c905eb166411a400d82c20c3c1bd8361028a00340bbc27922960cdc164400d82c20c3c0bb814506c202b400682d9043a0bd40808327059e363c1abcb3b04cd) (ReplayFast.packedGroup 6 0x45dc3d0892c8c0305a44fd45ef8702179e21f81628bc328e421fc43f034610ec16e443f82c22be4064843f00a6178459085e7154a2c7c17d86808bc30d143af8b1e887f014c29180c902662c1c59084ff262a1e8c3d2903f104a498c9ef86990fa90326064843f163a032421f844d133d032658780c9133910fe21f8441134d175e230885525420c6a2e2c4670ca20a6a2d0d01709223d3207dc0fb00350a9e1538b328b2316448c8452782d225fa179d31f134507ee301860714bd024e0498a268307151412c819b04a60b742f8840503ae126c06f812509ba095c2b4809f04f2415c4b5859503f6149ca2480011d9a426c0c1421184a617c4a4a8211076a0bca16ec273044d084616e82110be2525422785bb206116362dc89b48b1317942f380b48acb4edc17e82f71401024e4c5809314491506072864a8a6f033c3a082648a6b0cc4451852c8a6726b44d5809312fd142e203850a84b7096c30f45298a5229a2298c37b106114b61878a53061903ae23280ea83033c747a58f291b4e33ac67381811eb50dfe8c586e7091500660ce801884b7096c1bf8f7e8a53046c51e45278a4e123c2488f408a4f223479f451f97ba2ae228dc2730a2f438411345158336109c26e82268a272e443518b6c8a1f23944d3450b81aa2672284caf9088e2bfa283c9a7138a26bc40b89ba8a0b066c0a49072810309cc040450194862c444648b1e89ef0db45a29269164113d62b890a689e3119426744e992c6259406a80d71ada35940d98d6689c709cc821408184c61e62034c08100d10a961528068828f051c03444c7898e01a226cc53100d11356a738068847b08f4034415582aa01a20afc15f00d102e605c806889a7346403444cfa43601a21e3c3c700d10e861d08068899b13dc03444c589b201a2093c12700d109861308068858f0b1c03444b3a14a01a214dc29b00d112b69298068893723a4034449789a601a224ac96100d1122e24b806888df47bc034446b8fde01a222fc76900d11176488806888b31edc034418d831a01a2219c51f00d10dfe1bf8068883719fc034440b899e01a2138c27100d11026483806888032364034425b84b601a21ffc8e700d10eee2058068875b1e6c03443a59ac201a21cdd2a700d10e3642f806887132214034437d912e01a21b7c4e300d10d0e3588068866f2004034432f9b2e01a2193cf1f00d10c8ea65806885eb527403442f3a9c201a2176ccb700d10b66a4f8068853f4bfc034416f82de01a2146d17f00d1007600e8068850b43fc0344279a15201a2139c52700d1098e282806884af14a4034425388b201a2113c53700d107ce29a806883b714cc03441a38a1601a20cec50900d1066e2838068832f47a48a7822e82ff365403441138852161c04440f18b22431a04dcd2300d1021e55987e71699003604d8984801301a4285814503960d840b08009010e040486d800d293e1d34089837b122a06841298a07067a139491980f1218a34eca4d884482270c1c0928342801b0404043800902c20d840a28e43001a0c3c0bf91d1053e044a0bfc361039605fc080814500120b0c0b0800d061e021c7218091229e062e42281da82ff05840068361028a0cdc198818a801b01a428583610202436c043800902c2003418383610396051415781a12362064c0a281cb06f60d8448a832f136a098c2b98571032d003603480870202142c1b090db001205840e5814502fe0a7c1bd89150342003416186210e9a07cc10a80690a3e526c0098401020e20a4377400d832615a42b9800c82ff021c0808e4306c205840488009039605148a781db0b421ee41618d2d0922336a089c091025a066c0ed410182020584004819f053e0c1c0d1806300da01c4008808701220d840a2819d00e6076c0f986d11f1a1bfc86841018012018c0368161033e0c1c074408780d200240b083610a16021ca4f8977241e04040cf806d060e01ca080c0690e9a327c2368530810f01a40048087000a01c4036880b1a31021e0348087001205841b0850b028a436c3a681f30472085410982730202044c484878f044d0406034814506c2058400480870a16436c3a681f30426149c0bf82730396041c12b90d1121a139437f8531094e128c41482b502021bc212bc1cb02fe085411c833704ae095415d82af0342473449389b510521bc41ee828104f20a341428b0f15b6110417882ed16f10a162268447050a30c2146c9a7133a264421f82f713f509e6140886f134e267421f899e84e70c3c0c582bb049507ce1b081cb05b2041c46e418b861e072c19e88451a7505fe86291990495021e004801128ee11b407380870f7205fc15b824a82ff01a429384a6810f01a429385a10b4612b2039d1b101d100368a783f0801301a4004816102fe0c24039800d0f82092c85f916b024a021c2938d9511d2117c113417f80e605fc3e08069001209cc8b5914b0316149c85f8bc1001a142c29b803f03e6089a139c17f00e6092e4a7813f075907ce0c586b30d5226d20c5c17f00e60034004816106c205140f98249033a0494048824b0316046c3d58af311da2bd20f9c009024a0584048817f00e60d840a280e9033a07cc0c5824b849609cc4d6899b1816265a139c079150e2a0c6058a988497266403c8a8483e700240b08091001a22ec08d87ab159a2bcc5dc867a833b)) (q (ReplayFast.packedGroup 6 0x1d2c06f402b808e14fc01585c1007e438416e8788808f00ac00685c1026600fc8708227008e152c35a8e250de60c0434a404784e64e42015c00d0b8204cc01f8261053e18f426e81630bd2388c01585b31c4a1a542a58255008e0dec09c83f3241e4daa09cc4c5216201bc1694047847e315a015c5e90602133411f817c801b00ac0238261007e05fc16e84ef034604e44ce800d026606140a7814301f227f45108a2305c2204a0a7d3bf13e9050e01f804705ba13bc0068133005609840d1899d02fe04e40c2814f0eb6050c0cc8a291442286437c852507f21f842398410833300fc02382dd09de0034099802b04c2068c4ce817f027206140a7875d0f4a1d6c0a186f7280a197ca198199140627f44fd852507f21f8423a841083330b541a8948c830b26144c7898d13060db41a282e1113a0e1a09cc133098e05a44f38981131a260c4c4834b0e55011e0158133007e037c09c8185008e0a7c2378527096227f2023c03f005604e40c2813301be011c428800d0b82137c270899b024a1c640728541017216649e89177071e0e4c9c28659067a0c5c708418582c2266a09cc13301be011c34c8133005626ac95089ac808f389432f800d005604cc09c818501be148c4d58345008d06164cd813302c225fca0289aa827300ac4d6400d805626b40068161005600fc0d18227133604cc16e80df13560d1428c804793321a8c023400d801a00ac09981630bd214ca006c00d0551011e17087ac801b0034047802b026600fc130829f0c7a1374884812501be058c38c80e501720e3c45c89e7250a3b3a006c5c1007e0fcc0158133033208a44ce86ab0272011c0c284ff01ca024400688df087108a613081248333170401f83f307ea04cc0cc80df030a0edc0b180e501720e3c2a088b924860a643b54185805604cc4ce86ab02721af4351804701ca4a8400640478b8200fc1f983f5026614342b99223110d00ae0c2802b008e06660bb803f05ba068c0bf8111098e058a054c4c10fba0eca023c03f008e0614015826105ba068c13982a30cde0b6c35c803f047a098413982a30cde0b740d180b5079e472c4f0402d807e146a015c185008e07fc2e081330da600fc31580df005621444638513076a0ee405482390f2a088c11483db00fa483c000804904fa09647d0802d0c7606641b589a505210dae2d080d51d66124473542918ac216ac0d987fd22360a4474480d51f690a4676b83c883331c1c0d98e310922383a016c5c10da600fc315863b005a1eec3c887070a7226943fe86252236066436b8e30805b00b414885a10ac21d2429c427d826609f4624429181aa18842488eb51d6615dc7444229807e170402381850056231c28983b910a202a411182390f2a03940b1813301be07fc369862b07e621ec8a790b1243a458c368804904fa19641ae8291236218ec274822906d6036406a8d811aee35fc2bbc57f117e14e21b5c03f126508a6701893301ae358c6b7842f141d088e61b881907e502a62e0803f0056231c09980df0a1a05f421280a9044608a40d3836a815335a41ed8c350db6035405445138b8200fc02381850056231c42884970a26131c2bb885b270a0f0c8f081628aef011c0c2802b026608e43d992230da1144e2e08047030a00ac42881330a2608e413e87b32439144e2e0803f026614346948fa510b617ec2aa8193001219642e881628057170401f8e250de60ca401593850a264fe46f9880504fa3e92289c02b1c4a1704379813301be00fc12f8671084a09f428685130e462f12289cd6907b62f1213ec0e5060d00ae2e086f31c4a04cc01f854b0c2e19bc2a087b3060e109413e896900550ca62e08133007e0fd41f5936500ca152c33791bd0f660a7c26e8278830b04942e0803f030a0f545f7905b07e5061601f85c1030a4f9c1fa4185807e38940bf826122d64fe2023c5c1007e18443178639030a0fcc32d80e5008e146c0924047807e18bc066848b0266037c2e0803f0c2218bc31c818507e6196c0728329215638942bb82d50c9e0ee46709385008a0ef402385e70a9652e43058695071a144c2208a4d170221cc5bb465b8b8200fc680850c8c9f18bc71286390c22039411f80e50bd237cc18341859c4a15dc01f849702660f6c04d80df024a2f14072818502c518e630885c1007e0fd41f580650c72166c2a091bd23960c1c1c681628c73170401f83eb07ea019462b90b101ca146a317c5c1007e18bc16e86b318ae0394870462fa2ee143401f85c10a82231c42886110dca125c8708163030a21ec9c2862f0bd208fa317c3c325da121a0c2c497047e0c1c2f491e1030918462e0803f28661bcc30882dd10a245dc463817d0a82058c0fb823e8c43399c7368e6b12e239820fbc5e903f207dc3ec82d88c231704379803f04c6066c63f81a30b3e0b6c62b460b92ca258c24980d701aa358a304cb1f08822c42300cb150f2e2c4a006c00d139902ee58380bb157517be28888cf163e2b1c23e8b4a8a0b064c28245e78bce2dec06a80d91b05179e6b8813b1c11178636585990d8e1964164443f8192178421f85e7163e4604590815f09622c622f3c43f08762c7c00d817f096e2c6221fc5ef0bc210fc38780c9087604cc30084970bce03945838b21012e1704263850d1f4a2b4ca0294af0cbe006c712943304c605fc829829b0606) (q (ReplayFast.packedGroup 6 0xb4213cc07900a221d412984050226400a056c87504a600ec04684051b823f2c7e68051030602b47e8418384a6023401d8cc2815b10a42c38079011101fe17b82fd160100ee0c7807f04f251dc610803b019600ac006808d015a47640c142798bca037a0c1c35f096e277a056c07f031e097c1b5827880ff063c01d8253011a066c0568bef030651dc9078c21054601fc0b342a3864e089a0c1c18f011a094c05683eb17de00eca3b80cb241e143c610818300ff0fac1228241072e17c406f8d0d00fd060e7318e9719f20a9c248879f0dbe0242056c3e704a614542b4803b07ce063c913849b04ae02b471b82410546055c8e18546815b0f9c056858d02c6060c10842a3a44e00ec04682a304822f1212fc00d0b6e16f420c418f84e6126a01dc25303360b7401d417b859e3aa450e817a807700ec129825f07ce063c4b68514831f0f9c01d82370872063a151c25300a6126c71b906884bf00ec12f8253011a0fac5f7920f04f208dc3ca812e84f3023412983eb076a09d63a5809084bf094c01d83970336126c16e849709ba02440b188f30e95063e13c81611c6d03c623684d8807703c412f803b011a094c907807d10320edc11780610aaa1e1413a8091031e2f1213ac19b05b9063e29893d081e30ddc12f803b011a03c41299477241e01f440c83b5076e229c444822f00c2063c3c2827519f220c42548bc51346014c06a84251dc62782149c37706aa12e212fc08d04a603c41f541d19f3a10a47d140f184a60f9c2b480f103a208bc462859706f60a4a0e8d4490a2903c62aa878501e10736254809080d301a482041af9eda28fc0dd8dc309223672052cdc3091e372a04ec22f06f608b419981d120de24ba03fc46900fe06f40db809d1ec901fe052807f035e12447db40a59f0a124478a408d887e0edc052808d04be10440e68013136a172c1ed83b506f2091c194825301a20edc0c9841323a20abc6c482a288270f6c20d4379893613142098da8839b10fc1ed80a5011a097c20885a31b52104c21f808d07b610442d181cd0be2091c13641cd887e0f6c052808d04be10442d18da901560f441dc91ad0b3e0ed40cd856b02c60d8416c81cd06e220a4375830e839b005c0e68ba10c1e12ac8da82190199097e2ca83d904f20ff44a8809e811b0294129808d07b21452046c25f079a168c0068379087e0f6c2088da9061a0c3c12683b5076e02942f2868d0772105c12f859f07a211cc00b8b3b0a5a24bc19680cd011911ce6d4830f1082058a21fc0a504f210e626e849a814b23d40528253084a0fd220dc2471ed5104e1cb8f6a86f3094c015854101ca166c4538c56814b0294129819b07c20f6420983788833097c2e1441382c20b7448043798b2a02942088569002617541238379098a126a1bcc3e104d9029605285951369029647a80a504a60fd2055c8e306f102961ed841107b2066c12980ab014a0edc20c8413229e031a209c27328ce0f3c0c9889e8823104420983db195234340ee44118826094c20883d10e8a0fd2208c253082215d4009441384a616541ec856f002610461fe873109650e1e4ee8dd886fb004c2ee818e86d700fc2a0434b94aa3f82194c3291eda06ec0de8dc686533db4a4c8dc083db0a9c0f6431794263b02173c72d17ae043a170c5f3125617da0f6c6cb03da369216dc56118210b1640584d28587161402785af0e7e01ea151c76b0dda1f32148c263084509f62b8881482cf3f8c0b38fe6830f113404b93f7030d08fe35a86f284631544a6142298a8646fa0fdc3d7013507de44981fb1386296a0f5ca0f1631079e25b80de8333066425e84b703ce098c00d41e7807e0b7458c41d9807e066c14f85e905ba137413c93c5237a4b2a0ccc00d163d06464668413016905f650a823125ae0c9405982d882f31cdc9a08990829f1ecc91186c68287277c17d8bf0827310bc7504115885210c475140b99a0a2cd2015c03f04ae089c8708257074a0e24006803f050a007419b81610c2a18dc27a80cd06fa089c01580b90ae6178c29783f5016a472c09c8ecb022a27446f74139817a277a08ac0b51d96274400d84791bf5036e00d80f909e502e601f82dd21c207ac14240a39266035406b8d72801b00fc2e0800d04ae029c20d840908de00ae9c2842326c90036006802b01ca0c0ca198571017100ae006803f092e00ac0bf846f0a7a2e7426f84e102c6028ca198e2505360acc156854f027205642e740a3807e11bc0b180a3001a4acc27084df02fe03745ce853d0b8204cc0a18555019a053c1b081d9034a1f6416c817d0322045434c86e5039e0b0c0cc817900ea0f6c00085d7011e036c5db813700fd036e54181e701b626420f3c7510f522a1c28883a28333138426f82c5057e0cf20bec16306c2170401f81a50fb20b6427084df001a1bcc313817d03ce0abc8d08177019a0f6c000835f06e62fdc42a843f085606140d98fbb09263c8a0c2ca13132105f62e0803f0cb60fcc82d8bc4829f04cc3144143807e058c05192b3173a05fc29e85c10266143409c814f00121ecc1948143270a1f6410a93f10d9e2d7416c414f847e07640fb81a482871704099803f06f600243d9938506720b9c3448234827300fc2e0850d0d6a153c9c2855b0b96088c11f837b046a483c34440479cb604f4753402b801a04cc0158e250d6e) (ReplayFast.packedGroup 6 0x14ec7948f4b1ce2163c02a803481133d54315862d1eae3cc40fc80e30876063c1d580890ad64d92044c43b1eaa18ac3168f571e6207e407184050b8e17ac95d827d1eba160464b82071e5239c402a80351e96166c12d8886806b10ac0444029806a00a47aa94491ce21d1c47a8f4a80533d546d3812d0052101488b85b108ad00d621d8f55075600d4202818f0186369c1f7802901ae39c43918f570afe16b48a780ac818710ec01a818f1eaa157c1d5849b07d6231c9b284c502423d742be854b01863ca47ab86d9000639c4295912b0b5500d6096803508760eac1d3412d9b4e0eac21d83f507da207c09682dd044e095c06491e903321644738842f1ead04b60968e1902ba07e4798412d81b23362071c6a1016902b60dc8f288087369c09d8ed51b4e010c7ae859f07ae3d0c0558e19004a33a4676824b03b607cc05680d101c63ca42c28c8f1eb61944452849d0c8613b2071c04321423d72055c12d01c63ca48a7825307ae010c7ae8499015607cc0ab848311a104b62d383f51b4e3d4c01e80d1025a3ca42128da7228a1f641258e711eb6035c36e855d0586009c7af8f1c825b055c26282270936098c46840e39b4e06e42c2825307ae3d0c0148c8f1eb602ae12582830475010e1ee8f5507ae3d0c2af83df1b4e00a412985810db205dc0218e19007a03442d787ff21460ecc23880aa81a333a40df81c103723c7479e8f291e6201c419d404387be0f5c1ee8f550db205dc6d38ce901a2038c0df81c103723c7479e8f291e62010c19d40e387ba3d540ed83df07ae3d0c0bb85810d32369c0148c8f1eb6038c794914f1552129c12580ad0506202a071cda70052157c2c086d90b5e1ff43128c8f1eb605dc02791f7233a0a54125867705060c1a068cf551e86157c014840f00e239c479480d303720b0a056c3dd1eaa0f5c7a1855f07be369c01482530496038c01f8ce919da001c00280431e3a06fc95e80ad09da3d742c086d9191e16bc7ad87ff050611fc86a81110fea05843528f30815b127485940ab82ae2342052c05301be0a643f59382813f1944146409d81220bb406f406d80da00ac00186ff0a960ca4187830d04a23dac15a82b702c6315c3258d2906ba0882036c0030452150c036809d12d632a41f9409d813a000c11481e0813b01b40018245048e084c10681a106b603449b9406d800608a437f806d048a091c0fa81cb19f636a4046c16306c2214a036c0030452077201dc19b04e6078a001c08d0076000c056825304ce0fb41f9856d080204b40368cc30b8644c404f80ab10f60c3405287951eda254c04e80bd029502961869453019a0cd46b4406d8076023412983f3000616e4056806d136a0fb4123879504d901b61298003033601b416e809080db023400180ad0076094c1f983ed0ada04b40e88951077206bc862806d26661f940f68247014a3db40dd84bf227e12ea0f6c253007602342c683f2835f023400180ad0076094c1f983ed0ada07444a885dd048e1e540d741d18b72094c8e1837f231602444da8183848e2f12096c03b011a094c0568003134e267c09686030306330c0558fe88307074401d808d04a60fcc4cf80ad134e04b4301840107da15b4001818303da16447e841ed80060bdc4cd41d184a600ec04683f30b7202b400189b5048d060e129819b23860b74281412d8076023412983f3025a16e44a884010006280c17b80ad04ce288c1f683b90ada17741be824713aa18744f684c30bb228a2096c401007602341338a23097a289a087c875061a04b2056c03b011a00fc12f83f2800702b412f818f0076023412983ed077202b42b6826709360584270810f12a216e40018183024a0744088817683a30c14125418386ea074445c8353049a060a0e8c30306ea05844ba81110d2a03a437790c5057e05941ca8183a25a4eec120410f811a00ec056825304ce0fb41dc818f0936095c08781250a8a219410882ed27c1043e1f6856d0b8621ec898824b072e060c2a2810f00f206d632689a2830725d4160410f83da369c0f58de71b96111c49840ad8076023420e40ab813e0c34187825303364c8c122837b049a44bc26f8226813f00ec056809f048a091c0878183076e06d464280aa836b09141bd82470b86164c81281a18012058a055cda901561d8c3cf41838076023412983ec821f094c01d808d0342177400983b707d9027e0568253007602340878183036a06840cf8d29013e0fbc3df8328836b0dec7898165183608b42b785930671043e12780790076094c0878c810306093c0468405051e09e40da81d0851f3f2c028828e821f060c056803b011a099c1298405054644c4873927f00220014024810f108a12ec147cfcb1f9a044c7e8410f849a0a3c941835d021d0a8e0c1824f00760234129840507de0ca41578c0700a20a8c35786910382218406c81131fc90abe19a8794849f02b401d808d04a6093c13c8cc3108a0abc122824705a21864648842919350b4664a8c930ec50abe6e48dc50852370a13cc2f705fa30ca127c03b1bb502b6129803b011a330c056824710ea094c01d808d049e373c7f98ff704f20a8e03c89a684f318b47fa81f5101a3dc40d88fa8849f21d401d8ddb10ea094c202805100f209e47ff82a3096a3a9c044824f0afa162c24686cd20110a8e43a80ad048e091401d821503ea))))) (q (q (q (ReplayFast.packedGroup 6 0x5840cc84b7014a2b1c5218b4b053a2c42052c3b503b1023606f84b709622caa044c7190049020e5439307153101ee00d89ab135a266c3cb89a880ef2c443008af680d30b641c6830f1439017e02f91de80af037c10588bb02362ee40958af280ab0034064805700aa01a41ed8bfb01ba05d404e406980460faa02ac00d0192015c1fa83f3297213143ec8f5f013a258c02a83010f022a1202ac3f5001a0324a5c83f300aa058c602824700bf0024122405582c2015202bc00d00ae063c0644057847a008c49e405582220a6424090b30dd5014628389b6809f02d49e28273007a29b4232826702060efc1e6850480932bbc1a18b4680870494a1d80ef013500e607584d2806b163c1344033908a00c60cc80311fe604547ff4031896a04e47fb402f8c6e00bc0ce819b242100be02a8226804f008c5f7881900030094011823d006a009c1f58033005e2fbc0218039072e02442488fbd0b0a04c408d84b71dfe3d7c0008561036600c2021c137004900e611e80251ff6097421580530122027401483910ff60b240f54027804e024409b8640806b3a7c011845b00463f74011823d07d600bc5f780250856066462c829102ce089c12b8327218e07ac2cc82648067008c0128ec5203a124421581991346032406a84251ca500be7158023804601948e580288047008c1ef849700ca0f6c8e584cf13ae0e5c13a402387be01941ed83e1004a063c24591cb034a1d148de802f004600a490581311e063be47728e0b1dd603242038585036618ac2d6402980520092018d20522c900be0988f04805304dc041402789223ae2012c0251ea6094c007c0251ea600a47aa80271b4e0f941ef8f431e96157c2c1800f1e3a00cc0178f5b0dba11dc64780a9037a06cc2478f3d1e52482c7ae402f804a3d4c0138da707ca3d0c0078f1d006600a47aa83df1e96160c2af802f1daa11e48b6813d21463cf43ff8031221e02a40d9848d091e3ca48fe8f5c8063009c6d380291eaa00947a983e51e8604f479e916d0f62446c1ef8f4b0b0612dc36c83cb1eba01749058f28805f003c78e80251ea6009c6d383df1e960f947a180291eaa00dc03e920f1e5206cc01784b70dc2029479e8283058900be01985830abe443c71087ff04b2428c16283b308e212c40298110801f009c6d3800f1eb643dc79e813d1ec63b52007c0271b4e00e40148f55004a3d4c1ef8f4b0b060f947a1855f19d233b432f86dd08ee00bc76a8489006245b405487b1091a123c88d81db03e601f4a3b88191eba003c02492871ce20f24276843121ea3d5a017c0291eaa1b740128f53004e369c1f28f4308ee197c01c83df28ee483c794802f12aa09fc79e86f5036e2e5a017c0291eaa00947a980271b4e00e49078f2907ca3d0c798807d001e197c1ef8f4b0b0600fc1318483235238640178c8f036e3cf433b827f139e477c0808244804f01d40bb80291eaa00947a9807500863d2c1f8803f0fb23d6c01a8f1d004e06fc09f91f10ffe43543fa81d71e6219dc123403580523d540128f5300ea010c1f8857b027e319c79e4029804a3d4c1f48da7004a3d4c01f8ce919da0f74798824b027e19dc12382450052072c373808c80533d2c7ae84a9091e0242012c035019200a47a1802507b23d2c01a83e71b4e10ec0cc8429085605dc125813f1eae39c43ec91451db618fc0d581510301009621d80251e960fcc5f7804f033210ac40c8e70804b3d5402780291e860f6c6d38035087605dc02287d9015603447ad8e190aba1b7406c802505863ca42628227074a108a027c0c9006b10140148f43076a01447aa805f009e369c1ed8f4b0b0600d4738899f085201a47ab403580ae00d2027c405031e00a47a183b50936014402f8f5504ae0ee421d807507e6453c0688f29009e01dc70c802500f61ce439e86250fb60ebc22984570c0e18ac67e8f5680ef01d4055813b1da9017e02f8f5700523d0c0348e7101aa3e8470c4069a64a3cc202fcf5500d239c402f8f3080d318b40148f4301ae10bc6d3845107b61f5c4a18f4a80bf3d5431680291e86033410a8f2900be369c1ed8f4b085201743b8405f9eaa10ec03a80d902760fcc70c80ab1da901460148f43080a0f9c1ec8da71e96014402f8f57022610a42c380d701b20f247988e711c321f142b18edf019a1dd478e8f2903fe06c47c8405f8936015612b85908053017c6d38055031e101401483ab0876126c1f6881f02a6095c2628a570b223ca47388f570406035c21789d90762065c9468f1c80bf01540cd840500520eac21d83e109363d2c26e8257084e164403487311eae39c478e84290b0e015c766918307910156064812d0052015402f843b092e0f8426983ab001a472c8de8ed5099e386423c840712b6311202ace7107c23d2c2158199019100a67aa80551e6201dc738850b1c3200a4315862d03f2038c7ab40779eaa0154096843b00ee3cc43d78f290b0a01941d580c9040e18ac70c8745018206cc78e407780aa04b47a580c9033210a42158f571ce23cc410e80ca80ab10ec1d5851500aa063c7aa855f075600a43168f311eae07e403b8ed50062325c7948f7b1e961c8c0908e7101ae369a03bc43b02ae4f1403b403d807a50dc057405581120154014408988760eac28a40559eaa3cc43168f570c5607e40718405031e02249e28c972486) (ReplayFast.packedGroup 6 0x39401f817f001a005c06f80a5004212dc00886091bce2fa4149812912dd0086015800102c2029400b83890a65005e000803f01ca00ac17685d310b60082008c02b0002058401f817f01be02941c484b7012601e454a4005a6be092a000c163005a00140068017061e0d74018802b061a004411c8001071201bc1e883cf216a0414048935923b64aec017402d801a005c186830f049a0d7401580110472001400081a3005a42c4859892f00da2cea018c1a30061005e002800d007e005c28d80328083433c276403380560dec8a7803327e221ac45882ca8067453c015837b07120e7c754859f05f1005e00291d1001a21d40158389007e00cc02080170e5a01ac89f943b050227e428d80910d96028406c83868083068c015803f17d2019486d8325046a0b740904033802200140d1802b0642086400b803180ca436a00bc00d10ea00ac1c4803f005a024409286cb014201cc4374011800a068c0158011002e0014006802b071201bc1e88071079e065c056837b0bc20e7a00bc005001a0004015830d061e0dec00b83d100ca01c41e7804d0122072c85a831f26b200ba00bc0050056068c008c03f05ba23da002c00d0002068c0a2802b005a00440028083002e00c4187835d21b600cc1c1804080670d7401f885b03460dc49ac80070e1220ec019819280830034018830f06ba005c015802d0022020c0d1800521b600fc0008069016601041f64069807e216c38481930ae600ce2de83ee806300ac01f801710b60034016808300220014000803100d200cc004884500ee0d9452893f10aae028c091807d0c264e2c25d85fb0ae602aa03bc02b0022020c03480330012024400081a300ee062a019c14506ba3a0c721822503aa3dba018c02b007e005c42d800d005a020c1c4887f23b60be40c9803106ba21c49ca4031801a00ac1c4802d007e005c42d91db25760004004814e802f00340168083002200140158389007e00cc00b830f108a00c431f821700d217842ab807d07e501a633e839e802f00ac11c8083002200040d18389007e0d7486d801700d201de091806d9c863142034c24d06ba05140cc802b007e0e7c10b80af21a1005e1ae814510fe005c07f807f11b602cc91a82de802f001c00b819480670034016808300220014000814500560e2401f8be9041e08549f8913f073e01a443f8033061e09bc8da827b26b20a0c323853507dd00ce006802b071200fc754887b05f100460a2802b007e0c84196833106f6214c43a80ad0432086c0184005800a00b4006800100560e2401f80a9047242d4008803326b2020c1878845033e0e7c39785e100620be42db82228067004401580a9047200b4006803300ee020c0318001216a02440a2802b007e01a494281590a2e193426f8a09038601b203bc06317d200040158239216a4aec1d4863b237222c439780c280670004002803f10f900be000819900560e2401f802f00f6006c03c80770882379a008c001005602a411c90b5000a004401693f118420034000803f07e621f431f9359061e00ca054c011005a00fc0548579184218dc1f940ad812200ac1c4830d10ea04943658fd308923caa054c02b230a00fc42d8005005a003400081a3092e020c43e819f28a608b419281d30c36414a051d3f10aae232c721817c810700ac1c4810e80db006c25e8b111692209c557400184c20002017c02b0712020c54a40018bd200042f2802f005600fc3258617012200341c49365116e1e5421280a907e601b48f480a311c102a601f819917d20f6c4af402f812200ac0008199007e216c31e802f08b64fc44af402f805e065a000c00d0bd200fc05484dd02aa09cc3228001098a02b406394771842008a056c0a904e617942f480ac800319140548273012200fc06083f328ee30841f9800117f5030e01f830d10ea00c2056c0c30121028e01f80ad014624cc06c8d84818700ac1c48a8724da1692060c02b042a08645f48bd7007e191414f827327e2088c006852d049502be3de8d4a815b028c70140ab807e26742b28742811b2d249a28b1080ff068c1b8403b84c61194448402b80560034046807f00762c14015800d00fe00ec01580af0bca0034046803f169a2a642f78003165e119c1da94592362145203fc07f150e0bec54a403b815600ac0b180af0bca00340469323019a066401d8a87000653449308ab88077149401d80ad0626413456440ad923e1834564403b868a1c1448f8a8107a617bca3093070006006c55b803b012102ae056802b015e1794006808d03322154216842f08c202ac5f88143018502ae0cc802b011a003442a80af0bca02ac06040c3868a511201dd45b020e00ea057c08d015e2a6405780c31322033401f8316818706640578a89088202bc006802b01834edc06040af833202bc056800d005601fc060844115ee0e2c3d1903f23a62aea060c02b133606644ca890f071502be056808d03322c5422089ac815b0034046802b019a00fc760851b10aa277c0489307063502ae03f8461133611f44ca40a9807e145a046c02b21c21022015c02b011a063c0548161007e039406689eb248e25ba054c08d02be05841308532811b058407280cd007e02342c4896f011a268c25b813302c216242f280e5019a1b8c4ef8df6811b058406f808d096e003432680a501250236006808d01be)) (q (ReplayFast.packedGroup 6 0x11c35b86f300aa049c0348497078e0f843e04069808e1adc3798055024e0fa43e0405589520f742454047808e00fe0148161049600fc9af40478fbe1f042ab8161052e0a2c05b403f804e11bca3b83e9193a5222013c273004e095c03880551346014c000806b00fa00fc02380dd06061c4408881db00d201fc8638591047d01a6139805500022cca023c1db007e09cc02a8053013a037c26e804700d201b42f88111090229b4259404783b6011c035800104e6015404e802704ae422466280bf19fa0fcc3ef8be9059e0e5c29b406d80da01ba034c1db007e009c0358375000209cc02a80531346032403487cb03221c9c727406f83b600fc000827300aa014c26d8f0920521c44a2c80c880db00fc03e802700d60dd4000827300aa014c03882571152180c3e58a7915b62f2c5cf927d01ee25ca034c00104e601544d18257019a033c454931f00e5011e12b827300aa02748ed859f007e13442b886510d26511c91a80010e82009c03583751346136c0ed83f3090a011ca258223034a22a498f83b5019201ca023c07b04e6015404e803f09a215c4328869304ae48d40ed91db0b3e0fcc03684db090a511c0008741004e01ac1ba805313460e5c5f482c900d21fec454931f008d01b601f802700d60dd4000827300aa037c1ac8053013a138426f84db01da0ae414b806f28b21c2a01fc06b04e6015404e80df004e095c261806d0cea076c8ed9235288e167c36f803f07e501f602a8273163101ae1398055163201f4035407f888e180c780406b84e6015402980df00d6130c06e81110e22049400089a30a5229e422381db1da501f6139805501be01ac26180dd013a197c5928ad709fa2baa035c27300aa009c12b87d100410156000802709b601540ed816100d625fc0b484b10036538ca0483b511de26aa035c055096e26a202ac1db00d601f402a8273004e0494093830302d901f6035802702c201f422380c90e96290401384db29c605c4a048b4515b6252c32f883e80fb0324035802702c228e43a594e30ece2c82035c06b096e2c7a035c06b096e2d0a035c02702c201c4223860304e6095c035902d04e61a743518af1148601b456e80f7092601f42ab86971e02123c24f8efa80fb09cc7a783731da60a64921407b84e6095c07a407780022d1a038c00100e2095c5a3407184ae26b412b8b2304ae01dc0388b4a80ef18ac223807b004e095c54c807903b601dc55982370526371203bc257004e111c03b8a9902c2291c03c88fb012a0d3458a814d000603cc07c85c5003501ee12b80cd019e16ec643807280ef111c12b8077148e009c54c807900f60d541ac808680f7095c54c8a47004e01ec03e830300da2b840ed80f705e23744a3e8ef280fb095c54c82731672009c0928af502360b940ed83971e6901ee13982571672009c97b812503b60d2a03bc161004d01ce0ed8ebc80e309cc12b84b7167101be1cc802680db009c1ba827309c2007c3b2824d06a60bfc2ab81f080d309cc12b817a804f009c139809104ae01a425b8b4a80d71d04814406980d209cc3bf4069804e26a458f8b0106da00049348b4280cb0a0c265405b819252e202ac93d00462fea028c001238500ce00080c8804f09cc26d802700660034028806f1c8642c4a2c853f0a920b82028c0270066016c032805103b6338c02a406580b6009c139806507b60f7c46386f280cb016c0198027176a1bd4074848103b60fd202dc033004e09cc26e84d109b616541f083d9216200341ee848300de1ba4039828122120322028c023007f09cc3ef403384e609d2013c1db006609cc0488027006609cc048803f009b00942488728807f00cc0128137009500ce0b182730fbe00cc006827327e204942ab803f009a21f41f985b900b61ba40288249136a19c48a54051801a09cc9f8855704ae329c123806500a205949e587cc80cb35a48d887cc80b7095c26d8445000626d4028824713d5013612983e327f21bac15c86f4807f076c1f6403384e61f7c1398125173a4afc26d91e109a200cc24381db07e633943e04033801a099c06484db23c209cc9f881250aae4f2c01981db123a0b1ca52864912662642019c00d04ce03245ce84db23c209cc04884e109be0ac415c82ab03b605641f98c3d067a25440e981cf048a016c0c2402787e6009c5fd40318292022a017c16302ee0424184824a805b2c441b0835d1546342c568402b80022c3a010c6cb002e02e40108aeb05d2403c1cb8fec8043005c25b80b8802f04940124011824a02244d14001804217a40108261001a00842f2801101be193400080e50056058401f8e37002d00ae00080e5005a00440b0803f005e00f401582e71ad100be016812502ed00ae006802b07121b2c00080e5024a00842f280df12621c64797402d801a0004072895d0022058407d800101ca257400880210bca17f40b08111089e00040728eee804300b4010800102c2004400680e5005e257408889e7006217f44df4031805a0084008802b00020394017895d001a0ddc37d819d05da0d642ef86931a521954329845504e606d2017c02d004200ac0008161071214cc5e8800100560034072803f0616216c18f402d805600041bb816101ca02d405881cb1b161c7c0fe859d227e08aa010c00101ca00fca5d800101ca00fc00bcbe912dd0046000802b02c2) (q (ReplayFast.packedGroup 6 0x4b7a070c0272221026604c801081bf113400840dd804e1c9206dc0e100210366000862281af00042fb40d5800217e203cc0790021034e0008aee81a300045a240cf80022b12065c00115fd03260008ada8187009c27640c180022ab205fc001148102a60008242814b111c0084095804e089a045c0111bd23b140698e52809351ac54c4041804e42540204003800a022c0088001012a2ab402489390f4a20940018b0f12fa4f1c04c84c314822b6c95f92bb0182006a001c00100220254556804912721e9441287a3207e021c1c091e5148202fc0548b45168e149496792630e2e2b1434c85ff0186006c1ce84fb15b650f41ae865f00fa01fc00185430a9620441288091032e4e544f780a4818700040548b4706820e040618aef0eaa0244104832f08ca0eb456d91f50536197c13540c3973a000c03f404980020db41b480488183197c3bd40958702058c00080950a1e033405485bb282902a600080a7068602a204ac001002a002404a8b47014e02a609282a7004902560008aef09862d1444187a5104a1e8c81f838122f2024410489230035022e0008b42800b00040458095000a2d0a04ac09502c500560a28014812b0004045816115fd022e04a8161160202a406180c901160302064c0110002009c57b844d01522c1437c814503462a8404c80c50df64afc95d871b003619b466b88a509f213b42318af907f2180c2928d530fc5031616b80108117058405480090986022a061c09502c22c0406180c500121aec543801b000612c44088090818b0004008809502c22c040548b0515f2180c28480bf15422c0c1a7844309f6006c5ce8003150d030e0b080a9018300040088b05157218140668bf1282902fe013845e81530d0c05381250416009204ac1630022001458f8a4301522abc3f3834d012a2d2400e8b4b0c06087a054c011000a2c7c054801d0be201ec5a58b110fa62b1a054c011000a2d240568500808f00045778ae715ea2b940238af28117000457c8b03160a2bfc0238af680b705140544047808e004200ac66b0011004602d899b015a0584008870f0a6625fc0008011015a26744d380c9133e149447d899300f600544ca4011935a009c0008011017e022c87d85ff02c2007405689a7019228644c386330b5226ea008c011142e02fe0138001011643ec2ff8161003a02b44ce89a7135625fc1a888028117016c4cd401180b6001450183430021016e1c080bf011613ac02d801a8117022c4d4405b933e03041c0805b135a000405f808b134e51ac41e873726820e8c4e084c3132d030604589a9014e0712008c0a7002102fe4d580ad133a41f40bc882e8117022c05e40a98ec60022045c08b015102be013846e8117009c0458465015e0f3425186c5133102be1c09323000202b40578080816f00042e6861e815f0e0401386fb08ca098c991816309da0d942e4861a81170e0425b8091015e02f4045829505f6009c00080b506c611940ce86d30fd612b42f6816306120024339843703ca402a05ac02706c611940ce8837087a152c21b86be8117009c00080ad070212dc04880bd08ca02bc37d819d23c6051427685c9011617da057c0ad133a23c44d5404f82ae013a056c027093502ae08f93c0815312dc4d140a384a6028a02ac0551351003e246800e814b00040c140a385d60492050c5670be901b61bd806c80bb00044b54021800a008201ac05d0069027e0df82da812f001404f409384c62532046c19d10f1022e13192e281130014146408783322c72041c053147901fe0008a9280fb0004123407b8be209c2039c001023101c6000824480df098c241406d8ca20312034c00508b1016e4cd836d135901560468b00808f180c226926906224172021d3d9072e092a01fc4d5065e039c34b8d5729122e3a01cc2f506460ef41eb86970071003603c8186800b009c006800509360c0c0b08125007e538c06e800f801e22ec08d87191466521c579403f82c200141818305001a0444092839713ad003602d8161000a0c1401f811106060034078893b02ed0036013800507260e5c02d804706ee00fc053849b001a0c14181806929b201b4254809b008645aca4184e7045e44b4843895100a901b6002839700b6011c1bb8161060a00fc08880a7001a0c0c418881d02ed01a60028393072e016c023837702c20c1401f8111014e003418183cf079a05dc40e90c1045e34a4896861e80b7011c1bb80a7000a0034181839727ce2fa40d38c1503a620c41178cf70951011e013803f093600340b080470a4e143c06d8a13017601e40c384f2808f009c0668005001a029c0678161060a00fc088849b0606011c9f38c7d00b601a40fb8869012e357c09d8dee80d3360409d8e5a80b7033c08881e513ce396a023c027000a003405380cf02c20c1401f8111093601ac0fb886903ca025c034924700b6009c002849b02c20c1401f8111001a029c067806b03ee21a40f2809700d20c0c02384a5054a13942738393071e07bc5d2406b9cda04c472d40699be204c46f74047800a0584182803f02220f7c0bb403f804e0014237803f22e2135437283d7064500fe013846508de098c002830502c2049c86184f10dca07ea002c027000a11bc023803f024a049c27883e50f8101561e183f0800b0014023805527ce1f0202ac029000b049c0b08004808f) (ReplayFast.packedGroup 6 0xbc0a280330fe2024a019c77f000100be00080150092000c9ac808f05f6011c0a2838b0f521d44131803301b6044c03a84b7005e014c8b580a3012611940428f19016600d419580dc806b1bf40a2847b0272118405d8367025500ce000804905f600ac023838b0f4a209400bc0a500661aec01a8b20800700043bf800105f600ac0248047028a0e2c3d4873304c6119400186c318560cbc2ff859b01c6036400480170c61000e00082fb00060054004830900fa3f52001c001002a0c24024846505f600ac023838b0f4a209409480550006028ca0584e30d1d000e28f80cd00663a8c0018faa80ab000400a830905f600ac1c587a5104a094c28f80cd1f663ab4001c4610406000a023c015000201241b287eb07fe0eec1848fd5096e02a405a80528057000400a802b00aa242c05f836505f6011c22e83ff0776347418481011d59011e000804900560154064833f121602fc1b286fb028a098c03b836d295a1d7c3d18053207e1f3c232804501860fdc02d8057065e00cc0438047079a048c17180b7019e034c1bd8139057622c202dc3ad00af1a649ea808680ab1fac024402b8002242c05f82fb0092034402a802b00ae1aec02d40578002015401580d1121602fc17d80490192015c02dc38b0f4a209401a40578002092407982ee80ab0004068890b017e0bec07484ff0182015406480090cca04844a340558002012448580bf26b2023c17d807f00f2050c028c43b02a5012e0818af8809302f400040478df606740338040808b005412983b50bd600ec02e40438ef2041a01ac0150e06094c1da80352362042407a8384806b0ed4244865f2239000e18d80030175006e95d8571003500a621e801b8b92035a00bc4650066502c02f80ee802b1b4c00040058692039c876813080070d1407c40018002094c028400180360004002838116222bc40148369148604ac00a8b49155e222c81987a50f1a000c1848add1faa4aec32f81c703f221da001c0050006006c0008af1162200a452190330f521ccc3d1903f06d204ac5a48015155e037c00b8b371695005e000800325761a1c2ed86310bfe1a2c05c8016803700040028381003609345888029148600d45a4805502562abc2a6847b13b500d60008b110052290c00d835d028a001437d83ff13b62d2c00a8aaf0ec62b1c0818b1e8053000400280ff07f603dc1b389db155e102c5a4401b80360004002800316222b7419f8029169205bc5a5903d163d00a60008005025603dc2a680091485006e000800516222abc1fd80e9002a290c5a4836708ba276a00ac00301be00141a0893901321e943d487790f8e1d4439981df020e103406d813d0c6a05ac18e81c90abe06fc2bf85af0ffe028485190d50ff2465c04f8661084100060018005008602b400d805107ca005421d83e300020b1c3e0400185aa0e2c3d1903f0052045c1c08045103a012c16a838b0f4e1d643d1903f0702011c00080790266050c1ae80f30069011615a83010f3e012200ac381004a0f5c1f2824b02ee0b543ec838b25761e944128015014e0d0c048880f0236147200ac045002a135441d40518292001201ac08f05b1006e0028149000a000c02180ad006a10ec00d805100ae1bcc3ef86b727cd015e03080750052045c16a932b07161e8c3d487a7207e1d443ac80db0282023c079838d07021d140008c75008d0146014803507020fc41ea86eb0de60b541c587a3207e014415a830100020774023405185aa0e2c3d1903f024a45ac1e6862721d60126063804780922a2a014c0a70686049200dc005008602b421d8381004a00a41e283df02ee092c0ac82d507161e8c3d287cf104a006c0538343012207ac45d811b0a420fe483e843515e60eec07e401b8086001401483df02ee092c0128381026a373400081090986011c00d4029800a000c02180ad004a10ec01a83810052029c1a18091101e116c026811b00fa01c4356843307362bcc2ff8bb080530fc40128381002a473425484d5182a1acc00d80291fae04dc23b8fd50dca3faa014c38100fa01c40a38009008e1bd40148287025e0532023c2d507161e94412892302a22d3200ac0250122116c03e8071002a00242618056806b0e042df8155029210ec1f480350496014402681cc806b16e40c68381006a2074025807d0866011c2d390330f521ccc31a404b9b9a043c09d91b11de100d62df85b903260a5402d8dcd1fba041409f8fd500960ad41e080351f4d05561c083dd02a505261c0815280bf05140d1870107fa030a02dc07100b601f2021d1e3000900c60a4906f01d500460218010801b00340084027804e00c201dc02700750006000805e82a7009c28b40bb81760042040c00101010546008800109ed051e0138146829f05cc008405980b200420a6c0010aa5052e0008cd682871cd400840fd81fa004209ec5b5002104e60138454826719e40084131900e0042034c00100d104b600085ba8253009c0d6412791a60042091c0270465048600084c8823f25bc008411993d6004208ac0271781044e3a98010821f4f640084107a6720042082d3eb0021040e3e980108203000428740ffa78e004207dc0011f0103e6900801081ef521c00840f5800242e2078d269002103be000818881db35a400840eba5f20042074d3450021039e6a8801081cb31e400840e3804e)))) (q (q (ReplayFast.packedGroup 5 0x7e00a835300120cdc044936f012e19649ca401da706390c00b8002801b000c005801b2706390c00b80150016000c06a801d001a0bb200dc0010fd6079a00bc6d50542005a006c14b0012476c3b2400b831e01243f5810b001a13541e7800b01010036001818f0026003417f839716fa31f4087400d8002000c024817f031e03cc00d83e30902007c36a800d019a394200fc0010026013c1548e40801b000c36a8185020213cc00680ba80371194085800304c60d4c009832304ee006c85f91f5022a01cc1f8401b8026000c1ba8b83111e009a00cc24b0027000c0099477009200ec3ef801b003200dc0b0810c8033012400980188037006c00c86df00c641aa00dc26300120cdc04a808907ca195c03740198eda02ba009c001002600ec05e40138002079c00a800100360064009800300b200741ac808d0d0a476c056854901ae01ec09680cd0fbe51dca44806b096e0bca00dc0030026025c1ba865106a60bfc00d87df0dbd006e00a801e803300540018013012e0dd4328801906a6006c36f82ff003f511c142922d0731006e00180130032025c030924b0e8a1dda00cc015259a0062009c01b0fbe00540108003066e006c0048375003e3c342fe92cd033a1bec1ac85710026095416682d3072e483c03181a91a8a34a4100806d01c203ec20a811e8043000c19b801b00121f7c00f80af04a60f7c026800581062c6456b80051615006e00d832f07be05fa00dc01b27ce008c254401b802a000c1ba80ab003617f41a9801f05fe04741cc800305fe0d4c0a787451dc638b200dc0150006016424a857107be12a404d811d0ca63b8c3498777266e257200cc0150bfa3c341ac8018802f01a4004c0210002005422587d0800702b40018af7002e1bec4858a35028a012413180331226119456780c300362c14014800900962ae2014caf701962a841a38af901e220e418c80431011006e05a8028802f02b40248003121628d40628af900022c0c57b84ff0196049c55c800926b2023c25785a9150d000e0b180510002000c0a282fb00560e2c3d487330092098c00b86fb0066244c23280450186006c3188009025900be2328263005a0eb415882ab027100b615982ad0271005e00a800100060bec1c587a5104a1e8c81f80ad002e02442ac930720fa2c5200bc049015a0514040400380020bec015838b0f521ccc3d288250092011c0018017006600541ae83210c6217fc39081590741005e00a80df02b2056c1b7802d1625000e00082fb00560124023838b0f4a20940018017000201240019359011e042417d838b0f521d4406d807502ee00bc18a945b06ad00be024800326b2) (ReplayFast.packedGroup 3 0x2c0068007052e0004009800300320e5c25b8105151d001e00a80010006003c005800d022211940bf82630532004c0c780390476004434b800717ae005c2358231007e043c20184a107ba0e5c0618d370115005e00980308023004c008909501d500461d6818f000611941318013049600941c988950059003e00a800b001a044423282630532004c00190bf09aa0eb4a178041031e08ec008400d82c2000a005c00302c2000c005800d05fe0a0c032809d015a0494007400d8016000c00d93831c86003400b803c801b0054005800d04a6000c1a9801b2706390c009801d003e1b7c3b2895d054252a415e821501c9)) (q (ReplayFast.packedGroup 2 0x1c00987c1001a0014001800100260e5c40e80ec801b001c0098176800b000c0038161001a02c489f800118fa004c1028004801b066c04a400580260462000c00300020e5c00540018002005400680030092098c003800b072602541298d29096e001417a84d7005d003600182ff0017001c00987c0800f) (q (ReplayFast.packedGroup 1 0x31f426a400d802a0024024800300022074066872d17ae0eb414488d503d1002e001801300160e5c08740098092000c000800700120cdc2e28088800b) (ReplayFast.packedGroup 0 0xc003816100020014024800909e20034005841f07ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32878 : (runProg 6 (evenMask 217) (s32878,get4 s32878 0) p32878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h44 h64 h72 h76 h79 h80 h84 h100 h103 h108 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s32878 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,Z7710,(R u1 Z4 1)⟩,⟨Z1161,(R Z4856 u72 72),Z1161,Z1161⟩,⟨(R u109 Z1917 109),Z5587,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2792,Z6895,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z221 65),Z4162,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1348,Z1348⟩,⟨Z2182,Z5974,Z2182,Z2182⟩,⟨Z2987,Z7092,Z2987,Z2987⟩⟩,⟨⟨Z492,Z4442,Z492,Z492⟩,⟨Z1443,(R (R Z5265 u15 15) u79 79),Z1443,Z1443⟩,⟨(R u45 Z2338 45),(R (R Z6398 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7268,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z907,(R Z4755 u72 72),Z907,Z907⟩,⟨Z1606,(R Z5383 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2577 49),Z6744,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3534,Z7529,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,Z7794,(R u65 Z34 65)⟩,⟨Z1187,(R Z4887 u72 72),Z1187,Z1187⟩,⟨(R u118 Z1966 118),Z5662,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2835,Z6949,Z2835,Z2835⟩⟩,⟨⟨Z281,(R (R Z4211 u15 15) u79 79),Z281,Z281⟩,⟨Z1382,(R (R Z5211 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2235,(R (R Z6028 u64 64) u128 128),Z2235,Z2235⟩,⟨Z3009,Z7119,Z3009,Z3009⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4527,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1484 93),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),(R Z6480 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3259 u128 128),Z7321,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z980,(R (R (R Z4777 u15 15) u72 72) u79 79),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5405 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),Z6770,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,(R Z7572 u24 24),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5069 u15 15) u79 79),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2034,(R Z5795 u103 103),Z2034,Z2034⟩,⟨Z2876,Z6986,Z2876,Z2876⟩⟩,⟨⟨Z323,(R (R Z4238 u15 15) u79 79),Z323,Z323⟩,⟨Z1403,(R (R Z5229 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6190,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3043,(R (R Z7151 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4616,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5306 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,Z7360,Z3372,Z3372⟩⟩,⟨⟨Z1009,(R (R Z4796 u72 72) u84 84),Z1009,Z1009⟩,⟨Z1756,(R Z5482 u103 103),Z1756,Z1756⟩,⟨(R u100 Z2671 100),(R Z6818 u24 24),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3647,Z7608,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4032 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1323,Z5116,Z1323,Z1323⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5834 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2956,Z7055,Z2956,Z2956⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4286 u84 84),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u12 Z1419 12),(R (R Z5246 u15 15) u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2321 109),Z6272,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u44 Z3072 44),Z7211,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 Z819 80),Z4660,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1534 93),(R Z5346 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),Z6714,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3455,Z7490,Z3455,Z3455⟩⟩,⟨⟨(R (R Z1119 u24 24) u54 54),(R Z4824 u72 72),(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,⟨(R u100 Z1854 100),Z5554,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u118 Z2772 118),Z6854,(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3733,(R Z7665 u24 24),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,Z7728,(R u65 Z21 65)⟩,⟨(R Z1171 u24 24),(R Z4872 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1945 u54 54),Z5603,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2801,Z6915,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4192 u15 15) u79 79) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1354,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1354,Z1354⟩,⟨(R Z2186 u108 108),(R Z5982 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2991,Z7098,Z2991,Z2991⟩⟩,⟨⟨Z504,Z4463,Z504,Z504⟩,⟨(R Z1462 u76 76),(R (R Z5278 u15 15) u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2358 109),Z6406,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3182 u54 54) u64 64),(R (R Z7289 u64 64) u128 128),(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨Z929,(R Z4761 u72 72),Z929,Z929⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5390 u84 84) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2588 49),Z6750,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3543,Z7536,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R (R Z7814 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1194,(R Z4903 u72 72),Z1194,Z1194⟩,⟨Z1983,Z5699,Z1983,Z1983⟩,⟨(R Z2839 u103 103),Z6956,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z291,(R (R Z4220 u15 15) u79 79),Z291,Z291⟩,⟨Z1388,(R (R Z5216 u15 15) u79 79),Z1388,Z1388⟩,⟨(R Z2239 u108 108),(R Z6056 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3028,Z7125,Z3028,Z3028⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4543,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1488 93),(R (R Z5294 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3317,(R (R Z7331 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4781 u15 15) u72 72) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5410 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2646,Z6793,Z2646,Z2646⟩,⟨Z3617,Z7579,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3988 u72 72) u84 84),Z88,Z88⟩,⟨Z1254,(R Z5073 u84 84),Z1254,Z1254⟩,⟨Z2044,Z5802,Z2044,Z2044⟩,⟨Z2885,Z7001,Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4243 u15 15) u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1407,(R (R Z5233 u15 15) u79 79),Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z6212,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3047,(R (R Z7169 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4627 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5310 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),(R (R Z6625 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3384,Z7367,Z3384,Z3384⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4800 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1788 u36 36),Z5494,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6825 u24 24),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3675,(R (R Z7632 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4042 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1330,Z5132,Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z5844,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,Z7060,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),(R Z4310 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1423 12),(R (R Z5251 u15 15) u79 79),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2325 109),(R (R Z6290 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3093,Z7223,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4671,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),(R Z5352 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6719 u24 24),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3489,(R Z7501 u24 24),Z3489,Z3489⟩⟩,⟨⟨(R u118 Z1125 118),(R Z4835 u72 72),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u100 Z1863 100),(R Z5561 u103 103),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u118 Z2776 118),(R (R Z6873 u64 64) u128 128),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3741,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,Z7739,(R u65 Z25 65)⟩,⟨Z1178,(R (R Z4876 u72 72) u103 103),Z1178,Z1178⟩,⟨(R Z1949 u54 54),Z5632,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2815,(R Z6920 u24 24),Z2815,Z2815⟩⟩,⟨⟨Z250,(R (R Z4198 u15 15) u79 79),Z250,Z250⟩,⟨Z1358,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1358,Z1358⟩,⟨(R u44 Z2198 44),Z5996,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2995,Z7105,Z2995,Z2995⟩⟩,⟨⟨(R Z508 u76 76),Z4490,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5282 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2362 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3232 u64 64),Z7310,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1640 80),(R (R Z5396 u84 84) u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2602 113),Z6756,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3568,Z7553,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R (R Z7850 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1198,(R (R Z5060 u15 15) u79 79),Z1198,Z1198⟩,⟨Z1996,(R Z5717 u103 103),Z1996,Z1996⟩,⟨(R (R (R Z2864 u24 24) u54 54) u64 64),Z6962,(R (R (R Z2864 u24 24) u54 54) u64 64),(R (R (R Z2864 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4226 u15 15) u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1392,(R (R Z5220 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u44 (R u12 Z2246 12) 44),(R (R Z6166 u64 64) u128 128),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3032,Z7137,Z3032,Z3032⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4592 u103 103),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1492 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6512,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3326,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z992,(R (R Z4785 u72 72) u84 84),Z992,Z992⟩,⟨(R Z1735 u36 36),Z5430,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2653 u36 36),(R (R Z6805 u64 64) u128 128),(R Z2653 u36 36),(R Z2653 u36 36)⟩,⟨Z3632,Z7586,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4008 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),Z5091,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u36 36),Z5808,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2921 113),Z7024,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4250 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1411,(R (R Z5238 u15 15) u79 79),Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z6224,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,Z7177,Z3051,Z3051⟩⟩,⟨⟨(R Z694 u16 16),(R Z4639 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5322 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2515 113),Z6694,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3395,Z7375,Z3395,Z3395⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4810 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1801 100),Z5516,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2726 113),Z6831,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3682,(R Z7639 u24 24),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4124 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1337,Z5164,Z1337,Z1337⟩,⟨Z2136,Z5854,Z2136,Z2136⟩,⟨Z2976,(R (R Z7067 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z455,Z4334,Z455,Z455⟩,⟨(R u12 Z1427 12),(R (R Z5255 u15 15) u79 79),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2330 45),(R Z6353 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3102 u108 108),(R (R (R Z7237 u24 24) u64 64) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4691,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5358 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6729,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3501,Z7513,Z3501,Z3501⟩⟩,⟨⟨Z1132,(R Z4842 u72 72),Z1132,Z1132⟩,⟨(R (R u100 Z1868 100) u108 108),Z5576,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u118 Z2780 118),Z6885,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3761,(R (R Z7696 u64 64) u128 128),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,Z7774,(R u65 Z29 65)⟩,⟨Z1182,(R (R Z4881 u72 72) u103 103),Z1182,Z1182⟩,⟨Z1957,Z5643,Z1957,Z1957⟩,⟨Z2822,(R (R Z6931 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z263,(R (R Z4203 u15 15) u79 79),Z263,Z263⟩,⟨Z1369,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1369,Z1369⟩,⟨Z2229,Z6008,Z2229,Z2229⟩,⟨Z2999,(R Z7110 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z516 12),Z4518,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1474 29),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,(R Z6452 u24 24),Z2382,Z2382⟩,⟨Z3237,Z7317,Z3237,Z3237⟩⟩,⟨⟨Z959,(R (R (R Z4772 u15 15) u72 72) u79 79),Z959,Z959⟩,⟨(R Z1654 u128 128),(R Z5401 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2612 113),Z6765,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3589,(R Z7567 u24 24),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1231,(R (R (R Z5065 u15 15) u79 79) u103 103),Z1231,Z1231⟩,⟨Z2001,(R Z5789 u103 103),Z2001,Z2001⟩,⟨(R u118 Z2869 118),(R Z6976 u24 24),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z300,(R (R Z4232 u15 15) u79 79),Z300,Z300⟩,⟨Z1396,(R (R Z5224 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u44 Z2254 44),Z6178,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3037,(R (R Z7144 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z579 12),Z4604,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1496 93),(R (R Z5302 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,Z7349,Z3351,Z3351⟩⟩,⟨⟨Z999,(R (R Z4790 u72 72) u84 84),Z999,Z999⟩,⟨(R u100 Z1751 100),Z5475,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2662 100),Z6810,(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3639,Z7601,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4020 u72 72) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,Z5106,Z1307,Z1307⟩,⟨(R u100 Z2067 100),(R Z5824 u103 103),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u113 Z2934 113),(R Z7041 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z366,(R Z4262 u84 84),Z366,Z366⟩,⟨Z1415,(R (R Z5242 u15 15) u79 79),Z1415,Z1415⟩,⟨(R u109 Z2317 109),Z6250,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3060 44),Z7204,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 Z709 80),Z4651,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1530 93),(R Z5340 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3434,Z7395,Z3434,Z3434⟩⟩,⟨⟨Z1101,(R (R Z4818 u72 72) u103 103),Z1101,Z1101⟩,⟨(R u100 Z1847 100),Z5530,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u118 Z2768 118),Z6837,(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3690,(R Z7652 u24 24),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4146,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1344,Z5179,Z1344,Z1344⟩,⟨(R u44 Z2151 44),Z5954,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2983,Z7085,Z2983,Z2983⟩⟩,⟨⟨(R u12 Z472 12),Z4426,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1431,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1431,Z1431⟩,⟨(R u45 Z2334 45),Z6360,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7256 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z894,Z4723,Z894,Z894⟩,⟨(R u93 Z1583 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),(R Z6736 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3528,(R (R Z7521 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R u118 Z1137 118),(R Z4850 u72 72),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u45 Z1873 45),Z5581,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u118 Z2784 118),Z6890,(R u118 Z2784 118),(R u118 Z2784 118)⟩,⟨Z3767,Z7703,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R (R Z7711 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1167,(R Z4858 u72 72),Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z5592,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2795,(R (R Z6900 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z226 65),Z4164,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1349,(R (R (R Z5195 u15 15) u79 79) u84 84),Z1349,Z1349⟩,⟨(R Z2183 u108 108),Z5976,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2988,(R (R Z7094 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z495,Z4444,Z495,Z495⟩,⟨Z1446,(R (R Z5266 u15 15) u79 79),Z1446,Z1446⟩,⟨(R u45 Z2339 45),(R (R Z6400 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,(R (R Z7271 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z908,(R Z4756 u72 72),Z908,Z908⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5384 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2578 49),Z6746,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3536,(R (R Z7530 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3873,(R (R Z7796 u64 64) u128 128),Z35⟩,⟨Z1190,(R Z4888 u72 72),Z1190,Z1190⟩,⟨(R u118 Z1967 118),(R Z5680 u103 103),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R Z2836 u103 103),Z6950,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z282,(R (R Z4212 u15 15) u79 79),Z282,Z282⟩,⟨Z1383,(R (R Z5213 u15 15) u79 79),Z1383,Z1383⟩,⟨(R Z2236 u108 108),Z6030,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,Z7120,Z3018,Z3018⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4531,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1485 93),(R (R (R Z5291 u15 15) u79 79) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),(R Z6484 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3260 u128 128),Z7323,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z981,(R (R (R Z4778 u15 15) u72 72) u79 79),Z981,Z981⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5407 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2617 113),Z6771,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,(R Z7574 u24 24),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3983 u15 15) u72 72) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1251 u72 72),(R (R Z5070 u15 15) u79 79),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2038,Z5796,Z2038,Z2038⟩,⟨(R u118 Z2878 118),Z6989,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R Z325 u15 15),(R (R Z4239 u15 15) u79 79),(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1404,(R (R Z5230 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u45 Z2297 45),Z6192,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,Z7160,Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4619,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z5307 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,(R (R Z7361 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z1042,(R (R Z4797 u72 72) u84 84),Z1042,Z1042⟩,⟨Z1763,(R Z5483 u103 103),Z1763,Z1763⟩,⟨(R Z2676 u84 84),(R Z6820 u24 24),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3649,(R (R Z7611 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4035 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,Z5121,Z1327,Z1327⟩,⟨Z2083,(R Z5836 u103 103),Z2083,Z2083⟩,⟨Z2958,(R Z7056 u24 24),Z2958,Z2958⟩⟩,⟨⟨Z406,(R Z4288 u84 84),Z406,Z406⟩,⟨Z1420,(R (R Z5247 u15 15) u79 79),Z1420,Z1420⟩,⟨(R u109 Z2322 109),Z6278,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,Z7213,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4663,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1535 93),(R Z5347 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),Z6715,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3456,Z7491,Z3456,Z3456⟩⟩,⟨⟨(R (R Z1121 u24 24) u54 54),(R Z4825 u72 72),(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,⟨(R u100 Z1856 100),Z5558,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u118 Z2773 118),Z6857,(R u118 Z2773 118),(R u118 Z2773 118)⟩,⟨Z3735,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R (R Z7729 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z1172 u24 24),(R Z4873 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1946,Z5605,Z1946,Z1946⟩,⟨Z2804,(R (R Z6916 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4194 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1355,(R (R (R (R Z5200 u15 15) u79 79) u84 84) u103 103),Z1355,Z1355⟩,⟨(R Z2188 u108 108),(R Z5984 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2992,Z7099,Z2992,Z2992⟩⟩,⟨⟨Z505,Z4470,Z505,Z505⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5279 u15 15) u79 79),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2359 109),Z6408,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u118 Z3202 118),(R (R Z7291 u64 64) u128 128),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4765 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5391 u84 84) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2589 49),Z6751,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3563,Z7537,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R (R Z7816 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1195,(R (R (R Z5057 u15 15) u79 79) u84 84),Z1195,Z1195⟩,⟨Z1984,Z5701,Z1984,Z1984⟩,⟨Z2840,Z6957,Z2840,Z2840⟩⟩,⟨⟨Z292,(R (R (R Z4222 u15 15) u79 79) u103 103),Z292,Z292⟩,⟨Z1389,(R (R Z5217 u15 15) u79 79),Z1389,Z1389⟩,⟨(R Z2240 u108 108),Z6070,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3029,Z7126,Z3029,Z3029⟩⟩,⟨⟨(R Z564 u79 79),Z4546,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1489 93),(R (R Z5295 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3319,(R Z7332 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4782 u15 15) u72 72) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,(R Z5415 u84 84),Z1712,Z1712⟩,⟨(R Z2649 u36 36),(R Z6794 u24 24),(R Z2649 u36 36),(R Z2649 u36 36)⟩,⟨Z3618,Z7580,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3998 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R Z5077 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,Z5804,Z2045,Z2045⟩,⟨(R Z2891 u128 128),Z7003,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4246 u15 15) u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1408,(R (R Z5234 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u45 Z2305 45),Z6217,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3048,(R (R Z7171 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨Z671,(R Z4628 u103 103),Z671,Z671⟩,⟨(R u29 Z1507 29),(R (R Z5311 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3385,(R (R Z7369 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4801 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1789 u36 36),Z5495,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6827 u24 24),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z3677,(R Z7634 u24 24),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4047 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1333,Z5159,Z1333,Z1333⟩,⟨(R u109 Z2121 109),Z5847,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2970,Z7062,Z2970,Z2970⟩⟩,⟨⟨(R u65 Z441 65),Z4319,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1424,(R (R Z5252 u15 15) u79 79),Z1424,Z1424⟩,⟨(R u109 Z2326 109),(R (R Z6291 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7226 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4679,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5354 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),Z6720,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R Z7506 u24 24),Z3495,Z3495⟩⟩,⟨⟨Z1127,(R Z4836 u72 72),Z1127,Z1127⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5563 u103 103),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u118 Z2777 118),(R (R Z6880 u64 64) u128 128),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3756,(R (R (R Z7686 u24 24) u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3843,(R (R Z7747 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1179,(R (R Z4877 u72 72) u103 103),Z1179,Z1179⟩,⟨(R Z1950 u54 54),Z5637,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2817,Z6921,Z2817,Z2817⟩⟩,⟨⟨Z256,(R (R Z4199 u15 15) u79 79),Z256,Z256⟩,⟨Z1359,(R (R (R Z5204 u15 15) u79 79) u84 84),Z1359,Z1359⟩,⟨(R u44 Z2199 44),Z5998,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2996,(R (R Z7106 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R Z509 u76 76),Z4502,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1470 29),(R (R Z5283 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2363 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3233 u64 64),Z7311,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z934,(R (R (R Z4769 u15 15) u72 72) u79 79),Z934,Z934⟩,⟨(R u80 Z1644 80),(R Z5397 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2603 113),Z6760,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3572,(R (R Z7556 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1199,(R (R Z5061 u15 15) u79 79),Z1199,Z1199⟩,⟨Z1998,(R Z5729 u103 103),Z1998,Z1998⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6971 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4227 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1393,(R (R Z5221 u15 15) u79 79),Z1393,Z1393⟩,⟨(R u44 Z2248 44),(R (R Z6168 u64 64) u128 128),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3033,Z7139,Z3033,Z3033⟩⟩,⟨⟨(R u12 Z573 12),Z4595,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1493 93),(R (R Z5299 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2470 80),Z6518,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3335,Z7344,Z3335,Z3335⟩⟩,⟨⟨Z993,(R (R Z4786 u72 72) u84 84),Z993,Z993⟩,⟨(R Z1736 u36 36),Z5438,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2654 u36 36),(R Z6806 u24 24),(R Z2654 u36 36),(R Z2654 u36 36)⟩,⟨Z3633,(R (R Z7587 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4015 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),Z5096,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2052 u36 36),Z5809,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u113 Z2927 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z354,(R (R Z4251 u15 15) u79 79),Z354,Z354⟩,⟨Z1412,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3052,Z7180,Z3052,Z3052⟩⟩,⟨⟨(R Z695 u16 16),(R Z4640 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5331 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),(R (R Z6697 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3397,(R (R Z7376 u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4811 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1811,Z5521,Z1811,Z1811⟩,⟨(R u118 Z2762 118),Z6833,(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3684,(R Z7641 u24 24),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,(R Z4126 u84 84),Z139,Z139⟩,⟨Z1341,(R Z5168 u103 103),Z1341,Z1341⟩,⟨(R u44 Z2138 44),Z5857,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2978,Z7082,Z2978,Z2978⟩⟩,⟨⟨Z459,Z4398,Z459,Z459⟩,⟨Z1428,(R (R Z5256 u15 15) u79 79),Z1428,Z1428⟩,⟨(R u45 Z2331 45),(R Z6354 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7240,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4700,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5360 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z6730 u64 64) u128 128),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3505,Z7516,Z3505,Z3505⟩⟩,⟨⟨Z1133,(R Z4846 u72 72),Z1133,Z1133⟩,⟨(R (R u100 Z1869 100) u108 108),Z5577,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u118 Z2781 118),Z6887,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3762,Z7697,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3855,(R (R Z7775 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1183,(R (R Z4882 u72 72) u103 103),Z1183,Z1183⟩,⟨(R u118 Z1960 118),Z5644,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2828,Z6946,Z2828,Z2828⟩⟩,⟨⟨Z267,(R (R Z4206 u15 15) u79 79),Z267,Z267⟩,⟨Z1370,(R (R Z5208 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2231,Z6016,Z2231,Z2231⟩,⟨Z3000,(R Z7112 u24 24),Z3000,Z3000⟩⟩,⟨⟨(R u12 Z522 12),Z4519,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1475 29),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),(R Z6456 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3254,Z7318,Z3254,Z3254⟩⟩,⟨⟨Z960,(R (R (R Z4773 u15 15) u72 72) u79 79),Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5402 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2613 113),Z6766,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3591,(R Z7568 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1236,(R (R Z5066 u15 15) u79 79),Z1236,Z1236⟩,⟨Z2030,(R Z5790 u103 103),Z2030,Z2030⟩,⟨(R u118 Z2870 118),(R Z6978 u24 24),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z310,(R (R Z4234 u15 15) u79 79),Z310,Z310⟩,⟨Z1400,(R (R Z5226 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6180,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3038,Z7146,Z3038,Z3038⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4607,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1497 93),(R (R Z5303 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2491 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3352,Z7351,Z3352,Z3352⟩⟩,⟨⟨Z1003,(R (R (R Z4791 u72 72) u84 84) u103 103),Z1003,Z1003⟩,⟨(R u100 Z1752 100),Z5478,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2665,Z6812,Z2665,Z2665⟩,⟨Z3642,Z7603,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4023 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1316,(R Z5107 u103 103),Z1316,Z1316⟩,⟨(R u100 Z2068 100),(R Z5827 u103 103),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u113 Z2939 113),Z7049,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4266 u84 84),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u12 Z1416 12),(R (R Z5243 u15 15) u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2318 109),Z6252,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3062 44),Z7205,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 Z711 80),Z4652,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1531 93),(R Z5341 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3451,(R (R Z7396 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4819 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u100 Z1848 100),Z5531,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u118 Z2769 118),(R (R Z6838 u64 64) u128 128),(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3691,(R Z7654 u24 24),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4148,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1345,Z5183,Z1345,Z1345⟩,⟨(R u44 Z2152 44),Z5958,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2984,Z7086,Z2984,Z2984⟩⟩,⟨⟨(R u12 Z475 12),Z4427,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1432 12),(R (R Z5261 u15 15) u79 79),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2335 45),Z6378,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7257,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z897,Z4727,Z897,Z897⟩,⟨(R u93 Z1590 93),(R Z5368 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),Z6737,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3530,Z7522,Z3530,Z3530⟩⟩,⟨⟨(R u118 Z1140 118),(R (R Z4851 u72 72) u103 103),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u45 Z1880 45),Z5584,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u118 Z2785 118),Z6891,(R u118 Z2785 118),(R u118 Z2785 118)⟩,⟨Z3773,(R (R Z7704 u64 64) u128 128),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7720,(R u65 Z19 65)⟩,⟨(R Z1169 u24 24),(R (R Z4868 u72 72) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨Z2796,Z6903,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z227 65),Z4182,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1350,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1350,Z1350⟩,⟨(R Z2184 u108 108),Z5978,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2989,(R Z7095 u24 24),Z2989,Z2989⟩⟩,⟨⟨Z502,Z4452,Z502,Z502⟩,⟨Z1452,(R (R Z5267 u15 15) u79 79),Z1452,Z1452⟩,⟨(R u109 Z2356 109),(R Z6402 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3180 u54 54) u64 64),(R (R Z7282 u64 64) u128 128),(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨Z926,(R Z4757 u72 72),Z926,Z926⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5386 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2579 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3538,Z7533,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,Z7806,(R u1 Z36 1)⟩,⟨Z1192,(R Z4901 u72 72),Z1192,Z1192⟩,⟨(R u118 Z1969 118),Z5694,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2837 u103 103),Z6953,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z283,(R (R Z4218 u15 15) u79 79),Z283,Z283⟩,⟨Z1384,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1384,Z1384⟩,⟨(R Z2237 u108 108),Z6046,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3023,Z7122,Z3023,Z3023⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4538,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1486 93),(R (R Z5292 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2396 45),(R Z6488 u24 24),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3261 u128 128),Z7326,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4779 u15 15) u72 72) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5408 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2626,Z6777,Z2626,Z2626⟩,⟨Z3615,(R Z7576 u24 24),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3984 u15 15) u72 72) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5071 u15 15) u79 79),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2039,Z5799,Z2039,Z2039⟩,⟨(R u118 Z2879 118),(R (R Z6991 u64 64) u128 128),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z326 u15 15),(R (R Z4240 u15 15) u79 79),(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1405,(R (R Z5231 u15 15) u79 79),Z1405,Z1405⟩,⟨(R u45 Z2299 45),Z6196,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3045,(R (R Z7162 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4623 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),(R (R Z5308 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,Z7362,Z3375,Z3375⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4798 u72 72) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z5489,Z1765,Z1765⟩,⟨Z2681,(R Z6821 u24 24),Z2681,Z2681⟩,⟨Z3651,(R (R Z7622 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4039 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1328,Z5123,Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z5838,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2959,Z7057,Z2959,Z2959⟩⟩,⟨⟨(R u1 Z408 1),(R Z4298 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1421 12),(R (R Z5249 u15 15) u79 79),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2323 109),Z6284,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3082,(R (R Z7214 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4664,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1536 93),(R Z5349 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2531 49),Z6717,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3458,Z7492,Z3458,Z3458⟩⟩,⟨⟨Z1122,(R Z4826 u72 72),Z1122,Z1122⟩,⟨(R u100 Z1857 100),(R Z5559 u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u118 Z2774 118),Z6861,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3738,(R Z7674 u24 24),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R (R Z7731 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1175,(R Z4874 u72 72),Z1175,Z1175⟩,⟨(R Z1947 u54 54),(R Z5626 u103 103),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2807,Z6918,Z2807,Z2807⟩⟩,⟨⟨Z244,(R (R Z4195 u15 15) u79 79),Z244,Z244⟩,⟨Z1356,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1356,Z1356⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨Z2993,Z7101,Z2993,Z2993⟩⟩,⟨⟨(R Z506 u76 76),Z4478,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5280 u15 15) u79 79),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2360 109),Z6426,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3207 u128 128),Z7307,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4766 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5392 u84 84) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2590 49),(R Z6752 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3564,(R (R Z7538 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R (R Z7817 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1196,(R (R Z5058 u15 15) u79 79),Z1196,Z1196⟩,⟨Z1986,Z5702,Z1986,Z1986⟩,⟨Z2846,(R (R Z6958 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z293,(R (R (R Z4223 u15 15) u79 79) u103 103),Z293,Z293⟩,⟨Z1390,(R (R Z5218 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2241,(R (R Z6098 u64 64) u128 128),Z2241,Z2241⟩,⟨Z3030,(R (R Z7127 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u12 Z567 12),Z4547,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1490 93),(R (R Z5296 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6500,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3320,(R Z7335 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z988,(R (R (R Z4783 u15 15) u72 72) u79 79),Z988,Z988⟩,⟨(R Z1733 u36 36),(R Z5416 u84 84),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2651 u36 36),Z6795,(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3619,Z7584,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3999 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),(R Z5079 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,Z5806,Z2046,Z2046⟩,⟨Z2893,Z7014,Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4247 u15 15) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1409,(R (R Z5235 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u45 Z2310 45),Z6218,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3049,Z7174,Z3049,Z3049⟩⟩,⟨⟨(R Z692 u16 16),(R Z4632 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5312 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3390,Z7371,Z3390,Z3390⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4802 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1799 100),Z5496,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2719 113),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3679,(R Z7635 u24 24),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4122 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1335,Z5162,Z1335,Z1335⟩,⟨(R u109 Z2122 109),Z5848,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2973,Z7064,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1425 12),(R (R Z5253 u15 15) u79 79),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2328 109),(R (R Z6292 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3100 u128 128),(R Z7227 u24 24),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4684,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z5355 u84 84) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2551 113),Z6725,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u118 Z1128 118),(R Z4837 u72 72),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5570,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u118 Z2778 118),(R (R Z6883 u64 64) u128 128),(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3758,(R (R (R Z7687 u24 24) u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R (R Z7767 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1180,(R (R Z4879 u72 72) u103 103),Z1180,Z1180⟩,⟨(R u118 Z1953 118),Z5638,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2818,Z6924,Z2818,Z2818⟩⟩,⟨⟨Z261,(R (R Z4200 u15 15) u79 79),Z261,Z261⟩,⟨Z1360,(R (R (R Z5205 u15 15) u79 79) u84 84),Z1360,Z1360⟩,⟨Z2203,Z6000,Z2203,Z2203⟩,⟨Z2997,(R Z7107 u24 24),Z2997,Z2997⟩⟩,⟨⟨(R Z511 u76 76),Z4507,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z5284 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2364 109),(R Z6449 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3234 u64 64),Z7314,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z936,(R (R (R Z4770 u15 15) u72 72) u79 79),Z936,Z936⟩,⟨(R u80 Z1646 80),(R Z5398 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2604 113),Z6761,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3574,Z7562,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,(R (R Z5062 u15 15) u79 79),Z1200,Z1200⟩,⟨Z1999,Z5743,Z1999,Z1999⟩,⟨(R (R (R Z2866 u24 24) u54 54) u64 64),(R Z6973 u24 24),(R (R (R Z2866 u24 24) u54 54) u64 64),(R (R (R Z2866 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4230 u15 15) u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1394,(R (R Z5222 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6170,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3034,Z7141,Z3034,Z3034⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4596,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1494 93),(R (R Z5300 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2476 80),Z6524,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3337,Z7345,Z3337,Z3337⟩⟩,⟨⟨Z997,(R (R Z4787 u72 72) u84 84),Z997,Z997⟩,⟨(R u100 Z1749 100),Z5449,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2659,Z6807,Z2659,Z2659⟩,⟨Z3635,Z7597,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4016 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),Z5099,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2055 u36 36),(R Z5821 u103 103),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2928 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z357,(R (R Z4252 u15 15) u79 79),Z357,Z357⟩,⟨Z1413,(R (R Z5240 u15 15) u79 79),Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z6238,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3054,(R (R Z7187 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z696,(R Z4647 u103 103),Z696,Z696⟩,⟨(R u93 Z1528 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3399,(R (R Z7387 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z1091,(R Z4812 u72 72),Z1091,Z1091⟩,⟨(R Z1817 u103 103),Z5523,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u118 Z2763 118),Z6835,(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3688,(R (R (R Z7642 u24 24) u64 64) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,⟨Z1342,(R Z5171 u103 103),Z1342,Z1342⟩,⟨Z2144,Z5859,Z2144,Z2144⟩,⟨Z2979,(R Z7083 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z462 12),Z4418,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u12 Z1429 12),(R (R Z5257 u15 15) u79 79),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2332 45),(R Z6356 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7245,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4711,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5362 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6734,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3506,Z7518,Z3506,Z3506⟩⟩,⟨⟨(R u118 Z1134 118),(R Z4847 u72 72),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5578,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u118 Z2782 118),Z6888,(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3763,Z7699,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R (R Z7786 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1184,(R Z4885 u72 72),Z1184,Z1184⟩,⟨(R u118 Z1962 118),Z5654,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2831,(R Z6947 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z269,(R (R Z4208 u15 15) u79 79),Z269,Z269⟩,⟨Z1375,(R (R Z5209 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2232,Z6020,Z2232,Z2232⟩,⟨Z3005,(R Z7114 u24 24),Z3005,Z3005⟩⟩,⟨⟨Z554,Z4520,Z554,Z554⟩,⟨(R u29 Z1477 29),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2384 45),(R Z6470 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3255,(R (R Z7319 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z962,(R (R (R Z4775 u15 15) u72 72) u79 79),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5403 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6767 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3594,(R Z7569 u24 24),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1242,(R (R Z5067 u15 15) u79 79),Z1242,Z1242⟩,⟨Z2032,(R Z5791 u103 103),Z2032,Z2032⟩,⟨Z2872,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4235 u15 15) u79 79),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1401,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1401,Z1401⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6182,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3041,Z7148,Z3041,Z3041⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4611,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1499 93),(R (R Z5304 u15 15) u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z6554,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,(R (R Z7352 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z1004,(R (R Z4792 u72 72) u84 84),Z1004,Z1004⟩,⟨(R u100 Z1753 100),Z5480,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2666 100),Z6814,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3644,(R (R Z7604 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4024 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1321,Z5111,Z1321,Z1321⟩,⟨Z2070,(R Z5828 u103 103),Z2070,Z2070⟩,⟨Z2942,Z7050,Z2942,Z2942⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4270 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1417,(R (R Z5244 u15 15) u79 79),Z1417,Z1417⟩,⟨(R u109 Z2319 109),Z6256,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u44 Z3066 44),Z7206,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z712 80),Z4656,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1532 93),(R Z5343 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),(R (R Z6712 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R (R Z7397 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1117 u24 24) u54 54),(R Z4822 u72 72),(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,⟨(R u100 Z1850 100),Z5541,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u118 Z2770 118),Z6846,(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3726,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4154,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1346,Z5189,Z1346,Z1346⟩,⟨Z2156,Z5962,Z2156,Z2156⟩,⟨Z2985,Z7089,Z2985,Z2985⟩⟩,⟨⟨Z478,Z4435,Z478,Z478⟩,⟨(R u12 Z1433 12),(R (R Z5262 u15 15) u79 79),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 Z2336 45),Z6386,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7261,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z898,Z4731,Z898,Z898⟩,⟨(R u93 Z1592 93),(R Z5370 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,Z6740,Z2575,Z2575⟩,⟨Z3531,Z7525,Z3531,Z3531⟩⟩,⟨⟨Z1142,(R Z4852 u72 72),Z1142,Z1142⟩,⟨(R u109 Z1905 109),Z5585,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u118 Z2786 118),Z6892,(R u118 Z2786 118),(R u118 Z2786 118)⟩,⟨Z3793,Z7706,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R (R Z7722 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z1170 u24 24),(R Z4869 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,Z5595,Z1937,Z1937⟩,⟨Z2797,(R Z6905 u24 24),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4190 u15 15) u79 79) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,(R (R (R Z5197 u15 15) u79 79) u84 84),Z1353,Z1353⟩,⟨(R Z2185 u108 108),Z5980,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2990,Z7096,Z2990,Z2990⟩⟩,⟨⟨Z503,Z4455,Z503,Z503⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z5277 u15 15) u79 79) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2357 109),(R Z6404 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),Z7287,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z927,(R (R Z4760 u72 72) u103 103),Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5388 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2587 49),Z6748,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3540,Z7535,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R (R Z7807 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1193,(R Z4902 u72 72),Z1193,Z1193⟩,⟨Z1972,Z5695,Z1972,Z1972⟩,⟨(R Z2838 u103 103),Z6955,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z290,(R (R Z4219 u15 15) u79 79),Z290,Z290⟩,⟨Z1385,(R (R Z5215 u15 15) u79 79),Z1385,Z1385⟩,⟨(R Z2238 u108 108),Z6048,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3026,Z7124,Z3026,Z3026⟩⟩,⟨⟨(R Z562 u76 76),Z4542,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5293 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,Z7328,Z3263,Z3263⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4780 u15 15) u72 72) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5409 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2628,(R (R Z6778 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3616,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3986 u72 72) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5072 u15 15) u79 79),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2040,Z5800,Z2040,Z2040⟩,⟨(R u118 Z2882 118),(R (R Z7000 u64 64) u128 128),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4242 u15 15) u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1406,(R (R Z5232 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u45 Z2301 45),Z6210,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3046,Z7168,Z3046,Z3046⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4624 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5309 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,Z7366,Z3382,Z3382⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4799 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1787 u36 36),Z5493,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6823 u24 24),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3672,(R (R Z7629 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4040 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1329,Z5129,Z1329,Z1329⟩,⟨(R u109 Z2115 109),Z5840,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2962,Z7059,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z434 65),(R Z4306 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1422,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1422,Z1422⟩,⟨(R u109 Z2324 109),(R (R Z6289 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3087,(R Z7215 u24 24),Z3087,Z3087⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4668,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨Z1553,(R Z5350 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2532 49),Z6718,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,(R (R Z7500 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z1124,(R Z4831 u72 72),Z1124,Z1124⟩,⟨(R u100 Z1860 100),(R Z5560 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u118 Z2775 118),(R (R Z6862 u64 64) u128 128),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3739,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R (R Z7732 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1177,(R Z4875 u72 72),Z1177,Z1177⟩,⟨(R Z1948 u54 54),(R Z5627 u103 103),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2810,Z6919,Z2810,Z2810⟩⟩,⟨⟨Z247,(R (R Z4196 u15 15) u79 79),Z247,Z247⟩,⟨Z1357,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1357,Z1357⟩,⟨(R u44 Z2197 44),Z5992,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2994,Z7103,Z2994,Z2994⟩⟩,⟨⟨(R Z507 u76 76),Z4479,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5281 u15 15) u79 79),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2361 109),Z6434,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,Z7309,Z3211,Z3211⟩⟩,⟨⟨(R Z932 u84 84),(R Z4767 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1638 80),(R (R Z5393 u84 84) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2591 49),Z6753,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3566,(R (R Z7545 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R (R Z7842 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1197,(R (R Z5059 u15 15) u79 79),Z1197,Z1197⟩,⟨Z1987,Z5704,Z1987,Z1987⟩,⟨(R (R Z2863 u24 24) u54 54),(R Z6959 u24 24),(R (R Z2863 u24 24) u54 54),(R (R Z2863 u24 24) u54 54)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4224 u15 15) u79 79) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1391,(R (R Z5219 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u44 Z2245 44),Z6138,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3031,Z7129,Z3031,Z3031⟩⟩,⟨⟨(R u12 Z568 12),(R Z4591 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1491 93),(R (R Z5297 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z6510,Z2435,Z2435⟩,⟨Z3325,(R Z7341 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z991,(R (R Z4784 u72 72) u84 84),Z991,Z991⟩,⟨(R Z1734 u36 36),Z5426,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2652 u36 36),Z6802,(R Z2652 u36 36),(R Z2652 u36 36)⟩,⟨Z3620,Z7585,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4007 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R Z5086 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2050,Z5807,Z2050,Z2050⟩,⟨(R u49 Z2895 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4248 u15 15) u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1410,(R (R Z5236 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u45 Z2312 45),Z6219,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3050,(R Z7176 u24 24),Z3050,Z3050⟩⟩,⟨⟨(R Z693 u16 16),(R Z4635 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5318 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),Z6690,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3393,Z7373,Z3393,Z3393⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4805 u72 72) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1800 100),Z5499,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2720 113),Z6830,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3680,(R Z7637 u24 24),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4123 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1336,Z5163,Z1336,Z1336⟩,⟨Z2133,Z5853,Z2133,Z2133⟩,⟨Z2975,Z7066,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1426,(R (R Z5254 u15 15) u79 79),Z1426,Z1426⟩,⟨Z2329,Z6350,Z2329,Z2329⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7235 u24 24),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4687,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5357 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),Z6727,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,Z7512,Z3500,Z3500⟩⟩,⟨⟨(R u118 Z1131 118),(R (R Z4841 u72 72) u103 103),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u100 Z1867 100),Z5573,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u118 Z2779 118),Z6884,(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3759,Z7694,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,Z7770,(R u65 Z28 65)⟩,⟨Z1181,(R (R Z4880 u72 72) u103 103),Z1181,Z1181⟩,⟨(R u118 Z1956 118),Z5640,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2820,Z6926,Z2820,Z2820⟩⟩,⟨⟨Z262,(R (R Z4202 u15 15) u79 79),Z262,Z262⟩,⟨Z1368,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1368,Z1368⟩,⟨Z2209,Z6006,Z2209,Z2209⟩,⟨Z2998,(R Z7109 u24 24),Z2998,Z2998⟩⟩,⟨⟨Z512,Z4510,Z512,Z512⟩,⟨(R u29 Z1473 29),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2365 109),(R Z6451 u24 24),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3235 u64 64),Z7316,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z941,(R (R (R Z4771 u15 15) u72 72) u79 79),Z941,Z941⟩,⟨(R u80 Z1649 80),(R Z5400 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2605 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3575,(R (R Z7565 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1229,(R (R Z5064 u15 15) u79 79),Z1229,Z1229⟩,⟨Z2000,Z5744,Z2000,Z2000⟩,⟨(R u118 Z2867 118),(R Z6974 u24 24),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4231 u15 15) u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1395,(R (R Z5223 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6172,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3035,Z7143,Z3035,Z3035⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4602,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1495 93),(R (R Z5301 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6528,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3339,Z7347,Z3339,Z3339⟩⟩,⟨⟨Z998,(R (R Z4788 u72 72) u84 84),Z998,Z998⟩,⟨(R u100 Z1750 100),Z5459,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u100 Z2660 100),Z6809,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3637,Z7599,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4019 u72 72) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1304,Z5101,Z1304,Z1304⟩,⟨(R Z2056 u36 36),(R Z5823 u103 103),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u113 Z2933 113),Z7039,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z360,(R Z4254 u84 84),Z360,Z360⟩,⟨Z1414,(R (R Z5241 u15 15) u79 79),Z1414,Z1414⟩,⟨(R u109 Z2316 109),(R Z6248 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3055 44),Z7202,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4648 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1529 93),(R Z5335 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2518 113),Z6704,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3433,(R (R Z7394 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z1095,(R Z4814 u72 72),Z1095,Z1095⟩,⟨(R u100 Z1845 100),Z5527,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u118 Z2764 118),Z6836,(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3689,(R (R (R Z7651 u24 24) u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4138,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1343,Z5172,Z1343,Z1343⟩,⟨(R u44 Z2150 44),Z5870,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2982,Z7084,Z2982,Z2982⟩⟩,⟨⟨(R u12 Z471 12),Z4422,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1430 12),(R (R Z5259 u15 15) u79 79),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2333 45),Z6358,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7247 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z883,Z4712,Z883,Z883⟩,⟨(R u93 Z1581 93),(R Z5364 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2556 113),Z6735,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3527,Z7519,Z3527,Z3527⟩⟩,⟨⟨(R u118 Z1136 118),(R Z4848 u72 72),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1871,Z5580,Z1871,Z1871⟩,⟨(R u118 Z2783 118),(R Z6889 u24 24),(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3764,Z7701,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,Z7792,(R u65 Z32 65)⟩,⟨Z1186,(R Z4886 u72 72),Z1186,Z1186⟩,⟨Z1963,Z5660,Z1963,Z1963⟩,⟨(R Z2834 u103 103),Z6948,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z270,(R (R Z4210 u15 15) u79 79),Z270,Z270⟩,⟨Z1380,(R (R Z5210 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2233,(R (R Z6026 u64 64) u128 128),Z2233,Z2233⟩,⟨Z3006,(R (R (R Z7117 u24 24) u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z558,(R Z4522 u103 103),Z558,Z558⟩,⟨(R u29 Z1483 29),(R (R (R Z5289 u15 15) u79 79) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),(R Z6472 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3258 u128 128),(R Z7320 u24 24),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z979,(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5404 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2615 113),Z6768,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3595,(R Z7570 u24 24),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3978 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5068 u15 15) u79 79),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2033,(R Z5792 u103 103),Z2033,Z2033⟩,⟨Z2873,Z6984,Z2873,Z2873⟩⟩,⟨⟨(R Z322 u15 15),(R (R Z4236 u15 15) u79 79),(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1402,(R (R Z5228 u15 15) u79 79),Z1402,Z1402⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6188 u24 24),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3042,Z7150,Z3042,Z3042⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4612,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1501 29),(R (R Z5305 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),Z6560,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,Z7353,Z3359,Z3359⟩⟩,⟨⟨Z1005,(R (R Z4795 u72 72) u84 84),Z1005,Z1005⟩,⟨Z1755,(R Z5481 u103 103),Z1755,Z1755⟩,⟨(R u100 Z2668 100),(R (R Z6817 u64 64) u128 128),(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3645,Z7606,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4030 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1322,Z5114,Z1322,Z1322⟩,⟨(R u100 Z2073 100),(R Z5832 u103 103),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2946,Z7054,Z2946,Z2946⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4284 u84 84) u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1418,(R (R Z5245 u15 15) u79 79),Z1418,Z1418⟩,⟨(R u109 Z2320 109),Z6270,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u44 Z3068 44),Z7209,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z722,Z4659,Z722,Z722⟩,⟨(R u93 Z1533 93),(R Z5345 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2525 49),Z6713,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3454,(R Z7489 u24 24),Z3454,Z3454⟩⟩,⟨⟨(R (R Z1118 u24 24) u54 54),(R Z4823 u72 72),(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,⟨(R u100 Z1851 100),(R Z5551 u103 103),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u118 Z2771 118),Z6852,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3729,(R Z7661 u24 24),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4156,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1347,(R (R (R Z5193 u15 15) u79 79) u84 84),Z1347,Z1347⟩,⟨Z2172,Z5964,Z2172,Z2172⟩,⟨Z2986,Z7091,Z2986,Z2986⟩⟩,⟨⟨Z491,(R Z4439 u103 103),Z491,Z491⟩,⟨Z1440,(R (R Z5264 u15 15) u79 79),Z1440,Z1440⟩,⟨(R u45 Z2337 45),Z6392,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7264 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z906,(R (R (R Z4751 u15 15) u72 72) u79 79),Z906,Z906⟩,⟨(R u93 Z1594 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),Z6742,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3533,Z7528,Z3533,Z3533⟩⟩,⟨⟨Z1148,(R Z4855 u72 72),Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z5586,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6893,Z2787,Z2787⟩,⟨Z3794,Z7708,Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32878 ok32878)
