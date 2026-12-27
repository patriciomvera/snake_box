import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s23118 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597504) (lf 57349) (lf 57349)) (node (lf 35737416622121) (lf 1117002666804314176) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827019) (lf 738668407435853838) (lf 1827019) (lf 1827019)) (lf 9445872513900345131196)) (node (node (lf 1006739467) (lf 918829986595848220) (lf 1006739467) (lf 1006739467)) (node (lf 1007677) (lf 137997836402696) (lf 1007677) (lf 1007677)) (node (lf 16443580645) (lf 1071946878650023972) (lf 16443580645) (lf 16443580645)) (lf 3309863)) (node (node (lf 5838659591) (lf 7527172394363048755240) (lf 5838659591) (lf 5838659591)) (node (lf 1630279) (lf 16844881968) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598604) (lf 118760543928368) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3178857)) (node (node (lf 57727649128487) (lf 7896026214343152943150) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523106831) (lf 639585917098639368) (lf 44535523106831) (lf 44535523106831)) (lf 113039213253971786519593014) (lf 900827139132686376))) (node (node (node (lf 1597579) (lf 112161125564492) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 1144050653250650176) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 936826793187901454) (lf 1826911) (lf 1826911)) (lf 141304291885304)) (node (node (lf 11610988677) (lf 1144014369366392860) (lf 11610988677) (lf 11610988677)) (node (lf 1126004373065187498) (lf 137998104920076) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16040927463) (lf 8560181053094384680996) (lf 16040927463) (lf 16040927463)) (lf 3359035)) (node (node (lf 51129237020685) (lf 1144006672785195048) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259987013) (lf 138004682702958) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654017663206) (lf 1044943977549987910) (lf 139654017663206) (lf 139654017663206)) (lf 3309941)) (node (node (lf 3154485291) (lf 1144009971320078382) (lf 3154485291) (lf 3154485291)) (node (lf 1728595) (lf 936823494652854280) (lf 1728595) (lf 1728595)) (lf 9372063017957968363702) (lf 107213927219244))) (node (node (node (lf 10000343173) (lf 1144031964036055126) (lf 10000343173) (lf 10000343173)) (node (lf 103915996881045) (lf 1144026463994642508) (lf 103915996881045) (lf 103915996881045)) (node (lf 843877) (lf 140747420860436) (lf 843877) (lf 843877)) (lf 3547567)) (node (node (lf 1171591) (lf 117653516173340) (lf 1171591) (lf 1171591)) (node (lf 1564735) (lf 1130517865209397262) (lf 1564735) (lf 1564735)) (node (lf 136904835915977) (lf 12348424230) (lf 136904835915977) (lf 136904835915977)) (lf 3162439)) (node (node (lf 1351843) (lf 810742495222071340) (lf 1351843) (lf 1351843)) (node (lf 128107668971721) (lf 1130534361642156102) (lf 128107668971721) (lf 128107668971721)) (node (lf 68727597867109) (lf 127557845188676) (lf 68727597867109) (lf 68727597867109)) (lf 3383707)) (node (node (lf 59926403915789) (lf 12080119860) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184259220) (lf 8781587002582412951560) (lf 134155184259220) (lf 134155184259220)) (lf 141303956299961) (lf 1135002774548742190))) (node (node (node (lf 10134560903) (lf 92365419511836) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669463) (lf 1117010363385905238) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925283) (lf 90163175014436) (lf 1925283) (lf 1925283)) (lf 3490073)) (node (node (lf 1543675923) (lf 1144050653250650140) (lf 1543675923) (lf 1543675923)) (node (lf 1441187619047702576) (lf 891802894427799588) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040943787) (lf 130856380121126) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 8412526037914533249156) (lf 1116987273641574444) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928820162629) (lf 1130534363923857512) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905641205941) (lf 9076861042636729712710) (lf 136905641205941) (lf 136905641205941)) (lf 10939269148)) (node (node (lf 26941189316623) (lf 918834385984782390) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798001593970114710) (lf 1044912086343532556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445854497302812229816) (lf 1116991674574110772)))) (node (node (node (node (lf 548871) (lf 139648916504640) (lf 548871) (lf 548871)) (node (lf 1466419) (lf 117653516173376) (lf 1466419) (lf 1466419)) (node (lf 2056395) (lf 7674584203072756809742) (lf 2056395) (lf 2056395)) (lf 2089087)) (node (node (lf 11476787339) (lf 11677319196) (lf 11476787339) (lf 11476787339)) (node (lf 417835) (lf 1130512367248523272) (lf 417835) (lf 417835)) (node (lf 16443547813) (lf 101166076166180) (lf 16443547813) (lf 16443547813)) (lf 3309867)) (node (node (lf 12282159239) (lf 109962437656616) (lf 12282159239) (lf 12282159239)) (node (lf 98530627489893313900199942) (lf 138004279394352) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298226494919463764140) (lf 1044949469739221040) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342697)) (node (node (lf 57727112224777) (lf 9371765740242601426990) (lf 57727112224777) (lf 57727112224777)) (node (lf 52232104501263) (lf 7674584199774221926408) (lf 52232104501263) (lf 52232104501263)) (lf 140204444672231) (lf 11275624488))) (node (node (node (lf 1089541) (lf 1117004870861127756) (lf 1089541) (lf 1089541)) (node (lf 11363464594523139899412) (lf 117661166649416) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6376054863) (lf 972891878251429902) (lf 6376054863) (lf 6376054863)) (lf 3162371)) (node (node (lf 918828891447050372) (lf 6442975260) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362575901) (lf 1130517865075179532) (lf 4362575901) (lf 4362575901)) (node (lf 16040911047) (lf 8560226089090658467876) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 10478164998020038606860) (lf 1116985074618466344) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729259986953) (lf 138002668585028) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712696983726) (lf 1108015263054217324) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3424633)) (node (node (lf 15772000427) (lf 9298122879135705120814) (lf 15772000427) (lf 15772000427)) (node (lf 1761491) (lf 140749837500424) (lf 1761491) (lf 1761491)) (lf 9372058511608756486326) (lf 1135001675037114412))) (node (node (node (lf 738671712145571973) (lf 1597536) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 9002857885867424759956) (lf 9372081008709192351820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 106994141370981130044981282) (lf 738672804811276310) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260681)) (node (node (lf 9597722761) (lf 139646433083420) (lf 9597722761) (lf 9597722761)) (node (lf 4228309039) (lf 81372115238932) (lf 4228309039) (lf 4228309039)) (node (lf 136904835670185) (lf 134148203610150) (lf 136904835670185) (lf 136904835670185)) (lf 3342663)) (node (node (lf 29140078370853) (lf 100067101294636) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044953874766045382) (lf 138003206504528) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13724918087124272316468) (lf 140753326932036) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3539327)) (node (node (lf 90673421238057828838834188) (lf 963869282075787316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 65426780905495) (lf 9003056017858387312648) (lf 65426780905495) (lf 65426780905495)) (lf 141303956283625) (lf 1144021519413788718))) (node (node (node (lf 13355901063) (lf 783720896249823260) (lf 13355901063) (lf 13355901063)) (node (lf 1107989974220161174) (lf 139652339056726) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876069) (lf 936838887815561252) (lf 1876069) (lf 1876069)) (lf 3473693)) (node (node (lf 12013707411) (lf 783718698434543656) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 16845832230) (lf 565315) (lf 565315)) (node (lf 68726792478765) (lf 1108015258624950310) (lf 68726792478765) (lf 68726792478765)) (lf 3375457)) (node (node (lf 56627600613383) (lf 1144008871808598060) (lf 56627600613383) (lf 56627600613383)) (node (lf 100344827939109294114947140) (lf 1130534364192292972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980549813) (lf 1153049061915164752) (lf 16980549813) (lf 16980549813)) (lf 13086867484)) (node (node (lf 34637770711055) (lf 1144014369366589494) (lf 34637770711055) (lf 34637770711055)) (node (lf 16711885001) (lf 936825693676273676) (lf 16711885001) (lf 16711885001)) (lf 2072827) (lf 100066497511478)))) (node (node (node (node (lf 1138821) (lf 109956397858883) (lf 1138821) (lf 1138821)) (node (lf 7717969971) (lf 139646433083456) (lf 7717969971) (lf 7717969971)) (node (lf 8389402717) (lf 9002749776382260445198) (lf 8389402717) (lf 8389402717)) (lf 115457101795695841518534718)) (node (node (lf 42333143932939) (lf 963869282075574300) (lf 42333143932939) (lf 42333143932939)) (node (lf 1548459) (lf 1130533257969762312) (lf 1548459) (lf 1548459)) (node (lf 7986815079) (lf 891802890871013412) (lf 7986815079) (lf 7986815079)) (lf 3178801)) (node (node (lf 1543675913) (lf 7896125290236420390952) (lf 1543675913) (lf 1543675913)) (node (lf 127008023044231) (lf 138005219033136) (lf 127008023044231) (lf 127008023044231)) (node (lf 61030076637231) (lf 17181638704) (lf 61030076637231) (lf 61030076637231)) (lf 3244399)) (node (node (lf 128105521160357) (lf 109962840309806) (lf 128105521160357) (lf 128105521160357)) (node (lf 1712209) (lf 74770012225544) (lf 1712209) (lf 1712209)) (lf 136905775440055) (lf 819749701120606252))) (node (node (node (lf 4630585349) (lf 639043) (lf 4630585349) (lf 4630585349)) (node (lf 101716973740181) (lf 139651399532616) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827031) (lf 738671705299648532) (lf 1827031) (lf 1827031)) (lf 3260675)) (node (node (lf 1215997189164187654) (lf 139646432968732) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8389107765) (lf 1130534357749841932) (lf 8389107765) (lf 8389107765)) (node (lf 66527500754985) (lf 9076734923155465437220) (lf 66527500754985) (lf 66527500754985)) (lf 3506497)) (node (node (lf 1826959) (lf 139649252048936) (lf 1826959) (lf 1826959)) (node (lf 57729796874249) (lf 138004682096708) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986896979) (lf 1044943972181000260) (lf 7986896979) (lf 7986896979)) (lf 3219847)) (node (node (lf 8633859947400709554314) (lf 136351119769646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 1044909887320522760) (lf 14430134419) (lf 14430134419)) (lf 1693419988264583272) (lf 819750800632234030))) (node (node (node (lf 2617319431) (lf 16644333688) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 1144031961552699470) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 8560027923010472411158) (lf 1876163) (lf 1876163)) (lf 3195149)) (node (node (lf 14026924169) (lf 1144031961552699420) (lf 14026924169) (lf 14026924169)) (node (lf 1564855) (lf 1130531059751780372) (lf 1564855) (lf 1564855)) (node (lf 9150634525732254580904) (lf 127555697704998) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457359)) (node (node (lf 95119098552453) (lf 1116987273641459756) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044953874766045320) (lf 1130538760359821392) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136905641320629) (lf 8781587036667273412678) (lf 136905641320629) (lf 136905641320629)) (lf 112163272884259)) (node (node (lf 130303739076749) (lf 12080382004) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110881991) (lf 6051171644292049518604) (lf 122610110881991) (lf 122610110881991)) (lf 136905641238713) (lf 918833290969448500))) (node (node (node (lf 4899282953) (lf 94563234840604) (lf 4899282953) (lf 4899282953)) (node (lf 136901614280873) (lf 1144050653250650208) (lf 136901614280873) (lf 136901614280873)) (node (lf 7047258149) (lf 1098968476816818212) (lf 7047258149) (lf 7047258149)) (lf 3195173)) (node (node (lf 1946329107) (lf 7379517376979811090472) (lf 1946329107) (lf 1946329107)) (node (lf 1630403) (lf 16846094374) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590604) (lf 127555697705008) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490145)) (node (node (lf 88859811084653856798556166) (lf 9298276000423524368428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472298815690) (lf 1130538762373087342) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69827109511255) (lf 140753327816812) (lf 69827109511255) (lf 69827109511255)) (lf 548892)) (node (node (lf 131403384971407) (lf 1116992771199860790) (lf 131403384971407) (lf 131403384971407)) (node (lf 1007709) (lf 972891878117212172) (lf 1007709) (lf 1007709)) (lf 2072701) (lf 1116992774085738550)))) (node (node (node (node (lf 1138823) (lf 1117002669690388552) (lf 1138823) (lf 1138823)) (node (lf 16308936883) (lf 138546787385408) (lf 16308936883) (lf 16308936883)) (node (lf 8389369885) (lf 101164599607310) (lf 8389369885) (lf 8389369885)) (lf 9445881521099197104318)) (node (node (lf 9887797112474035109892) (lf 963870381587218460) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 2056383) (lf 140754333794312) (lf 2056383) (lf 2056383)) (node (lf 7449927719) (lf 1107975676206022692) (lf 7449927719) (lf 7449927719)) (lf 3424565)) (node (node (lf 18790662152) (lf 9371864816135868874792) (lf 18790662152) (lf 18790662152)) (node (lf 8486466154191170060422) (lf 138002669437008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13503584176538450182190) (lf 140753326932016) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3178869)) (node (node (lf 127555698237604) (lf 9371864819434403758126) (lf 127555698237604) (lf 127555698237604)) (node (lf 53331750395977) (lf 1044909887320277000) (lf 53331750395977) (lf 53331750395977)) (lf 140204310323415) (lf 918841537910636588))) (node (node (node (lf 2483200005) (lf 138551552344142) (lf 2483200005) (lf 2483200005)) (node (lf 134702859493557) (lf 1135019264605536332) (lf 134702859493557) (lf 134702859493557)) (node (lf 193520556818524) (lf 81367081992212) (lf 193520556818524) (lf 193520556818524)) (lf 3350935)) (node (node (lf 1216014783430647814) (lf 112155421147164) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12685058221) (lf 137998239137806) (lf 12685058221) (lf 12685058221)) (node (lf 13282128667113555558440) (lf 140751985213476) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3195205)) (node (node (lf 303139) (lf 783720899605282860) (lf 303139) (lf 303139)) (node (lf 114912455614601) (lf 1130517868967493702) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224480056519836713138) (lf 1044949469739221060) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441021)) (node (node (lf 59926403964941) (lf 9372080992216517935150) (lf 59926403964941) (lf 59926403964941)) (node (lf 134155184308434) (lf 8560181037701221892104) (lf 134155184308434) (lf 134155184308434)) (lf 136905775554793) (lf 95668451147822))) (node (node (node (lf 4764852231) (lf 17047249022) (lf 4764852231) (lf 4764852231)) (node (lf 11437260579116744491030) (lf 17046683726) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1892547) (lf 140751985098774) (lf 1892547) (lf 1892547)) (lf 3244303)) (node (node (lf 1712269) (lf 16643981340) (lf 1712269) (lf 1712269)) (node (lf 2089151) (lf 137999715450916) (lf 2089151) (lf 2089151)) (node (lf 16040960235) (lf 1044943972181000230) (lf 16040960235) (lf 16040960235)) (lf 3277139)) (node (node (lf 125906229502117) (lf 9150503889449974857772) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980235) (lf 138005085618292) (lf 13758980235) (lf 13758980235)) (node (lf 139104933028069) (lf 8707908146763358076998) (lf 139104933028069) (lf 139104933028069)) (lf 107213926793244)) (node (node (lf 1062952877763674252) (lf 918834384642506806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135804116164759) (lf 7305649320498383061004) (lf 135804116164759) (lf 135804116164759)) (lf 141303956054201) (lf 98966986031156))) (node (node (node (lf 11342520453) (lf 1135001672419213340) (lf 11342520453) (lf 11342520453)) (node (lf 136351858458792) (lf 1130480481410842632) (lf 136351858458792) (lf 136351858458792)) (node (lf 7852564549) (lf 891802890870849572) (lf 7852564549) (lf 7852564549)) (lf 3326245)) (node (node (lf 12147925125) (lf 92365419708456) (lf 12147925125) (lf 12147925125)) (node (lf 11953832472922519257092) (lf 138005084799014) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307900154029) (lf 17181376560) (lf 130307900154029) (lf 130307900154029)) (lf 3195235)) (node (node (lf 26940786663461) (lf 98967723868206) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472097464460) (lf 630578717172793352) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826975260759) (lf 9076897092324469669996) (lf 69826975260759) (lf 69826975260759)) (lf 138551552344092)) (node (node (lf 1071961176664260750) (lf 138550679928886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810643) (lf 1153051256375050252) (lf 1810643) (lf 1810643)) (lf 141304224719085) (lf 117658683621440))))) (node (node (node (node (node (lf 155653) (lf 136350381572160) (lf 155653) (lf 155653)) (node (lf 35737416605737) (lf 13690830912) (lf 35737416605737) (lf 35737416605737)) (node (lf 2056415) (lf 828752500919402510) (lf 2056415) (lf 2056415)) (lf 9445872513900345000124)) (node (node (lf 5033271307) (lf 95662746484764) (lf 5033271307) (lf 5033271307)) (node (lf 516147) (lf 137997836484616) (lf 516147) (lf 516147)) (node (lf 15638241445) (lf 1098968476816900132) (lf 15638241445) (lf 15638241445)) (lf 3326247)) (node (node (lf 5838921751) (lf 900812289685913640) (lf 5838921751) (lf 5838921751)) (node (lf 47834058006599) (lf 138001997414448) (lf 47834058006599) (lf 47834058006599)) (node (lf 1135037413930598572) (lf 1044943972181000240) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211625)) (node (node (lf 57727112241161) (lf 819750796135940142) (lf 57727112241161) (lf 57727112241161)) (node (lf 52232238784527) (lf 7674485120582419595272) (lf 52232238784527) (lf 52232238784527)) (lf 113039213249465437307715638) (lf 918841537642201128))) (node (node (node (lf 1335443) (lf 112163273048140) (lf 1335443) (lf 1335443)) (node (lf 29140480991253) (lf 1144052852273938496) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510338135) (lf 1044913185855406094) (lf 6510338135) (lf 6510338135)) (lf 17249059068)) (node (node (lf 13758472325) (lf 112155286831132) (lf 13758472325) (lf 13758472325)) (node (lf 1548349) (lf 138001058463756) (lf 1548349) (lf 1548349)) (node (lf 16577798375) (lf 9076689887159191650340) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 10478020865789331144716) (lf 963862685677174824) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 40136939708425) (lf 138005219573878) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407344877742) (lf 140750777417798) (lf 131407344877742) (lf 131407344877742)) (lf 3162487)) (node (node (lf 90068884478223274941366282) (lf 963865984212058158) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7718232147) (lf 1044909887320358920) (lf 7718232147) (lf 7718232147)) (lf 9372063017957968232630) (lf 11543085091))) (node (node (node (lf 11074084997) (lf 786467) (lf 11074084997) (lf 11074084997)) (node (lf 134702322458773) (lf 136353133035596) (lf 134702322458773) (lf 134702322458773)) (node (lf 827427) (lf 140749837598740) (lf 827427) (lf 827427)) (lf 3383707)) (node (node (lf 11745222791) (lf 639004) (lf 11745222791) (lf 11745222791)) (node (lf 4362592311) (lf 1130531059349127182) (lf 4362592311) (lf 4362592311)) (node (lf 136904835915945) (lf 114354578391078) (lf 136904835915945) (lf 136904835915945)) (lf 3211591)) (node (node (lf 1400995) (lf 810742497369554988) (lf 1400995) (lf 1400995)) (node (lf 119311039013001) (lf 1130537660177088582) (lf 119311039013001) (lf 119311039013001)) (node (lf 68727597867061) (lf 17181638724) (lf 68727597867061) (lf 68727597867061)) (lf 3408255)) (node (node (lf 90671650296583557193433100) (lf 1144013269854847028) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 134155184308372) (lf 1153035862943596552) (lf 134155184308372) (lf 134155184308372)) (lf 136905775456473) (lf 1135014320159031342))) (node (node (node (lf 13355786375) (lf 11274616860) (lf 13355786375) (lf 13355786375)) (node (lf 855785096552530070) (lf 1144031961552781398) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1990851) (lf 101166075920420) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 3422724115) (lf 1144052852273938460) (lf 3422724115) (lf 3422724115)) (node (lf 175926223028272) (lf 1130531060825522212) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224444023324234301610) (lf 17181638694) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835)) (node (node (lf 30239724216359) (lf 1135001672419491884) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 1130537662458789992) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712114357) (lf 1044953874765250640) (lf 16712114357) (lf 16712114357)) (lf 109964249595932)) (node (node (lf 61026184060967) (lf 112162400469046) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564384969) (lf 101164465389580) (lf 14564384969) (lf 14564384969)) (lf 9445854496202495295672) (lf 1135006073083625524)))) (node (node (node (node (lf 155659) (lf 139651063988288) (lf 155659) (lf 155659)) (node (lf 3691421747) (lf 639040) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967398977738) (lf 972867688995258382) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 14093884496544902529118)) (node (node (lf 909820592747806859) (lf 1116988373152940060) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 94905178124558540946620442) (lf 1130517864806744072) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1099008067021611172) (lf 891813892295540772) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3391789)) (node (node (lf 14429642887) (lf 9150485872852442087464) (lf 14429642887) (lf 14429642887)) (node (lf 98531217785703672605851654) (lf 138004547862576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135037413527748780) (lf 140751447654448) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3244397)) (node (node (lf 57727649128457) (lf 95663954591790) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028197523471) (lf 972867688592605192) (lf 61028197523471) (lf 61028197523471)) (lf 140204444672215) (lf 13087604776))) (node (node (node (lf 872488965) (lf 1135019269370642508) (lf 872488965) (lf 872488965)) (node (lf 11363716799950764785684) (lf 13422559304) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8523604055) (lf 140751985033230) (lf 8523604055) (lf 8523604055)) (lf 3187075)) (node (node (lf 1171471) (lf 524316) (lf 1171471) (lf 1171471)) (node (lf 8389140541) (lf 138003205947404) (lf 8389140541) (lf 8389140541)) (node (lf 16577781959) (lf 8707800041680603316260) (lf 16577781959) (lf 16577781959)) (lf 3408193)) (node (node (lf 1237135) (lf 1144006672785342504) (lf 1237135) (lf 1237135)) (node (lf 57729796874309) (lf 16846094404) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986913395) (lf 140753327554668) (lf 7986913395) (lf 7986913395)) (lf 3449251)) (node (node (lf 11745452171) (lf 9371909855430677545006) (lf 11745452171) (lf 11745452171)) (node (lf 1990867) (lf 891787497708224520) (lf 1990867) (lf 1990867)) (lf 2039929) (lf 1135014320024813612))) (node (node (node (lf 1105927) (lf 136350381572192) (lf 1105927) (lf 1105927)) (node (lf 9002839869819446395028) (lf 14362001486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1892581) (lf 738672805482364950) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 1171597) (lf 14362001436) (lf 1171597) (lf 1171597)) (node (lf 8523341879) (lf 138001058529300) (lf 8523341879) (lf 8523341879)) (node (lf 1117020816129425608) (lf 17180262438) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457353)) (node (node (lf 88255274378863047984037892) (lf 918828887084367916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 972891882211819656) (lf 1130531063778312272) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13724936101522781798452) (lf 140753461166148) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 95668450910254)) (node (node (lf 130303739125925) (lf 12080234548) (lf 130303739125925) (lf 130303739125925)) (node (lf 12617996332616565440534) (lf 1153049057083326472) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 141303956283609) (lf 819754099167117364))) (node (node (node (lf 891795199122014343) (lf 819749693805658140) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 101717107974313) (lf 16643981408) (lf 101717107974313) (lf 101717107974313)) (node (lf 7315726437) (lf 118758261964836) (lf 7315726437) (lf 7315726437)) (lf 3490077)) (node (node (lf 14161207443) (lf 7379481348182792060968) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 16844881958) (lf 581699) (lf 581699)) (node (lf 68726792429645) (lf 140753326932006) (lf 68726792429645) (lf 68726792429645)) (lf 3408225)) (node (node (lf 30239724199943) (lf 136350985551916) (lf 30239724199943) (lf 30239724199943)) (node (lf 100344827939109294114947084) (lf 1130537662727225452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547829) (lf 9076861048134287851600) (lf 16443547829) (lf 16443547829)) (lf 117658683621404)) (node (node (lf 61026049777679) (lf 963870382258569270) (lf 61026049777679) (lf 61026049777679)) (node (lf 136354006221000) (lf 140746884153356) (lf 136354006221000) (lf 136354006221000)) (lf 2089211) (lf 100066497658934)))) (node (node (node (node (lf 1204357) (lf 109964249645128) (lf 1204357) (lf 1204357)) (node (lf 92487031301390908245950482) (lf 14362001472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510321693) (lf 1153011674090078222) (lf 6510321693) (lf 6510321693)) (lf 141304358953199)) (node (node (lf 24740957888517) (lf 12080021532) (lf 24740957888517) (lf 24740957888517)) (node (lf 2056381) (lf 1130534357481406472) (lf 2056381) (lf 2056381)) (node (lf 7047274567) (lf 936838887815807012) (lf 7047274567) (lf 7047274567)) (lf 3244337)) (node (node (lf 153933104447496) (lf 918826689403387944) (lf 153933104447496) (lf 153933104447496)) (node (lf 1035945575462789314) (lf 17181925424) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 69826438291535) (lf 1099005860212703280) (lf 69826438291535) (lf 69826438291535)) (lf 3285391)) (node (node (lf 128104447385737) (lf 918829986730311726) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523156041) (lf 101164196872200) (lf 44535523156041) (lf 44535523156041)) (lf 136905775308983) (lf 94562295316515))) (node (node (node (lf 1409392645) (lf 1597518) (lf 1409392645) (lf 1409392645)) (node (lf 99517816152213) (lf 9298276015816687157320) (lf 99517816152213) (lf 99517816152213)) (node (lf 2089183) (lf 738671705970737172) (lf 2089183) (lf 2089183)) (lf 3293443)) (node (node (lf 1216014781350232070) (lf 109956397858844) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 4094009373) (lf 1130537656284774412) (lf 4094009373) (lf 4094009373)) (node (lf 66527500509225) (lf 1153035864822644772) (lf 66527500509225) (lf 66527500509225)) (lf 3522881)) (node (node (lf 1827007) (lf 9372080988917983051816) (lf 1827007) (lf 1827007)) (node (lf 12101532530700077006856) (lf 138005084799044) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577896691) (lf 1062958370958917700) (lf 16577896691) (lf 16577896691)) (lf 3375485)) (node (node (lf 1417261) (lf 138550143057966) (lf 1417261) (lf 1417261)) (node (lf 16443482329) (lf 140746615717896) (lf 16443482329) (lf 16443482329)) (lf 206716307161192) (lf 95668450885678))) (node (node (node (lf 4764803079) (lf 16644595832) (lf 4764803079) (lf 4764803079)) (node (lf 30239992635415) (lf 786510) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876131) (lf 140747555078166) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 1712271) (lf 786460) (lf 1712271) (lf 1712271)) (node (lf 17114325175) (lf 137998776172566) (lf 17114325175) (lf 17114325175)) (node (lf 1117020816129196200) (lf 17181376550) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3178833)) (node (node (lf 99517145063557) (lf 1135001672419377196) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663051) (lf 140754334384208) (lf 1663051) (lf 1663051)) (node (lf 16980549875) (lf 1153035867104346182) (lf 16980549875) (lf 16980549875)) (lf 1597475)) (node (node (lf 846771849111306380) (lf 136351522422836) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804250415303) (lf 738667307253137420) (lf 135804250415303) (lf 135804250415303)) (lf 136905641107641) (lf 918841538447507508))) (node (node (node (lf 9740205152082650513412) (lf 94564442800156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717040857256) (lf 138555109113976) (lf 101717040857256) (lf 101717040857256)) (node (lf 7852630117) (lf 1107975676205776932) (lf 7852630117) (lf 7852630117)) (lf 3227941)) (node (node (lf 1946329093) (lf 100066832859176) (lf 1946329093) (lf 1946329093)) (node (lf 1663171) (lf 138004279394342) (lf 1663171) (lf 1663171)) (node (lf 13429720636300764741676) (lf 130854232637488) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 6715425586424339398702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 990906280989769868) (lf 140754334629998) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69827109511223) (lf 140753998905462) (lf 69827109511223) (lf 69827109511223)) (lf 1597468)) (node (node (lf 104465350082702) (lf 1135007169977778230) (lf 104465350082702) (lf 104465350082702)) (node (lf 761883) (lf 8560226075896518934540) (lf 761883) (lf 761883)) (lf 14020088513050675216444) (lf 1144014371850010678)))) (node (node (node (node (lf 1335431) (lf 1144024267454660680) (lf 1335431) (lf 1335431)) (node (lf 12282388627) (lf 16643981376) (lf 12282388627) (lf 12282388627)) (node (lf 1810637) (lf 1044913185855242254) (lf 1810637) (lf 1810637)) (lf 9408965512754617893054)) (node (node (lf 9887797121270128132100) (lf 100062001020956) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466539) (lf 1130481581190922252) (lf 1466539) (lf 1466539)) (node (lf 7986798663) (lf 140748494766116) (lf 7986798663) (lf 7986798663)) (lf 3359031)) (node (node (lf 18790645768) (lf 963862685006020648) (lf 18790645768) (lf 18790645768)) (node (lf 1035945575395639430) (lf 16846094520) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503516619794991923246) (lf 140753863868464) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3195253)) (node (node (lf 127554691563656) (lf 963865983540903982) (lf 127554691563656) (lf 127554691563656)) (node (lf 1513254010252525640) (lf 1098953083654029320) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 140204310323383) (lf 94568939372588))) (node (node (node (lf 4630683653) (lf 139648916504654) (lf 4630683653) (lf 4630683653)) (node (lf 101716973625493) (lf 117661435084876) (lf 101716973625493) (lf 101716973625493)) (node (lf 1585320401457348688) (lf 101165002260500) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3449251)) (node (node (lf 9961593105863866925062) (lf 13690830876) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16980091061) (lf 138001058480142) (lf 16980091061) (lf 16980091061)) (node (lf 108807751456828358694338600) (lf 9003056033251550101540) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227973)) (node (node (lf 319523) (lf 9297942734051098345516) (lf 319523) (lf 319523)) (node (lf 128107668906183) (lf 138003206422598) (lf 128107668906183) (lf 128107668906183)) (node (lf 2007157) (lf 1062963868517138500) (lf 2007157) (lf 2007157)) (lf 3506557)) (node (node (lf 26941055082509) (lf 7896026217641687826484) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960776290452) (lf 1153030365385375752) (lf 120960776290452) (lf 120960776290452)) (lf 136905775554745) (lf 11678277678))) (node (node (node (lf 2617434119) (lf 1135043456478969976) (lf 2617434119) (lf 2617434119)) (node (lf 11437512784544503578646) (lf 1135043453861691470) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1892515) (lf 9076861016248450646038) (lf 1892515) (lf 1892515)) (lf 3375385)) (node (node (lf 1712265) (lf 16912449564) (lf 1712265) (lf 1712265)) (node (lf 1441187619047702576) (lf 90168208261156) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906726091) (lf 118761215098918) (lf 15906726091) (lf 15906726091)) (lf 3293523)) (node (node (lf 6641602578041397330052) (lf 9298077842039919706156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053954476615417994) (lf 138005219836022) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980582645) (lf 8781695123058330501190) (lf 16980582645) (lf 16980582645)) (lf 95668450738204)) (node (node (lf 8707709974640019669132) (lf 100060793143350) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135804116066455) (lf 7674584201973245181964) (lf 135804116066455) (lf 135804116066455)) (lf 136904835801273) (lf 107214464090164))) (node (node (node (lf 13490004101) (lf 1144008871808172060) (lf 13490004101) (lf 13490004101)) (node (lf 516157) (lf 1130481580922486792) (lf 516157) (lf 516157)) (node (lf 7852564517) (lf 936838887815643172) (lf 7852564517) (lf 7852564517)) (lf 3162407)) (node (node (lf 98966046916740) (lf 11274813480) (lf 98966046916740) (lf 98966046916740)) (node (lf 97926681079912863791333380) (lf 138005219033126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127590605) (lf 114354578554928) (lf 139104127590605) (lf 139104127590605)) (lf 3260771)) (node (node (lf 22542605918217) (lf 9371756733043346669614) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472298815628) (lf 7674476113383164837896) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 65428660084791) (lf 1153056760375722092) (lf 65428660084791) (lf 65428660084791)) (lf 139648916504604)) (node (node (lf 130854635823246) (lf 139650191573046) (lf 130854635823246) (lf 130854635823246)) (node (lf 1810635) (lf 6051198666989325418510) (lf 1810635) (lf 1810635)) (lf 141304224719037) (lf 10939531328))))) (node (node (node (node (node (lf 286725) (lf 138549404860480) (lf 286725) (lf 286725)) (node (lf 1369121227842879528) (lf 1117004865827602496) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1728715) (lf 738668408778031118) (lf 1728715) (lf 1728715)) (lf 9445872513899808129212)) (node (node (lf 9597722763) (lf 963865983540641820) (lf 9597722763) (lf 9597722763)) (node (lf 516123) (lf 138001058430984) (lf 516123) (lf 516123)) (node (lf 16443613413) (lf 1107975676205858852) (lf 16443613413) (lf 16443613413)) (lf 3457321)) (node (node (lf 12282159251) (lf 7896107275837910876200) (lf 12282159251) (lf 12282159251)) (node (lf 56630687948871) (lf 138002668585008) (lf 56630687948871) (lf 56630687948871)) (node (lf 1067481769849749676) (lf 140750776483888) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3228009)) (node (node (lf 26940786647049) (lf 100067235512366) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806735) (lf 8559928836122088685576) (lf 61028331806735) (lf 61028331806735)) (lf 140204444672243) (lf 963862690173468712))) (node (node (node (lf 1597587) (lf 13691543628) (lf 1597587) (lf 1597587)) (node (lf 64324987412517) (lf 112163608428616) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510338127) (lf 140747018371086) (lf 6510338127) (lf 6510338127)) (lf 17249059064)) (node (node (lf 13758734477) (lf 5235015708) (lf 13758734477) (lf 13758734477)) (node (lf 4362575925) (lf 137998105083916) (lf 4362575925) (lf 4362575925)) (node (lf 15638257863) (lf 1153030367264423972) (lf 15638257863) (lf 15638257863)) (lf 3506491)) (node (node (lf 10478164980977407000588) (lf 117659019165736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874311) (lf 17181925560) (lf 57729796874311) (lf 57729796874311)) (node (lf 139654017663150) (lf 1044949475108126800) (lf 139654017663150) (lf 139654017663150)) (lf 3252619)) (node (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (node (lf 5839151123) (lf 140746615554056) (lf 5839151123) (lf 5839151123)) (lf 9150697582724241866934) (lf 11544059948))) (node (node (node (lf 11074117765) (lf 1335392) (lf 11074117765) (lf 11074117765)) (node (lf 6936804533563976614036) (lf 138552156323916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 843843) (lf 9076861015148939018260) (lf 843843) (lf 843843)) (lf 3178761)) (node (node (lf 1433743) (lf 136347495546908) (lf 1433743) (lf 1433743)) (node (lf 4362592303) (lf 1130533258372415502) (lf 4362592303) (lf 4362592303)) (node (lf 128108608430249) (lf 14495907878) (lf 128108608430249) (lf 128108608430249)) (lf 3227975)) (node (node (lf 1466531) (lf 98967589650476) (lf 1466531) (lf 1466531)) (node (lf 128107132035209) (lf 1130538759688732742) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528306044981) (lf 140753058463812) (lf 66528306044981) (lf 66528306044981)) (lf 3441023)) (node (node (lf 90673421238059478307651620) (lf 112162266251316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761367) (lf 1044953869933412360) (lf 1761367) (lf 1761367)) (lf 136905775456441) (lf 1144009971319816227))) (node (node (node (lf 10134610055) (lf 1134999473395925020) (lf 10134610055) (lf 10134610055)) (node (lf 1107989974287311026) (lf 136353804124246) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1990819) (lf 90164517191716) (lf 1990819) (lf 1990819)) (lf 3391773)) (node (node (lf 5570207763) (lf 7527046293573482151976) (lf 5570207763) (lf 5570207763)) (node (lf 175926223011888) (lf 140754334023716) (lf 175926223011888) (lf 175926223011888)) (node (lf 1941613) (lf 1099005860212703270) (lf 1941613) (lf 1941613)) (lf 3490139)) (node (node (lf 56628003282983) (lf 117659287601196) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928820162573) (lf 1130538761970434152) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980549861) (lf 1098997070293794896) (lf 16980549861) (lf 16980549861)) (lf 112163272884252)) (node (node (lf 61026184060943) (lf 9298077847537477845046) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711885015) (lf 140749837533196) (lf 16711885015) (lf 16711885015)) (lf 1024123) (lf 1144013272338382900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918844288233209928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7717953587) (lf 136347495546944) (lf 7717953587) (lf 7717953587)) (node (lf 1810525) (lf 8560027918612425900046) (lf 1810525) (lf 1810525)) (lf 14093884496544902398014)) (node (node (lf 1155085) (lf 1135002771930857500) (lf 1155085) (lf 1155085)) (node (lf 1564861) (lf 138003205914632) (lf 1564861) (lf 1564861)) (node (lf 1892455) (lf 936849888569327652) (lf 1892455) (lf 1892455)) (lf 3457325)) (node (node (lf 14429905047) (lf 9298059825442386935848) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821732469624815622) (lf 138004682096688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 127557845188656) (lf 1957999) (lf 1957999)) (lf 3309933)) (node (node (lf 10920940888539839889416) (lf 11677466670) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 100949364644900102929465414) (lf 9002749773083725561864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140204444672183) (lf 783720896249823267))) (node (node (node (lf 1409359877) (lf 117660831105102) (lf 1409359877) (lf 1409359877)) (node (lf 11363716799950764670996) (lf 1117002666804510792) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8523604047) (lf 9076861011850404134926) (lf 8523604047) (lf 8523604047)) (lf 3195139)) (node (node (lf 43433863536651) (lf 136347495432220) (lf 43433863536651) (lf 43433863536651)) (node (lf 4094074925) (lf 1130531059214909452) (lf 4094074925) (lf 4094074925)) (node (lf 1108016365787996358) (lf 8781587017975575740452) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3440961)) (node (node (lf 1564823) (lf 136350717116456) (lf 1564823) (lf 1564823)) (node (lf 44535120437257) (lf 138004279394372) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679251) (lf 936857579513495620) (lf 7852679251) (lf 7852679251)) (lf 3539321)) (node (node (lf 15772016811) (lf 11677728814) (lf 15772016811) (lf 15772016811)) (node (lf 1728659) (lf 936823494653018120) (lf 1728659) (lf 1728659)) (lf 66528440393833) (lf 1144008874291871788))) (node (node (node (lf 1006706695) (lf 138549404860512) (lf 1006706695) (lf 1006706695)) (node (lf 9002857884217955877012) (lf 1117010363385823310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1925349) (lf 7305649325995941199894) (lf 1925349) (lf 1925349)) (lf 3326217)) (node (node (lf 14026924173) (lf 1117010363385823260) (lf 14026924173) (lf 14026924173)) (node (lf 8523341871) (lf 137998641954836) (lf 8523341871) (lf 8523341871)) (node (lf 1117020816129425576) (lf 114361557975078) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391821)) (node (node (lf 88255274414894044026257412) (lf 963864884029161516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044949476249747592) (lf 1130533262801600592) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104933028083) (lf 972891882009526342) (lf 139104933028083) (lf 139104933028083)) (lf 10939293760)) (node (node (lf 130303739125901) (lf 117659824472116) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104422856248672278) (lf 9076861008551869251592) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141303956283577) (lf 98966985769012))) (node (node (node (lf 1122313) (lf 94562295316508) (lf 1122313) (lf 1122313)) (node (lf 136901614297269) (lf 16912449632) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852597349) (lf 1044925280483065892) (lf 7852597349) (lf 7852597349)) (lf 3522845)) (node (node (lf 945853788350218387) (lf 783718700582027304) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 614467) (lf 138001997414438) (lf 614467) (lf 614467)) (node (lf 68726792429613) (lf 108863999754288) (lf 68726792429613) (lf 68726792429613)) (lf 3440993)) (node (node (lf 56628540203047) (lf 138550008840236) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323595) (lf 140754334613612) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298276040563618513076) (lf 140753059381352) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 10939531292)) (node (node (lf 91276186993368266130636814) (lf 117659958689846) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 778333) (lf 7674737324360576057356) (lf 778333) (lf 778333)) (lf 2056435) (lf 12215148598)))) (node (node (node (node (lf 1335429) (lf 109964249792584) (lf 1335429) (lf 1335429)) (node (lf 12282405043) (lf 1117010363385823296) (lf 12282405043) (lf 12282405043)) (node (lf 8389369933) (lf 78068547108878) (lf 8389369933) (lf 8389369933)) (lf 9445881521099734106302)) (node (node (lf 42333143932933) (lf 100059853537308) (lf 42333143932933) (lf 42333143932933)) (node (lf 1564851) (lf 1130537656016338952) (lf 1564851) (lf 1564851)) (node (lf 7047274535) (lf 118758262210596) (lf 7047274535) (lf 7047274535)) (lf 3309875)) (node (node (lf 153933104447496) (lf 112161460944936) (lf 153933104447496) (lf 153933104447496)) (node (lf 963880284776317062) (lf 16845832260) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 61029808201775) (lf 140753058463792) (lf 61029808201775) (lf 61029808201775)) (lf 3309935)) (node (node (lf 128105521160329) (lf 112161863598126) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412365) (lf 74771354402824) (lf 53331750412365) (lf 53331750412365)) (lf 140204310421719) (lf 94568939257900))) (node (node (node (lf 2483134469) (lf 136352529055822) (lf 2483134469) (lf 2483134469)) (node (lf 103916265447589) (lf 9372062992111659581512) (lf 103916265447589) (lf 103916265447589)) (node (lf 1585320401457348688) (lf 7305649324896429572116) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3318163)) (node (node (lf 9961593105863866925062) (lf 13422362652) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8389107757) (lf 140754333827084) (lf 8389107757) (lf 8389107757)) (node (lf 13282196222757368004680) (lf 1044953871812460580) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3547567)) (node (node (lf 122058542596238) (lf 6715398563727063498796) (lf 122058542596238) (lf 122058542596238)) (node (lf 119311039013063) (lf 138005219033156) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577880275) (lf 140750776483908) (lf 16577880275) (lf 16577880275)) (lf 3391869)) (node (node (lf 26941055131661) (lf 139649654702126) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832836757) (lf 7674737322161552801800) (lf 14832836757) (lf 14832836757)) (lf 206716307144808) (lf 107214061174830))) (node (node (node (lf 1543626759) (lf 16912769148) (lf 1543626759) (lf 1543626759)) (node (lf 65424633258023) (lf 16643981390) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925351) (lf 140749837615126) (lf 1925351) (lf 1925351)) (lf 3162383)) (node (node (lf 1155209) (lf 138546787385372) (lf 1155209) (lf 1155209)) (node (lf 1564847) (lf 1130531059885998102) (lf 1564847) (lf 1564847)) (node (lf 1117020815994978472) (lf 17180426278) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3244369)) (node (node (lf 125906229469349) (lf 7527172396562072010796) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302231115) (lf 138004280311912) (lf 5302231115) (lf 5302231115)) (node (lf 139104664576181) (lf 1044953874094161990) (lf 139104664576181) (lf 139104664576181)) (lf 136350381572163)) (node (node (lf 1062952877763674276) (lf 138550545711156) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311441649815) (lf 738667307924226060) (lf 119311441649815) (lf 119311441649815)) (lf 141303956185305) (lf 98966985883700))) (node (node (node (lf 11342520455) (lf 11543085084) (lf 11342520455) (lf 11342520455)) (node (lf 136351858475188) (lf 139654620758136) (lf 136351858475188) (lf 136351858475188)) (node (lf 7315693637) (lf 140748494520356) (lf 7315693637) (lf 7315693637)) (lf 3260709)) (node (node (lf 3557007381) (lf 9297978760649094119464) (lf 3557007381) (lf 3557007381)) (node (lf 1728707) (lf 138004547862566) (lf 1728707) (lf 1728707)) (node (lf 139104127639757) (lf 134152767569968) (lf 139104127639757) (lf 139104127639757)) (lf 3539297)) (node (node (lf 88859811120685952352403462) (lf 810743595673223214) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062963875027697804) (lf 140754334679156) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 66528440279127) (lf 9076861061328427384936) (lf 66528440279127) (lf 66528440279127)) (lf 136350381572124)) (node (node (lf 130854635823274) (lf 1144014369366736950) (lf 130854635823274) (lf 130854635823274)) (node (lf 104576584825608356753915930) (lf 140751985016844) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050138345532) (lf 10939383872)))) (node (node (node (node (lf 1597575) (lf 112163272900684) (lf 1597575) (lf 1597575)) (node (lf 16308953267) (lf 16912449600) (lf 16308953267) (lf 16308953267)) (node (lf 2072797) (lf 1062927584633159694) (lf 2072797) (lf 2072797)) (lf 141304359002361)) (node (node (lf 11610988683) (lf 12214255644) (lf 11610988683) (lf 11610988683)) (node (lf 2056371) (lf 1130484879725854732) (lf 2056371) (lf 2056371)) (node (lf 7986798631) (lf 7674737337554715590692) (lf 7986798631) (lf 7986798631)) (lf 3424567)) (node (node (lf 237595) (lf 11274928168) (lf 237595) (lf 237595)) (node (lf 1646665) (lf 138004280049768) (lf 1646665) (lf 1646665)) (node (lf 140203773485231) (lf 14497022020) (lf 140203773485231) (lf 140203773485231)) (lf 3228021)) (node (node (lf 127555698237576) (lf 11677581358) (lf 127555698237576) (lf 127555698237576)) (node (lf 14027432137) (lf 140746615472136) (lf 14027432137) (lf 14027432137)) (lf 140204310192311) (lf 963864889196724268))) (node (node (node (lf 4630814725) (lf 139651063988302) (lf 4630814725) (lf 4630814725)) (node (lf 134702591025317) (lf 13690994764) (lf 134702591025317) (lf 134702591025317)) (node (lf 193520556818512) (lf 1044916484390125588) (lf 193520556818512) (lf 193520556818512)) (lf 3482023)) (node (node (lf 1171595) (lf 1135019264605519900) (lf 1171595) (lf 1171595)) (node (lf 16980091053) (lf 137998239301646) (lf 16980091053) (lf 16980091053)) (node (lf 13282196222757367775272) (lf 1153049058962374692) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3293509)) (node (node (lf 352291) (lf 9371729710346070769708) (lf 352291) (lf 352291)) (node (lf 119310502125705) (lf 1130531063107223622) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727597867123) (lf 1071971067906097220) (lf 68727597867123) (lf 68727597867123)) (lf 3539325)) (node (node (lf 59926672416805) (lf 100067638165556) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098999269854691476) (lf 972891877848776712) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 141303956300009) (lf 13087653934))) (node (node (node (lf 4765048839) (lf 1144052854756982908) (lf 4765048839) (lf 4765048839)) (node (lf 11437512780695877238806) (lf 1144052852273938510) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1990891) (lf 1153051257046138902) (lf 1990891) (lf 1990891)) (lf 3408153)) (node (node (lf 114358739894408) (lf 17046683676) (lf 114358739894408) (lf 114358739894408)) (node (lf 1441187619047702576) (lf 137999715532836) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906726059) (lf 1044949469739221030) (lf 15906726059) (lf 15906726059)) (lf 3359063)) (node (node (lf 8412526040113757855906) (lf 9371864818334892130348) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679437) (lf 17181925592) (lf 1679437) (lf 1679437)) (node (lf 139104933028021) (lf 9076843028238220197958) (lf 139104933028021) (lf 139104933028021)) (lf 107214061027356)) (node (node (lf 1062952877763625100) (lf 100062001102902) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076798002144061571270) (lf 972867688861040652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445854497302812360920) (lf 12080021539))) (node (node (node (lf 13490266249) (lf 810743593928343580) (lf 13490266249) (lf 13490266249)) (node (lf 499763) (lf 1130484879457419272) (lf 499763) (lf 499763)) (node (lf 6778560549) (lf 118758262046756) (lf 6778560549) (lf 6778560549)) (lf 3211559)) (node (node (lf 1237015) (lf 1116985074618204200) (lf 1237015) (lf 1237015)) (node (lf 11953940559313576148996) (lf 17181925414) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127590573) (lf 17180426288) (lf 139104127590573) (lf 139104127590573)) (lf 3309923)) (node (node (lf 57727112241189) (lf 7527091332868290822190) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139599) (lf 8559919828922833928200) (lf 44535523139599) (lf 44535523139599)) (lf 69826975031351) (lf 139651063988252)) (node (node (lf 1071961176664260750) (lf 9298276005921082507318) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2056413) (lf 6051207674188580175886) (lf 2056413) (lf 2056413)) (lf 141304224653533) (lf 1335360))))) (node (node (node (node (node (lf 90119) (lf 139646432968739) (lf 90119) (lf 90119)) (node (lf 1369129474381414440) (lf 1135019264605519936) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2056403) (lf 7305649321597894688782) (lf 2056403) (lf 2056403)) (lf 9335178535360133824700)) (node (node (lf 13624254603) (lf 95663954444316) (lf 13624254603) (lf 13624254603)) (node (lf 1007679) (lf 137997836648456) (lf 1007679) (lf 1007679)) (node (lf 15906676901) (lf 140748494602276) (lf 15906676901) (lf 15906676901)) (lf 3506473)) (node (node (lf 14429642899) (lf 900812290893873192) (lf 14429642899) (lf 14429642899)) (node (lf 47834057990151) (lf 16846094384) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135037413930401964) (lf 118761215098928) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3309929)) (node (node (lf 57727649128485) (lf 9150404811357684154414) (lf 57727649128485) (lf 57727649128485)) (node (lf 43435743043599) (lf 738665108900970504) (lf 43435743043599) (lf 43435743043599)) (lf 136905775538359) (lf 107213658783784))) (node (node (node (lf 7158066364012550996100) (lf 13691805772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64324987297813) (lf 13422411848) (lf 64324987297813) (lf 64324987297813)) (node (lf 8523620447) (lf 8560181040999756775438) (lf 8523620447) (lf 8523620447)) (lf 17249042680)) (node (node (lf 112711552835717) (lf 117653516058652) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362575917) (lf 1130512367516958732) (lf 4362575917) (lf 4362575917)) (node (lf 16577847527) (lf 972891879727824932) (lf 16577847527) (lf 16577847527)) (lf 3350935)) (node (node (lf 10478164998020038606868) (lf 11275075624) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 44535120453641) (lf 138001997414468) (lf 44535120453641) (lf 44535120453641)) (node (lf 139654017630382) (lf 17181638840) (lf 139654017630382) (lf 139654017630382)) (lf 3342711)) (node (node (lf 11611234443) (lf 9150548926545760272430) (lf 11611234443) (lf 11611234443)) (node (lf 12470512451469747699730) (lf 1044936277747367944) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 9372063017957162926262) (lf 1116987276527599660))) (node (node (node (lf 11074183301) (lf 786499) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759972) (lf 139651667968076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 843811) (lf 1153051256911921172) (lf 843811) (lf 843811)) (lf 3211529)) (node (node (lf 11745222791) (lf 138546787237916) (lf 11745222791) (lf 11745222791)) (node (lf 8523358271) (lf 1130534357884059662) (lf 8523358271) (lf 8523358271)) (node (lf 128108474212521) (lf 127550328537126) (lf 128108474212521) (lf 128108474212521)) (lf 3293511)) (node (node (lf 1351717) (lf 7527091331768779194412) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 140754334302278) (lf 128107668906121) (lf 128107668906121)) (node (lf 13724936103172250681444) (lf 1108015258624950340) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506559)) (node (node (lf 90673421238059478307651596) (lf 9371864822732938641460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 65426781003847) (lf 140751984984072) (lf 65426781003847) (lf 65426781003847)) (lf 136905775325369) (lf 1144009973803499566))) (node (node (node (lf 13355835527) (lf 1144006672784883740) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925142) (lf 138552827412566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929278100447367282850) (lf 891802890870767652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440925)) (node (node (lf 10134659219) (lf 6715398561528040243240) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 16844718118) (lf 1597507) (lf 1597507)) (node (lf 68726792478797) (lf 140753058463782) (lf 68726792478797) (lf 68726792478797)) (lf 3318163)) (node (node (lf 30239321546759) (lf 11543511084) (lf 30239321546759) (lf 30239321546759)) (node (lf 59928551661581) (lf 140754334580840) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664461493) (lf 140751985573968) (lf 139104664461493) (lf 139104664461493)) (lf 10939383836)) (node (node (lf 25841409253391) (lf 12214452278) (lf 25841409253391) (lf 25841409253391)) (node (lf 136903762043081) (lf 891789696731480076) (lf 136903762043081) (lf 136903762043081)) (lf 1040507) (lf 100066497396790)))) (node (node (node (node (lf 1106053) (lf 109956397858851) (lf 1106053) (lf 1106053)) (node (lf 3691405331) (lf 138546787237952) (lf 3691405331) (lf 3691405331)) (node (lf 6510321741) (lf 8781388847497343172622) (lf 6510321741) (lf 6510321741)) (lf 14093884496544365527102)) (node (node (lf 24740957888523) (lf 1144009971319816220) (lf 24740957888523) (lf 24740957888523)) (node (lf 1548467) (lf 1130531058946473992) (lf 1548467) (lf 1548467)) (node (lf 7449944167) (lf 1044936279626416164) (lf 7449944167) (lf 7449944167)) (lf 3359023)) (node (node (lf 963870385950048390) (lf 9371846801737359360040) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023060679) (lf 138005084799024) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438324303) (lf 130856380121136) (lf 69826438324303) (lf 69826438324303)) (lf 3162479)) (node (node (lf 101716168319113) (lf 900815588220796974) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465358) (lf 1153011673687425032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905775440087) (lf 810742501865848876))) (node (node (node (lf 2483101701) (lf 13087014990) (lf 2483101701) (lf 2483101701)) (node (lf 101716973740197) (lf 136352864600136) (lf 101716973740197) (lf 101716973740197)) (node (lf 17114587351) (lf 1153051256509267982) (lf 17114587351) (lf 17114587351)) (lf 3219847)) (node (node (lf 43433863536647) (lf 138546787123228) (lf 43433863536647) (lf 43433863536647)) (node (lf 4094074909) (lf 1130533258238197772) (lf 4094074909) (lf 4094074909)) (node (lf 1908841) (lf 9002947946860493013028) (lf 1908841) (lf 1908841)) (lf 3473729)) (node (node (lf 1826967) (lf 138549740404776) (lf 1826967) (lf 1826967)) (node (lf 57729259970569) (lf 138004547862596) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679219) (lf 118760543928388) (lf 7852679219) (lf 7852679219)) (lf 3187075)) (node (node (lf 15771984011) (lf 1144009971320225838) (lf 15771984011) (lf 15771984011)) (node (lf 16309215443) (lf 118756383162376) (lf 16309215443) (lf 16309215443)) (lf 206716307161204) (lf 810743601377476654))) (node (node (node (lf 1543577607) (lf 139648916504672) (lf 1543577607) (lf 1543577607)) (node (lf 9002857885867424645268) (lf 1135024762163740750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1990885) (lf 7674584207470803320854) (lf 1990885) (lf 1990885)) (lf 3178765)) (node (node (lf 1171593) (lf 1135024762163740700) (lf 1171593) (lf 1171593)) (node (lf 12819292335) (lf 1130512368053829652) (lf 12819292335) (lf 12819292335)) (node (lf 1049465172316979368) (lf 14497021990) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359055)) (node (node (lf 99517413531813) (lf 11543248940) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044953874296258696) (lf 1130537660848177232) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16712114419) (lf 8560226107782356140102) (lf 16712114419) (lf 16712114419)) (lf 109964249595939)) (node (node (lf 130304812884133) (lf 9371909858729212428340) (lf 130304812884133) (lf 130304812884133)) (node (lf 12618104422856248573974) (lf 1153051256106614792) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 136905641238745) (lf 900827139937992756))) (node (node (node (lf 2751537159) (lf 918828887084204060) (lf 2751537159) (lf 2751537159)) (node (lf 136901614297257) (lf 17046683744) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258181) (lf 1071946878649942052) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 1220629) (lf 9371729708147047514152) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 138002668584998) (lf 680003) (lf 680003)) (node (lf 68726792233005) (lf 14497022000) (lf 68726792233005) (lf 68726792233005)) (lf 3473761)) (node (node (lf 88858040197222780681601030) (lf 139649520484396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323533) (lf 1130537662861443182) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 1108015265201700972) (lf 2023543) (lf 2023543)) (lf 1335324)) (node (node (lf 91277957943850287122169870) (lf 12214599734) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 761939) (lf 8560181039900245147660) (lf 761939) (lf 761939)) (lf 2056427) (lf 13087719478)))) (node (node (node (node (lf 1597573) (lf 13423370312) (lf 1597573) (lf 1597573)) (node (lf 12148170899) (lf 786496) (lf 12148170899) (lf 12148170899)) (node (lf 6241755165) (lf 1044913185855160334) (lf 6241755165) (lf 6241755165)) (lf 9445881521099733975230)) (node (node (lf 42334217805837) (lf 918834384642424860) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564843) (lf 1130538755527983112) (lf 1564843) (lf 1564843)) (node (lf 7449927751) (lf 1044925280483311652) (lf 7449927751) (lf 7449927751)) (lf 3391797)) (node (node (lf 18790662164) (lf 9150503887250951602216) (lf 18790662164) (lf 18790662164)) (node (lf 1035937878814244998) (lf 138001998348358) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438094895) (lf 1108015258624950320) (lf 69826438094895) (lf 69826438094895)) (lf 3482023)) (node (node (lf 101166412497032) (lf 9298077843139431333934) (lf 101166412497032) (lf 101166412497032)) (node (lf 53331750412361) (lf 118756382916616) (lf 53331750412361) (lf 53331750412361)) (lf 140204310421687) (lf 900827139401121836))) (node (node (node (lf 4630618117) (lf 138549404860494) (lf 4630618117) (lf 4630618117)) (node (lf 103916265447573) (lf 13690847308) (lf 103916265447573) (lf 103916265447573)) (node (lf 1585320401457348688) (lf 7674584206371291693076) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326211)) (node (node (lf 1216014783430647818) (lf 1117002666804314140) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 8389107741) (lf 137998239055886) (lf 8389107741) (lf 8389107741)) (node (lf 13282196222757368004648) (lf 1071975469576732708) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178821)) (node (node (lf 1335331) (lf 783720898397323308) (lf 1335331) (lf 1335331)) (node (lf 128107132035271) (lf 17181925444) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577880243) (lf 118761215098948) (lf 16577880243) (lf 16577880243)) (lf 3416479)) (node (node (lf 24741897609229) (lf 9372062977818008420398) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443449493) (lf 972886380290555912) (lf 16443449493) (lf 16443449493)) (lf 141303956300021) (lf 963865988708352046))) (node (node (node (lf 2617368583) (lf 16913031292) (lf 2617368583) (lf 2617368583)) (node (lf 65424633159703) (lf 16912449614) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990887) (lf 972891878788300822) (lf 1990887) (lf 1990887)) (lf 3211535)) (node (node (lf 14026907785) (lf 139646433230876) (lf 14026907785) (lf 14026907785)) (node (lf 17114325167) (lf 140754333909014) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 936857579513495590) (lf 7449976939) (lf 7449976939)) (lf 3162451)) (node (node (lf 99517413499013) (lf 112161729380396) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772262603) (lf 138004548747372) (lf 15772262603) (lf 15772262603)) (node (lf 16443662517) (lf 140751985492038) (lf 16443662517) (lf 16443662517)) (lf 94568939094044)) (node (node (lf 1062944631225090188) (lf 139650057355316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804250415255) (lf 828752500785184780) (lf 135804250415255) (lf 135804250415255)) (lf 141303956185273) (lf 963869287243235380))) (node (node (node (lf 13490004103) (lf 1116987273641295900) (lf 13490004103) (lf 13490004103)) (node (lf 136351858475176) (lf 139654889193596) (lf 136351858475176) (lf 136351858475176)) (node (lf 7315693605) (lf 101166076002340) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 12147925139) (lf 900812289283194920) (lf 12147925139) (lf 12147925139)) (node (lf 11953940561512800755778) (lf 138004682096678) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 139104127639725) (lf 135252279214128) (lf 139104127639725) (lf 139104127639725)) (lf 3162467)) (node (node (lf 1384489) (lf 7896017207143898185774) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 140754334695542) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528440148023) (lf 9076870070726705397868) (lf 66528440148023) (lf 66528440148023)) (lf 138549404860444)) (node (node (lf 130853629149326) (lf 136351656640566) (lf 130853629149326) (lf 130853629149326)) (node (lf 1827037) (lf 9076861010750892507148) (lf 1827037) (lf 1827037)) (lf 114852565098911132447113276) (lf 13086867520)))) (node (node (node (node (lf 1204363) (lf 963882483530252364) (lf 1204363) (lf 1204363)) (node (lf 8929043885775664726162) (lf 17046683712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980353229) (lf 140749837549582) (lf 16980353229) (lf 16980353229)) (lf 141304291885304)) (node (node (lf 13758472331) (lf 1135007169977434140) (lf 13758472331) (lf 13758472331)) (node (lf 2056363) (lf 137998104838156) (lf 2056363) (lf 2056363)) (node (lf 6912794663) (lf 972886382169604132) (lf 6912794663) (lf 6912794663)) (lf 3506487)) (node (node (lf 33537050976269) (lf 1116985074618318888) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535120453701) (lf 138004548485228) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452463) (lf 118760544862278) (lf 140203773452463) (lf 140203773452463)) (lf 3277173)) (node (node (lf 1400875) (lf 1135002771931119662) (lf 1400875) (lf 1400875)) (node (lf 14027423944) (lf 101164196954120) (lf 14027423944) (lf 14027423944)) (lf 9372063017957968363734) (lf 94568939520044))) (node (node (node (lf 9463472261) (lf 14362894422) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025301) (lf 1135019264605683788) (lf 134702591025301) (lf 134702591025301)) (node (lf 193520556802128) (lf 1098959680723877908) (lf 193520556802128) (lf 193520556802128)) (lf 3514795)) (node (node (lf 11745222795) (lf 1144026463994478620) (lf 11745222795) (lf 11745222795)) (node (lf 138551150149804) (lf 1130512367651176462) (lf 138551150149804) (lf 138551150149804)) (node (lf 13282196222757233557544) (lf 9076861023945032040484) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3342661)) (node (node (lf 417827) (lf 6715425585324827770924) (lf 417827) (lf 417827)) (node (lf 128106595147913) (lf 1130533262130511942) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528306159669) (lf 140751447654468) (lf 66528306159669) (lf 66528306159669)) (lf 3359103)) (node (node (lf 59926672416781) (lf 918833285130879028) (lf 59926672416781) (lf 59926672416781)) (node (lf 134154915823764) (lf 8560226073697495678984) (lf 134154915823764) (lf 134154915823764)) (lf 141303956299993) (lf 1116988376039227438))) (node (node (node (lf 9597689991) (lf 1144052856904466556) (lf 9597689991) (lf 9597689991)) (node (lf 11437512784544503480342) (lf 14362083414) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1925315) (lf 1153056754604359702) (lf 1925315) (lf 1925315)) (lf 3424537)) (node (node (lf 1204243) (lf 1135043453861691420) (lf 1204243) (lf 1204243)) (node (lf 175926223028284) (lf 891802890870751259) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040943819) (lf 127557845188646) (lf 16040943819) (lf 16040943819)) (lf 3490135)) (node (node (lf 8412490009117514285188) (lf 11543363628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551710733) (lf 1130533264412213352) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712114405) (lf 1153049061244076102) (lf 16712114405) (lf 16712114405)) (lf 100066497314844)) (node (node (lf 1433647) (lf 12214337590) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 8560027917512914272268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445854497302812360888) (lf 12080930868))) (node (node (node (lf 900812293645844612) (lf 819750793317302300) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 499739) (lf 1130485978969063432) (lf 499739) (lf 499739)) (node (lf 15906709733) (lf 1044925280483147812) (lf 15906709733) (lf 15906709733)) (lf 3227943)) (node (node (lf 5838659603) (lf 1144006672785080360) (lf 5838659603) (lf 5838659603)) (node (lf 11953940561512599404548) (lf 16845832240) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 139104127393965) (lf 936857579513495600) (lf 139104127393965) (lf 139104127393965)) (lf 3342691)) (node (node (lf 26940786663433) (lf 819750794927980590) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028331806791) (lf 639585916427550728) (lf 61028331806791) (lf 61028331806791)) (lf 65427854778423) (lf 900812295390167080)) (node (node (lf 35737416622125) (lf 13422362688) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827027) (lf 738668406764765198) (lf 1827027) (lf 1827027)) (lf 9445872513900345131228) (lf 548928))))))
set_option maxRecDepth 524288 in
private def p23118 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c37386c90d020c340818e909d6f14cc2cf4eb587163ac47384e998a4611742d24e71892e0e2c185444388ba148a1e1c443171232a41e182f1094a0cfc18b43c399523a9c73843bf877e0fe41e14e71993a110c5c48ca9191a3ad4634819500fe324c0148195093e017409d8277019e094463d8c0903c205d43418e990d4e11a436484d11c6e12847384eb5868e329a747c05d02760bac04081e11caa18b4398865701611ae6175867d0e621ae4747803719253ace1858eb1816a19643624eaf880a10041ee4ead853607ca755c0cf181138a6714867a9d4b0a440f94ea3876e3aba74dc26104ed08de11b8231054113ce26b84f29c9f1294178833b1c9d39f673e86c69d330bac33e87310d720bf2221cca91d363aac22145858b0a119a221c44308823ab474c8c6900a23a9274cc443088232740298ea3094231a46568e8500e6192c37386811d3205c2751cc9d00a63ab4742807318d231ec22184410c961b9c340817103be3a8a757ccaf08f2324a756ccab08ea324a74dceab1d351af639886f9089118d631a86bc8e471c6439787229d5731a4754c17f18f53a9e74a8c8c9d4b3a1c32586e70d0205c40ef84a518f63a8e0f18e9f19593a860f1851a9d3f13642914e9d878a09440874e9b98d2014474386470e621ae474b8c929d33078c63d4e9785d200c417e4e958bae32ca749c1ad054138c671886b89d2304ec24f81729cd739ac6564e8f85fa324a28cc4d70a313a3625085229d1707840b84e898e5e1914743c0731d0b00c46494e8381be043a740c103061939fe6df86c29cfb1b9c3404e7b8bb232ca73cc40106e139de09d81731cca05c41288cb103be39d625386131c8211742944e739c2a1c02738c38b195939be0f181709cdb0ba423c82fc9cd7184c6594e698b4214742334e6787520f7a732c2571c99398e18e84bb1cc311bc6494e5f8dce192a72ec06100fd396e25580630631396624085cf09a1395e24085d109a1395602a80810019393609d8e4c9ca704ec0f081710162394633f86598e4a1962727c3d50631393624a805b02e50c4e1788312849f019c18b424b849e0a3c1254e4b87a60c4a724c141008a056a285c0e701f5141e285844d0a0d1a3638b868c9c8f124c25d41ef834207ba722c2cf04c5390e3538708829704e401a81c10295169e2f585e90c41168e2d184570b4d1d1612d87450d3b1cac34e4e41894e184c2d04e3f875614e238dc7310e3538f60a181a7004d389e0298e269c77077c2914e398036119a71bc49f06170bac1854e3585d60174186471f8e261c7a719c5270c8938961938e248ce301cc3388e318e62191a349c7250d2538be25c8e2d82e238ae29387009c531cbc3484e259c3e38940394e2785d60c2c03986c11c4b1cbc3224e23834a07ca710c4670bda14d42054e1f85d604ec33d86c102e615dc1864e1d8942133270dc28b0d521d043504e19858a0b7270bc2c505bd1ce615482de8e531ce42d7863b8c761ca217dc2e905f5385639786c09c2704e40a54e118942132a707c2e908de0cac17d4e0d8ca619ca705c5690c05382621982d90c31380670084389c0f106c1b94e058bd610bc2ce86169bd30b146f445538aca154c2334e03856a13bc2fa4e0185c237fe37886f30d6118162f4841d0ab6181a04cc41f0c09002e2f486030c0a14cc24284668007002c0018363013137f60a08043091208f40c781608c5f0034317862c9bf7137c1ad431b80d20c6a6fcc5eb0b0a185c1ff85389bef10ec3078df58e7e1ba232fc72b0cbd0c6e17883db09560c6a6f9c2d70c3537c624784bc9bb311c40a54dd785e23762004c0090002375a6f7c21d054137b620d83769bd708541324de985560b826f3c72f0e013796073810e8c3717ac30d4ddd85e237726f1c3a908151c3e397870e8c6b18d43904ac7958e102a6f0c6e70d79377e39886709bbb0f5419a83149bb712946e94dd987aa0cd418c467981d20a8231cc6390cf1375e23784bb1b6a0bf26eac2f10629374e17883169ba3121c2824dcf89b214826e6c1a503f1372e20d83ba9b930bc418d4dc79b7a10ea6e2c3a90781370e35d86538e4a194a367c7410d9d1c2e392870a9b8317a43024dbf8e621ae236ec7410db91b4633286ea8c7b18f4368468b8e6e1a2a6dec7350dd51b7e37986de8d3f1b7c379869e9b771af437386769b73107c1bc4db78d321cac33346158bd618526dac6b90e621c0a6d9c543056217ca6d8c4d90a0536be34c872b0e7136b6253852089ab06940fa44d389a6112c26a4dab88ae11742904da9889611342904da785c61cea6d2c08d09ca36726d1c4a70b41368607c83c29b330abc6cc4d9f828605141504d9d834a07626cdc5e9057a13fc30346f78bca1bda6ccc5e50832150c2f94d979b0a0b7a6cac6ab0ccb1cdc3324d939b0a0b726c8c14f0572074a34bc7370d2d363e17982f50815363603483169b1708546c4c1a505720a826c3c11d0832049a6c2c7350d55190e32186dd0799360e105825a8def10642f946b38cde149e397867a8a4b149422a85268c831904359462b8c561bdc224468f8e821a3a6c0c3a907791cd639b87348e7f1d0439f4d7f811a0762335c2b903a918fe17082e58e7e1d0435442e38c7e19aa13dc2e504f60b8a21fc11d08260aa4093443d86ae0dc21f6c43f07da10f26bec2c305c5) (ReplayFast.packedGroup 6 0xba417f4175827605d20b7c13b02dd0c36175830c82e304ec0b846118bce1842306c5e70c19182e2f3860a8d6b17946d945f38bca17ca184c2eb061117d62f285f48c1f179c307466d8d6a19b2353c6f30de1198637986608c6f1a9c31b464d8d4e193234ac6e70d2918ce37386328d8f1b9c36346cb8e2e1b2a342c7170d091a6639586988d471cdc35146318e6e18c2366c7370d990fd63a083f48d371d0434d46898e261a2236ac7250da919463988650874f1cbc1d346298e5e18a2224c6ff08911b5e37e84488d4b1bec22443f58dc20fd2351c6e307e90e9e36b83a68d2b1b6c1d346898db20e9a145c6a5051518c6351828a84271a5410941a38d12068a006c631001918a6314800c8c6718cc00646378c6e0032646c45d0a0531ee24f805d07020c2a634c4a90625313e02c8e70986f0174748424f85e2093a23bc5ed1c7d052e23b814a9813017471b4bdb85e637ea04cc5e901311c260348ddc8def01a46eb45398bda14e20d8c1430361185e2f586168c3317ac30c435b85e60d6a0b0c14102c105760a0815c82bf05040af44e38bde138a301c5e90c0518062f486008bff17a42ff431985e20c6210fc145043d056e0a0815a8c0f17a430346e5856e1bda360c2d31c0919ee2f58e08862f107c6cd431580b201745ff423f85360a5c13241dd847e327433d805903b908fe11f8315067a329a18ac2f1047e0c5c030831507aa329a0eece4f1811075e0eb829103b90c5e6278c69062e329a341c46f097118b61fa828b1ce61b9218bc23f1d5608fc18b805b0cf63234658849504ae31ec0c08e4d0d061a9c3848bdb0b5a32bc649867d0e6218b436083b7186d2f6e72584b7062d1b0611f813b01c203543608bda99270ba46494e1f830238ba659c063195b12a46e94c8d867a0bc41e98e5a8cf70c5c64e8e77194e31ec33d8e4b062e32742498c8d196231a40c08e1f0e5e1c047314c8d9c963234656867b0b560c5c64e849307ae098463485a3030238bc7354cad98f6327418b8e77189e0c5c6348e61193a19ec2d58cad1965379e2498e2d1bce391a360c0331ca919ee18b8c9d1cee31ec11f8e4b18d204ec18b8c9d0926060472387010e5e19ec0b881e11d5505ce09d849305d6391c380872f0cf61b0474081729b170b3c6c54e778642324a739c6f30d49392e7308316995b0c5c24981811c5e32b473b8e4b1cdf1a9c3414e63830212e2716c13b05d619ec36081731d3a0c326f8c181027637c40f18e2c9c9f033c11f46b9894e1ae2725c31709261c2425c4e2f8276078c7174e2b9c5612e2655ce73097132a62558e4a9713365416d423f847e31ea17ec2e905f9242e09d81728d73184c2cf423f994e08fc73d8c8c8c9704ec737423f97120c5c11f832f192508fe6558ca7171208fc61b864b07aa1ae2325cb89194e3a5411f8c37191a3aa401683170316044462783eb1d3632c4039864d0d4e1c24654423f9956329c74a8b89062e062c646864b07a60f546588c4f0922013c11f890b1c9e398a11fc3170b5a32bc11f82788c97329c6468cab1d2a2e2418b818b0c96313c03480e7021e09441308c69196204ec24a805102e61a0c35387091952242c1db85ad195d32a618b818b1951192e18b818b009e31a432584ab09520edc6588cad195e16b47328e2b1be1192e18b818b1d0a192c0394e4f9c9e324a325c317092a192c37386811d463aea754c05118d13a8e0338dc89d1311bc24784b89957329c5c48317031632741948cab191a171c2e98cb1195e3aa438386e70c963a242d58ea29d773a2c6044ea380a60c5c194818b1d46324c7278e469d5311b42d68e46995732745c4805319553a9e26c86130a413a267448c369d2b0c5c257819a9d13014c18b8329031600b40394e4f80620c5c0c58e438e0e3636373864b00e532ae18b84af069a0fac7428317193a124c1758329078a0c34360872f0c8a062c0394ca9862e324c237831d092212e22c1c64d1c8612e219dce430c990c5e6468ca91d2a32a474484a505e20cec18e8583062e2e222c1cc691d5232a474484a505e20cec18e8d8d0b0631a412b8ebb19611c9e34184490d4e1bfa37cc0691c9d160e19d8ca918f63afc64982e908fe32ac2408caf08d231a4028813b1d12129418e8ea700ce30240f0816f0cfa1a0c39886a70df21c9c75d8cb1093a14ac22484d7195a0c4c1e285830c1236a275ec2f11d7936366c68c4e9d7f0cec18e8ca91d1212942654ebb994e32a474484a505e23aec19d43bd88360ef218bc063062d3af618e83169d770c747254ea79d120cec18e8ddb195137de2138df69d1332a47538e889d1f11e42a44e89993a3a2464646558e5e1952388c7250e213a266548e89032a3a3a75cc1bf08ea0d9c2794e8f86760c742698ca89d132e2419d8323192538a671482049d0f077c10246b98222313a350c04100fd0f0e3a086a105150cee65483c30d72019c6048063171231a4025801d194e31ec19d84a502fe3a1c32586e70d023a2c24e8e4b19611ae61e18ca9193a32347448e95194e31a402f8c0918f607840258061189e127c09d819501aa2f6c7478c371d461ae40ba825104ed3a3e07080331d1d3a261e18c9d18d2127c5c48eb918f60194604804b02fe3a2c744867a9d1704ec0bf8e8a9d732e246278e85193a31a40258ea900e6127c175864d0c96)) (q (ReplayFast.packedGroup 6 0x1d04059466185a2099a1cdc54d08cd0cfe21c86a30dd5087602c8c4f03ca3ac205cc21d08ed02de0d68466800f02e400380b6862b1c0c25a4309847209e2001c30917fe0774001833f180e127c600831d18160d1c606831518090cfe600831d067e30346028495062b060434187031b7e02cc06a8bd08613000c18e81dd06120e0402c831518d60d1c636849306161b1436a80d5073512fe2b183b8873732bc1cd431586120774001831d07021bea184c003063a077418a8c67067e018c1848c6d01aa31946578bd3073612fc05943158006077418a8661068e327a39bcdbf05ed1b4e23a8081006e06fc04d8dc305f502d60f080570169198663c831d1942375c56f8da10a4e1c043418660862b015c19e833f01aa2f7465a8c7d062a020424a8181116502d60408363016a1954369839a8e5702cc6df870308de12d238bcda91c390c5664f806306291a1e1b08e0e8cc3325419e8c90897b0b4c15044479b5616a2222c46b09690c662548dc8862b0e146e484a9196d0c261c28dc9095231ba0f3c0f701d902ce01b8bfa80070c54001880f180611146054003862a12bc18c800300da077425e81e705d60e0402c87171892240c06a8bd30102063434386610166195c32c86c506160c2422380ff0c5e00cc08d471783ce07741c083190df703545ea41e7862a079c0ee8319097a322c65285d709a512f60bb8195097a0e0463180590e2e31da25ec19503ce322a18ac31900060c545fe8bff181a016c24a8c0103021bec48281031216302c1f585270b5612f237dc3151962066218ac3190006077418a872b01aa1cdc1c08ca118ce31e45ec8dd70df51cde40880551206375c5ea8c6d17a6124c040830b0d8a1964059472b862a0c6400181dd02ee1cac1c08bdf19411cae4088055033205dc06a8c090e6e2f546368bd30e56319239bc3c90e6e2f5463985c707d530266508c6718f22f6424a8bd7810222ca408cc4d07022042570c1e102e1203e0ca8c02888b176c26943198632111440785db07d5203e0ee8315101d111618a844503b92b7e24a849f194122ce0f0872486330c640ee48119892015c6268c511896060438b480f99160c7c64445b9894616e475b4731991e318c0c08c768e5700dc2498bfb1cfe0c32389c3bb0c5b10141b944bf8daa1aea18cc71300c60c6464a832b196912f63808383897e110425e437d8e0212d218ac0631ba9079e0318318824310cc09a411f86b2022a06fc29b04d100fe31986808007077403080df002600a401f8003023e043c1288d9b0242079c5e88c0518020d8c18a8bff06fa127c39584a10706300c72b8c1108f20bec35b852702ea08044ff4383921619f46df82f886fb2ffc60488110d89079e1c08bd500b20e045e98c65195e020405986570cb236fc36282fb08820c2a090c0df002601840878003063200fc63c8c0717b202041288c671916015c0f082610162328c32c849d1b65047e0308003063207743898c9d03ba329418f8c9a8007037c009806117ae043c1288731008200fc01481dd000630346038bd1180a2ffc5fd86b70a4e30dc0c08c0080070e041be838319422b7c5708bd9192230d4633808105d22fec09d80570d6e1aec31486550ca6039407180030162048408f81e703d218b2398c1dd01be00fc3988029101e30345e88c0506c62fec35d88118daa0e6a407cd9b01be2f5c0ee803f0e620104014880f1022240c4598dd700b22f545e98c65186231b40408bfb01e218a435b4bd580b231ec3628659016602e404081e117a9375e6508c67030231e2398c0610e6136ce33f81749b3701e406f4caf97a60d8c6324bd780c237523a0cdb50d051cc66ea84458e821cc206fc06103ba375406f807f02ee065463b8c631806322c24f805703c20e0422240df80c201fc0308dd503ba2f5c06a81770332037c65783811963302c1f585d9182532be6508c0718ce31e45ec86fb892a020437d4c0f8d0611bc01d87031b7e0bf25efcc6718f212546d085270e021a0c6484bd782ee01846ea81dd1b3603545ef83810e6332841958c90888b05c433f8659016a020406a8bd681bf05dc06f8731088a16ac1f587368e6331846078caf0e6209446f24445996211146064cb1862a1c5c2228c6c981f0c541758c0118c22f5409d8c09195e020401986c904a23a0c31b4bdf9b3632c406f8325062a31b46078bde9b43015c0f0849502e1366e6068325180d32c663c832518fd32be6048ca79cfa30da64ec5d507d5325e23f84ca99270e04607c1e10102127c39240df980e2f640408c6718f2078402b80df016a039c32c810f0cfe09440b74bfb86c6383a3a0c325063e325a39bc315181631f46358717893e078438b8c08888b124c25e87010e0a385436a830b073601645e883631809037e63c8c0718ce30d45ec813b03c2015c0198081016a195c32c867f02de05c41288445021e037c3174731862a30cc5fd8c3118f6127c0f087168e5f09442d4472b87020dfc6074725816a39440b847178d9239bc0b84713993e0c7c64a4319894a0c6237fc49d1c491bf62538e688df7015c72946f3892a387a378c4951be11b9e0288e8a8dc704e46ec46e18bca380a36dc5e91c151b6620d8da0824f047409345f78bca17da0a6c139029904a608e8128824704740914125823a049217bc2e905ed0be617482f885ff) (q (ReplayFast.packedGroup 6 0x35d46748495088235846ba8029095202b40338ebd1819087e485825104e903a6074821e8dc735d401484a9015a019c75e813909761254674444180aa2f346248055179a35d4194849318ca19142938e15061a0f1437186f718b604e40568ce9186e09446f284408def04e40818c3719d11b8e09c80ad00ca33a462d8103186d1a7e09c8055179a013c03945c980aa051c0cd81728a1711c425c41738a1633a422b8055179a05cc65f802f00a204e403986471b7e31ba285c173197e11c46ba802908d211ec6bc8d7b094217242664457815a00a418e83890df635821c4c067195905ce0148055179a0e240b9831d195a35841948d750942120c2674173871200a40b98d61095232b46e483e31add110e6e48055179a35bc1ea88e482e734a402a8bcd0886311401681731aea120c67480510272351c6188c770051110e0b98d75008e314469441739a5202b40b9823b08810ed66c6868082e702b40b98c5b076a11066048c4487a338ec0b843b587120504056804701ce142c0b0815b08a2009c71e808503b105ce02a8bcd19d2014409c8111188a011c0b9438980aa2f340568ce900a204e4007806700ca358462d83891aea0ca4694880f02e7058423481730b5609e21c4c0ad00ca316c0078483101e0582056c055179a33a405683b502f60e240238cbe876b0ed402a8bcd185a01346a3803100e619142938ce907a20ed402a8bcd185a01346a3803100e6191c6df844105f90f465708d16876b351c02a8bcd064635846b78029065e35d4250831d06260f4463980ad1a52176c26583b5089a36a429182d70c2e07cc31382910c0d0e260568ce900aa2f340bd8183197e34a46288d7481c3115c22140ad9a5231146b78055179a044461686e31aea01545e6802d009a33a40c186f700e61914293837b0276125448581e9015a358401484a918b601a41ea8dc8815b00b402680730c8a385432382eb1c4e0c341c480ad0c5e038407280e304b61a7c1e646f780aa2f340148331065235ac6b084a90dee2392371c055179a00b46748c2d009a322465f817b17be358424f8d1715c21a0472f86e300e5322668b8191090600a42508055179a00b46748c2d009a05fc5ef8d611ade127c2ed86e709a21a0418e8d8c98f7011c6284c799a8e11f436a4c778ba23872639c481063a132c2e78d6e8a17011c120850a98df0bf46a34243808e1224121816097b711c45fe4087810e2f6a636c6ab05bd319e349820489c313840d8481188e2123c4088bfc98c700ac0268072805331b46338c6317ee35dc0148d75091e04e402a8bcd18de013461680d31ad602cc6a34c6f98ce01545e68c6317ee00ac09c807298db397c3838c671aee00a46ba848f181b04e46064c698b0601ca633c0291aea01546338bcc98c700a46ba8055179a318c633c32f1a8d319609c805500e62f32631cbff027201545e680cb185a01340398d77005235d424781391cbe1c1c606c6831a8d302602a8bcd022230225ffc05518922f3219bc48f06fe2ffa014c02900aa2f3419b8d6118c60c9c6064c639a8e35dc19b8d61092e01545e68029027200c4713837f181b034c6b5433780aa2f3419b88b380a233a219bc029066e35ac02a8bcd181a22cc624c0311a8d22ce68b8d77027201545e680730c8a149c674864b8932192a014cd171aee01545e68c2d0052149c6248ce8805334a40148055179a345c02681391aee1914337807318c62fdc0408c65188a2f7c6b08497071622cc6744c6598c62fdc18e8055179a351c1918d611ade0edc6bc847917fa376c65f800f18a1318e6a38055179a0cb406c8d6a805301545e68029005e00b465f8c4518a306442418c4d84760582624c4990dcd0cde252833689c70d5c2714c35842a099a618cd7908f2304617e86bf0c9a01ca606c055179a0cb46a34c098256316a603ce3302e130162ed834109a50cde19b824e97bf01545e6811118b61be46b748e58222316a407c055179a0444694823b18891bee02a8bcd0dc70c8c6a3413980aa2f34674817f1a2d015606a805500fa01540bb8d2919d2345c37d8c5b00b606546ba8495031e32fc5fb803503761b8c337852715c230b402f817103c635dc6ef870317be32b46b080b501a235aa05ac325097101564078bf71ade015405a813900fe0c7419e83471ac2351c6ba8493016504e602a8bf71a2e010c6a38cbf03ae06ec47240b59a2e012c031805f1ac233a46498c2c80ab345c5fb86fb18b6351c174803706c630140678c2d0102015409c80631ac233a418f8381016904e637d8c5b17ee345c350807f188a010c0708cbf027206ec314864f013530166b78d17068e30146ba46fb97ee35bc68b8d470df60c7419e8343068e35846b58d75092602cc602c18119d11bee5fb8c051a8e345c72e8043197e075c37d81bb101e23961c8836306ea2392602cd291ade345c0bb818f032a32fc6ba8ce908e206ec24a8bfd0cde19cc6ef85270d261c0c6d08c2d01a235ac25c8205063a0c940f18d611aee0f546344bff99560c2a5ebc05717ad2ff601a81bb1c252fee1a38043032639725efc46f1a8d2f76244816097b3112c6e94bd5808601fa5e9c0a506e92f4625084ce95bf120c0af48119bbe1c0c25c480f81b635aa3a0c05d093e192a37dc17919d11b5601e82fc86f712540c1817086eb0dd41fd837a8167) (ReplayFast.packedGroup 6 0xe2c417400b9b1e002a76ec2d70a3e07d25ffc42d17fd3b6e738874887f30fe420283789db317d46d3858899130fdc6444ed78bde06a41504ed5857205642b082469da712bc0ce4ed189ca14ec4724ecf842e3622766c419056e049c6d386e49d97221c0b188609d93106c1b84ec789b20752762c2b9053608cc0e94ec38206045a05bc29b052202da760c29b0522091a29cc2190a7118d631a8e549d7f091c124804702bd1e863cf87a108cd2116422884908cd154610c85511bf13af62b085de9d770ae46c48d9f0432119a75bc2a11d62102a75ac53b04993ace32f81188b2f166c2cb40c7818e07da758c35706b206c205bcd9f016e0a824c1c2c513053aae6ca827a9d53053c0cd49838586260a753c21905413a8e227844b0b493a762c8824c803f007c0874e958a6a119a748c725182d3a3e02f81209d1b0d441a480631b913a2e04481b09d0b055c0eb4e83845e0a82740c7190a9139fe21982d90c3539f628f84669cf708bc0ed45978b2e119a73bc3ab077139ce0d484e29ce3190416f4e6b8dca03bc29d83be9cd314742714e6385a20a82730c15f00860d4272dc58704c9395e10a88108b230a6c0ed45878b0e16442334e2d84120922330c2150cc102b60c280ac9bef179c6fb4e2b8b9638b26fdc3251c55126602b84989ad712546fd4c45855635aa5fbc0591d690cde1928336816b124c05a40b3865602ca248c46d09212b861578bf690230ae46224695830e2042184c5cd06111a2602b8ae0874f0bbc34a421385de0e9a0d1c2ef0d1104fe09f8212827b04f40d14d75856635d237dc2cb0df5305615d8c148b130adc2c4413980ba04e20aec48902b9395601d8e6c9b4306046d04ca985e232a2729c38b092e079426b851a810b064c0424d75882e35d2728c417171235d2727c41705be36546ba4e4b88260abc21c86d11ac130c615b84190cca1cd40938c310dc91bee21586fa9c7f109c21c4e3b8846104c21c4e399556102a306c4391bea183260dc2cf03e5305e21982d90c2d30562ae860091cb0ae44728246970b0ae4138814f11ca31122c4c4190251161627f809884bf16242c2412185b2048212ec25f050609721bdc05106f52e060308de496ff2dfc5c0818b030630525c0cc1b02fe305a5bfcb7f170206045c24e3787a6168a719c4d91c5f12a42904e2d8bf2187a248c4910b5a12ea715c05d066d38a671581709c4f156c3014e25814a14021e8c49f00ba149c1e84e1f807a11f47094e0f803a38e2706c46f05f5371e6e385f49c1712a42914e03808a380a704c5d7099938162ce82688c6b18d474745cf8682173c2694e03890e07440af4d8d87163632608c34707b91c9625385228dcf014c0188c10876b0ed4373467188fa00f43388e12893307ac24c83850e4937f60c18e4c9bf711ac0c184b89be3106415b85f49bbf174c1f54ddd883217d2357c68d0d5d37660f18e290c95318e0df8c629b77162c1ee4bdb807a11f40b98dbb05f519ce3398bda9baf13647464dd38c3a180a6e1cc7b1bfa0f026d9c341077136be706809a9b371284290421d81020e2c10e4d93894e3a9a6c6c0591d652f6e0c38bda861b014c186450588aa14126bdc15703a535e623f83410995319e040809a98c70d944ab458388d6062c19484930b06318a369c3670da51c363868de105f519ce63386728f7b078c3de4d7787ca0f7236dc41d05761b6a0aec23d02b935d604b81289adf12141dc4d6b8822365c2fa469d8d3a1ab26b0c41317ed353e083810b004d351e21385e7023a104c3514d2985e60dc268bc5550ace119a674c4270dbe331e6fa84388dbf0b2c36f4cbf8da210e265bc2d90c492efe69c8bbf0646353a0e3c2a703fe071a632c291051a3192658c58b03f710bc30b41f783f60a5c0fb46e1881e371c37041c78342071a1b5c09706d532be20886b499570ec40764c3181de30c2394c7290dc9328e243815c8dbf109c36f4c9f882a1b8264ec6330dad326e1638c5b8856316a64ac2c70c19115e22b83cc99270c041ee4c91814202740134c8f829e065a645c21504913226200837698f315bc25785b098ef364c2f942dd85ba36142fa436986aa0da25efc2b117be17ca639c73f0c1d31be0bd8cc698cb030c0f9472d8c821cb262dc5710c19314615b841909ca17d2624c5f903a931160a78246986314ec1244c2d86aa0e3a606c6a70869302605281d8888f129c2234bff8a2e183a5fbc0f5024d2f7e6d7822a979b0934472c29b03a91b8e21686e2916713bc46d480f87421a8a37dc57d0c191bde081825a8dc70b2c36fc5730c191a7e06281f88b9336a45e844418882044a22bc6df0e8d110e244815c86b70d6c20544418cca19720adc04702b50e0e07e856f04cd087e241815c82e711f45fe408589060156021815e805301543238dbf08ae31e4014405588ae2ffc02a4029805202140b94139893e05c202ac05518c902b63388bfc810b32fc0c88d2880ab01544598bcc805301545e688b3088235840428c45005212a405680670885021602a8bcd0882358410f808517ee00ac6ba8029095202b40338ebd027201cc72f8707070502166a385c9197e011c0a082f1015a019c042802701ce316c0148d7509523af402a8bcd006211bc34f8e5f0e0e1b8a10fc5ab1a52172465f8d75027208ec67484950dee1c04293821e8def)))) (q (q (ReplayFast.packedGroup 6 0x18527d7cdff1ea937d66fa83ec89c713d42714fad89f615943034fab854a0b7a7d2c42308713bee1368efa9f370aa47cd4559857a1562734c1ad1cd12ffe1668bfe9ac30abc6b04de780ba379a37fc05d0dfd371e2088dc69f2333140c18d0c9efb0aa47d24cdd830e05e466e4c73884e31cc21c4d0f858e0b141618988978b3e447be8baf06562f12670cce11a1e331215ac2b50be53ea615981289f4f327c4364f9b85663e6a7d2cba302512e8667d8ba1064633fa7c9cda7193d35fe6188589053635fa7c6cf91175e3e4c5e24b979f1a2f140c08b969f470aec3034c0d981a1d1a639cc730dd13e8614a828d048d3e7e1f68dff04f511de10c84769f2b05047ca4f9d858e37da5cfcb9f15fd3e6e15b89529f33004c10b80f71e45079e1d681e69f0308647c04e4f8566393a5cfca8503162c725c9cb93173d3e5e15481289f233e446a083231aa93e560a181d49f270c845db4f9186520cbc6974f8f8902120c1234f8d82fe062c66f4f0585520a9c43b4e518566080c7284ba78576345c303460d884e18325c9cf05174e06045c94ba79e0a2e9a7c5c141032d3e2605180269f0f0854169826283cf085c0f34055890e01527c2c56b048d3e0e2088413081e22f27c0c55708ed3dfe2ab8ebe92a328144a88d7511593df66a68d6306522ef25e6c2b917993dee1b389549ef30aac16f4e8385520a9c15588788c37165c30d4235846a3a0a25ec5eb042a12f25c5cf79171605f40c48b9697172e2c0c18c6a9ef332d45e2817b19bd3dde14d829104992e7e6608b9f030633c27bac411081e281a670c1e503c23382687c1eb1a1d31de1558c76930f0b0c4c34a618d4e0fb200fc4231c01006600c801e8a9f153c5304f5b9aea36541704f1385b23c4a7a7c41d1e9d377615b86650e6a16246ee808d1eb53dce23f8db09ee312242b6423f84de08fc60d456184e21582779c2d91de632c40874e959b1e3a54205455989fa15643004f138bd6367c7894f6f883a0ee27b6c63f0df536166c28e189ed7060c6654e498862399a651c9270292259a221c443194639240ad8f309ed30aac2fa4e21895638821e5c6dd07953d9e0d082ad0c613d960368118838b1a2c318822503893cb65368f2d12cd161615e85849d573aac570469d9dd61a7412e4f63857a0a82132c26f04c93d86243850080170b642f58d9f001637027afc58d0c35002e27b800a9ebb106c1e04f5b89ca075a7acc0ef078129c615780f514e22b8276dc2c71db53c9616a845b08c2148479244c988b61184290435189920fa41a84f4b854a3d526c3cd870dca03bc7a54f5797462b820ccc1410331389e20e8e26814f054405381d69e8f040c7a34f55858e0b7a7a9c6a90e7e316a771c2c3058e27d22ffc25f0a8b107c27d85590bfd0e6e1698ee28133107c04c860309ea13ec1cd453f8a7e15142244f51894a119a7a7c55b0bfd3d3630e8ef29e130b4478441c38446070a01fc05d007e04e2722ce4518353d2e29d8d809e9302ac0f94e45853639120f8cf110ccd02260f880889b33366479f4f47859615f43a286fa9e8b153c23b444181ea11027a1c4e506e93666336873d1b313d0629d85e08abf157c2a78e7c9e7f10645704db78d3a0b6a6d2c6ab1dd52f7615b84190cca1cd42c48da50be929c633386998d3208a2531cdb7045529862af84668bef106415b85f70b1101160228bdc93d729844f589f494c32984538857714c529862b9857d14c13cf615381c49cfb147473e4f3b8212048279cc2bb183a181a79bc249008e091a020c041032d3cd615d8569083a181a799c0f91b953cc620d8379080a0f02797c3ff02693cb62778a3c9e57120c240824a88bb117422a85a49e530f8c1d48dca9e4f04247224485890a140a76dcedb0c1d3c960a181f49e470914731815e9e4336a40af4f1f890e140a749c5ef1d253c761d483e31e37106c1dc4f1988fe133422a85029e2f0f0c0cf81f89e2b042408280269d4f106c6c04de38bda3a9a6e9c2bb0aba374a270c41b1bc5022604484e09e27107c04c84f500151bde2bb86f685c30a9c1704f118cbe045a776c2d11dd920864108823004d398e12284890491327610a8e62983b091c2438ebe980330740e08c0082db121c6d8416b82da05ac64e4d8187ca3602787c43102693c362c682669e1736143724f098862043409a45f78cda17da77fc40707fa0eea63fc4331b1d31be2508efe9747365416f4b87970e31fc6378ba2970f2e1c0c1818918c1002e2f48c170cf610cc253800a97232e94665817b190d2e1e5c3817d17213c1e22c845f0a413c160c5817f19a13c0e15b8d86971f19ec73f85c10c4d27c65e58187171d27ae4f8857113d53c061908bb4973b2e745d2818117953a3e0308e8e9d6b0adc75a4c53974a31040888c529db30adc20c8ed88bef1cf42fb4eff8946186a220c2b70882361a77ec23305413bee10a8ef98b1a0992774cee91def01840874ef581de093275dc2d71d753bce2c68c169de30b546c44eef877e0ea41f54eed8b2604341334415882a0d942fa437d8c560df272dc2151daa396a775c2c305bd3ad66c386e501de3ad212cc1ed05120962774c21701ce0912773c29b04993b9615585f29dc7167430d4e5b842a362c16785ef1cb5164615c859104893b860a781d69d77147c28e8eba8ac315840aa824a9dbf) (q (ReplayFast.packedGroup 6 0x644547831d0e83018c5ea46878282120c7694191865a0c74004829f05322d2c5aa8b1d00b62d943848ad503222bcc12b8feb16c22c240fa817f0b9b078c473419180b60a6414e8268831f17b42f584ab1fc105c60188686827317bc2f48f1f0a0207441ae8a79006e3832032c46d1c8e16ac5744009831e05dc3de819100122a045758af100ca2bec2e385e90bd6187c57e406595e212ec57c832f00c9039e1978af109762be402d8afb00cb00b4248405b8bda17ac2e38646805b1c0c6df8b068013063c0168a87005a063c3de8a8303222b3438085271b4229ec0bb8009151201743258a93161e04e40ef805b094e2a5c7328a7f00ca1c0c6df846f0642379c54680e7097629f45888a9480b717bc2f5852880132c3c016818f03222b343808527092a05dc02d85cd1f96077c543800902e11736016818f15262a640c787bd005a2a0c0bb8acd0e02149c32580010e82016c3818dbf0b9a2a547368a8680b700b40c78a8303222b3438085271b4229ec0338177063a0e24549864b00b629fc54683d51ba91d063de83b50e8232a61fe840707711d060c8818f005a1ef40bb8a83159a1c042938da114f61d0454b8e65025629fa588c3211ca92c3e56687010a4e063c3de802d150606440bb85ab076a2a542d68a97151a1d063a0825104c2393453f47418bda17ac71b8da315121d045494acd831e00b45668a86876b17b42f483b4959b063c0168191092a05dc23784b70b56169c54c464789560f4c2cf402d805a19f46df81910f7a191c58786b3159a2caa587c5ed0bd208f47b885cd166e2c1e2378acc8c8f1ef425d802d0a4e1c0433e8dbf032212543598647159b0cbc74b46478d6605dc2f485eb096e16ac3108b36805b01440c88177005a0c7419783291602192c5938feb166112ee2f685e9047a174c7b8402d83221ef40bb85ed0bd200b411e8f710b9a2cdc01886fe805b05dc3de81910d0212ec3838e5f1fd201440bb87bd03221a043838e5f0e0238543258da1092a242c128837b03be2cc455e86471cca2b4c0328fcb164e38d41e28de500e600b45664647966217bc2f58fd9166912ee359817700a2192c24a890b04a20dec0ef84bb0b562c1c2488b0f00623ae43238dbf1d2d2c3e2f685eb166a368c5984b078bd614945b74681892a014448582510bd62c04018846f0dfe2c3c65484bb092216ac5888b071c6e1a045814ca98062390a37fc46f0bda17a411e8f710b560bf46da8fc88d0317a42f5846d1c8e16ac30f8b12867712e419d8eb8876b08f47b841918d0232a43de8191031e2a3c5798051161205dc2f7829f053217ac59680310dfe07cc5618529091a0ed237fc0d30dfd1936364864d1d711a0665487bd0322063c5478af300a22c240bb86809fd300c475c46ff99521ef40c8818f151e2bcc0288b0902ee1bfc340cb610c961a0472f807300622cb237fc7bd032232a47f48af30bde17ac71781911612063c0bb8b3d1fda3f9c37f4fed83222c240c78177094e1bfe5b28b3d093e2a3c5a580510bd62cb41a680311d721bfc3228a350a4e3854485857d1c6932a63de8191031e2a3c5798b09053e0a6418e8b2d1fa20cb45a58b551fd607d45b081e315e60a6414e870919522b541348b6504ae26127f5c5ef053e0a642f584a9071207cc2944fe98f7a06445b385d916a93f9e2f685eb0b3e16841e28251194d3d462b88b76994f329c71a4ed38bde17b41788f50964317bc204840307fa2cd459382f11c411ef63de8b1495d3169c59247bd831e06740c78a851da62c5c1918ae9053e0a640a0848315fe1ef426284a103ea2c844c8c1e313211ef657f8ae90bde0a7c2f6829908ce3f9c0fa87bd16413f9e2f58f069da717bc2f6814105e23b4c58e84831ea13b4e0c78ed29fcb0d9c17d4fe38bde17ac7174fe187a616a27eec32f164d3f6e5a38b3b966e0c8c54c4abb951a2cec1918b2a831f3f7455d818f1fb62c5c1908b149fb73f7455d818f02ee036c2f7829f053217ac06a80cf03e63f8c7ed8fe09fc70cac58c4fe195d62a945948abd1662020424c4fdf92d626c40ff8a1a9fbb063c0c98b1c9f9717bc2f58fda9577063c0c98b1d019e063c7e58aff0a4e2ba46d08aba9fb712a42944fcb8e02063c0c981771f962c727ecc4a70a513f2e7e58fd78bde17ac58a8e891c5e2c827eacb691d122cba7e5c5e90bd62c5c58a8fcb0b56187c5924fd3892612545764fd1967a2cb41918a8e8d6711bc2368b328d13127c0bc86890d66387a7e7c18100ba38a27e6c057030207847144fcb88de0c8472340e9846603a27e4c49509753f1e20d862d8c5a0f02714c4951c513aee16384111f71186e2f58eba88f70b3c30d414d806211d417e4039807211ec0a64045847a01126c4c2b91b123b5c2914fc580c21a826a1cd431aad19fe3448c670ca619fa7e1c251186d3f067e08d569a872f1c1918d429f83350c18f8d669d7301440bf80729c6b127c71a470d86ce00dc3868eb897132e2421f4fbf88360de27dec427181a3252651cca313a10fee20283fb07713eee05281d68b7b16f42e185c51a4d3a7615c814f1d390cce2598071066539ee15c829b1cf510d620c84351b7a1b927a1c6eb0cca1cd42c48df1011a3d0a7dcc2ab1f6f38fc7dace710de93d3e2ae8fa28bff18747a78c1709ea17fa7d9c2df1f632984358461585ae) (ReplayFast.packedGroup 6 0xb63c58257125900a60028175001200a402f802d01de001418a80659dfe12ec58c405f86c22452014c00502ea17bc2f48029008f3d845a64029805a03bc77f802d01de00140ba806100120ff420383c1008e017c014806512020fa448b40658012018402f8029016a0e5403240b5920e0fa44944065923e0fa4481405f87c62422014c0090bd600a402f806512460e5448d40658bd615c449583951241017e48c8571122100a624485ef0bd214042f58b5f0b7200a2023c493181d00b6002817500c200241fe85eb080e064412183b900ca00b401b836312021e0c48c82f907d20f8c35b8dbf122e244429387030ae2011c05a805f092602ca05ac5ef0bda17a40a0848308ce128c2808028808f0184023838b00bf17ac5b285a31f862bca016c06500120644121840707fa0ee4002817500c217a42f5805f068600b41b0890105ee0fa46df8703008e187c5b3404789261a0a016c0090486017c1a180610bde17ac01680470476112c243815b16be06cc58580b50e061c146df869305fa000419b8b691d0e14a2016c00904860ed402f8311163e01840048e0314f200b455643b580122dac7018ab2868711bc23c8b6280bf0024121838b00be0d0c1da8e0308f22daa02fc00908060a641a38bfb0d42017c09a43b580c200241a18e030dce2a421c5c48300c200242f785ed0bd217ac0a0836112021e0c48c83e907c6119c48b8911094615c430f8b7680cb06440028065169631ec58c4065832200140ba8371169a124c0048243169e11e403084b90e0636fc74b837d07162a2a016c02d00c90e2e06a8aa886fb00dc7f243718bde17a47b04343890617bc2f48501155d0c4606a8aa283230ff420383c11dfe12ec565400583222c6c1888191000a169c2df8b2286232c940c8c311000a06441318b7683230644188431587fa101c7ac41918b8e169c25d83fd080e0f042e3819100c20024023823b02b6112c243818f062a2a3c5798fe702fe2c2218aca9915fa060c7f34311800a0ff42038b5b077216ec1da430d87fa101c1e0400582c20012131c5d90b4d05862f485eb0c450016002819100c217ac5b38b73166e11bc589852503be3f3c57e4047808e3132002c56f0a1a064418084ad0bde17b40a08263000a119c0b084bb0012064403083110686205a0b0c009028217b42f78467002e383c0c88161062a0c341be8310861b01840c8830d102e214c1a185d915310c560c8830d00120c543c588530306176457e43158012064418a4161861a002400b8161044201845968b630a5618d4568823b06fa0dc4547437d868601fa1b8c009062b01b4188cb9f0f1500160c88489061a121c234849b00c200145af84b50e02385462780d3158900160c88489061a11a424d82eb00c2135c0028b2d166612d429587030d7a04ec57540058322098c244830d00c200141f283e3145d0c362d585a716ce16b45ba4005891211a4131819100c200242f485eb000a2d9c30f829d8bb22c72002c4d709360bac2f584b50e023854002862b0a560a742bc8a3112620d0c54a818315f10a76514830d06862a52002c49b096a1c0c6df800505f9098e24d856f03220c0417580610806101c5aa8b2b07ba11bc131848709122d5c5ac84d70a5616b425a87030d7a04ec578426388de018400485ef081217b420183fd0bd217ac203814108ce098c5ab8e030a0238e41ae803705f6216441f8dbf0ae20c52131c4d70ea6216441f85710af20df20c8c191068207f6654800904863bfa0c8c0d301b200242418bd105320a7c0fc806103222a845588a9b03ca0e2c4c741918012120c5e88299053e07e40fe80610bde10242f6829308060ff420381410322076456f801708ce12341318b0d158e2cc43698b68832300ac004848317a20a6414f81f900c217bc204840307fa17a42038191099e3c7c1ae848d0366098c5868af7158e05fc33f426384c62b9c55c808103d63632131c21d156e05fc0f188ea83fb036c0fe418f853e0a4c0c741fd80120ff420381fd04c636cc269426387fa101c54c85d50771095e260846683fb002412185cf1dfd06462f785e90a0105d6004840907fa0dcc701837080c301840ba8abb0322002418e84d30baa3f6a0c8c19100c205d47e8419180c206441948321150d06460ba80611fba2a220c7c0d703b101860c7805f00c2100c14c8134831f0c741314175863a05d40c880090e8105d60ba8687165a05d419881fd04ae063c0c18aea84af16ac2f685eb1656093c3238b34849f16ac2d68b15076a2cca0c7cb2916562bac24a8051096e1c04293890b04a21c240c78ad304ae2cd20fec1750bd611ac59586b3165e38ac59b4191950e05d617885ef053e10242f6840305320ff42f5829d02820ba40c8846f065e093c7108467091a12a4224804b00d2019c031831114fe09a40fe8a7b15022a5c549825703d604ec4c0897f131205d428785790e4d11260c8832f0282093c18e832b04c62a042f685ef05e2119c254840307fa10247108a9715162a340048299053a1c2453f826904ae2a4c540829f053207d454181810b99098e0048bd4849f0644197831d0912121c225846f05d20a6414e824f17b2012c034806314fe2a045468a91152a29ec24a8feb1526135c0f58449152e016c131818e889304ec2958257089239bc0ba47bd801201fa0c8c0090d0e))) (q (ReplayFast.packedGroup 6 0x5d40308009005211ac016804506c21c34512833d008e03245554047922a143414f829903f226540f280b4808b11ac02280c9157a3f34575404589ca0a7c14981d918c62a92016c06100020e440ba802d09120ff42038b0106c2289419e83b8805b010c000850d072205d400482990bd6057c58084d506c2291c4ca8517146d00a60008b2d06c22c24000839102ea01841fe8407144a0cf40148489077100a60308001072205d4512850d00120a647308af309aa078c4ca4001800a00a402384e5000200b402a8b3d008a2a3a02ac6871512063c042402d800200a4023800500c2002402f8b27167a0ba423a848300aa31ec0168acf1686395435b80651c122d1a032c48d0942128c5a08b4515da135c295813b0c55017e014800100be1a1c5848fe316c20184004829f05322bcc0fa81e311d60cd45aa405f8d0e2c240bf8af2800300140008055005a32a41318b4680ab001458b400180023f8c0b08b72809b060c0288e28800300a40008aff009a0154380852700bd00b600482430059017e0308a8315ce060c3404055808e01845418d6b15cd0136002804516050006014805500020116021806306721ef2000c029091e011c235806100022a1c0c584b90e02149c57581e306f50006014804708d60184004870d00ca013453c8045152a00046df870300be3a22000c0611cda00043798a80809b0184235870d09ca00c40c58e890e061c1c6df8e5f009a0184004829f052607640ae8ab31caa2a7411d815a80cb01842578b9f1d121c0438787031b7e00a402a848f008e135c004829f05320ff4203814d181e033453e851b048614640328335077103360f18a8080cb143428b81f511d501360668eb900e6013455b4055808e11ac0028061164e1c3455380551d121c0c6df80d7029a2a2202ac005008e01842358b270e1a2a9c0c580d71511011e0028047164e2cfc0048191151201540d98e03154e00dc0328b3d00c20dc41ae8e0d0d76194c63380d1157d06460048e03154e00dc0328b3d160601841b8835d15da383409cce311d710196581806100ca2a2457685ef0bd605fc0288eb90c8a149c3258d9b16810196004834509a62d1c2eb8b16808f018400485ef0bda05041788687008e2cb45af8e03090e2ab42338b09006e2bcc24684a916c2078c03280db151d01960bf8051180e3ae2023c5ef0bd638bc023805f15ce060c06d8a8280bf06040c580db1501011e023800500c2002414f829902822cbc5988b01090e2c8457581f5049e078c37888eb00a20ce4543404785e2018400485ef0812100c1fe8141008e3f547448e03090e2ac4710803715ee3f5c5b886ff09222dba023c7031b7e11bc030800912120cd419c8b57090e0dc409c835d00620bea014c5ef0bd205d40238aef000a2ce43438b4b00be2d3c0148b290d0e2d2c237806100ca1c0c6df837d15522c147e680cb1581019624a84b480bf00241218064805b12ec77f40298b5a2d4458c805b1691001601680050052017c5a58b0503022bba02fc02d005200141fe840715de2c140bf8a8b1b862c62016c5ef0bd6017c6cd805f005a06441b08363000a05d41b88b5f053a0baa0c8c05f005a00140ba830100c20dc417b82eb161228941a680c916ce2ab412b819085ef00140ba837100be0c040308009053e0a4c2f582eb053a02340ec82f700863c8217bc34d14490bae14f82990bd607cc292429d80520a741758ae70316032454042eb8052060c0c080c915050a765508181153d095e2d5808d053e0a4c0ec85ed0bd62d7c23a837d037e1adc4ae8af31c2a38d41e285710d722d920c8c08d053e0a4c0ec830103222d7c0df895912aa0a741a4419189261caa05acac31572060455b405f80be0c04002802d005205d403085ef0bda100c2f5840702820dc45b48361016a2d842418b0d104e291c5128467094613045b88af7148605fc2b88a93182228ea05ac05f00522c340c08af680bf00140ba802d06fe02d41b8829f053207d402f40b586c228da02fcaf51616078c4ce402d800a05d42f785e900be2cb4241802d000a2ca41758b3106fe0bac5988497000a02d4594817500c228dc0c883650e2a2a94363830b00a6095a175c0b509ca017c5968483001217bc14f85ed052605042508467002e057c0ec8aeb00522c040bf825781922a1a0c8c05f165a120c0a08b01032212342508b3115d6135c75041918bde17b44198466816b017c59680051652018455e838103221b1405a8b00832301642f785eb0616313c2468521166102d62f785eb0e22394c6cd8b3080bf00a45758181160100b62808b2e8053001401481750bde17a40168f61165d00b60308009121200a40168b2d08d6124c030800509721c0429383010bda17ac1a4805f089602d459a8aeb1fce30dc1f3872e816b00a40168b2d08d6124c030800509721c040ba80090bd217ac05a405f805a00140148b2d08d6124c03084b90e0205d400485e90bd6017c59a80b595d6385429382eb027630dc71a857b0afa18ac49984e71231017e014802d165a11ac0028b290bde17b40a0805f08ce129c5758dfb1661017e004878a805b00a40028061001217bc2f681410906017c0168b3509461e2c233405f965217bc2f6878108ce1284598837f120500b624180090bde17b40a0802d0012018401485eb126215cc2b88ca715d5) (q (ReplayFast.packedGroup 6 0x56c5d980d5019e2fac66a8cfd184a127c1c08bd682b700ec05d8325064e0bcc0ad8bb101aa033c6118381105e0e640c8415b807601c40ad817588a20c7422c81718baa132a00ec025003a005c0108393072e20820adc325064e2ebc6a081951a3901c601d831d003a005c03f80bb007601c418e845908a20bc40ad8bbd175a2f0c5da832102e1056e18e845908a20bc40ba831f06562edc5dd815b177105d618e845908a20bc45d98baf17560c940ad8bb080e302ec01d831d08b2114417881e500e21bac1f6832d064e0cc469a8d2f02b634c2038c03b0cca1cd40ba85891be20234272837500e21e0a0f2c03b00e21e1a0bac03b063a116422882f102ba020c69f8d2d065234dc0b8cbbf02b7175426840e788be11642288025003a005c231802101ce20840ad873b05c63c0c6ba80ef0f420ae40a78ee71b21056e22f845908a2118c6f88c9f09ca3b843d040e785e60bd420d83c106f203bc27280e71e0502ee05d8170819b3e4c6ba40bb80760c741cf80bb0dd61cd46f884e501b20bcc7df40bb87220fb2042c42507da1bd432086ef0d961ba42f283550dc20fd429682130d221c642a48333040e385c102404584263a0201dc171010a0fb4022803b019a1bac33287350b1237c404684e5073a0dd2022c0bb008a1bac041c6650e6a16241b38df0808b02141f6403b810a0fb43a880bb010a033417386e90dd61b3c36e86650e6a3c0c2c486e51be200ec022847903fa056c35b86bb10520f8c38586530a7a207c0788423103a05d404d8081010613cc1c740bb817602140668419043a07f4375817103ca10ea10ec421010a10640b8843b0dd603340fe80ba83cb0bc417a8423084a109c41681e5107907f61f4815a83cb0f9c6dd41919c0e207205dc085017634fc2f88626817717c431380ba831f19940b4c6eb07d902ee1788d35010a05c406684190be2117c22c8451073a036406d80d30a022fac5d98c2519fa35240158053010208742c18d4b1a8a148c1a084cd03be056c0bb86eb00e610ec32284250caa02ea042c0cd02e2021420c818f0dd605a20c7c6650e6a0e442c48df1011a13941ba814c82eb023c27486290c5604041838575079d05a61f181688167208c20d80b282d305a421c4085810a05c622f845908a2118c4224169884a108c416415d856e199439a84150b1102161c88085029b20cc1ca8826819b20540a683ed019a1bac0adc6650e6a39ac781414d902a03341c88813072a0214406413986c60d8476c40e79b4e37c2072c53b01de3b32068c0ef0a760f02066c0e5078a033440680d1083204742f2881508721bac33287351e0616246ba86e51be203bc019808d06be02443cb84e506ce13ac27386a3074a0e8c29d874f05ce007400b83eb15c216ac3e785491d3a1c643c0807f0c56039c31440e5819a2034068874f083204742f282e7003a005c40a84390dd6199439a8f030b1235d43728df101de00cc046835f01221e5c29d84e506ce13ac27386a30a5a03940d186a5001a2b843e78e9d0f0201fc073c06f02d22e52066c0cd01a320542128812819b03441c880cd1029034620c88151e8610e2066c3ed086a1bac29d80c98cca1cd478185891be203bc04680b589ca3cc2059c2f31a520dcc272808d1db1021617982f508360ee476483730a76139404685f680cb101476440618ba215b202fc0db01aa016e5f881dd0376341a02ac4d909ba07e2028c44b0a0901360408bf6808f0d8c5ed404588ea0df2021c399072e28da018ca6b124e12cc515402d916e28b451a8a33084e10d2014c2b71b2e37c2002c05102fe3762000c02d000a1a1c014800100c200c4235804316022bac028804d0de6077c7e58b3080870004016806100520014343803102e236fc3818d6b15ce062c0738fd680632cb45848af3006211d41b0813905f500b60028687005201840218b2f16be00c42378af5161600260c1849506750016014806d00020e440ba800500c20024593802d167a0d340228b3f1c062a9c581836303162402022c005164e00b459e8001072200a4036834d02ea018400483611202062c581402d80520014593803100da00041c8817500c200242f785ed0282120c0218b3f08ea0d8417d86bb0e1600b40d984f316821284233880d1c3a2d1c2ea834a805b0014593800100862cfc1b080290062018423a82fb0d6e120c17480090bde17b40a0821f15be005c2338065168608f458b402980020e440ba8005053e0a4c0a0802909061a1c5938a89010a010c59f81d906c200b45a08a3701920112016c5ef0bda1284413846680530014014802d151101161c28abe805b00140008b27167a2c0c01680d5154d010e000839102ea0dc2016caed1fa6010a014c001072205d4014802d06e22a42016c02d03f9010e0c080b2805b018c0218009008900a60308029005a011c59680cf1586035458486d31559011e03180430012011c0228b2a808f00041b082f1072205d400485ef0bda0ff42038141008e12a423384890772018c1fe8407067a1a841e0404795ee2c340c08914808b0cf403f402d80520bc400080610bde17b40a08a8f15262a1c23584a906c2119c2448a95005a011422287370e0501165478495150100b62d68a97151a016c542402980522a0c0008029150e0d84286839102ea0a7c14c80cd03ea2652014c0010722) (ReplayFast.packedGroup 6 0x2f6c0b9835d0cde01441e8406380122d1c1908b36809f0004572817d15f900261b18008807b36fc36a400980c62a64038800115ca2cdc5ae8b1300122d9c37c8ad7009e19c40de8b6d16ba2c942ed84a5192d00260318a99162601c40008ae5166e11f401e800915f9018e0388b3700c62d9c0f18b531626011e0008ae5008e0d920f1c00115ca32cc06b8b73156a1a545894071966e0004572807116ce0cbc1958a9916a632cc5b980d7156a2bf458981e3069501c60008ae5166e11f401e8b5d164a12942ed806315320cb45a98d7916da2c4c03886771bc20bfc1b380d91569018e2528b5d164a0ff42038063032a1a8472c83c086cb035455a436396260004572817915f9076e59b8b6d00022b9414f840905260ff455a81db06f207047bd436185360a44122434b830e06ec3394345800a027c7c443378406255a021c04314490c461cc8395144d0bde06280dc85eb03bc21f42eb8c8207f61548eea8263189436d4025882638fc00bcdff0671001600282eb002e0fa442481fd004a1da419b87630e8e0e5c5304025909207f41888413198e009200bc2eb05ee0bd400b83ba804b212417582f703fa0c4417a80250ab60f0409880ef0dd6199421f880085d70bdc42481fd06220bac2f48d8f086204c437486f5000a1cfc3208337068a202c0ad87c8868b0d143fb882d193620d21a2cbff06721ed2098c43908261dca002c00505ee0bac2f48d8f026207da1a1c0c505aa373217bc41d05d507f642480050cf60bdc0fe433d8822098a19dcfb508710ba61638f78843f0b5434f4025843e0ba4012433985523d52174cbff05d10ad620882b4864f1cc4193818702f2334219bc7690efa2ffc3ae4311884e0c4219ac0530ce1052e14f814a866706140bc818717310cc600081d2864f33040be8cf0864b0b1c7be4315818a3c22188c42510790bee6438cbd030231d20eac2cb1bed05360c78d6080432ecc0ea8bba800b3c1c00282eb083e07f2002c849029a0bec0028f07109207f420d81fd083a008217dcf0703fa212417bc2f7083a189a0eac321179505be1e8866f00e1001678388490ee6143422f84590a4620cc21281a505ae104c002843710ae1ba40b786cf104e0d547a4838e829700040ea402182960082092c0ef011a049217cc2b3037e04a2012c85f000a1df200bc025002e0bd425f80fa85ef0b6417b8cb10c3a0baa17bc2f71e9a0bae175885685ef20fc40087ef084607f420684390dea190477582a90ee50bce1528eea85e3104c10342eb800a1dca174c75d000a1f0a173c67b0b7e39fa14ec5d50b86305a131c43904af0aac7da424f872a10ea10fc769000a20e210ec2d91961084e3778436840f10dc3688d60840b03d408b41fd8bd631fa0f2cbdf0e7a0a0c7384171858e05c20c9c55d03230aec1244175842a0b4c7864171854a3d4c7aa416f85e613fc0528db88153365409340218eca1de422f8451002e008405485090eb2327c277873b1a922fe4353836307d905a61558eea82b70aa470b414b800a20ac22f8451002e008405485090f56025c6ba8beb17f219941b0816882730e5437040e784e2053c12540bb9f5e38fa059c2c70c1902161698efa8107061c0bc8cde80e306f470f405f8b6e19ea01dc5c5182d0076217840a800b01c401d831d0be2116422882f1003a00141968139063e0cac02f8083177605c45dc408386560c7c0bb845f08a20bc406a80cf0166020c0c98c2717de357c66c8081093200dc6ad8085036606fc2818d58810b078402b845905e2118c33f8c67093a193c6ae85270c2616fc0b782510b41020e18f832b010a020c059c2f11a0a05d4681408585e232840ba8ca48107033c06a832b063e05dc178803d08fa020c0ca8c2717de02040dd8daf17f9020e1788d2102ea348a02fc01d00760014195831f065a01c41788bb71aaa065468f4005803a01c405d803b05e2020c0028d4d06460c845de8d630326077466d8d07019e017c3448c28800b02ec01d831d08a20bc404280d501ce2efc0028323178617547088bc101963b7c5c14005811a1624336873d00760c7406a80bb08a20bc46a98bb50baa38446a880b31742327c0028cd681cf0cbc7804085817601c401d845f08b21144178846301660214336873d1be2327c27283670f422fb4191832103ae2dec0c98bf2810b02ec059807100760c7420c845f08b211442318f031aea03bc3d08ae10fb6053c15c80e71b220ecc14d829f1b1e09142188dde810705dc01d82f107da1bac332873501063c0c2c486e51be200cc046847909ca0dd417f86bf0c72052c0ee8f3f0fa6053c3cc81bf19fe2e8419081931a11007605d801d1a7e0bc46968d3700760c742288085011a03540658589175a308433283290dd634e41f685d51c223b7c69e4085803a117c22c845108c6021433286eb0321021678180bb003a056c69d803b19f60794372847317d206fc1ba82f11a5a01c415b8419023a2b8407881fd1066209c181808483fb117c22c845108c61e8477087da83cb117c22c845108c61cec353819187da21120adc5f108be114427285011be20d7439d86a707da02ca00ec0bb007617c422f845105e20bcc0ad81911a620cc45d580d5003a381c280401d85e22f9c05d803b1a660dd41b2801d103906460ad82f1007634bc0ba8d3482b701c40bb803b064e))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c24b816b028a0504168845f04a60c341e88255021a3c2413480cf0ade066c2578475058a11c21e8c4130eae1d6c3bd81ff04f61aa439f8bff0ecd0c3624b8253026e0954209876e84ab3e9407142538dd61bd4332864105be0b1424787ae826f0b440a2810d1c09038e3b587d70f3a1edc0ff8eaa807f119c0cc8015004600fc13a80fb057e0b441868d9e807f117c1458467033205dc135844508be3a0c16f86b10d4e00fc3bb8411087210943b3403f85be1ac43538413007e10e4212879a807f0b7c35886a708263df43558665087e1aa401f80290872109441b403f811e00cc2098fa5023a04dc0a084e505f206e40e08adb18c2321c1e180e307a2094c12a84a3189632143a587b7007e0c6c1eb8d0087a30f443f444a382823184232825304aa312c642812b1c8230040f58c8082d70a2c2338199026e05140a087a70eaa0a9c22f884b0eea1efc209811d03fe068416282db0d521aac3328735087e04a46b080ef01e603c404787e104d609343f882bb10b617946228ee5078613b427481c10a5e05aa249c41108710a2e23381990f2a200c0a2814108be1fec3b087b3041e09ac16887cd1ac203d4333865f0c76046c08b806d01fa066c13484af0ade16ca107c41310061f9c13a8ce91012118c15d8805041e1a9c249420f8bca104c16481a1056604743a6813702821cec1458df10422083c27684e909261bac33281271f520be4019808f038205ae0b58c60892710e421287f488cf0664138826f08ce1e543e687e70ff60ab41058761023a3584171845f0f660684164828b0bce179440484931009117e0a182d508bd127e1d4849d87ca0ee224bc2a5054e1e3a233c19904e209bc23387910f1e1d5c3cf82c308261032233c4670332124c138826f092d126639f84270c1d125e15384911e4a1f643b687eb109e3b8c3dc8fab023a082c2f381a11c35124e00d8023028218747798c1702421714067819a89230a9c7928d0f05be1aac33287df1ac21dba247cd610eb5119e0118199002a09c407d8141057e118c3118f2508ce346c6208c87091b089c3ef447d8fb21db4426838b109d11ee2e38c1688d7380421287d488c717ac16c8d9e833311ac7c5819908b6114c23144798fe61fac012875e88eb1ee43e380250eb511c616f872d0b6511ae7c5814308d6119c06781f303ee0b5c264446b833211ac237c5d519dd11ae7c58143019e33e423382d503e5119e3dd87a503fe1ff2231c07d09950c3622984650bd215b4186404788b6114c266403d828200f45848add02fa2b9a01ec141007a011a22fc0c503e51166635818119690bee0a082fa88a313fc15e8f94889337746d2444585860b143d84421828a0b44086859304d110562ad8d80881b0abc7ab44098c4a370217bc2f704f5101e3d3878f0a861ea2201c1f11e050ff616281ff1eb50f9e0d684e2839f0b1c16289fb039e26121efc1ff1c310eee1d8810707bd0ece2cc859500c5073e4f7889d13be104c15481cf0252199437583ba839f0b5c44e89ef018a02341d98d61137a388c0e78948876727bc062812101fa199c332865f0dd604641d983ec87a3109421c41cf913a025c4f189df083627bc21f80ef13ce10943f681cf13ee158c0028d8113f227b471d86eb0dea1cd43208df1076b06fc13d41cf93be22744f78413039e0bde6ff8438839f02341da87350d9a16ac16b85eb04f610cc06289ef0826358421f89bd01de0bdc71189491aea06fc4f18df108360e744fc8f350ad2073c777840a85ef031409080fd13de0bdc03681190cbe1bb41ddc439084a279a1dac2a90cba1aac375833905be27ec1628985018a27bc090841301fa04a408c83ed011a0ece036839105ed0b961638c5b05ca0ce21d2c4131c7d0b7615582dc873310742ad83b881530aa405483388727199439a8d86871f14ec1dc438b858e0dae152835388323d5a0e7c4e507220d4c1b6836b13c5072e0e581cf05410dfe251853700c50bf630183f70c2e367c0f14037806e0bf21bec1bf01350dee2b48dc486e3019c6ea43678a6616dc2d243658b4a12f42cf4005800a17fa1b1c00508f50d2e0028ba6865b00142a7432b800a3c5204cc00501310c860028e7c863f00142af42ff800a186a05bc005016d0a660028e5a84bf00142cb41e3800a097a0edc0050b0d06560028d4e82e7001468b416f800a32420b0c0050df9035e0028e3c80e300142a94063800a119a013c005004d01763a486411dd5013e23f8502807b00040c3803c80130584004404795c605e4579403d83022b62017ca4b134a145c534400986c6011c5b38b2500122d1c0178b3716760c7c0ca8b53180a2d72017cafd000a2c940048b47008e2d9c01780630bde17b42f5803d16e61284589804f08ce017440d40638bb62d7202ec3c50bda17ac2cf8f511031013e250800115ca17bc23f8b3702de2db201ec50d053e0a6458981f5132100be0048b47005e2dcc02786c91cde2bf402e864b162500be002804716ce00245a38b2500022b942f785ed094200bc3bf846708d22cdc01e86c3009f38d457e402f80022b940ca8afd15322c4c71a802f0c99011e0238a99009e00245a3832909260004572850b065200045728053005e390a023c009168e2bf402e804f00022b9423885ef053e0a4c58980630de62dcc59b804716a6035c55a81d303b6) (q (ReplayFast.packedGroup 6 0x39241f083e3071104e6212813885db10941764347993e07fc6c2432f8752156c24e42ef982e0f5c1ed8d56817b030405e802285db0bbc1768439065e1ba4140827f07e9066e208819b0d690d1627f8bd2865f0bbc176833b050a0a1c19f432d8ba61764301419184da0642195c16304b90c862b48316863f105c206430d8e461522184c2151dd90a2e03e835084e7045c1c185ae8107020c22c425f84be35141918d5e84bf0cbc1948d34832308540c84255854a03d45d1812284730adc6e3421b801e39720f1c0c503ed005600a825483b700541454195802a0eca0bcc0150689001600a800482ef00541b14173802a0d2a0b7c0151d29058600a832c828300541954099802a0262099c015064104b600a831e815b00540564113802a097a07dc01503c501fe00a81da80e300540ca4063802a05ca023c01502dd00fe00a8160807b00540384027802a018a011c015004d006e0e5815e802b011c0bc803f02ee08e401f8177002a05040898b87007a006c02381790046033c06d82d11e12367c001830906a601fc13680fb091a0d1a03fc04702f200fc0bb830d0c4d006e00d803f02ee00540a08179008e09dc2eb8113170e01fc2e085d908b6086c06d8133025a399c746421b807e05dc0bc804704ee175c10d803d0b8209cc73f8d9f0576188a10dc45f0435011e023811382261ff2023c03f02820c9c0bc846f007e05041938177008d0d4e01f8141190633240be8d12868f00fc0a08c33187205f461e41798ffa05e4089c03f0406044a0bcc03f02ee116c229814106a605e41a38b9086a733e401f81790bb634421a3c4d1068e344201fc789007e06cc08943118b1639fa186c2bb04f1086e230845b0a45043e15c84bc8027086c655400f8026003c08742fb884e3b6a0b5c16b1ac10b8e212842312350ad61678e22855b0aa4700429f885e162c30e82d70c2d090e27f83170486075a0e5c00103950a6620e837a80870c440214295852a3ab20a2c14506fd0a5e20e8414852710c41dd417584da05d2113c41f1f5900e61138038816f0a5c05b414b8526052a146c4f91ce5071615681c4815b09b414c4035806a02b211ac0010469002e15e800a816f0a7c05b428b885e37cc1f383b284ab10bc1d9861683a718747134143882224ba09bc2bd09fe3022089c45f0f4a050c0a081d31f2a075c33582bd022605040eb808d1f2a1d8415e88050b1219b439e81430cd604dc20c86b510061b9429d8ddd0dd61fec3b08015004603ec71d87f904a70f941df4113826e02343b78113058a029412941138ede05043e087b9056a10642c487b10cda044c39e86b50f7d074e22f87a50286050427287fd05c60a3416081d3011a0a2c228825485c713940a1814505160a8e2f48f6285170a2c3b782a3057204dc17182c506a62152171c76f0f821ee46f8873b05c6123a15fc2d705410ad615484488517118422981430282074c7128f9484cb00d46d78e1284ab1dbc129c825030f105c7be417985f605e4665817d1a2905e60bc818719cd08e622d84531c1106fe1548b8883330aa420b8126826f04dc3e64113826e1dbc210811307163584420816b8cca1bac71d411388420b4409b876f028a1634231816b04d20afc07e81bf0dea044c0cc86aa8227104c154814105be09ec1418ddd0cba03d471d8a71022606143c241bf8cda358209bc76f02821f643f18137037e1bac37a864106721f942318ddd057d06fe0df8e3b08421f5a0dfc7cb0586104c15480e31dd600a47be853b0d5613940468665087e03bc0df8f310fa106fe1548141019a11243c741378fb21f8c3b78413055204dc3e582c3037e11aa09bc76f0fb21f8c0a08ebb0fca04dc3eb84631c760afc6ee86ea837f1064154814105be038c0148f7d0d5606fc6ee8406844b09ac6f5419b9b7a3e920ccc6651ac105ae0a282d304c901862088ee4807f05ac42880610ab600fa030c03f03320184229846504d609bc2b64061833200fc29d816b044a3a0c03082710eea216c12a87f081c73c2c16f4061833200fc29d816b044a3a0c2298465028215b403082bf0b76174c0cd807d08be118c23e800904a6367c0968e4901c612443ab40e3882638ec071422590061e543b0880504e209bc15984190f9a1f9c57080f50416298a0b5c03f0a76066422984650b5605ac2b6826b0472089212acf0b1dd508961128761100a1f9c23184190ff633a440442259d06118c11287570f3e00943d6422588f23bac3558735044a1ddc15a876c844b1b94426802510b9083e2bb85ae82d716ac01f853b033205140a0845f02d61e543b087fb0f66083c13582d10f9a358407a86670cbe18ec08b811b01fa01b41348c79033505ae22f803f08c2116c0b5846305b210cc2fd85230c3105ae0cc803f02d6117c2f480150286008c0a2847904d60b4407d82a10bf608943cf876d0f721f640ff80f51881089624b83d104a610e471f8425107505ae2d582510ad209d201fc28b007e05ac24b80150046050422f879f0fb21db407d87b901ea047416281ff034230cc5648c3f05b6089470d416b807e0a2c2338199028209ac22f879f0fd61db43dc8983054e04740ff81a104f61aa4355866502d621342f280290b120f0c27281c10946321a0b5c5e905761b6c65b8d9e807f00fc2f4816b0576367c2338cb70db505ae233819904ea) (ReplayFast.packedGroup 6 0x2bc00bc8831342109c00b843a822b0054006840f084a093c3758665022a06340b28888831b103c212824f0dd6199420388dd02cb0dfc21f4115881e10941278625022a222437a86410672053436d897a822b103c212840701d30b1419d82a911b9005600a800d015e220c154814d07da25d437a82130c82144c16f40af858a0fb4461809d8dea0aa47384015802a007600683af07da22ec4f182eb0de9002e20e800a802b103c212824f0dd21b3c1cd86f50c821bac332800d002a007404e887f10d20a9c775409d9aea07f449a401d802a103c212800d058a3e7c0ff833b055221d200ac40f084a093c37486cf07361bd432086eb0cca003400a801d013a0aa45708eeb12e5027643f82f310f900762078425049e1ba4367839b0dda197c37586cd003900560068425081e093c37a86410dd20d541628fab002900761d4841d003a002c0d9835505b208742f484311e6a15a429784e509b613f429f83e306d206540d3839f1cfe0d2c1b182a3078214346eb80fd046203a4077838d022a077429b8323066900561628015067601be1548892802b0b1404e82d90bd210c47cf820106760a0413f82a907ea218c1d08ee11b22137427e81a70a7e0052006c00d1415011639a8df109ca377402382b902ae138a006c98d001a07545018355084a3dd421883c5086e1ba439f86cf00720ea41f2806f11623dd41aa85ab008901be16685170c220e342b78c92808b1094103811d086e1bac39a86650dd21cfc5ff8a230bca3c0c21a8df1067e03c42968473008900e621284370dd21b3c1aa84310b160c44286838d06020ea46bb400d9416280c4c681d5078a00e41aa84251eea10dc37486eb0d9e199439a895100de04747cd8d750252049c4a98793012a024407885e50bea0cfc2f984e709d614f40d1846b001a1454057855280df3e9c457403986aa10940ea8f75078a06cc2c7824f0dd21bac377873f0cca1cd43428bff04be22c44038a23144204742f28df10dca1624781833f09ca139c275853d011a025404880f11dc2068c47f867508d60034258806f007205940c6458f83aa3dd42cb409d85b2028404e80cb06a50e6e218839b1e1214342c74597884a189c33d824f0a1a1ba4367859d0aa507560ea8a0284270b642cc41d5931a165c10e840f1416167c1098a1f03aa277a109c425081e3c2405585530c7a084a2cfc517143d165e4c6859707da1ba439f8a0b17fe287a2cecc17015604841eb8ce303c234422cbca0b05b210944558e4b1382165c2ccc10d0b3a135a2cbc40f084a093c37586651aea253c72589c10b2e143473f85990b2a12cc79a4597884a392c4e082bb081e093c37586651aea253c376865f0dd21b3c1aa84310aa60e340558301024203f4083810b008e165c7b283a90156167c06e83dd07c60e7a2cfc5951c820f5c6704597820e042c0238c170cf6166427943df854e0f7a1a3c2ab068d11be275846e8b2730345ff458f8156154a2c3cf2b0999124639a84908af333e4669817f175115ce0c48c868a9f153c0ee449198a212422b6c18b02fe339a2afc18b030a32f225cc4b918a9154e2128c2c8a9f3374661817d1a11150e0d48ec683f7149439281fa8a7f17f427b835a803b17ac00e453987ee39e2076c29b01da035a291c219096513ce74f84f30a45020e0418c7d198a05f4686453783ba34940be8ccc8a67053c7608d9083032df40c08b78856334445e3817f19c50abe15882af115d0bfe21784f709fa0bfc0ca8df28a5f0ea431385691edd14a60c18c688a17184c28545278ad63c6a28dc3a907ba01a4733451986722662289c2c3058a25fa0b9c41f02e5142e14681948a1304cc0ed45059e3a0394794439987ca0ea41cc44f98822104c45743d387ca39240b0c3e50b1e05821c4c3d30711087630e821c89e706a40ec42bf8bd6069415f43899cfe0e2409044ef8aca0652276c2ff03e9037e06f81d889c7035c0ec44d9840209ea184c26d0611135e10a826889ab157418b44d1884a2972267c5cb0bb20922000c0011df9097e4e18a21195e288a010c25f004105861d481611e351326085812b00e2035c08f44c18ae61d1436f44bf86c2312412544bb829e36440eb85f91d8112e60888c42896f0af471340fb81f618520e1c68b054a0b140d081c31ecd12d615482a5112112ce27e84f7004d12b6137855d1cad12962278c8c88bf0b1422f44a386ca0a6c6c4449d88ca11ba24bc425141112463328d7e891f0ae41b2448d8bda37ba23ece7b1b110bb6176853e801b0bb4006447985da18da23ac2ed0c5111be17686d688d70bb4352446785da18aa232c2ed0c65118e176862e88c3069c0a0445f8586260222dc5130c16126c1c643659bc60d9222cc9cd1ac2232a229c2151861114644c8ae1137511264d386b512ed07262728247028e07221ddc2bb09ca17e41dd44458d5605a2210c5171db5105616382a717fe07fc31f4407872a145c7ce43d18832198c39982f91be10eee12681471e79096634d868f058608040b182588767106c0bc871280cf12ac03342ed8ffe1dc4423841305da20c21d7c59d021a0d2a1c1c5631e39019e6e4831b00ce04821bfc0ef052d0c9604b832480a3014474f4363875e14e21a5ce7f075210cc1a5812086a710c4038813483cb0aac20881e500c10d4621783a905b201c473f81350697))) (q (ReplayFast.packedGroup 6 0x9b479c412580de02bc005815105ea0bf420780b30afa0b1c639850d024a0d0c4c24125881e02cc2be8e3f0dd61bd4320866509b223cc44e813104e2157409242fd884e0bf4178c2f10d610bf64f681fd11950bd60a8806f015e103c71f86f50c8217a417e840f1c7e1bac3328131095a064417a886285fb13640128d8b1111098e26c89a482a301bc057800b02a2098c17e415180de02bc005815105f90bbe230866082a30bbc2078e3f0dea19041638c730a1a0bfc71f86f50c821bac33280b30ae215bc10a82b909b2236c539892f055204a4168826d1daa023476b850102a10bf617e840f0d621a9c71f4263881e38fc37a8641058e31cc286826309b20bfa131c40f1c7e1bac33280b30afa15c4163842704c627f444f88f504e2158c09242ff858e0ce416f82ab0686223217ec2c706720b7c15588ce80df02bc17e806f058e103c7db42fd858e109c20782a506750bc6353824f14950bbe20782c71f71099e152820302923cf41448228832315740c841d98afa115a0a8c1d903ae0a6c0d381510282099a057c0af143d04960a78533024a092a14cc26d0aba3b5479b807f028230d2057c40f0016109c50984390dd21cfc37d89df1156103c21384390dd619946ba80af018a0ad44a740af884e26340578a0a83bb25dc1788884831f299c46580cd12c902be20783950b2500e61e383f480271aa41e882e08017004c01c800b0026031478480af086e077414c818e8567109419d4299854e0aa443741dd9146104c1d481dd0cca1bac04e83ec83bb10744a582b315c2049c4df80ef0ad20f02057c00b018a3c240098f83140602bc0c7c0950d621a9c21c8425146d025600682de807f0b0c19e4039882622ea009c01303ba002c0628f09072a103c46189e7012a0aa41618eeb081a393c35589cb12be057417f8a56806b279c212824f0dd619944de8d611139004e009800b018a3c240ee8437006a0a9c0068fb2806b031409080fd1e120fb437586ed0dea199432f8641022e03bc01a803903fa21d201cc86b029a10741bd893e806b3a0c77582fc802700d40098039084a093c375866508b500e60c788a4806b077420780391415004e0ee800b018a048407e840f006a0fb437586ed0cca197c21b886d0026045c0778298806b03140908f090c4e305c33d8595007e0f5c1ed846905de359c615805901b2036c1cf8bf5178e344418e80351972120c1a743a7884a109c50841dd8016031478483a708de10d4243800d0732077472788b3188a236a0eec87512da07744a44487801611bc21a83a7090e0e644b788dd019a29da243c40f1f3a14340f1446f812a287c0058435081e109c21d846b8dd619944a7845b9aea22aa1d3c00b018a3c241d38437001a116c4b78e4f11b9116e2078445054e02ea222c02510e910de005843585aa101e0628e22874f103c4ef8a1b19d2287a1cdc07d01b90e4e37582ce87130b0c7be42ff85ae069417f866b02b213b20c7c18f1ae90dfe6ba896e86d303344b54139918604e443a433592f2358444443238e6a26e44db888f193e32bc49e849112f50c0603c80dc85fb22746ba894885d7072c12342e99396053446142cf884a093a15bc2cb0981006e243801a849f103c12742af872a154a120c3d507110006120800085030a94157427f859e0892139c2b70725073e30e82fc81c70aa40714043858a0b0c4be400d8586073a005c00d0016010a0eec15d088902be15582a91179002e0058a37001602bc2128995117604fe162813d88260456154833a8017002c00680af072a230c4ce8a57055205741628c6c80170e6400680af00160e54461802514b1002e00680af081e0e54461899d07fa0b144af840d0016272c1f1852e815f003404eca03012b0e5450540918b1237c404a809109ce13ac24e4045829e09c4768401d90ce21ec25688a0802f0d8429d80ef04e5005637a86411c2d004e6ba8ae11281003600a800d0026005c00e8999132e0b1c0ee401d858a00740ee8a38803b109400e8045087610444ad84151491011637486f50e7e19045ff83df12b9007621282c51f0610ec37486eb0dea1cfc3208bff09b23eac5248919138e053c6ee88be802f0074009c00d002a0f140578013002e04542078425049e1bac39a8045111a327c4344045881e109412786eb0e6a199437486cf0e7e0d546ba843f127a24ec3c680f11f3a3ef46a3845b1ed2143c29883a708dd005e1628e831f65004e057840f013a005c2078425049e1bd43208013111a0ba44474013881e109412786f50c821bac39a86650dd20d540d983c5023a0aa421f8f9715c203bc078809104fe17947b48ee502d20fd4273852d074e04f409f83c30672343c4bd810d1e12004c060804484ff0ce44dc409d858a09fc04e81dd118d0276162840f013a10ec2138a5884ff0b142078425080e093c37a86410e720774471425f8572124208ac937133e033444140af822a02bc4ce42318552081e7d88e1683bb0aac7d941d591b606360b4889c822b103c212824f0dd21b3c1cd86f50c8204540c681a383fa26120c6c88d02d221fa08ac40f084a093c37a8641058a0b7c15582a911b5005600a800d022a06344c98881084a104c21d86f50c8214620c6c18d117222fc6fa8bfe831b02bc209842508761ba439f8bff148d05961538f54822b103c00a800d022a) (q (ReplayFast.packedGroup 6 0xaf44c28569042a052c1264087881e108c21c86eb0cca0cd4057841d028a0af42078439015e1bd4320889305e622740d282d9091a3eac1438285086617ac17483551dba0cfc1d0840b0966367404381f4815f1bd432086eb0cca0aa45708eeb053226f2022c423058a0b64059840f084610e437a8641058a3eac05780448167103c08a8144815f103c21184390dea190426c82c50dd21a6c15e80af11b2218c7d9827d0dee02cc44e40af858a093a022c89313960aa41ca8fb2806b03a42f5840f006a02bc02240e185b2101a059c2151dae03b2022c9a5008a362c00640af858a011652588cb084a045201ac035058a0b0c1f686eb0cca02bc22884250532077201ac4b51f65005603180170bd6103c0058045084610e437a86410166005401a82b901c2069464e88db05523bac4fc40e1881e108c21c86f50c820b64070888d09b20754432858d04490386207842308721bd4320815b136500d62078423036610e200ac40f084610e437a86410dd61cd4030853b002a069401a82b901c22f740c6403585ae108c20784390dea19040b486e90d9e00d42c68e7f0a1a09144618f49055d0916207842308721bac39a8f690bca199437486cf023a057421f8f9715c20ba4078835f0fba0bd2087c2f107190056207842308721bac39a80610a761bd43208169002a03840c6815b13090386087826d02963b0200ac40f084610e437582ab0cca005419a40b38016005c0318045081e108c21c862701660b6433d8c17094e03840d2848f03671bac332824481c3018c313801700160114207842308721bac0598c170cf6129c33280e10e4a16940d4810f048902ce3138045081e108c21c86f50c821bac33285eb02d20b6433d8c170a1a129c0d982b1034a123c207842308721bac39a8f6900c2199437486cf0166057421f8f9715c20ba4078835f13a61f7412b838c85631c9419a898503520a7615c8c9c84c70b147d542578a7a0242127c40f084604520d9c40f084610e41628256808b06cc16c84070089081e37582b4808b292c212824f0dd61bd433287350c82098c533840f00c23da422c8045124906ce16c840701d2103c0d98425149e266c1558206836710ec37586f50c8206cc7bc8115119d06ce39a82c508be22144d48449032f052c6ee40e9872a292a031c063001603a4207842308d610e2048c307060a0242074c94d114e03a46ba4145872a230a059c7350cca09144498caf11b10276138853280c706cc0598017081e002c0318a13084610e437486cf13be040c04e82b9028a053c1388196839f0ae42f5861d0aba30542ac84f7039d05162078a13084610e4376865f066223ec08c806d028a2e4c14e8cef02fe333a0a2c06d028a305c2e382b0828b01b42ec85d7172e3e4204ec1210156034c04e8a0b18ae0abc28682e680c7005c16c84070016005c21982d90572103c17f8a13084610e4376865f0582053c1988119022e01b40778ea918de05142a1806306462f320a2c2d9086631bc73f867b06ce1174751814504990cc608189de8583103c21184390dda18ec32f86e90d3609dc4ef8103058223a447e82c91d86083c37b80ef0a7638b2160c119022e01b407782c08647148c12642ff802e002c31382fd982e19ec167c45d0e49065e774819685832e4c6378586856b0b3c52542a38c3a12da122c9d51ac2236a0d9c0170bd602cc6c580b30572005c2f581b3193a052c11ac1a7046903b610a82d304d603b211ac2150ad2056412641b3842a0ae416985eb193a052c76b81a7042a0564122826d171e189c74841658e6a199475a415981f203dc0a080bd0241052e2f582b9193a069c16982151dae05640ab81130282135a076c81100c6166c6f540e98cca0e4c50440b38016284c4e0840f084610e437586651ac222aa057c8c115c22722037c4230675007603a8c8e802f01bc46e806f015e002c00b8a69081e108c21c86eb0cca01bc1bf40158846005200bc40f002e29a4211801d016610d444740b3822a0b042038d0e803b108c0744015802a10e200bc40f016608540b2842308721bac3328017003a17a40768ef1111d03b621f80ef032204c200ec40f084610e400b86eb0e6a085400e888f11c63bc415585f509ca052a00ec40f084610e400b86eb0cca085415c82a90252023400e80ed042a26e415188ee803b0aa4207842308721bac3328129011a005c10a82b901da26e400e826d186103b615c81a506623bc200ec2b9081e108c21c86eb002e1bd432082a90cca04a416f8287058210fc07880ef023a1bb431d873513721f1419189b700c217d46ee853d06be055c11a833f034e0e840a080ed009602442ba84b10b65005e21c86f50c821bb431d865f042a0ae412881b3058a136415a85e9022a219c00e82d1193a053c1358811002e238215ac2c5022a0cf447142a384d630c20b2c8d102ca26ac14cc0c5056908c610a82d10546069c15c8ed705310596118839514a102ce059840f084610e4375866502c90bd61c6833f05e30c1c18283a3012105964eb81259ac22372059c40f139e234457086650dd60b3c528406f80de02bc09282f1081e38fc37a8641016615f417a8165081e38fc37a8641067221aa17ac40f1c7e1bd432086eb0cca02cc2b782c7088a0f7c1708d751112080c13f886285e30494057842700160bc40b2896482a3) (ReplayFast.packedGroup 6 0x1a5c2ad8151124e10b44b382a70be2274465180f50452099c116820d08e6151c38e8edb0e16143c27840ab8126077c4b382a7015e28f404c8a6b14a602ac4f782c3018a048446980fd0202274415d81731e26297c2bb842903fa1a7423886a90d561ab434d86dd0d16197c31d8f35079e0894107830308da3f3a080c2a71dd61ab432f820481ff0b0c15382db03861aaa055c0af147a024c52980c51e1204844698a5f01fa0424082842902f202e41ba8f35073a2744515820504560112049c09314a629bc4d6841512cd024e04989ef12ce26b40d081d9058a0a9c0578a3d083e17a421988d307be1aa435586ad0d361a2c0e1865f13a20aec6e98f350db6089c53584e509ea07c40e38a5f011a13840ca835906da0d2c0fa80708127259c4d6809314a610545374093935a07644b380af147a3d341ef819f14d6234c1ef86ab075e297c356863b0cbe1aa4347811d04a2068416282a71086274407a8123040a294c0db811b0126023c07e810101fe0824090814508c611e4055856f0cfa07bc0f68dfd0a22145417685b08457196c1f783030795070e08e81c2844b0b0c37b828903e1081e1ce839a83eb107c2b480f90c5907c676186f701de08241dd41db818a306c11f81e3035a36b20cfc2bb097a067c0e4ceb1083e048474580cb01a613d41bb419f8d5a197c355868b057612f40cf8f13042a03f479a83bb01de045a0a8c21502a1070e07a820b036d05de15d8f4f081102e621984f509f604540bb8c17026617e405c41238cca3ea409183f1038505ce0b984f509f614240ca855506c505ce20f8fa31cd205cc2b3851f03b507160778dc48383159478d41b78d2e19940938123045208ac1f881c1036e071207dc227083e147428f8133007a0eac1e0409985ae18742a280fb01320a3c0e4813307ce009a0e4c61d0a9a37e207dc4550a3e03ea08ac4f509f6044a057c967054e234c6ba86650d5602bc77589ee815f02bc4b388d306ba072453782c70bd20b440f8811513a107c66ba86650d56199c32f8e5107be249c4d6826f018a391407e8204839335d433286ab0cd21a34331869b012e0a9c30e8f4d03e2305c4f7800d14be15bc081825b1b0639444e889270aba09c40e441f1853e0f7c4d6419783420f7c3578f3c815f02bc4f782c312ce393c46940af815e065c53788d3082e0c920cbc0af0c4a25a41638873082e103436d8942815f259c4698417032e35d406286670cca048432f86ab01fa09ec1018045022e249c4e880ef015d077677a811683b307fc4b341c984120a2415d81c90c0107561638f6c83970b4c7af418f98de063c26641b398de063c2654197935a0ff450b40e5829e364429980e506c103a60748312831f0af427e84810c0d04e620b80a881d30dc4074410f9b22035475440ed8bf239dc25940e9895207da029c2011b6e0caa022c04515c1005609c8043057603b40e9810f01d2010c2f881390442005402988ba80e715dc08184231afa0bdc35483ef0c85014e08184231c761ba437686f50d361b7432f863b0c8207f45028577041e3b0c1e785b3079a097408c80f300a6060c2368329074601cc2a5871f0c91043e074810f002a276444b82a91c761bd43208094808703a47c180151f4a1bd43208043031e22f40fe8a06831f3e9437a8641002a06360b48a028087005408780e91f063e9437a86410dd61cd4332842313ca276444b8f69021e03b400a813d04f6010c17c80e1128d0576354820b0d361bda0adc4111ed105161698268821f03b400a800b028a04e445d85eb05a6104c51d842314060aa417b833b058a0aec64e8215132a3bc4087833704d6245209cc015001622ec2098138828b005445d8f83001600540768a3b1f4a051452286eb032e280c37587351be219942c486f50c820ed44ab41459f06002c00a813994763e94375866515c22712057c2bb0ad202ba076c01501da291a059c427059615f405983ef0c19045615d8215193a09b4087cf350ad2137412381cb1ba103b600a8a03004a22ea074c015001628ea059c6fb02060762048c2a5017501fe0d5802280c709b4229404581ea07c201ac2b905a209b410a8c8b1e6e091c76b8ed5000201fc1774017826607da00ac045006a005403180170016232c207842308721bac37a864110ea0f7c153888908660b642f588c306760d5414282870d460e8406281e303e6107428e81ab06b501160318015006a002c04884231c761bac332819901de103c5708d75055204744af894506760d5402286da815f09ac64540459e6a0a1c4078044812325946ba8665040d01867318112806b00540308035002a018c00b800b031e103c71d86eb0cca06640788e830dea19047758d750dd21b3c21180911292163473f850d12da19947cb8d750e6a04742f28f6906be257c3d1810f0d4500d600a803500c304e446d403580c600540058017031e103c21184390dd619946ba819901e200d403080918cca35d41ca815d12c50186207842308721bac33287350dd21b3c21982d91aea108c313896d0f46257c30c80610a7a0d542868091071900d61b48970802b005c00a82a30069021e16c81f2808b10742fc83c0806b002c00b8063002a00d4022840f084610e437a86410dd61994374869b0bd6021c05788d911123bc46c58209113a0b0c37b40af8552066477580ef01c2)))) (q (q (ReplayFast.packedGroup 6 0xbc20f82d902c23e7c13d83910d5a197c0398215097a072475880fd0212041408b817901de0ddc0fa8569049a322c135801a80e7227403988ca821f00bc07280a100de05847cf8391006b0aec21982d90bd615a479a822709c2053c78e803509ea0d6407c8241032a043a050c0e501420b1446d833d0846232a072c015027e039415482c505be1aac332843f01de053e20f837a826f029415c8c170cf6129c27940e5805e16ac31382a908260b1407286c102760cea072c02f0b56189c60b867b094e3a64050c02f008716ac3138172805f00bc2d58130805f010c162802f067a236a021c2a908260b14012833b084a2962017c427084a232200fc02f002a010c190801e80df0c5c05284ff1dc202842b382bb1e26037c21982d90426142c13b806f1cfd0286052824280df029427f82bb0b22055c09b84f3034e12a4087401f802a010c0288f0500de236416284131fbe007c532406f8086014446c82c5083e3f7c2b481c5037d014615d855d0c3a180433d8f1300a1010e02180a105720b642f5806f0c4e19ec60b84a702e6128a037c06f01ca03fc042889d007e232a072c085014a039407f814f0402249401f88f2829f0b146f486b10d4e38ec52584250679039613880e480df236c07f82a908260b140378a668143010c0a780a082e719ec21982d90bd6058e270835703f5053e021814f01fe058446d8de90d621a9c09d849282c307fc43a414f81fe04fe09f813b884610945254113884a293a07fc5eb0866162c18884e107060f9428d8cad1d5d028605082c51d06237c4628877082210940ff8e008143028409f80d18846109452640a7820a079a050c413058a106c1d4813f084a258452d81ff18ee03440df4035886617ac270835906ae0ea4293819506a2146c14980f9076500be01a802e813b107c27f8176806b00d404e86250b0a005204ec4d5002900d601a88dd0552104c162896f03fe0f7c0df86b101de1b6c35386251c760a5c07f4035806a21d420a88c2806b0aa401a8415022500d621382c512be07fc053402f805e237400a802f01420b1404e86230a4a0a3409d8a750ac600d44fd803f14d104ee53a84310ac60f941e983a9070605842ee810b1bb60f7209cc563075a03dc26783bc821f0d4c03883e1076202f204ec2a90826134419d402f814200bc04e8411058a048c461409d91be010c05288c717fe1d2432084d910ca158c04e402f802a028409c82a905720294292828d021e0bec209802e821f0aa40878a5501ae0f4c07b80f9099104e6154810f14ad018e0f380bc805f145c0178a551f4a02cc375806313cd043e28b82fa81430b1408781390142237209cc87910f621c420881238a2e31ca087ce83002a043c4b7811385f6145c4af410f8142043c53a40a1882a028452b410f87be1ac43538e3b058a07fc0df841301de035c07fc2c514a2109470040ed85f2056a073c93b1d7624f206fc2d9039d035e2b18ea6814f104c15640a187be1ac435384111c7d00fe211803e812706040bf818b17c101ee74f844b1b61011e0238b8d1976060c6384047808e05f40c48b9a808f33940bd8bc8806301ec03b8022803b024c00e84ff057a1814049801d006218942c240318126007427f8f35008e10cc16c8093003a04dc0d48317057a029427f8d9d0b0a187401e8c6f02a209e46788bd3073a00c2023c093057a0074052831709fe161430e81d7091204dc0d381a905b2029c02382750282044c06f40478126007421982d9026e06a418b803d18de011c06d819c808f024c1a2801d812610d409186db003a024c09180470462054430e8399014227bc07685d901ae039c66240d791f2218449580d7124503b60c98cc1041203fc0738f4712450286049801d0246011c11881510c3a0e6407780a10c3a285c6be86a90d561cfc33280ed0df6297a076c8d703322902073c0ff02c63b2c4c589a301af0aa40ea40a193ba226c4f0813913e9011e09180470db501360508e84808f048c2b4801d02a2035c13b8625086632dc0498cc1083a063c6788031063a048c79a8173043212cc10b813b044217c467a804702ae07441198be3017a30ec23680331832020402b80e70a1a07ac0268e7f095633b2073c27702a233cc4698e7501e233dc232852b0e42152a023c01d0c4a035c0a88277198210cc65b809302460af42f484bf048e3b0447286791d8a17f4023808d031e03041938c1911f22184476891303d2061a06bc093057a048c312814b0bd208d464e401d8126048c15e85e9029e035c2ae827101ce3b047d086790039035e09186db0126048c15e8625196e10cc79a80d7039a378c0cf810e81af3cd42b4841d0866053c15e8d910536093407c80f7017a035c7478ea901ba31bc0d9834101d9067e63784b2803b1b6c25d801d008d05ce15e856905d63cd20a8ca17135a08044934123824610d40494123942e28f44d689d1058a0c7c469411b8a1a07da080c17906e9024e0498a1681ff26bc4fa8163125502be15d8f130ad23cd411381e30157364c23b8132812702bc51e89670156024c46989ef14de107c07f89d103fa1aa439f86db0df618941978a5e81ff27bc4698a6f041603fc08e82c70bce0a9c19c82550d5206d41e14093815629bc1638093015e28f420f8967018a294c78488d314be0b9453581db124e080c17086ab0d16) (q (ReplayFast.packedGroup 6 0x57c06f400980fe07ca003c221002203141108011002e00b400483c505aa001c09081350146009c2d186db005600541fb82d5086a002a015c3c5010d009e1358e44800f08840088017005a00241e280410db6001c2f5867b182e00d4070851d0a3e16942ab8015078a169429a8ea30ade04bc07e841b005605bc06480ef17020ee41f5834d095e009c741800d08e229cc01f89f6804f287420188aa800f005400483c50442004401680170082168c36d84350056009c05181df185635cc6ab80ff00b2126c00386590d8a3f041854027883601042d18f8105aa0fac03e80a3069a009c02a843c804f131426380268083306c084826b020a06ac0208022805b088400880c5005a048400b8c171d360884008867b0a3a00241e280490a3e17ac77882d503e60a440d5804f02b20182027cea31efe1692016c2210022031400a822100220b540168135080200241e280af002e10d4015804f0522019a043c3eb18b2355c1e48d72809f079c1e282d5086a00ac09a840107ee0ffc051804f042a3a4c04385031ade002c1f54087820237b406a806a809f100413b804f0536019e0fc8da91b623b22027c04f183a14e2027c0670a7100b600a822100220b547528221002200241e28017015e10d401582d50146013c10a8109020a3a4c080817900ce3c7c01680dd1f8a0932015c39d07d600aa027c221002200241e280a3002e02bc21a82d504ee003c7568f991e463bdc2bc81f71b521c5c75f83b700563f041a78908802f005c00a40498536021a00bc2210022031411080110c4e189420f80171f4613ec05581f6802f159c2aa80168083054c02083608013005405780c10012088400884350092013c051c0c505aa01a60f181f31b5636a425480b6809f189c01580c501fe02f2015c0c505aa077c06c80db073a03a46ab802b18562fd46888bc7089a115402a84cb1ae2160c6b640498442004421a80af018200241f5839d04420044024804f00d20c640f1406780aa1212027c0c505aa04d429c8e3303c5012605780c100120fac1ce841b0442004406282d5001604d405e802d0146027c0a08066805b01ec703837506ae12142818fc708fe03e407b834d02823bda005c39d080214e41b980d500aa013c1a640098442004406282d50862002c787810b020e05e403d835300e60884008800b02f200c403d83d5005a0c040044031834a0ae46bd400982f200c400484e10836040407c8357090a3712018c03106ea3c641a6402d8016189c1c880db073a0fb400486ed09c2106c07c863b06da3714024853b047a054c2698021005a16d460f8be519f234ac69185831751030600a80af0442004431380c101c2292c0628121182e0c6c33d851d03be03ac01580ff9856355c1c08d6680570d746158d5700b2036406d8bf51a222f1c040802b0162195c328809b06fa06ec6b88f1f197103ae1108011015e189c33d80eb0ad6155c09940eb84420044057862701820fac1ce80e1182e19ec0758ec906b203240ac8a4b00cf1094509800d00cd03ae28e851f018a048416a84a51e3e169413080df9d8207ca060c0c50242305c33d851d00160f5c1ec8527032902be00a80af026102f650488c1004a2942057c221015e004201ac069006901ee0d5811e80e70ea4799406f889e112c2d44067867a299a00fc41101d6124a008c01f00222632028c0c908150046008801f138100d603383191cfd0046039801f002a004415c803500a20304190862680a301bc3138136806b004400a80a501be22ac50e80ff021e1bac39a86650ac63c0c0508df08023005416c8051006a085410980a700f60aec2b48f35044e12f408a84f5039222ac0d880fd021e00446f586ed04d6197c0af81dc80f7010c0bc841b0c4e19ec60b807b0e4a137c1bc403580a2005421982d90bd6106c0918627057600d4455810f0dd21a6c36e812913be109450d80bd142504a64ed8a0d1412108c05e412388660b642f5867b182e058c167410f882638ec24b8438819310147ae405180a2043c5098015143a158c20888ab1f4a0324375406380c60482087c0ff002903b646c889d020615dc1e640e782aa3e12060c2d90cf6305c39284a703520d9205ec2c90aee040c37b83cd04120e8475b40b58a2e282a04ecbff118501ce00f88ab00e6007c04e40a181de02d204ec413143e0b3409140739416007e00f897900e6007c4494073803e0aa420982c50566272a017c41f065d007e00f80a1002a00bc444404381823cea017c2a9005e010c039810f0dd61bd43328641087e03bc15d82d90ad23cd418b84f5012a085425e8c8b049a06c41358011003501ce021802f055216ac313867b182e129c209841b0e4a3a7c08784df0dd61994094808d06f1010e01289b4805f00bc02180358bd610c401a8f3506da1382021c043005f039c15c809d004a26e401780730dd6085478480a702ca055c05e40e78b56189436d80e7004a26e420989a1005e1094075c6eb05ee199439a80ec8143005400f8889003e028407589b1010a043c37a86410345043e20984391c7610944cd40eb93620aa4209856300e600bc37586650e6a04a421f808d01de06444d980b502b503960f380f701d60ef2050c01f014203fc4d840a180e60c244d840738552343c7da802f88260e9421c84251341007e00f801501ca028408783210576) (ReplayFast.packedGroup 6 0x104c09e8439001a1bac0628665183610fc14881e301de03ea00dc0051381001e0088005802a0014209816b1ac219b439e801b081a3aac1418a71028e001c6f884e5037a3eec0168964800f006c0028413081a0b146b086650d560bcc0b58015000e008c04c8a67062a27e2011c9a5043a26ca00dc00501ea05ac00a80070036026450e8ecd0a76106c24f8a12803700140b58015000e006c5094005802a001c4558005018a048407e80230822009c01688cb1f4a00fc37586ed113a1cd432f8043020a056c08b8179014100b600a800707ca0ea402c4023800a001c00a809911b5001600a800700360014465401b886617ac2c5831109c20f941ab8e0b1d5d001e003801b11b2104c0b5840d00622992003c007002a006c011803d008a0ebc016800d07c63eac35586651ac2230c1cb88b4808b232c09d8e4a807b0a940a68fb3119600c61d7800c8047001c00d82a5002a05ac0028023072200c4006889d02ba0252018c0c500620482011c005018a048407e83c5002a3ecc1f6800d0dda010c082865f02f2045c07780228063010c05c8105020100b621985eb075213840e08357032a39fc75783fb095200f200dc015000e10cc2f5802d006222ac2098e4b008a006c07e84e11e3a0d2c1ab84ee805b05344554007802a0124025804f008e00b400380c502420f5c1ec8059885e17ac27083fb00b2372a016c04f08220ebc02d840d11162314212802c80b70b144c3405981de14ec0f240478096011c46680d11c95013e00a88ad02d628542828a01029a0e5c506404b809210446cc8caf0e761a9c21c8425118501260258049009e08841d7827500b6016446d405b800e031409083d70c4e349a02cc413081a392c2128512809f233c0898e4a80930f14024404b915e392c2128a0e8093236c0b58a66808f05ac46d819b11b10016008816b0846222400288db115600b6162833c800b011c008816b1112108c00a88ab054a0b147d5833b0d521aac35686b107e20fbc1f986dd0cbe1a9c00283ed01da0e44021834510ea3d9c104804901fa041408b810104461394016404982420514065811506e9011e008816b118600440b588ab08460a940b588dd08422222011c0b906ea008c1ce83ea8083029427f82bd1b3900ee1ce828a807322b405d88e0806f10cc33d81cb0c4d00c6505839713fd00b60ff8196805709bc16b8ef8804f009c0968e7e804f04b402f402387f2372a010c20b056d006e211849680330274444400f870e00e2003c627182d000e2f582d71d9e0ae415f80a5000e00c4001802280170b1c19e40098b1a09fa003c1ab017e0d6404f808a8007030c75640018442004421a8015000e000400580030bae00ea001c2210022001c03080c500160484000826d0ac6005c0728ef704e2000c01a8019001217040338d43120a23c447b803f121900261108011018a002c090800700c200d4000801700320b5413682710ac6003c072800900963bdc0018b8f0b56077c7c0813308d20efc11d848b09ca3e3400d80dd011a2e2c4318ed91219006e1c880d900362dfc0238b870666024c04080b10cae36fc38d80370a9214ac64c401b90c60b8c11c890c80330e741a440178bb211ea005c221002201f41108011000e000413682d500c20314034800b000609c400b821b026a07dc06a80db1b5200b200bc2210022001c000826d05aa018406280690016000c3118563001e09c40108391003601ec00b80188037106c117823b003601941e0402184420044003800104da0b5403080c500d2002c001862304e2008406c8d531786342c6b4832903160062010c001000e088400882d500c20314034800b0006188c110801105aa001c2b1826d001e09c4756802700f6008400c40278476006c798400f883603e40078f2f0781002e1f4839d00fa0d22001c007000209c413682210022018420d835d018a158c16a85e905761b6c79a81d3065a02ac2eb80691d5a1b6400482a100363ddc077800b00d6036c03b80d50006009c015839701062472015c0830031009e2a78c291ac6359402d8bf1010211b4132400b81fa3bdc1a7800b06de2f145c5801980fe2412005c0dd07220fb478886ec80030884008800700c203142b182d50082002c02c80010242012400c8027005619ec2a8813301ce15846328de480570b542b180c50082106c0158023075a03dc1e0402b98ca031c07381330c263d12013c221002207cc148804f1f32092477b80ef1726050c43182e31f3632fc093400185aa158c062804100b2002c030841b0c46009c75682d50ac60314020800101ee3a941244001818a0004632802a80030b547498249048e00040d5802300ea028a02cc0c5042a029c793802b80b2008a013c027043e0a6c148802a804f009c037400b85aa158c06280410bd20aec36d8f3503a6089c0558ead00160a840d5802300ea031c0438dce808301040f9406187ca01cc030406f888e177a015cebf005601bc75e40ab842e04e2051c0c70a42021e261819c80ff23c4059890e80fb031416a81e303e612840d6852080f701ec2af89f080f734542b98ba480cf2e742b68f6b1a29018606282d51e1e042c083835300b305e403d405589722ea2027c29b052200aa020c29b05223cda016cdb1191100ae7c78ebe804f12847b985c9088e14842f083410879005e1cb891c8017))) (q (ReplayFast.packedGroup 6 0x15241e787190afe119a005c047007a000400c81690d5619940058001003200f416180470036038c781853b01de094c12f80228017011c01e800100320074008862302d21aa4355873f0e6a006c01286e508321b8c29d801507ca002a003c039008e00f40008019058600740038041001e00440b486a90d561cfc3328735003600947818df10dc610b45ff80ef002a183c01080d70a1a0d0c02f400f808e00f400080190586006c20c800f04e200a47be84e5011a3b84011400f808e006c20c842f0bd6000400c803d0586007413b858b002e2e3c16c816900523df435584e5011a0ea4139851b07ba106c656830f08fa017a003c039003a011c01e82ab000e17ac000801902060f14161801b0832003c2d5862704ee00a40718f7d0806139429d808d171e10cc60b80ef1d3a129c2d2805f0756106c028400f807200541388003804e000400c81030072011c01e82ab0036106400385eb058601640b4802901c63df435486ab08e61a6c3328f0301e603c4007857b0afe152438c871d08ce194c27484e7013600c400f808100060964010400f8072011c155800100320b0c02c825d00a6096c0b3802104120844778854900621c640478474800f000400c803d005a0042000c0010042001c01c803d058a011c004c36b003500060008009000e00e401e801d008e031401f803700360a5407e801506d61064015844105063aac5388185004d00260088007007a010c02340078036011c20c811d007a179410a8001009200547768041000e008406280ad0062004c163801102ea16340048027004a00d4101842919da011460c800f19ed004e01e80470092005410a80011dda01040038021015a00c420c822104a2004c025860902ea16340048027006a080c6768c7705ba33dc24d8473005d012e10a80011dda0104168803d002210ac64a856f1bd5001e01e821500020b14009804b0ade1634003801080970b440008dea8027011c3a1873f0025012600e8001006d004e6188013057200c201fc039007a006c0238f3f0716199400886ab0242098c0628020800300f401f8011008e000400a826d008700e41c5801a800300fc00e8623008e00f4008801b07160b9420c8039008202a4135810d1e120c5407780cf000100fe01e8047003a00fc090801b018a032c0698021058a00a41b584e500720dd4025805e807f011c155801d01fa098460b80490c4e00e413780270036106479f836b1d5603d422086670506061434c4037807a013c2d586270036366401c80a70832013400886c1006e305c021856f0e52349c29d83eb1f0e03f420180ef007e092c018816d019a007c1ce8100809b006c17280a9008203bc0868f09019e0152000c00118a5012e02680628093189c04286228017002c2f14047803a013a022c6a907a209ea01fc5eb02963ddc14e402f8a560c342c0402d80ba1bea011c01d0c4e305c0118277005a0f5c693402d85b23c3c062800119f1008e00e8627182e19ec25382d90bd6008c0168f0f018a032c06980891d3e0dd4313805f18ba34ac5e78275046e0444623402d803a189c60b83d707b6041c095810b004600b40bc82071a860032016c01d0c4e017c2838d708047007416c843100da033c06a8079026a01c401181ab03e5008e16c813501fa189c60b867b0046047c0d787248047189c02f8507004634646178ceb03c2016a011c0231d661ab2011c0470046105c0668097007e0e240224023809200bc01183470059011e025818d008d001609580c5003a001417e801d0c4d00162d18621000a317a000c00102a10076000801c80bf0004796405b800224e202cc0011085013e0008a6c8097000451f404980022352023c00113c1011600089f28083000452f403f8002286201ec001142d00e600089d0806300044b3402f800221ca016c0011151009e0008926804b000452940238002221a010c0011359007e0008a3c803700044694019800227ba00ac00114d500460008a6e801b0004515400b8b7a3d04772400788563252002c9eb000300040028007001600944e0400b800a0032003c893000b00442138e4b0032004400d8427000e0a04062800509f2046c76d40058032004400d800b084e0b2c00382d50166007c0628f0f01fa00841408015000a10e405d80390dd622bc39a841b07520f941c785f2803f233c19e88a68017109c44f800b1129006e21385e7002a001c00d83f3113a0b2c10580b311960b540628f0f01fa0adc00f82a51e963b6c354850d1e2d007e01788ac8037109c21c801f0de9004600c80050022104c6b086650d561bac21c842513d20bcc00283a6803300642138e4b0036006445580910822236a00dc01b000e0c54465401b802a001c0208019084e001400d80c503b6110c45582a51e963b6c35886a707da21d443188c302920e146018c130bb2302a00dc8ab02e2236200cc0110826001c6b086650dd610e418a813a8023001446e40078022006c0038f4b0d5619946b086a90e7e0062003c0071319006e0038011000a223c4d084131ac2109465f4007800e004400d809d0e92007e3208f4b1155006e16684131ac2103433180b50931001e0028011000e098c35586650249003600289d6800f287c002c001000a272c212800d13aa006c0038945003e224a003c0e1000d003600d8007000a00544e584251126) (q (ReplayFast.packedGroup 2 0x6c2bb8eeb1a4e10640718f7d0d3a1ab42388403000a0fac2a08033092a197c60f831d0232015c294400380720074023803d0556001c00580410002006408182c30bca01642d581690d521aac00d80030dba047420c80e31efa00a429d84e508e62e14018805f037213a401d8631004a003410884290606) (ReplayFast.packedGroup 1 0x8e000400c803d0586002401c8047003a000400c803d05860aac003800b0082040c00180150c4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23118 : (runProg 6 (evenMask 217) (s23118,get4 s23118 0) p23118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h44 h56 h64 h72 h76 h79 h80 h83 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s23118 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4540 u56 56) u96 96) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1206,(R Z5714 u96 96),Z1206,Z1206⟩,⟨(R u109 Z2319 109),(R Z7083 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3206⟩,⟨⟨(R u1 Z195 1),(R Z5106 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1472 29),(R Z5980 u83 83),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2550 113),(R Z7508 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3505⟩,⟨⟨(R u12 Z521 12),Z5373,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1765,(R (R Z6456 u88 88) u98 98),Z1765,Z1765⟩,⟨(R Z2781 u120 120),(R (R Z7653 u44 44) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3793⟩,⟨⟨Z996,Z5526,Z996,Z996⟩,⟨Z1984,(R Z6736 u88 88),Z1984,Z1984⟩,Z3021,Z4276⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4602 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,(R Z5751 u96 96),Z1307,Z1307⟩,⟨Z2382,(R Z7129 u98 98),Z2382,Z2382⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u72 Z285 72),(R Z5137 u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6056 u88 88),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2602 113),Z7533,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩,⟨⟨Z689,(R Z5396 u103 103),Z689,Z689⟩,⟨Z1821,(R Z6520 u28 28),Z1821,Z1821⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7699 u28 28),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3848⟩,⟨⟨(R u29 Z1044 29),(R Z5565 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2083,(R Z6821 u88 88),Z2083,Z2083⟩,Z3047,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1350,(R Z5810 u112 112),Z1350,Z1350⟩,⟨(R u49 Z2490 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3339⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z5166 u78 78) u103 103),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1553,Z6140,Z1553,Z1553⟩,⟨Z2662,(R (R (R Z7567 u28 28) u83 83) u88 88),Z2662,Z2662⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5432 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1861,Z6588,Z1861,Z1861⟩,⟨Z2957,(R (R Z7748 u44 44) u98 98),Z2957,Z2957⟩,Z3881⟩,⟨⟨Z1114,(R (R (R Z5604 u56 56) u96 96) u120 120),Z1114,Z1114⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6859,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3085,Z4414⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5083 u78 78) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1396,(R Z5854 u112 112),Z1396,Z1396⟩,⟨(R u113 Z2517 113),(R (R Z7489 u83 83) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3437⟩,⟨⟨(R u1 Z408 1),(R Z5191 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6367,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2720 113),(R (R Z7614 u44 44) u83 83),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3733⟩,⟨⟨Z933,(R Z5485 u103 103),Z933,Z933⟩,⟨Z1936,Z6660,Z1936,Z1936⟩,⟨Z2987,Z7789,Z2987,Z2987⟩,(R (R Z4146 u78 78) u96 96)⟩,⟨⟨Z1154,(R Z5675 u112 112),Z1154,Z1154⟩,⟨Z2241,(R Z6965 u83 83),Z2241,Z2241⟩,Z3101,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4550 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1254,(R (R Z5726 u96 96) u103 103),Z1254,Z1254⟩,⟨(R u109 Z2325 109),Z7087,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3211⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5111 u56 56) u78 78) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1477 29),Z5996,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2557 113),(R (R Z7512 u28 28) u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3524⟩,⟨⟨(R u79 Z555 79),(R (R Z5378 u56 56) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1787,(R Z6472 u88 88),Z1787,Z1787⟩,⟨Z2785,(R Z7661 u88 88),Z2785,Z2785⟩,Z3800⟩,⟨⟨Z1005,Z5531,Z1005,Z1005⟩,⟨Z1995,Z6798,Z1995,Z1995⟩,Z3030,(R (R Z4298 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,Z4612,Z35,Z35⟩,⟨(R Z1328 u28 28),(R (R Z5775 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2393 45),(R Z7145 u44 44),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3317⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5143 u78 78) u96 96) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1503 29),Z6072,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2613 113),Z7540,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3614⟩,⟨⟨(R Z695 u16 16),(R Z5409 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1828,(R Z6540 u98 98),Z1828,Z1828⟩,⟨(R Z2839 u103 103),(R Z7725 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3860⟩,⟨⟨(R u93 Z1077 93),Z5575,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6838 u28 28) u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3051,Z4362⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R (R Z4696 u56 56) u112 112) u120 120),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1356,Z5816,Z1356,Z1356⟩,⟨(R u49 Z2505 49),(R Z7307 u83 83),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3355⟩,⟨⟨(R u72 Z380 72),(R (R Z5171 u78 78) u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1564 29),(R Z6187 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2674,(R (R Z7575 u83 83) u88 88),Z2674,Z2674⟩,Z3651⟩,⟨⟨Z894,(R (R Z5450 u56 56) u120 120),Z894,Z894⟩,⟨(R Z1865 u98 98),(R Z6604 u44 44),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2970 u42 42),(R (R Z7762 u64 64) u98 98),(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z3886⟩,⟨⟨Z1120,(R Z5626 u103 103),Z1120,Z1120⟩,⟨Z2209,Z6871,Z2209,Z2209⟩,Z3089,Z4420⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5088 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1412 u83 83),(R (R Z5859 u56 56) u120 120),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2522,(R Z7493 u83 83),Z2522,Z2522⟩,Z3455⟩,⟨⟨(R u65 Z440 65),(R Z5329 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6408 u28 28) u83 83),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2743,(R Z7625 u83 83),Z2743,Z2743⟩,Z3758⟩,⟨⟨Z946,(R Z5502 u112 112),Z946,Z946⟩,⟨Z1945,Z6676,Z1945,Z1945⟩,⟨(R u106 Z2991 106),(R Z7807 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩,(R (R Z4160 u78 78) u103 103)⟩,⟨⟨Z1165,(R Z5686 u103 103),Z1165,Z1165⟩,⟨(R u106 Z2282 106),(R Z6993 u98 98),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4482 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4559 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1267 29),(R (R Z5731 u96 96) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2332 45),Z7092,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3237⟩,⟨⟨Z256,(R Z5121 u78 78),Z256,Z256⟩,⟨(R u93 Z1486 93),Z6012,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2577 49),(R Z7522 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3545⟩,⟨⟨(R u12 Z567 12),Z5384,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1811,(R Z6488 u88 88),Z1811,Z1811⟩,⟨Z2803,(R (R (R Z7672 u44 44) u64 64) u88 88),Z2803,Z2803⟩,Z3821⟩,⟨⟨Z1030,(R (R Z5547 u56 56) u120 120),Z1030,Z1030⟩,⟨Z2030,(R (R Z6806 u83 83) u88 88),Z2030,Z2030⟩,Z3034,Z4322⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1336,(R (R Z5785 u56 56) u120 120),Z1336,Z1336⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z7202 u83 83),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3323⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z5147 u78 78) u96 96),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u29 Z1507 29),Z6088,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2637,Z7544,Z2637,Z2637⟩,Z3618⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R (R Z5414 u56 56) u120 120),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1837,(R Z6556 u98 98),Z1837,Z1837⟩,⟨(R u49 Z2907 49),(R Z7735 u98 98),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3868⟩,⟨⟨Z1091,(R (R Z5581 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u109 Z2122 109),(R Z6842 u98 98),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3076 u28 28) u44 44),Z4374⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4710 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1360,(R Z5827 u103 103),Z1360,Z1360⟩,⟨(R u113 Z2509 113),Z7314,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3373⟩,⟨⟨(R u72 Z386 72),(R Z5182 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6212,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2678,(R (R Z7582 u28 28) u83 83),Z2678,Z2678⟩,Z3684⟩,⟨⟨Z921,(R Z5461 u96 96),Z921,Z921⟩,⟨(R Z1870 u98 98),Z6624,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2976,Z7772,Z2976,Z2976⟩,Z3938⟩,⟨⟨Z1140,(R (R (R Z5643 u56 56) u112 112) u120 120),Z1140,Z1140⟩,⟨Z2220,Z6887,Z2220,Z2220⟩,Z3093,Z4434⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5094 u78 78) u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1454,(R Z5867 u112 112),Z1454,Z1454⟩,⟨(R u49 Z2526 49),(R Z7498 u83 83),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3489⟩,⟨⟨(R u12 Z460 12),Z5353,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6424 u44 44) u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2755 u56 56),(R (R Z7637 u28 28) u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3762⟩,⟨⟨Z959,Z5506,Z959,Z959⟩,⟨(R Z1971 u98 98),Z6696,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z3005,(R (R Z7826 u44 44) u64 64),Z3005,Z3005⟩,(R (R (R Z4175 u56 56) u78 78) u120 120)⟩,⟨⟨Z1190,(R Z5699 u112 112),Z1190,Z1190⟩,⟨(R u45 Z2300 45),(R Z7009 u44 44),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3158,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1287 93),(R (R Z5745 u96 96) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2339 45),(R (R Z7107 u28 28) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3261⟩,⟨⟨(R Z269 u8 8),(R Z5132 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1492 93),(R Z6028 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2588 49),(R Z7529 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3566⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z5389,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1815,(R Z6504 u28 28),Z1815,Z1815⟩,⟨(R Z2809 u56 56),(R (R Z7681 u64 64) u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3842⟩,⟨⟨(R (R Z1037 u83 83) u88 88),Z5558,(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨Z2041,(R Z6812 u83 83),Z2041,Z2041⟩,Z3042,Z4336⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4644 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1346,(R Z5794 u103 103),Z1346,Z1346⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7215 u83 83) u88 88),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3328⟩,⟨⟨(R (R Z325 u8 8) u15 15),(R (R Z5157 u78 78) u103 103),(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨(R u93 Z1531 93),(R Z6124 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2651 u56 56),(R (R Z7551 u44 44) u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5426 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1851,Z6572,Z1851,Z1851⟩,⟨Z2942,(R Z7742 u98 98),Z2942,Z2942⟩,Z3876⟩,⟨⟨Z1105,Z5586,Z1105,Z1105⟩,⟨(R u106 (R Z2183 u98 98) 106),Z6850,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,Z3080,(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4720 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1381 u28 28),(R (R (R Z5834 u56 56) u103 103) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u113 Z2513 113),(R (R Z7382 u44 44) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3385⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z6352 u83 83),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2708 113),(R Z7599 u83 83),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3703⟩,⟨⟨Z927,Z5478,Z927,Z927⟩,⟨(R u109 Z1906 109),(R Z6644 u44 44),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2983,Z7782,Z2983,Z2983⟩,(R Z4132 u78 78)⟩,⟨⟨(R Z1145 u88 88),(R Z5654 u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2231,Z6950,Z2231,Z2231⟩,Z3097,(R Z4450 u112 112)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5100 u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R Z1465 u76 76) u96 96),Z5956,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u49 Z2530 49),(R Z7503 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3496⟩,⟨⟨(R u106 Z505 106),(R (R Z5368 u96 96) u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1734 u42 42),(R Z6440 u83 83),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2770,(R (R (R Z7642 u28 28) u64 64) u88 88),Z2770,Z2770⟩,Z3767⟩,⟨⟨Z990,(R (R Z5517 u56 56) u120 120),Z990,Z990⟩,⟨(R Z1975 u98 98),(R Z6718 u83 83),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z3011,Z7846,Z3011,Z3011⟩,(R Z4184 u78 78)⟩,⟨⟨(R Z1198 u88 88),(R (R Z5703 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2314 109),(R Z7030 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3195,(R Z4530 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4542 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1212,(R (R (R Z5721 u56 56) u96 96) u120 120),Z1212,Z1212⟩,⟨(R u109 Z2320 109),(R Z7084 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3207⟩,⟨⟨(R u1 Z201 1),(R (R Z5107 u78 78) u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1473 29),(R Z5984 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2552 113),(R Z7509 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩,⟨⟨(R u12 Z522 12),(R Z5374 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1770,(R Z6460 u88 88),Z1770,Z1770⟩,⟨(R Z2782 u120 120),(R Z7654 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3794⟩,⟨⟨Z999,(R Z5527 u112 112),Z999,Z999⟩,⟨Z1986,Z6740,Z1986,Z1986⟩,Z3025,Z4280⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4604 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1315,(R Z5752 u96 96),Z1315,Z1315⟩,⟨(R u45 Z2383 45),(R Z7131 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u72 Z286 72),(R (R Z5139 u78 78) u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1500,(R Z6060 u28 28),Z1500,Z1500⟩,⟨(R u113 Z2603 113),Z7537,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3591⟩,⟨⟨(R Z692 u16 16),(R Z5403 u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1822,(R Z6528 u28 28),Z1822,Z1822⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7704 u28 28) u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3850⟩,⟨⟨Z1065,(R Z5572 u112 112),Z1065,Z1065⟩,⟨(R u45 Z2095 45),(R Z6823 u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3048,(R (R Z4353 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4693 u56 56) u112 112) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1353,(R (R Z5811 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u49 Z2494 49),(R (R Z7247 u28 28) u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3341⟩,⟨⟨(R u72 Z332 72),(R (R (R (R Z5168 u56 56) u78 78) u103 103) u120 120),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1554 29),Z6148,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2663,(R (R Z7570 u83 83) u88 88),Z2663,Z2663⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5438 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1862,Z6592,Z1862,Z1862⟩,⟨Z2959,(R (R (R Z7753 u44 44) u64 64) u98 98),Z2959,Z2959⟩,Z3882⟩,⟨⟨Z1116,(R Z5607 u96 96),Z1116,Z1116⟩,⟨(R u106 (R Z2188 u98 98) 106),(R Z6862 u64 64),(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,Z3086,Z4416⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1407 u83 83),(R Z5856 u112 112),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u113 Z2518 113),(R (R Z7490 u28 28) u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3451⟩,⟨⟨(R u1 Z414 1),(R Z5192 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6380,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2731,(R (R (R Z7617 u44 44) u64 64) u83 83),Z2731,Z2731⟩,Z3735⟩,⟨⟨Z941,(R Z5486 u103 103),Z941,Z941⟩,⟨Z1937,Z6664,Z1937,Z1937⟩,⟨(R u106 Z2988 106),(R Z7797 u44 44),(R u106 Z2988 106),(R u106 Z2988 106)⟩,(R Z4152 u78 78)⟩,⟨⟨Z1155,(R (R Z5676 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u106 Z2270 106),(R (R Z6971 u28 28) u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3104,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4552 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u29 Z1255 29),(R (R (R (R Z5728 u56 56) u96 96) u103 103) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7088 u44 44),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z244 u77 77),(R Z5112 u78 78),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1483 29),Z6000,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2574 u98 98),(R Z7513 u28 28),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3528⟩,⟨⟨(R u79 Z556 79),Z5379,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1788,(R Z6476 u88 88),Z1788,Z1788⟩,⟨(R Z2786 u120 120),(R (R Z7666 u64 64) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3813⟩,⟨⟨Z1008,(R (R Z5537 u96 96) u112 112),Z1008,Z1008⟩,⟨Z1996,(R Z6799 u44 44),Z1996,Z1996⟩,Z3031,(R (R Z4300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1330 u28 28),(R (R (R Z5779 u56 56) u112 112) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2394 45),(R (R Z7157 u44 44) u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3318⟩,⟨⟨Z300,(R (R (R (R Z5144 u56 56) u78 78) u96 96) u120 120),Z300,Z300⟩,⟨(R u29 Z1504 29),(R Z6076 u44 44),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2615 113),Z7541,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3615⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5411 u112 112),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1830,(R (R Z6544 u44 44) u98 98),Z1830,Z1830⟩,⟨(R u49 Z2895 49),(R (R Z7726 u28 28) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3861⟩,⟨⟨(R u93 Z1082 93),Z5576,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6839 u98 98),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3052,Z4364⟩⟩,⟨⟨⟨Z88,(R Z4698 u112 112),Z88,Z88⟩,⟨Z1357,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1357,Z1357⟩,⟨(R u113 Z2506 113),(R Z7308 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3357⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1566 29),(R Z6192 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2675 u120 120),(R (R (R Z7577 u64 64) u83 83) u88 88),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3656⟩,⟨⟨Z906,(R Z5455 u96 96),Z906,Z906⟩,⟨(R Z1866 u98 98),Z6608,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2971 u42 42),(R (R Z7765 u64 64) u98 98),(R Z2971 u42 42),(R Z2971 u42 42)⟩,Z3919⟩,⟨⟨Z1128,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1128,Z1128⟩,⟨(R Z2211 u44 44),(R Z6873 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3090,Z4422⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z5090 u78 78),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1441,(R (R (R Z5863 u56 56) u112 112) u120 120),Z1441,Z1441⟩,⟨(R u49 Z2523 49),(R (R Z7494 u44 44) u83 83),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3456⟩,⟨⟨(R u65 Z447 65),Z5330,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6412 u83 83) u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2751,(R (R Z7626 u64 64) u83 83),Z2751,Z2751⟩,Z3759⟩,⟨⟨Z953,(R (R Z5503 u56 56) u120 120),Z953,Z953⟩,⟨Z1948,Z6680,Z1948,Z1948⟩,⟨(R u106 Z2992 106),Z7810,(R u106 Z2992 106),(R u106 Z2992 106)⟩,(R Z4166 u78 78)⟩,⟨⟨Z1167,(R Z5693 u112 112),Z1167,Z1167⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z7000 u64 64) u98 98),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4494 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4560 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1278,(R (R (R Z5739 u56 56) u96 96) u120 120),Z1278,Z1278⟩,⟨(R u45 Z2333 45),(R Z7094 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3242⟩,⟨⟨Z264,(R (R (R Z5123 u56 56) u78 78) u120 120),Z264,Z264⟩,⟨(R u93 Z1488 93),Z6016,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2578 49),(R Z7523 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3547⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5385 u112 112),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R Z1812 u103 103),(R (R Z6492 u64 64) u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2804,(R Z7675 u88 88),Z2804,Z2804⟩,Z3823⟩,⟨⟨Z1031,(R Z5551 u103 103),Z1031,Z1031⟩,⟨Z2031,(R (R Z6807 u28 28) u83 83),Z2031,Z2031⟩,Z3035,(R Z4325 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1341,Z5786,Z1341,Z1341⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z7203 u88 88),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3325⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R (R Z5149 u78 78) u103 103),(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨(R u29 Z1508 29),Z6092,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2648,(R Z7545 u64 64),Z2648,Z2648⟩,Z3619⟩,⟨⟨(R u80 (R u79 Z760 79) 80),Z5417,(R u80 (R u79 Z760 79) 80),(R u80 (R u79 Z760 79) 80)⟩,⟨(R Z1844 u44 44),(R Z6560 u98 98),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2921 113),(R Z7736 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3873⟩,⟨⟨Z1095,(R (R Z5582 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u106 Z2174 106),(R (R Z6847 u64 64) u98 98),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4712 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1374,(R (R (R (R Z5828 u56 56) u103 103) u112 112) u120 120),Z1374,Z1374⟩,⟨(R u113 Z2510 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3375⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1592 93),(R Z6256 u98 98),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2679 u120 120),(R (R (R Z7587 u28 28) u64 64) u83 83),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3689⟩,⟨⟨Z923,(R Z5462 u96 96),Z923,Z923⟩,⟨Z1871,(R Z6628 u64 64),Z1871,Z1871⟩,⟨(R u106 Z2978 106),(R Z7775 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩,(R (R Z3958 u56 56) u120 120)⟩,⟨⟨(R Z1142 u88 88),(R (R Z5647 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2223,(R Z6946 u83 83),Z2223,Z2223⟩,Z3094,Z4436⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5097 u78 78) u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z5869 u56 56) u120 120),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u49 Z2527 49),(R Z7499 u83 83),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3491⟩,⟨⟨(R u12 Z470 12),(R (R Z5359 u56 56) u120 120),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6428 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2757 u56 56),(R (R Z7639 u28 28) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3763⟩,⟨⟨Z960,Z5509,Z960,Z960⟩,⟨(R Z1972 u98 98),(R Z6700 u64 64),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z3006,(R (R Z7832 u44 44) u64 64),Z3006,Z3006⟩,(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z1195 u83 83) u88 88),(R Z5700 u112 112),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u45 Z2301 45),Z7010,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3181 u64 64),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4586,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5747 u56 56) u96 96) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7112 u88 88),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3263⟩,⟨⟨(R Z270 u8 8),(R (R Z5133 u78 78) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1493 93),Z6032,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2589 49),(R (R Z7530 u64 64) u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3572⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z5391 u103 103),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1817 u103 103),(R (R Z6508 u28 28) u44 44),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2810 u56 56),(R (R Z7686 u64 64) u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3843⟩,⟨⟨(R (R Z1038 u83 83) u88 88),(R Z5560 u103 103),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6815 u83 83),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,Z3043,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4646 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1347,(R (R Z5803 u56 56) u120 120),Z1347,Z1347⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7227 u28 28) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3333⟩,⟨⟨(R Z326 u15 15),(R (R (R Z5161 u56 56) u78 78) u120 120),(R Z326 u15 15),(R Z326 u15 15)⟩,⟨(R u93 Z1533 93),(R Z6128 u28 28),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2652,Z7554,Z2652,Z2652⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5429,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1852,(R Z6576 u44 44),Z1852,Z1852⟩,⟨Z2946,(R Z7743 u98 98),Z2946,Z2946⟩,Z3878⟩,⟨⟨Z1107,Z5592,Z1107,Z1107⟩,⟨(R u106 (R Z2184 u98 98) 106),(R Z6855 u64 64),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,Z3082,(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4722,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1383 u28 28),(R Z5835 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2514 113),Z7390,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3432⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z6355 u88 88),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2713 113),(R (R Z7605 u44 44) u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3704⟩,⟨⟨Z930,Z5479,Z930,Z930⟩,⟨(R Z1920 u103 103),(R Z6648 u44 44),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u106 Z2984 106),Z7783,(R u106 Z2984 106),(R u106 Z2984 106)⟩,(R Z4134 u78 78)⟩,⟨⟨Z1146,(R (R Z5655 u96 96) u103 103),Z1146,Z1146⟩,⟨Z2235,Z6951,Z2235,Z2235⟩,Z3098,(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5101 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1468 29),Z5960,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2531 49),(R Z7504 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3498⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z5369 u56 56) u96 96) u120 120),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1735,(R Z6444 u83 83),Z1735,Z1735⟩,⟨Z2777,(R (R Z7644 u88 88) u98 98),Z2777,Z2777⟩,Z3771⟩,⟨⟨Z992,Z5520,Z992,Z992⟩,⟨(R Z1976 u98 98),Z6723,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z3015,(R Z7848 u64 64),Z3015,Z3015⟩,(R Z4186 u78 78)⟩,⟨⟨(R (R Z1199 u83 83) u88 88),(R (R Z5704 u56 56) u120 120),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u109 Z2315 109),Z7039,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3197,(R (R Z4534 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4546 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5722 u96 96),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z2322 109),(R Z7085 u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3208⟩,⟨⟨(R u65 Z221 65),(R Z5109 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1475 29),(R Z5988 u28 28),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2553 113),(R Z7510 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3512⟩,⟨⟨(R u79 Z550 79),Z5376,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1782,(R Z6464 u88 88),Z1782,Z1782⟩,⟨(R Z2783 u120 120),(R (R Z7659 u64 64) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3795⟩,⟨⟨Z1001,(R (R Z5528 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1987,Z6742,Z1987,Z1987⟩,Z3026,Z4290⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4606 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1316,(R (R Z5757 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u45 Z2384 45),(R (R Z7136 u64 64) u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u72 Z289 72),(R (R (R Z5140 u78 78) u96 96) u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1501 29),(R Z6064 u98 98),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2604 113),(R Z7538 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3595⟩,⟨⟨(R Z693 u16 16),(R (R Z5404 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1824,(R (R Z6532 u28 28) u64 64),Z1824,Z1824⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7706 u28 28),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3854⟩,⟨⟨(R u93 Z1070 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2096 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3049,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4694 u56 56) u112 112) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1354,(R (R Z5812 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u49 Z2497 49),Z7285,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3351⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R (R Z5169 u78 78) u103 103),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u29 Z1555 29),Z6152,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2664,(R (R (R Z7571 u44 44) u83 83) u88 88),Z2664,Z2664⟩,Z3645⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5439 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1863,Z6596,Z1863,Z1863⟩,⟨Z2961,(R (R Z7758 u64 64) u98 98),Z2961,Z2961⟩,Z3883⟩,⟨⟨Z1117,(R (R Z5621 u56 56) u120 120),Z1117,Z1117⟩,⟨Z2189,(R Z6863 u44 44),Z2189,Z2189⟩,Z3087,Z4417⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5086 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1408 u83 83),(R (R Z5857 u56 56) u120 120),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u113 Z2519 113),(R (R Z7491 u83 83) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3452⟩,⟨⟨(R u1 Z415 1),Z5318,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6400 u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2734,(R Z7620 u83 83),Z2734,Z2734⟩,Z3739⟩,⟨⟨Z943,(R (R Z5495 u56 56) u120 120),Z943,Z943⟩,⟨Z1940,Z6668,Z1940,Z1940⟩,⟨(R u106 Z2989 106),(R Z7800 u44 44),(R u106 Z2989 106),(R u106 Z2989 106)⟩,(R Z4156 u78 78)⟩,⟨⟨Z1158,Z5678,Z1158,Z1158⟩,⟨(R u106 Z2271 106),(R (R Z6991 u28 28) u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u45 (R u29 Z3115 29) 45),Z4466⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4556,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1261 29),(R (R Z5729 u96 96) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2329,Z7089,Z2329,Z2329⟩,(R Z3234 u64 64)⟩,⟨⟨Z247,(R Z5113 u78 78),Z247,Z247⟩,⟨(R u93 Z1484 93),(R Z6004 u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2575,(R Z7514 u28 28),Z2575,Z2575⟩,Z3531⟩,⟨⟨(R u79 Z557 79),Z5380,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1789,(R Z6480 u88 88),Z1789,Z1789⟩,⟨Z2787,(R (R Z7667 u44 44) u88 88),Z2787,Z2787⟩,Z3816⟩,⟨⟨(R Z1013 u28 28),(R (R (R Z5538 u56 56) u96 96) u120 120),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1998,Z6803,Z1998,Z1998⟩,Z3032,Z4313⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4628 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1333 u28 28),(R Z5780 u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2396 45),Z7165,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3319⟩,⟨⟨Z316,(R (R Z5145 u78 78) u96 96),Z316,Z316⟩,⟨(R u29 Z1505 29),Z6080,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2626 u83 83),Z7542,(R Z2626 u83 83),(R Z2626 u83 83)⟩,Z3616⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z5412 u56 56) u120 120),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1831,(R Z6548 u98 98),Z1831,Z1831⟩,⟨(R u49 Z2901 49),(R Z7733 u98 98),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3864⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5577 u56 56) u112 112) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6840 u98 98),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3054,Z4366⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4702 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1358,(R Z5825 u103 103),Z1358,Z1358⟩,⟨(R u113 Z2507 113),Z7311,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3359⟩,⟨⟨(R u72 Z383 72),(R Z5180 u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1568 29),(R Z6196 u98 98),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2676 u120 120),(R (R Z7580 u28 28) u83 83),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3672⟩,⟨⟨Z908,(R Z5458 u96 96),Z908,Z908⟩,⟨(R Z1867 u98 98),Z6612,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2973,(R Z7769 u44 44),Z2973,Z2973⟩,(R Z3931 u96 96)⟩,⟨⟨Z1131,(R (R Z5639 u56 56) u120 120),Z1131,Z1131⟩,⟨(R Z2212 u44 44),Z6876,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3091,(R Z4426 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5091 u78 78) u96 96),Z141,Z141⟩,⟨Z1443,(R (R (R Z5864 u56 56) u112 112) u120 120),Z1443,Z1443⟩,⟨(R u49 Z2524 49),(R Z7495 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩,⟨⟨(R Z455 u77 77),(R Z5335 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6416 u83 83),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2752,(R (R Z7634 u28 28) u88 88),Z2752,Z2752⟩,Z3760⟩,⟨⟨Z954,(R (R Z5504 u56 56) u120 120),Z954,Z954⟩,⟨Z1953,(R Z6688 u64 64),Z1953,Z1953⟩,⟨Z2994,(R (R Z7822 u44 44) u64 64),Z2994,Z2994⟩,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z1169,(R (R Z5694 u56 56) u120 120),Z1169,Z1169⟩,⟨(R u45 Z2297 45),Z7001,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4498 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4572 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1281 93),(R Z5740 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2337 45),(R (R Z7095 u83 83) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3259⟩,⟨⟨Z265,(R (R Z5127 u78 78) u96 96),Z265,Z265⟩,⟨(R u93 Z1489 93),Z6020,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2579 49),(R (R Z7524 u44 44) u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3560⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z5386 u56 56) u120 120),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R Z1813 u103 103),(R (R Z6496 u28 28) u98 98),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2806,(R (R Z7677 u64 64) u88 88),Z2806,Z2806⟩,Z3824⟩,⟨⟨Z1035,(R (R Z5555 u56 56) u120 120),Z1035,Z1035⟩,⟨Z2032,(R (R Z6808 u83 83) u98 98),Z2032,Z2032⟩,Z3037,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4640 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1344,Z5787,Z1344,Z1344⟩,⟨(R (R Z2456 u44 44) u64 64),Z7206,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3326⟩,⟨⟨(R Z323 u8 8),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1509 29),(R Z6100 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2649 u56 56),(R Z7546 u44 44),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3620⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z5419,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1849,(R Z6564 u98 98),Z1849,Z1849⟩,⟨(R u113 Z2933 113),(R (R Z7740 u64 64) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3874⟩,⟨⟨Z1098,(R (R Z5583 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u106 Z2175 106),Z6848,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z4380 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4714 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1375,(R (R (R Z5832 u56 56) u103 103) u120 120),Z1375,Z1375⟩,⟨(R u113 Z2511 113),(R (R Z7352 u28 28) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3382⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5185 u78 78) u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6272,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R Z2680 u120 120),(R (R (R Z7596 u64 64) u83 83) u98 98),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3691⟩,⟨⟨Z924,Z5464,Z924,Z924⟩,⟨(R u45 Z1873 45),(R Z6632 u44 44),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2979,(R Z7776 u44 44),Z2979,Z2979⟩,Z3963⟩,⟨⟨(R Z1143 u88 88),(R (R Z5648 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2224,(R Z6947 u88 88),Z2224,Z2224⟩,Z3095,(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R (R Z5098 u56 56) u78 78) u120 120),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R Z5870 u56 56) u120 120),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u49 Z2528 49),(R (R Z7500 u64 64) u83 83),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3493⟩,⟨⟨(R u12 Z471 12),Z5361,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6432 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,(R (R Z7640 u28 28) u88 88),Z2768,Z2768⟩,Z3764⟩,⟨⟨Z962,(R Z5513 u103 103),Z962,Z962⟩,⟨(R Z1973 u98 98),(R Z6708 u64 64),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z3007,Z7835,Z3007,Z3007⟩,(R Z4178 u78 78)⟩,⟨⟨(R (R Z1196 u83 83) u88 88),(R Z5701 u112 112),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u45 Z2312 45),(R (R Z7021 u44 44) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3182 u64 64),(R (R Z4522 u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4592 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z5748 u56 56) u96 96) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7113 u88 88),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3291⟩,⟨⟨(R u72 Z276 72),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1495 93),Z6036,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2590 49),Z7531,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3575⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1818,(R Z6512 u28 28),Z1818,Z1818⟩,⟨Z2828,(R (R (R Z7690 u28 28) u44 44) u98 98),Z2828,Z2828⟩,Z3845⟩,⟨⟨(R (R Z1040 u83 83) u88 88),(R (R (R Z5562 u56 56) u103 103) u120 120),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R u72 Z2069 72),(R (R Z6817 u64 64) u83 83),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3044,Z4346⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4648 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1348,(R (R (R Z5807 u56 56) u112 112) u120 120),Z1348,Z1348⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7232 u88 88),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3335⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z5163 u78 78),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u93 Z1535 93),(R Z6132 u98 98),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2653 u56 56),(R Z7556 u64 64),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5430,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,Z6580,Z1853,Z1853⟩,⟨Z2947,(R Z7744 u98 98),Z2947,Z2947⟩,Z3879⟩,⟨⟨Z1108,(R (R Z5594 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u106 Z2185 106),(R Z6856 u44 44),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3083,(R (R Z4408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4730,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1384 u28 28),(R Z5837 u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u113 Z2515 113),(R Z7391 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3433⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R (R Z5189 u56 56) u78 78) u120 120),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6356 u88 88),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2714 113),(R Z7606 u83 83),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3716⟩,⟨⟨Z931,Z5480,Z931,Z931⟩,⟨Z1924,(R (R Z6652 u44 44) u64 64),Z1924,Z1924⟩,⟨Z2985,Z7785,Z2985,Z2985⟩,(R Z4136 u78 78)⟩,⟨⟨(R Z1147 u88 88),(R (R Z5658 u96 96) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2236,(R Z6952 u44 44),Z2236,Z2236⟩,Z3099,(R (R Z4453 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5102 u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1469 29),Z5964,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2532 49),(R (R Z7505 u44 44) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3500⟩,⟨⟨Z512,(R Z5370 u96 96),Z512,Z512⟩,⟨(R Z1736 u42 42),(R (R Z6448 u64 64) u83 83),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2778,(R (R (R Z7651 u64 64) u88 88) u98 98),Z2778,Z2778⟩,Z3773⟩,⟨⟨Z993,Z5523,Z993,Z993⟩,⟨Z1981,Z6725,Z1981,Z1981⟩,Z3018,(R Z4188 u78 78)⟩,⟨⟨(R Z1200 u83 83),Z5705,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u109 Z2316 109),Z7054,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3198,(R (R (R Z4538 u56 56) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4549 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5723 u96 96),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u109 Z2323 109),Z7086,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3209⟩,⟨⟨(R u65 Z227 65),(R (R Z5110 u78 78) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1476 29),(R Z5992 u98 98),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2555 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3514⟩,⟨⟨(R u79 Z551 79),(R Z5377 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1783,(R (R Z6468 u44 44) u88 88),Z1783,Z1783⟩,⟨(R Z2784 u120 120),(R (R Z7660 u44 44) u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3799⟩,⟨⟨Z1002,Z5529,Z1002,Z1002⟩,⟨Z1990,(R Z6794 u88 88),Z1990,Z1990⟩,Z3029,(R Z4296 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4608 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1327,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1327,Z1327⟩,⟨(R u45 Z2385 45),Z7139,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z292,(R (R Z5142 u78 78) u96 96),Z292,Z292⟩,⟨(R u29 Z1502 29),Z6068,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2612 113),(R Z7539 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3613⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5408 u56 56) u112 112) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1825,(R Z6536 u98 98),Z1825,Z1825⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R (R Z7717 u28 28) u44 44) u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3857⟩,⟨⟨(R u93 Z1076 93),Z5574,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2107 u42 42),(R Z6833 u28 28),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3050,Z4358⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4695 u56 56) u112 112) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1355,(R (R Z5813 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u49 Z2498 49),(R Z7286 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3352⟩,⟨⟨(R u79 Z343 79),(R (R Z5170 u78 78) u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1557 29),Z6156,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2670,(R (R Z7572 u83 83) u88 88),Z2670,Z2670⟩,Z3649⟩,⟨⟨Z883,Z5445,Z883,Z883⟩,⟨Z1864,(R Z6600 u64 64),Z1864,Z1864⟩,⟨(R Z2967 u42 42),(R Z7761 u98 98),(R Z2967 u42 42),(R Z2967 u42 42)⟩,Z3885⟩,⟨⟨Z1119,Z5624,Z1119,Z1119⟩,⟨Z2203,(R (R Z6868 u44 44) u64 64),Z2203,Z2203⟩,Z3088,Z4418⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5087 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1409,(R (R Z5858 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u113 Z2521 113),(R Z7492 u83 83),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3454⟩,⟨⟨(R u65 Z434 65),Z5328,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1659,(R (R Z6404 u83 83) u88 88),Z1659,Z1659⟩,⟨Z2742,(R (R Z7622 u64 64) u83 83),Z2742,Z2742⟩,Z3756⟩,⟨⟨Z944,(R (R (R Z5499 u56 56) u112 112) u120 120),Z944,Z944⟩,⟨Z1943,(R Z6672 u64 64),Z1943,Z1943⟩,⟨Z2990,(R (R Z7802 u44 44) u64 64),Z2990,Z2990⟩,(R (R Z4158 u78 78) u103 103)⟩,⟨⟨Z1160,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1160,Z1160⟩,⟨Z2276,(R Z6992 u98 98),Z2276,Z2276⟩,(R u45 (R u29 Z3121 29) 45),(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4557 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1266 29),(R (R Z5730 u96 96) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2331 45),Z7091,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z255,(R Z5114 u78 78),Z255,Z255⟩,⟨(R u93 Z1485 93),Z6008,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2576 49),(R Z7516 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3536⟩,⟨⟨(R Z562 u76 76),Z5381,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1799,(R Z6484 u88 88),Z1799,Z1799⟩,⟨Z2801,(R (R Z7669 u44 44) u88 88),Z2801,Z2801⟩,Z3818⟩,⟨⟨Z1029,(R Z5543 u103 103),Z1029,Z1029⟩,⟨Z2001,(R Z6805 u64 64),Z2001,Z2001⟩,Z3033,Z4318⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4632 u103 103) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1335,(R (R Z5783 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u109 Z2420 109),(R Z7166 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3320⟩,⟨⟨Z319,(R (R Z5146 u78 78) u96 96),Z319,Z319⟩,⟨(R u29 Z1506 29),Z6084,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2628,Z7543,Z2628,Z2628⟩,Z3617⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R Z5413 u56 56) u120 120),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1834,(R Z6552 u98 98),Z1834,Z1834⟩,⟨(R u49 Z2902 49),(R (R Z7734 u44 44) u98 98),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3866⟩,⟨⟨(R u93 Z1088 93),(R Z5580 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2121 109),(R (R Z6841 u44 44) u98 98),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R (R Z3075 u28 28) u44 44) u64 64),Z4370⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4706 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1359,(R Z5826 u103 103),Z1359,Z1359⟩,⟨(R u113 Z2508 113),Z7312,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3372⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5181 u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1590 93),Z6200,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2677 u120 120),(R (R (R Z7581 u28 28) u44 44) u83 83),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3680⟩,⟨⟨Z920,(R (R (R Z5460 u56 56) u96 96) u120 120),Z920,Z920⟩,⟨(R Z1868 u98 98),Z6620,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u106 Z2975 106),Z7770,(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z3934⟩,⟨⟨Z1139,Z5642,Z1139,Z1139⟩,⟨(R Z2214 u44 44),(R Z6877 u64 64),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3092,Z4432⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z5093 u78 78),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1448,(R (R (R Z5865 u56 56) u112 112) u120 120),Z1448,Z1448⟩,⟨(R u49 Z2525 49),(R Z7497 u83 83),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3488⟩,⟨⟨Z459,Z5339,Z459,Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6420 u83 83),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2754,(R (R (R Z7636 u28 28) u44 44) u88 88),Z2754,Z2754⟩,Z3761⟩,⟨⟨Z957,(R (R Z5505 u56 56) u120 120),Z957,Z957⟩,⟨Z1966,Z6692,Z1966,Z1966⟩,⟨Z2999,(R Z7825 u44 44),Z2999,Z2999⟩,(R (R (R Z4174 u56 56) u78 78) u120 120)⟩,⟨⟨Z1172,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1172,Z1172⟩,⟨(R u45 Z2298 45),Z7003,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4500 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4576 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5743 u56 56) u96 96) u112 112) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2338 45),(R Z7101 u83 83),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3260⟩,⟨⟨Z267,(R Z5129 u78 78),Z267,Z267⟩,⟨(R u93 Z1490 93),Z6024,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2587 49),(R Z7525 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3564⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z5387,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1814 u103 103),(R Z6500 u28 28),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2807,(R Z7680 u88 88),Z2807,Z2807⟩,Z3830⟩,⟨⟨(R (R Z1036 u83 83) u88 88),Z5557,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z2035,(R (R Z6811 u44 44) u83 83),Z2035,Z2035⟩,Z3038,Z4332⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4642 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1345,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1345,Z1345⟩,⟨(R (R Z2457 u16 16) u44 44),Z7207,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3327⟩,⟨⟨(R (R Z324 u8 8) u15 15),(R Z5154 u78 78),(R (R Z324 u8 8) u15 15),(R (R Z324 u8 8) u15 15)⟩,⟨(R u29 Z1510 29),(R Z6120 u83 83),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2650 u56 56),(R Z7548 u44 44),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3632⟩,⟨⟨Z830,(R Z5423 u103 103),Z830,Z830⟩,⟨Z1850,(R (R Z6568 u64 64) u98 98),Z1850,Z1850⟩,⟨(R u113 Z2934 113),(R (R Z7741 u44 44) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3875⟩,⟨⟨Z1101,Z5585,Z1101,Z1101⟩,⟨(R u106 Z2178 106),(R Z6849 u44 44),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3079,Z4398⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4716 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1380,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1380,Z1380⟩,⟨(R u113 Z2512 113),(R Z7370 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3384⟩,⟨⟨(R u72 Z392 72),(R (R Z5186 u78 78) u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1594 93),(R Z6292 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2682 49),(R Z7597 u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3697⟩,⟨⟨Z926,(R (R Z5477 u56 56) u120 120),Z926,Z926⟩,⟨(R u109 Z1905 109),(R Z6636 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u106 Z2982 106),(R (R Z7781 u44 44) u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩,(R Z4130 u78 78)⟩,⟨⟨(R Z1144 u88 88),(R (R Z5649 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2225,(R Z6948 u28 28),Z2225,Z2225⟩,Z3096,Z4446⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5099 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z5871 u56 56) u120 120),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u49 Z2529 49),(R (R Z7501 u28 28) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3495⟩,⟨⟨(R u106 Z495 106),(R Z5363 u96 96),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1733 u42 42),(R Z6436 u83 83),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2769,(R (R Z7641 u28 28) u88 88),Z2769,Z2769⟩,Z3765⟩,⟨⟨Z989,Z5515,Z989,Z989⟩,⟨Z1974,(R Z6712 u64 64),Z1974,Z1974⟩,⟨Z3009,Z7844,Z3009,Z3009⟩,(R Z4182 u78 78)⟩,⟨⟨(R (R Z1197 u83 83) u88 88),(R (R Z5702 u56 56) u120 120),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u109 Z2313 109),Z7029,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3183,(R (R Z4524 u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4600,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1304,(R (R (R Z5749 u56 56) u96 96) u120 120),Z1304,Z1304⟩,⟨(R u109 Z2363 109),(R (R Z7127 u28 28) u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u72 Z277 72),(R Z5136 u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1497 93),(R Z6052 u83 83),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2591 49),(R Z7532 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3578⟩,⟨⟨Z688,(R Z5394 u103 103),Z688,Z688⟩,⟨Z1819,(R Z6516 u28 28),Z1819,Z1819⟩,⟨Z2831,(R (R Z7698 u28 28) u44 44),Z2831,Z2831⟩,Z3847⟩,⟨⟨Z1042,(R Z5564 u103 103),Z1042,Z1042⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z6818 u28 28) u88 88),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,Z3046,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4680 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1349,(R Z5809 u112 112),Z1349,Z1349⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7235 u88 88),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3337⟩,⟨⟨(R u72 Z329 72),(R Z5164 u78 78),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6136,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2654 u56 56),Z7559,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5431,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1854,Z6584,Z1854,Z1854⟩,⟨Z2950,(R (R Z7747 u64 64) u98 98),Z2950,Z2950⟩,Z3880⟩,⟨⟨Z1111,(R Z5599 u96 96),Z1111,Z1111⟩,⟨(R u106 (R Z2186 u98 98) 106),Z6857,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,Z3084,Z4410⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4732,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1385 u28 28),(R (R (R Z5853 u56 56) u112 112) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2516 113),(R Z7397 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3434⟩,⟨⟨Z406,(R Z5190 u78 78),Z406,Z406⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6365,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2719 113),(R (R Z7612 u44 44) u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3722⟩,⟨⟨Z932,(R (R (R Z5484 u56 56) u103 103) u120 120),Z932,Z932⟩,⟨Z1934,Z6656,Z1934,Z1934⟩,⟨(R u106 Z2986 106),(R Z7786 u64 64),(R u106 Z2986 106),(R u106 Z2986 106)⟩,(R Z4142 u78 78)⟩,⟨⟨Z1148,(R (R (R Z5659 u56 56) u96 96) u120 120),Z1148,Z1148⟩,⟨Z2238,Z6953,Z2238,Z2238⟩,Z3100,(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5103 u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1471 29),Z5968,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2549 113),(R Z7506 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩,⟨⟨(R u12 Z516 12),(R Z5372 u96 96),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R Z1737 u42 42),(R (R Z6452 u28 28) u88 88),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2780,(R Z7652 u88 88),Z2780,Z2780⟩,Z3774⟩,⟨⟨Z995,(R Z5524 u103 103),Z995,Z995⟩,⟨Z1983,(R Z6735 u83 83),Z1983,Z1983⟩,Z3019,Z4274⟩,⟨⟨Z1203,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1203,Z1203⟩,⟨(R u109 Z2318 109),(R Z7082 u83 83),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3205,(R (R (R Z4539 u56 56) u96 96) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23118 ok23118)
